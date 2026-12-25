import GW.LEANFULLA.Statement

/-! The original-time mixed model and the existing quantile schedule model. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace GW.LEANFULLA

private theorem cdf_on_support {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) :
    ContinuousOn (cdf ν) (Icc a b) ∧ cdf ν a = 0 ∧ cdf ν b = 1 ∧ StrictMonoOn (cdf ν) (Icc a b) := by
  obtain ⟨hcont, ha, hb, hderiv⟩ := LEANG1.compact_event_cdf hab hν.1.continuousOn
    (fun x hx => (hν.2.1 x hx).le) ν hν.2.2
  refine ⟨hcont, ha, hb, strictMonoOn_of_deriv_pos (convex_Icc a b) hcont ?_⟩
  intro x hx
  rw [interior_Icc] at hx
  rw [(hderiv x hx).deriv]
  exact hν.2.1 x (Ioo_subset_Icc_self hx)

/-- The event CDF supplies the increasing clock in the mixed model. -/
theorem cdf_clock {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) :
    StrictMonoOn (cdf ν) (Ioo a b) ∧ MapsTo (cdf ν) (Ioo a b) (Ioo 0 1) := by
  obtain ⟨_, ha, hb, hmono⟩ := cdf_on_support hab hν
  refine ⟨hmono.mono Ioo_subset_Icc_self, fun x hx => ?_⟩
  exact ⟨ha ▸ hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
    hb ▸ hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩

/-- Linear extensions of the CDF at the support endpoints give a global
order isomorphism for transporting CDF representatives. -/
theorem orderIso_clock {a b : ℝ} (hab : a < b) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) :
    ∃ e : ℝ ≃o ℝ, EqOn e (cdf ν) (Icc a b) := by
  obtain ⟨hcont, ha, hb, hmono⟩ := cdf_on_support hab hν
  let H (x : ℝ) := cdf ν x + min (x - a) 0 + max (x - b) 0
  have hL : Monotone (fun x : ℝ => min (x - a) 0) :=
    fun _ _ hxy => min_le_min (sub_le_sub_right hxy _) le_rfl
  have hR : Monotone (fun x : ℝ => max (x - b) 0) :=
    fun _ _ hxy => max_le_max (sub_le_sub_right hxy _) le_rfl
  have heq : EqOn H (cdf ν) (Icc a b) := by
    intro x hx
    change cdf ν x + min (x - a) 0 + max (x - b) 0 = cdf ν x
    rw [min_eq_right (sub_nonneg.mpr hx.1), max_eq_right (sub_nonpos.mpr hx.2), add_zero, add_zero]
  have hstrict : StrictMono H := by
    intro x y hxy
    have hmid := monotone_cdf ν hxy.le
    change cdf ν x + min (x - a) 0 + max (x - b) 0 <
      cdf ν y + min (y - a) 0 + max (y - b) 0
    by_cases hx : x < a
    · have hleft : min (x - a) 0 < min (y - a) 0 := by
        rw [min_eq_left (sub_nonpos.mpr hx.le)]
        exact lt_min (by linarith) (by linarith)
      linarith [hR hxy.le]
    by_cases hy : b < y
    · have hright : max (x - b) 0 < max (y - b) 0 := by
        rw [max_eq_left (sub_nonneg.mpr hy.le)]
        exact max_lt (by linarith) (by linarith)
      linarith [hL hxy.le]
    · have ht := hmono ⟨le_of_not_gt hx, hxy.le.trans (le_of_not_gt hy)⟩
        ⟨(le_of_not_gt hx).trans hxy.le, le_of_not_gt hy⟩ hxy
      linarith [hL hxy.le, hR hxy.le]
  have hsurj : Surjective H := by
    intro y
    by_cases hl : y < 0
    · refine ⟨a + y, ?_⟩
      have hx : a + y ≤ a := by linarith
      have hc : cdf ν (a + y) = 0 := le_antisymm (ha ▸ monotone_cdf ν hx) (cdf_nonneg ν _)
      dsimp [H]
      rw [hc, min_eq_left (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (hx.trans hab.le))]
      ring
    by_cases hr : 1 < y
    · refine ⟨b + y - 1, ?_⟩
      have hx : b ≤ b + y - 1 := by linarith
      have hcx := monotone_cdf ν hx
      rw [hb] at hcx
      have hc : cdf ν (b + y - 1) = 1 := le_antisymm (cdf_le_one ν _) hcx
      dsimp [H]
      rw [hc, min_eq_right (sub_nonneg.mpr (hab.le.trans hx)), max_eq_left (sub_nonneg.mpr hx)]
      ring
    · have hy : y ∈ Icc (cdf ν a) (cdf ν b) := by rw [ha, hb]; exact ⟨le_of_not_gt hl, le_of_not_gt hr⟩
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hab.le hcont hy
      exact ⟨x, (heq hx).trans hxy⟩
  exact ⟨hstrict.orderIsoOfSurjective H hsurj, heq⟩

private theorem measurableVisit {a b : ℝ} {m : ℕ} (i : Fin (m + 1)) :
    Measurable (fun s : OriginalSchedule a b m => s.val i) :=
  (measurable_pi_apply i).comp measurable_subtype_coe

/-- Apply an increasing time coordinate without changing any cell rank. -/
def transformSchedule {a b : ℝ} {m : ℕ} {H : ℝ → ℝ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (s : OriginalSchedule a b m) : LEANMIX.Schedule m :=
  ⟨H ∘ s.val, fun i j hij => hH (s.property.2 i) (s.property.2 j) (s.property.1 hij),
    fun i => hI (s.property.2 i)⟩

theorem measurable_transformSchedule {a b : ℝ} {m : ℕ} {H : ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b))
    (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    Measurable (transformSchedule (m := m) hH hI) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ fun i => hm.comp (measurableVisit i)

def transformDesign {a b : ℝ} {H : ℝ → ℝ} (η : Measure (ScheduleDraw a b))
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) : LEANMIX.Design :=
  fun m => (stratum η m).map (transformSchedule hH hI)

theorem intensities_transform {a b : ℝ} {H : ℝ → ℝ} (η : Measure (ScheduleDraw a b))
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    let μ := transformDesign η hH hI
    LEANMIX.firstMeasure μ = firstIntensity η H ∧
    LEANMIX.lastMeasure μ = lastIntensity η H ∧
    LEANMIX.adjacentMeasure μ = adjacentIntensity η H ∧
    LEANMIX.visitMeasure μ = visitIntensity η H ∧
    ∀ N, LEANMIX.truncVisitMeasure μ N = truncatedVisitIntensity η H N := by
  dsimp only
  have ht (m : ℕ) := measurable_transformSchedule (m := m) hm hH hI
  have hv (m : ℕ) (i : Fin (m + 1)) :
      ((stratum η m).map (transformSchedule hH hI)).map (fun s => s.val i) =
        (stratum η m).map (fun s => H (s.val i)) :=
    Measure.map_map (LEANMIX.measurable_visit i) (ht m)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [LEANMIX.firstMeasure, firstIntensity, transformDesign, hv]
  · simp only [LEANMIX.lastMeasure, lastIntensity, transformDesign, hv]
  · unfold LEANMIX.adjacentMeasure adjacentIntensity transformDesign
    congr 1
    funext m
    apply Finset.sum_congr rfl
    intro i _
    exact Measure.map_map
      ((LEANMIX.measurable_visit i.castSucc).prodMk (LEANMIX.measurable_visit i.succ)) (ht m)
  · simp only [LEANMIX.visitMeasure, visitIntensity, transformDesign, hv]
  · intro N
    unfold LEANMIX.truncVisitMeasure LEANMIX.visitMeasure truncatedVisitIntensity
    congr 1
    funext m
    split <;> simp [transformDesign, hv, *]

/-- On the complete observed sample, the transformed likelihood still uses
exactly the original occupied cell, with both endpoints transformed. -/
theorem occupied_mass_transform {a b : ℝ} {H : ℝ → ℝ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (o : Observation a b) (F : ℝ → ℝ) :
    LEANMIX.cellMass (F ∘ H) (occupiedCell o) =
      LEANMIX.cellMass F (LEANMIX.occupied (transformSchedule hH hI o.2.1) o.2.2) := by
  rcases o with ⟨m, s, i⟩
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      change LEANMIX.cellMass (F ∘ H) (occupiedCell ⟨m, s, (Fin.last m).succ⟩) =
        LEANMIX.cellMass F (LEANMIX.occupied (transformSchedule hH hI s) (Fin.last m).succ)
      rw [LEANMIX.occupied_last]
      simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_last, LEANMIX.cellMass]
      rfl
    | cast i => simp [occupiedCell, LEANMIX.cellMass, transformSchedule]

theorem likelihood_transform {a b : ℝ} {H : ℝ → ℝ} {n : ℕ}
    (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (w : Sample a b n) (F : ℝ → ℝ) :
    likelihood w (F ∘ H) = LEANMIX.fullLikelihood (fun i => (w i).1)
      (fun i => (transformSchedule hH hI (w i).2.1, (w i).2.2)) F := by
  unfold likelihood LEANMIX.reducedLikelihood LEANMIX.fullLikelihood
  exact Finset.prod_congr rfl (fun i _ => occupied_mass_transform hH hI (w i) F)

/-- The two roles of each original visit give the same intensity after the
change of variable. The countably many schedule lengths are unrestricted. -/
theorem visit_balance {a b : ℝ} {H : ℝ → ℝ} (η : Measure (ScheduleDraw a b))
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1)) :
    firstIntensity η H + (adjacentIntensity η H).map Prod.snd = visitIntensity η H ∧
    lastIntensity η H + (adjacentIntensity η H).map Prod.fst = visitIntensity η H := by
  obtain ⟨hf, hl, ha, hv, _⟩ := intensities_transform η hm hH hI
  rw [← hf, ← hl, ← ha, ← hv]
  exact LEANMIX.visit_balance _

/-- The occupied experiment has the actual first and last intensities in
its tails and the actual adjacent-pair intensity in its middle. -/
theorem occupied_base_of_mixed_design {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    LEANMIX.cellBase (transformDesign η hH hI) =
      (tailDensity s₀).map Sum.inl +
        (LEANG1.originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
        (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
  obtain ⟨hf, hl, ha, _, _⟩ := intensities_transform η hm hH hI
  rcases hd with ⟨_, _, _, _, _, _, hs₀, hs₁, hJ, _⟩
  rw [LEANMIX.cellBase_split, hf, hl, ha, hs₀, hs₁, hJ]

private theorem tailDensity_add {s₀ s₁ : ℝ → ℝ}
    (hc : ContinuousOn s₀ (Icc 0 1)) (h₀ : ∀ x ∈ Icc 0 1, 0 ≤ s₀ x)
    (h₁ : ∀ x ∈ Icc 0 1, 0 ≤ s₁ x) :
    tailDensity (fun x => s₀ x + s₁ x) = tailDensity s₀ + tailDensity s₁ := by
  classical
  let s := Ioo (0 : ℝ) 1
  let ρ : Measure ℝ := volume.restrict s
  have hmeas : Measurable (s.piecewise s₀ (fun _ => 0)) :=
    (hc.mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hae : ∀ᵐ x ∂ρ, x ∈ s := ae_restrict_mem measurableSet_Ioo
  have hf : AEMeasurable (ENNReal.ofReal ∘ s₀) ρ := by
    apply hmeas.ennreal_ofReal.aemeasurable.congr
    filter_upwards [hae] with x hx
    simp [Function.comp_apply, piecewise_eq_of_mem s s₀ _ hx]
  have hsum : (ENNReal.ofReal ∘ fun x => s₀ x + s₁ x) =ᵐ[ρ]
      fun x => ENNReal.ofReal (s₀ x) + ENNReal.ofReal (s₁ x) := by
    filter_upwards [hae] with x hx
    exact ENNReal.ofReal_add (h₀ x (Ioo_subset_Icc_self hx)) (h₁ x (Ioo_subset_Icc_self hx))
  change ρ.withDensity _ = ρ.withDensity _ + ρ.withDensity _
  rw [withDensity_congr_ae hsum]
  ext A hA
  rw [Measure.add_apply, withDensity_apply _ hA, withDensity_apply _ hA, withDensity_apply _ hA]
  exact lintegral_add_left' (hf.mono_ac Measure.restrict_le_self.absolutelyContinuous) _

/-- Both domination alternatives give a finite weighted-error coefficient
for the actual quantile pushforward of the original schedules. -/
theorem weighted_error_of_mixed_design {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    let μ := transformDesign η hH hI
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ F, LEANMIX.ValidCDF F →
      (∫⁻ x, LEANMIX.sqError F id x ∂((2 : ℝ≥0∞) • visitIntensity η H)) ≤
        K * LEANMIX.reducedHellingerSq μ F id := by
  dsimp only
  obtain ⟨hf, hl, _, hv, hN⟩ := intensities_transform η hm hH hI
  rcases hd with ⟨hc, _, _, hn₀, hn₁, _, hs₀, hs₁, _, hdom⟩
  rw [← hv] at hdom ⊢
  rw [← LEANMIX.rowMeasure_eq]
  rcases hdom with ⟨C, N, hC⟩ | ⟨C, hC⟩
  · rw [← hN] at hC
    refine ⟨2 * (C : ℝ≥0∞) * (4 * N), ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.natCast_lt_top N)), ?_⟩
    exact fun F hF => LEANMIX.weighted_error_le_truncated _ N C hF LEANMIX.validCDF_id hC
  · rw [tailDensity_add hc.continuousOn hn₀ hn₁, ← hs₀, ← hs₁, ← hf, ← hl] at hC
    refine ⟨2 * (C : ℝ≥0∞) * 4, ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.coe_lt_top) ENNReal.ofNat_lt_top, ?_⟩
    exact fun F hF => LEANMIX.weighted_error_le_tails _ C hF LEANMIX.validCDF_id hC

#print axioms occupied_base_of_mixed_design
#print axioms orderIso_clock
#print axioms cdf_clock
#print axioms weighted_error_of_mixed_design
#print axioms intensities_transform
#print axioms occupied_mass_transform
#print axioms likelihood_transform
#print axioms visit_balance

end GW.LEANFULLA
