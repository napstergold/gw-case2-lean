import GW.LEANFULLC.CombLinks
import Mathlib.MeasureTheory.Measure.Real

/-! The components of the S10.1 density integrate to one on the open triangle. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1

private abbrev triangle := orderedTriangle (0 : ℝ) 1

private theorem triangle_measurable : MeasurableSet triangle :=
  (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))

private theorem triangle_subset_closed : triangle ⊆ closedOrdered 0 1 :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, h.2.2.le⟩

private abbrev outsideFirst :=
  (Icc (0 : ℝ) (68/100) \ ⋃ i : Fin 3, core i) ∪ Icc (74/100) (75/100)

private abbrev fillerReturns (D : CombDesign) :=
  Icc (75/100 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)

private theorem core_measurable (i : Fin 3) : MeasurableSet (core i) := measurableSet_Icc

private theorem outside_measurable : MeasurableSet outsideFirst :=
  (measurableSet_Icc.diff (MeasurableSet.iUnion core_measurable)).union measurableSet_Icc

private theorem filler_measurable {D : CombDesign} (h : D.allowed) :
    MeasurableSet (fillerReturns D) :=
  measurableSet_Icc.diff ((comb_return_sets h).1.union (comb_return_sets h).2.1)

private theorem core_subset (i : Fin 3) : core i ⊆ Icc (0 : ℝ) (68/100) := by
  fin_cases i <;> norm_num [core, coreStart] <;> exact Icc_subset_Icc (by norm_num) (by norm_num)

private theorem outside_subset : outsideFirst ⊆ Icc (0 : ℝ) (3/4) := by
  rintro x (hx | hx)
  · exact ⟨hx.1.1, hx.1.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0:ℝ) ≤ 74/100).trans hx.1, by linarith [hx.2]⟩

private theorem bumpAt_measurable {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    Measurable (D.bumpAt i) :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.1.continuous.comp
    (continuous_id.sub continuous_const)).measurable

private theorem peakAt_measurable {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    Measurable (D.peakAt i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_,_,_⟩ := h
  exact (hs.continuous.comp (continuous_id.sub continuous_const)).measurable

private theorem link_measurable {D : CombDesign} (h : D.allowed)
    {S : Set ℝ} (hS : MeasurableSet S) (i : Fin 3) (q : ℝ) :
    Measurable (fun p : ℝ × ℝ => S.indicator (fun _ => q * D.peakAt i p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ => S.indicator (fun _ => q * D.peakAt i p.1) p.2) =
      (Prod.snd ⁻¹' S).indicator (fun p => q * D.peakAt i p.1) := by
    funext p
    rfl
  rw [heq]
  exact (measurable_const.mul ((peakAt_measurable h i).comp measurable_fst)).indicator
    (measurable_snd hS)

/-- The density defining the ordered visit law is Borel measurable. -/
theorem comb_density_measurable {D : CombDesign} (h : D.allowed) :
    Measurable D.density := by
  unfold CombDesign.density
  apply Measurable.indicator _ ((measurable_fst measurableSet_Icc).inter
    ((measurable_snd measurableSet_Icc).inter (measurableSet_le measurable_fst measurable_snd)))
  have hcore (i : Fin 3) : Measurable (fun p : ℝ × ℝ => D.bumpAt i p.1 * D.bumpAt i p.2) :=
    ((bumpAt_measurable h i).comp measurable_fst).mul ((bumpAt_measurable h i).comp measurable_snd)
  have hrect (i : Fin 3) :
      Measurable ((core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator ((core_measurable i).prod measurableSet_Icc)
  have hE := (comb_return_sets h).1
  have hL := (comb_return_sets h).2.1
  exact (((((measurable_const.mul (Finset.measurable_sum _ fun i _ => hcore i)).add
    (Finset.measurable_sum _ fun i _ => hrect i)).add
    (link_measurable h hE 1 _)).add (link_measurable h hL 2 _)).add (link_measurable h (filler_measurable h) 0 _)).add
    (measurable_const.indicator (outside_measurable.prod measurableSet_Icc))

private theorem bumpAt_nonzero {D : CombDesign} (h : D.allowed) {i : Fin 3}
    {x : ℝ} (hx : D.bumpAt i x ≠ 0) : x ∈ Ioo (coreStart i) (coreStart i + 1/10) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hs,_⟩ := h
  have hx' := hs (subset_closure (Function.mem_support.mpr hx))
  exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

private theorem core_integral {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    (∫ p in triangle, D.bumpAt i p.1 * D.bumpAt i p.2) = (∫ x, D.bump x)^2 / 2 := by
  let g := fun p : ℝ × ℝ => D.bumpAt i p.1 * D.bumpAt i p.2
  let U : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hinside {x : ℝ} (hx : D.bumpAt i x ≠ 0) : x ∈ Ioo (0 : ℝ) 1 := by
    have hcx := bumpAt_nonzero h hx
    have hh := core_subset i (Ioo_subset_Icc_self hcx)
    have hi : 0 ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by dsimp [coreStart] at hcx; linarith [hcx.1], hh.2.trans_lt (by norm_num)⟩
  have htri : triangle.indicator g = U.indicator g := by
    funext p
    by_cases hp : p ∈ U
    · by_cases hgp : g p = 0
      · by_cases ht : p ∈ triangle <;> simp [indicator_apply, hp, ht, hgp]
      · have ht : p ∈ triangle :=
          ⟨hinside (left_ne_zero_of_mul hgp), hinside (right_ne_zero_of_mul hgp), hp⟩
        simp [indicator_apply, hp, ht]
    · have ht : p ∉ triangle := fun hh => hp hh.2.2
      simp [indicator_apply, hp, ht]
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    apply (ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact Filter.Eventually.of_forall fun x => by
      rw [ae_iff]
      simp [eq_comm]
  have hswap : (∫ p in Uᶜ, g p) = ∫ p in U, g p := by
    rw [← integral_indicator hU.compl, ← integral_indicator hU, Measure.volume_eq_prod,
      ← integral_prod_swap (Uᶜ.indicator g)]
    apply integral_congr_ae
    rw [← Measure.volume_eq_prod]
    filter_upwards [hdiag] with p hp
    by_cases hl : p.1 < p.2
    · have hs : p.swap ∈ Uᶜ := not_lt_of_ge hl.le
      rw [indicator_of_mem hs, indicator_of_mem (show p ∈ U from hl)]
      exact mul_comm _ _
    · have hr : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hl) hp.symm
      have hs : p.swap ∉ Uᶜ := fun hh => hh hr
      rw [indicator_of_not_mem hs, indicator_of_not_mem (show p ∉ U from hl)]
  have hgi : Integrable g := by
    have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hbcont : Continuous (D.bumpAt i) := hb.continuous.comp (continuous_id.sub continuous_const)
    have hcompact : HasCompactSupport (D.bumpAt i) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun _ hx => Ioo_subset_Icc_self (bumpAt_nonzero h hx)) isClosed_Icc)
    have hbint : Integrable (D.bumpAt i) volume := hbcont.integrable_of_hasCompactSupport hcompact
    rw [Measure.volume_eq_prod]
    exact hbint.mul_prod hbint
  have htotal := integral_add_compl hU hgi
  rw [hswap, Measure.volume_eq_prod, integral_prod_mul] at htotal
  have hbshift : (∫ x, D.bumpAt i x) = ∫ x, D.bump x := integral_sub_right_eq_self _ _
  rw [hbshift, ← Measure.volume_eq_prod] at htotal
  rw [← integral_indicator triangle_measurable, htri, integral_indicator hU]
  nlinarith only [htotal]

private theorem triangle_rectangle_integral {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA' : A ⊆ Icc (0:ℝ) 1) (hB' : B ⊆ Icc (0:ℝ) 1)
    (hord : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (∫ p in triangle, (A ×ˢ B).indicator (fun _ => (1 : ℝ)) p) =
      volume.real A * volume.real B := by
  let R := A ×ˢ B
  let g := R.indicator (fun _ => (1 : ℝ))
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p.1 ≠ 0 ∧ p.2 ≠ 1 := by
    rw [Measure.volume_eq_prod]
    apply (ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ 0 ∧ p.2 ≠ 1)
      ((measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        (measurableSet_eq_fun measurable_snd measurable_const).compl)).2
    have hne (c : ℝ) : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ c := by
      rw [ae_iff]
      simp
    exact (hne 0).mono fun x hx => (hne 1).mono fun _ hy => ⟨hx,hy⟩
  have heq : triangle.indicator g =ᵐ[volume] g := by
    filter_upwards [hae] with p hp
    by_cases hR : p ∈ R
    · have h₁ := hA' hR.1
      have h₂ := hB' hR.2
      have ho := hord p.1 hR.1 p.2 hR.2
      exact indicator_of_mem (show p ∈ triangle from
        ⟨⟨lt_of_le_of_ne h₁.1 hp.1.symm, ho.trans_le h₂.2⟩,
        ⟨h₁.1.trans_lt ho, lt_of_le_of_ne h₂.2 hp.2⟩, ho⟩) _
    · have hzero : g p = 0 := indicator_of_not_mem hR _
      simp [indicator_apply, hzero]
  change (∫ p in triangle, g p) = _
  rw [← integral_indicator triangle_measurable, integral_congr_ae heq]
  change (∫ p, (A ×ˢ B).indicator (fun _ => (1:ℝ)) p) = _
  rw [integral_indicator (hA.prod hB), integral_const, smul_eq_mul, mul_one,
    measureReal_def, Measure.restrict_apply_univ, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

private theorem core_union_length : volume.real (⋃ i : Fin 3, core i) = (3/10 : ℝ) := by
  have hd : Pairwise (fun i j => Disjoint (core i) (core j)) := by
    have hdisj {i j : Fin 3} (hij : i < j) : Disjoint (core i) (core j) := by
      have hcast : ((i:ℕ):ℝ) + 1 ≤ ((j:ℕ):ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (show (i:ℕ) < (j:ℕ) from hij))
      refine Set.disjoint_left.2 (fun x hx hy => ?_)
      have hx' := hx.2
      have hy' := hy.1
      unfold coreStart at hx' hy'
      linarith only [hx',hy',hcast]
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hdisj hij
    · exact (hdisj hji).symm
  rw [measureReal_iUnion_fintype hd core_measurable (fun i => measure_Icc_lt_top.ne)]
  norm_num [core, Real.volume_real_Icc_of_le]

private theorem outside_length : volume.real outsideFirst = (39/100 : ℝ) := by
  have hU : MeasurableSet (⋃ i : Fin 3, core i) := MeasurableSet.iUnion core_measurable
  have hs : (⋃ i : Fin 3, core i) ⊆ Icc (0:ℝ) (68/100) := iUnion_subset core_subset
  have hd : Disjoint (Icc (0:ℝ) (68/100) \ ⋃ i : Fin 3, core i) (Icc (74/100) (75/100)) :=
    Set.disjoint_left.2 fun _ hx hy => by linarith [hx.1.2,hy.1]
  rw [measureReal_union hd measurableSet_Icc
      (measure_ne_top_of_subset diff_subset measure_Icc_lt_top.ne) measure_Icc_lt_top.ne,
    measureReal_diff hs hU measure_Icc_lt_top.ne, core_union_length]
  norm_num [Real.volume_real_Icc_of_le]

private theorem filler_length {D : CombDesign} (h : D.allowed) :
    volume.real (fillerReturns D) = 12/100-D.theta*(∑' j, D.a j)/8 := by
  have hR := comb_return_sets h
  have hsub := hR.2.2.trans (Icc_subset_Icc (by norm_num : (75/100:ℝ) ≤ 4/5)
    (by norm_num : (69/80:ℝ) ≤ 87/100))
  have hnonneg : 0 ≤ D.theta*(∑' j, D.a j)/8 :=
    div_nonneg (mul_nonneg h.2.2.1.le (tsum_nonneg fun j => (comb_stage_positive h j).1.le))
      (by norm_num)
  rw [measureReal_diff hsub (hR.1.union hR.2.1) measure_Icc_lt_top.ne,
    Real.volume_real_Icc_of_le (by norm_num), measureReal_def, comb_combined_return_length h,
    ENNReal.toReal_ofReal hnonneg]
  ring

private theorem triangle_finite : volume triangle ≠ ∞ :=
  measure_ne_top_of_subset (fun p (hp : p ∈ triangle) =>
    show p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from
      ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩) (by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)

private theorem triangle_integrable {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ p, |f p| ≤ M) : IntegrableOn f triangle :=
  Measure.integrableOn_of_bounded triangle_finite hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hM p)

private theorem comb_core_total {D : CombDesign} (h : D.allowed) :
    (∫ p in triangle, D.kappa * ∑ i : Fin 3, D.bumpAt i p.1 * D.bumpAt i p.2) =
      D.kappa * (3 * (∫ x, D.bump x)^2 / 2) := by
  have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [integral_const_mul, integral_finset_sum]
  · simp_rw [core_integral h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · intro i _
    apply triangle_integrable
      (((bumpAt_measurable h i).comp measurable_fst).mul
        ((bumpAt_measurable h i).comp measurable_snd))
    intro p
    have h₁ := hb (p.1-coreStart i)
    have h₂ := hb (p.2-coreStart i)
    change |D.bump (p.1-coreStart i) * D.bump (p.2-coreStart i)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg h₁.1 h₂.1)]
    exact (mul_le_mul h₁.2 h₂.2 h₂.1 zero_le_one).trans_eq (one_mul 1)

private theorem rectangle_integrable {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    IntegrableOn (S.indicator (fun _ => (1 : ℝ))) triangle := by
  classical
  apply triangle_integrable (M := 1) (measurable_const.indicator hS)
  intro p
  rw [indicator_apply]
  split_ifs <;> norm_num

private theorem fixed_core_total :
    (∫ p in triangle, ∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p) =
      (6/1000 : ℝ) := by
  have hI (i : Fin 3) : IntegrableOn ((core i ×ˢ returnBand i).indicator
      (fun _ => (1 : ℝ))) triangle :=
    rectangle_integrable ((core_measurable i).prod measurableSet_Icc)
  rw [integral_finset_sum _ (fun i _ => hI i)]
  have hint (i : Fin 3) :
      (∫ p in triangle, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p) =
        (2/1000 : ℝ) := by
    have hi : ((i:ℕ):ℝ) ≤ 2 := by
      have := i.isLt
      exact_mod_cast (by omega : (i:ℕ) ≤ 2)
    have hi₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have hR : returnBand i ⊆ Icc (0:ℝ) 1 := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [triangle_rectangle_integral (B := returnBand i) (core_measurable i) measurableSet_Icc
      ((core_subset i).trans (Icc_subset_Icc_right (by norm_num))) hR]
    · unfold core returnBand
      rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
      ring
    · intro x hx y hy
      have hx' := hx.2
      have hy' := hy.1
      unfold coreStart at hx'
      linarith
  simp_rw [hint]
  norm_num

private theorem fixed_outside_total :
    (∫ p in triangle, (outsideFirst ×ˢ Icc (87/100:ℝ) 1).indicator (fun _ => (1 : ℝ)) p) =
      (507/10000 : ℝ) := by
  rw [triangle_rectangle_integral outside_measurable measurableSet_Icc
    (outside_subset.trans (Icc_subset_Icc_right (by norm_num)))
    (Icc_subset_Icc_left (by norm_num))]
  · rw [outside_length, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  · intro x hx y hy
    linarith [(outside_subset hx).2,hy.1]

private theorem link_integrable {D : CombDesign} (h : D.allowed)
    {S : Set ℝ} (hS : MeasurableSet S) (i : Fin 3) (q : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => S.indicator (fun _ => q * D.peakAt i p.1) p.2)
      triangle := by
  classical
  have hw : 0 < D.peakWidth := h.2.2.2.2.2.1
  have hp := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply triangle_integrable (link_measurable h hS i q) (M := |q| * (2 / D.peakWidth))
  intro p
  rw [indicator_apply]
  split_ifs
  · unfold CombDesign.peakAt
    rw [abs_mul, abs_of_nonneg (hp _).1]
    exact mul_le_mul_of_nonneg_left (hp _).2 (abs_nonneg q)
  · rw [abs_zero]
    positivity

set_option maxHeartbeats 900000 in
/-- The mass of the density in the actual ordered sampling model is one. -/
theorem comb_density_integral {D : CombDesign} (h : D.allowed) :
    (∫ p in triangle, D.density p) = 1 := by
  let C (p : ℝ × ℝ) := D.kappa * ∑ i : Fin 3, D.bumpAt i p.1 * D.bumpAt i p.2
  let R (p : ℝ × ℝ) := ∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1 : ℝ)) p
  let E (p : ℝ × ℝ) := D.earlyReturns.indicator (fun _ => (8/D.theta)*D.peakAt 1 p.1) p.2
  let L (p : ℝ × ℝ) := D.lateReturns.indicator (fun _ => (8/D.theta)*D.peakAt 2 p.1) p.2
  let F (p : ℝ × ℝ) := (fillerReturns D).indicator (fun _ => D.filler*D.peakAt 0 p.1) p.2
  let O := (outsideFirst ×ˢ Icc (87/100:ℝ) 1).indicator (fun _ => (1 : ℝ))
  have hform : ∫ p in triangle, D.density p = ∫ p in triangle, (C+R+E+L+F+O) p := by
    apply setIntegral_congr_fun triangle_measurable
    intro p hp
    unfold CombDesign.density
    rw [indicator_of_mem (triangle_subset_closed hp)]
    rfl
  have hb := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC : IntegrableOn C triangle := by
    have hi (i : Fin 3) : IntegrableOn (fun p : ℝ × ℝ => D.bumpAt i p.1 * D.bumpAt i p.2)
        triangle := by
      apply triangle_integrable (M := 1) (((bumpAt_measurable h i).comp measurable_fst).mul
        ((bumpAt_measurable h i).comp measurable_snd))
      intro p
      change |D.bump (p.1-coreStart i) * D.bump (p.2-coreStart i)| ≤ 1
      rw [abs_mul, abs_of_nonneg (hb _).1, abs_of_nonneg (hb _).1]
      exact (mul_le_mul (hb _).2 (hb _).2 (hb _).1 zero_le_one).trans_eq (one_mul 1)
    exact (integrable_finset_sum _ (fun i _ => hi i)).const_mul _
  have hR : IntegrableOn R triangle := integrable_finset_sum _ (fun i _ =>
    rectangle_integrable ((core_measurable i).prod measurableSet_Icc))
  have hE : IntegrableOn E triangle := link_integrable h (comb_return_sets h).1 1 _
  have hL : IntegrableOn L triangle := link_integrable h (comb_return_sets h).2.1 2 _
  have hF : IntegrableOn F triangle := link_integrable h (filler_measurable h) 0 _
  have hO : IntegrableOn O triangle := rectangle_integrable (outside_measurable.prod measurableSet_Icc)
  rw [hform]
  rw [integral_add' (μ := volume.restrict triangle) ((((hC.add hR).add hE).add hL).add hF) hO,
    integral_add' (μ := volume.restrict triangle) (((hC.add hR).add hE).add hL) hF,
    integral_add' (μ := volume.restrict triangle) ((hC.add hR).add hE) hL,
    integral_add' (μ := volume.restrict triangle) (hC.add hR) hE,
    integral_add' (μ := volume.restrict triangle) hC hR]
  have hf := comb_peak_link_integral h (filler_measurable h)
    (show fillerReturns D ⊆ Icc (3/4 : ℝ) (87/100) from fun _ hp => ⟨by linarith [hp.1.1],hp.1.2⟩)
    0 D.filler
  dsimp [C,R,E,L,F,O]
  rw [comb_core_total h, fixed_core_total, (comb_return_group_mass h).1,
    (comb_return_group_mass h).2, hf, filler_length h, fixed_outside_total]
  have hIb : 0 < ∫ x, D.bump x := comb_bump_integral_pos h
  unfold CombDesign.kappa
  field_simp [hIb.ne']
  ring

/-- The ordered comb visit law is a probability measure. -/
theorem comb_probability_design {D : CombDesign} (h : D.allowed) :
    IsProbabilityMeasure D.visitLaw := by
  obtain ⟨K,_,hK⟩ := comb_density_bounds h
  have hint := triangle_integrable (comb_density_measurable h)
    (fun p => (abs_of_nonneg (hK p).1).trans_le (hK p).2)
  constructor
  rw [CombDesign.visitLaw, originalDesign, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ p, ENNReal.ofReal (D.density p) ∂volume.restrict triangle) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun p => (hK p).1),
    comb_density_integral h, ENNReal.ofReal_one]

#print axioms comb_density_measurable
#print axioms comb_density_integral
#print axioms comb_probability_design

end GW.LEANFULLC
