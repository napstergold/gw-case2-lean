import GW.LEANFULLB.RetainedDrift
import GW.LEANFULLB.RemainingVariance

/-! At the selected window, the original Poisson compensators add
when the two disjoint parts of the retained score are put together. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (Configuration markSum)
open private weightedMark weightedMark_measurable from GW.LEANFULLB.PoissonPrefix
open private measurable_retainedCellEndpoint abs_retainedCellWeight_le windowBump_bounds
  from GW.LEANFULLB.MixedTrial
open private empiricalMarks empiricalMarks_finite integral_empiricalMarks
  from GW.LEANFULLB.EmpiricalWindow

noncomputable section

private theorem remainingWeight_zero_off_endpoint {a h D : ℝ} (c : Cell)
    (hc : retainedCellEndpoint a h c ∉ Ioc (a-2*h) (a+2*h)) :
    remainingCellWeight a h D c = 0 := by
  classical
  rcases c with t | p | t
  · exact indicator_of_not_mem hc _
  · change retainedEndpoint a h p ∉ Ioc (a-2*h) (a+2*h) at hc
    have hp : p ∉ retainedWindow a h D 1 := by
      intro hw
      by_cases h₁ : p.1 ∈ Ioc (a-2*h) (a+2*h)
      · exact hc (by simpa only [retainedEndpoint, if_pos h₁] using h₁)
      · have h₂ := hw.2.resolve_left h₁
        exact hc (by simpa only [retainedEndpoint, if_neg h₁] using h₂)
    simp [remainingCellWeight, retainedWeight, hp, indicator_apply]
  · change (Ioc (a-2*h) (a+2*h)).indicator (fun t : ℝ => -(1/(1-t))) t = 0
    exact indicator_of_not_mem hc _

/-- The remaining prefix controls the centered score in every monotone
fitted tent direction. -/
theorem remaining_fitted_score_of_prefix (σ : Measure Cell) [IsFiniteMeasure σ]
    (w : Configuration Cell) {a h D d A : ℝ} (hh : 0 ≤ h)
    (hD : 0 < D) (hd : 0 < d) (hlo : d ≤ a-2*h) (hhi : a+2*h ≤ 1-d)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hp : ∀ t ∈ Icc (a-2*h) (a+2*h),
      |weightedPrefix σ (retainedCellEndpoint a h) (remainingCellWeight a h D) (a-2*h) t w| ≤ A) :
    let e := retainedCellEndpoint a h
    let g := remainingCellWeight a h D
    let f := fun c => g c * windowBump a h (F (e c))
    |markSum f w - ∫ x, f x ∂σ| ≤ h*A := by
  dsimp only
  let e := retainedCellEndpoint a h
  let g := remainingCellWeight a h D
  have he := measurable_retainedCellEndpoint a h
  have hg := measurable_remainingCellWeight a h D
  letI := empiricalMarks_finite w
  have hf : Measurable (fun c => g c * windowBump a h (F (e c))) :=
    hg.mul ((windowBump_lipschitz a h).continuous.measurable.comp (hF.measurable.comp he))
  rw [← integral_empiricalMarks w hf]
  refine signed_endpoint_fitted_tent_bound (empiricalMarks w) σ he hg
    ((one_div_pos.mpr hd).le.trans (le_max_left _ _)) (abs_remainingCellWeight_le hD hd hlo hhi)
    (l := a-2*h) (r := a+2*h) (by linarith) hh hF remainingWeight_zero_off_endpoint ?_
  intro t ht
  rw [← integral_indicator (he measurableSet_Icc), ← integral_indicator (he measurableSet_Icc)]
  change |(∫ x, weightedMark e g (Icc (a-2*h) t) x ∂empiricalMarks w) -
    ∫ x, weightedMark e g (Icc (a-2*h) t) x ∂σ| ≤ A
  rw [integral_empiricalMarks w (weightedMark_measurable he hg measurableSet_Icc)]
  exact hp t ht

/-- The original-intensity score uses every retained middle mark and
both tail marks. Its two parts share the same fitted direction. -/
def fullRetainedWeight (a h b : ℝ) : Cell → ℝ := by
  classical
  let I := Ioc (a-2*h) (a+2*h)
  exact Sum.elim (I.indicator fun t => 1/t)
    (Sum.elim (retainedWeight a h b 1) (I.indicator fun t => -(1/(1-t))))

theorem measurable_fullRetainedWeight (a h b : ℝ) : Measurable (fullRetainedWeight a h b) := by
  unfold fullRetainedWeight
  exact ((measurable_const.div measurable_id).indicator measurableSet_Ioc).sumElim
    ((measurable_retainedWeight a h b 1).sumElim
      (((measurable_const.div (measurable_const.sub measurable_id)).neg).indicator measurableSet_Ioc))

/-- Away from the two endpoints, a single cap applies to the tails
and to the retained middle records. -/
theorem abs_fullRetainedWeight_le {a h b d : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (hlo : d ≤ a-2*h) (hhi : a+2*h ≤ 1-d) (x : Cell) :
    |fullRetainedWeight a h b x| ≤ 1/b := by
  classical
  rcases x with t | p | t
  · change |(Ioc (a-2*h) (a+2*h)).indicator (fun t : ℝ => 1/t) t| ≤ 1/b
    by_cases ht : t ∈ Ioc (a-2*h) (a+2*h)
    · have hbt := hbd.trans (hlo.trans ht.1.le)
      rw [indicator_of_mem ht, abs_of_nonneg (one_div_pos.mpr (hb.trans_le hbt)).le]
      exact one_div_le_one_div_of_le hb hbt
    · rw [indicator_of_not_mem ht, abs_zero]
      exact (one_div_pos.mpr hb).le
  · exact abs_retainedWeight_le hb p
  · change |(Ioc (a-2*h) (a+2*h)).indicator (fun t : ℝ => -(1/(1-t))) t| ≤ 1/b
    by_cases ht : t ∈ Ioc (a-2*h) (a+2*h)
    · have hbt : b ≤ 1-t := by linarith [ht.2]
      rw [indicator_of_mem ht, abs_neg, abs_of_nonneg (one_div_pos.mpr (hb.trans_le hbt)).le]
      exact one_div_le_one_div_of_le hb hbt
    · rw [indicator_of_not_mem ht, abs_zero]
      exact (one_div_pos.mpr hb).le

theorem fullRetainedWeight_split {a h b D : ℝ} (hbD : b ≤ D) (hD₁ : D ≤ 1) (x : Cell) :
    fullRetainedWeight a h b x = retainedCellWeight a h b D x + remainingCellWeight a h D x := by
  classical
  rcases x with t | p | t
  · simp [fullRetainedWeight, retainedCellWeight, remainingCellWeight]
  · let e := p.2 - p.1
    change retainedWeight a h b 1 p =
      retainedWeight a h b D p + {q : ℝ × ℝ | D < q.2-q.1}.indicator (retainedWeight a h D 1) p
    by_cases hgap : e ≤ D
    · have heq : p ∈ retainedWindow a h b 1 ↔ p ∈ retainedWindow a h b D := by
        change (e ∈ Icc b 1 ∧ _) ↔ (e ∈ Icc b D ∧ _)
        exact and_congr_left' ⟨fun h => ⟨h.1, hgap⟩, fun h => ⟨h.1, h.2.trans hD₁⟩⟩
      simp [retainedWeight, heq, indicator_of_not_mem, show ¬D < p.2-p.1 from not_lt_of_ge hgap]
    · have heq : p ∈ retainedWindow a h b 1 ↔ p ∈ retainedWindow a h D 1 := by
        change (e ∈ Icc b 1 ∧ _) ↔ (e ∈ Icc D 1 ∧ _)
        exact and_congr_left' ⟨fun h => ⟨(lt_of_not_ge hgap).le, h.2⟩, fun h => ⟨hbD.trans h.1, h.2⟩⟩
      have hnot : p ∉ retainedWindow a h b D := fun hx => hgap hx.1.2
      simp [retainedWeight, heq, hnot, indicator_of_mem, show D < p.2-p.1 from lt_of_not_ge hgap]
  · simp [fullRetainedWeight, retainedCellWeight, remainingCellWeight]

/-- A good trial prefix and a good remaining prefix give a deterministic
positive score budget before the fixed-count transfer. -/
theorem mixed_full_retained_score {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) (n : ℕ) (w : Configuration Cell)
    {a h b D c d A R : ℝ} (hh : 0 < h) (hhb : 2*h ≤ b) (hbD : b ≤ D)
    (hD₁ : D ≤ 1) (hc : 0 ≤ c) (hd : 0 < d) (hlo : d ≤ a-2*h) (hhi : a+2*h ≤ 1-d)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hrect : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (a-h/8) (a+h/8) → p.2-p.1 ∈ Icc b D →
      p ∈ orderedTriangle 0 1 ∧ c ≤ J p)
    (hclose : ∀ t ∈ Ioc (a-h/8) (a+h/8), |F t - t| ≤ h/8) :
    let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
    let ρ := (n : ℝ≥0∞) • P
    let e := retainedCellEndpoint a h
    let f := fun x => fullRetainedWeight a h b x * windowBump a h (F (e x))
    w ∉ mixedWindowFailure ρ a h b D A →
    (∀ t ∈ Icc (a-2*h) (a+2*h), |weightedPrefix ρ e (remainingCellWeight a h D) (a-2*h) t w| ≤ R) →
    (n : ℝ) * (h/4) * ((c*h^2/32) * Real.log (D/b)) - h*A - h*R ≤
      markSum f w - ∫ x, f x ∂ρ := by
  dsimp only
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  let ρ := (n : ℝ≥0∞) • P
  let e := retainedCellEndpoint a h
  let q := fun x => windowBump a h (F (e x))
  let f₁ := fun x => retainedCellWeight a h b D x * q x
  let f₂ := fun x => remainingCellWeight a h D x * q x
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  letI : IsFiniteMeasure ρ := P.smul_finite (by simp [ρ])
  have hb : 0 < b := by linarith
  have hD : 0 < D := hb.trans_le hbD
  have hq : Measurable q := (windowBump_lipschitz a h).continuous.measurable.comp
    (hF.measurable.comp (measurable_retainedCellEndpoint a h))
  have integrable_weighted {g : Cell → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
      Integrable (fun x => g x * q x) ρ := by
    refine (integrable_const (M*(h/2))).mono' (hg.mul hq).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hq' := windowBump_bounds (a := a) hh.le (F (e x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq'.1]
    exact mul_le_mul (hM x) hq'.2 hq'.1 ((abs_nonneg _).trans (hM x))
  have h₁ : Integrable f₁ ρ :=
    integrable_weighted (measurable_retainedCellWeight a h b D) (abs_retainedCellWeight_le hb)
  have h₂ : Integrable f₂ ρ :=
    integrable_weighted (measurable_remainingCellWeight a h D) (abs_remainingCellWeight_le hD hd hlo hhi)
  intro hgood hrem
  have htrial := mixed_retained_score_of_success hμ n w (A := A) hh hhb hbD hc hF hrect hclose
  dsimp only at htrial
  have hleft := htrial (fun t ht => le_of_not_gt (fun hbad => hgood ⟨t, ht, hbad⟩))
  have hright := neg_le_of_abs_le (remaining_fitted_score_of_prefix ρ w hh.le hD hd hlo hhi hF hrem)
  change _ ≤ markSum f₁ w - ∫ x, f₁ x ∂ρ at hleft
  change - (h*R) ≤ markSum f₂ w - ∫ x, f₂ x ∂ρ at hright
  have hsplit : (fun x => fullRetainedWeight a h b x * windowBump a h (F (e x))) =
      fun x => f₁ x + f₂ x := by
    funext x
    rw [fullRetainedWeight_split hbD hD₁, add_mul]
  change _ ≤ markSum (fun x => fullRetainedWeight a h b x * windowBump a h (F (e x))) w -
    ∫ x, fullRetainedWeight a h b x * windowBump a h (F (e x)) ∂ρ
  rw [hsplit, integral_add h₁ h₂, show markSum (fun x => f₁ x + f₂ x) w = markSum f₁ w + markSum f₂ w
    by simp [markSum, Finset.sum_add_distrib]]
  linarith only [hleft, hright]

#print axioms remaining_fitted_score_of_prefix
#print axioms measurable_fullRetainedWeight
#print axioms abs_fullRetainedWeight_le
#print axioms fullRetainedWeight_split
#print axioms mixed_full_retained_score

end
end GW.LEANFULLB
