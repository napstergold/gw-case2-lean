import GW.LEANFULLA.OracleMoments

/-! A retained mark has a single informative coordinate throughout
a parent interval. This gives the usual iid marked-prefix readout. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

/-- The informative coordinate selected by the parent score. For an
inactive mark, the coordinate does not matter because its score is zero. -/
def mixedRetainedCoordinate (y b : ℝ) (S : Set ℝ) : Cell → ℝ := by
  classical
  exact Sum.elim id (Sum.elim
    (fun p : ℝ × ℝ => if p.1 ∈ S ∧ y+b ≤ p.2 then p.1 else p.2) id)

theorem measurable_mixedRetainedCoordinate {S : Set ℝ} (hS : MeasurableSet S) (y b : ℝ) :
    Measurable (mixedRetainedCoordinate y b S) := by
  classical
  exact measurable_id.sumElim ((measurable_fst.ite
    ((measurable_fst hS).inter (measurableSet_le measurable_const measurable_snd))
    measurable_snd).sumElim measurable_id)

/-- Every prefix is the parent score restricted by its informative
coordinate. A retained upper partner cannot itself lie in the parent. -/
theorem mixed_retained_mark_prefix {S : Set ℝ} {y b : ℝ}
    (hS : S ⊆ Iio (y+b)) (w : ℝ → ℝ) (c : Cell) (t : ℝ) :
    mixedMovingOracle y b (S ∩ Iic t) w c =
      if mixedRetainedCoordinate y b S c ≤ t then mixedMovingOracle y b S w c else 0 := by
  classical
  rcases c with v | p | v
  · by_cases hv : v ∈ S <;> by_cases ht : v ≤ t <;>
      simp [mixedMovingOracle, mixedRetainedCoordinate, hv, ht]
  · by_cases hp : p.1 ∈ S ∧ y+b ≤ p.2
    · have hremote : p.2 ∉ S := fun hm => (not_lt_of_ge hp.2) (hS hm)
      by_cases ht : p.1 ≤ t <;>
        simp [mixedMovingOracle, mixedRetainedCoordinate, movingOracle, hp, hp.1, hp.2, ht, hremote]
    · have hp' : ¬ ((p.1 ∈ S ∧ p.1 ≤ t) ∧ y+b ≤ p.2) :=
        fun h => hp ⟨h.1.1,h.2⟩
      by_cases ht : p.2 ≤ t <;>
        simp [mixedMovingOracle, mixedRetainedCoordinate, movingOracle, hp, hp', ht]
  · by_cases hv : v ∈ S <;> by_cases ht : v ≤ t <;>
      simp [mixedMovingOracle, mixedRetainedCoordinate, hv, ht]

/-- A fourth-moment budget for the same parent score follows from its
second-moment bound and the largest possible retained reciprocal. -/
theorem mixed_retained_fourth_le_second {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {y b : ℝ} (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    {S : Set ℝ} (hS : MeasurableSet S) {w : ℝ → ℝ} (hw : Measurable w)
    (hwS : ∀ t ∈ S, |w t-y| ≤ b/2) :
    let Y := mixedMovingOracle y b S w
    (∫ c, (Y c)^4 ∂cellLaw μ) ≤ (2/b)^2*(∫ c, (Y c)^2 ∂cellLaw μ) := by
  let Y := mixedMovingOracle y b S w
  have hY : Measurable Y := measurable_mixedMovingOracle hS hw y b
  have hcap c : |Y c| ≤ 2/b := abs_mixedMovingOracle_le hb hy₀ hy₁ hwS c
  have hint (k : ℕ) : Integrable (fun c => (Y c)^k) (cellLaw μ) := by
    apply integrable_of_abs_le (M := (2/b)^k) (hY.pow_const k)
    exact ae_of_all _ fun c => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcap c) k
  change (∫ c, (Y c)^4 ∂cellLaw μ) ≤ _
  rw [← integral_const_mul]
  refine integral_mono (hint 4) ((hint 2).const_mul _) fun c => ?_
  change (Y c)^4 ≤ (2/b)^2*(Y c)^2
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) (hcap c) 2
  rw [sq_abs] at hsquare
  simpa only [← pow_add] using
    mul_le_mul_of_nonneg_right hsquare (sq_nonneg (Y c))

#print axioms measurable_mixedRetainedCoordinate
#print axioms mixed_retained_mark_prefix
#print axioms mixed_retained_fourth_le_second

end GW.LEANFULLA
