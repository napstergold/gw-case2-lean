import GW.LEANFULLC.CoefficientTranslation
import GW.LEANFULLC.VisitGeometry

/-! The probability-square estimates can use a globally nonnegative
representative because the law and all the row conditions use the square. -/

open Filter Function MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANG1

private abbrev I := Icc (0 : ℝ) 1

def nonnegativeVisits (J : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := max 0 (J p)

theorem nonnegativeVisits_data {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hsym : ∀ x u, J (x,u) = J (u,x))
    (h₀ : ∀ p ∈ I ×ˢ I, 0 ≤ J p) :
    Measurable (nonnegativeVisits J) ∧ (∀ p, 0 ≤ nonnegativeVisits J p) ∧
      (∀ x u, nonnegativeVisits J (x,u) = nonnegativeVisits J (u,x)) ∧
      EqOn (nonnegativeVisits J) J (I ×ˢ I) ∧
      originalDesign 0 1 (nonnegativeVisits J) = originalDesign 0 1 J := by
  have heq : EqOn (nonnegativeVisits J) J (I ×ˢ I) :=
    fun p hp => max_eq_right (h₀ p hp)
  refine ⟨measurable_const.max hJ, fun _ => le_max_left _ _,
    fun x u => congrArg (max 0) (hsym x u), heq, ?_⟩
  unfold originalDesign
  apply withDensity_congr_ae
  have htri : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  filter_upwards [ae_restrict_mem (μ := volume) htri] with p hp
  exact congrArg ENNReal.ofReal (heq ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩)

theorem visitRowIncrement_congr_square {J J' : ℝ × ℝ → ℝ}
    (heq : EqOn J' J (I ×ˢ I)) {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) :
    visitRowIncrement J' (x,z) = visitRowIncrement J (x,z) := by
  unfold visitRowIncrement
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change |J' (x,u)-J' (z,u)| = |J (x,u)-J (z,u)|
  rw [heq (show (x,u) ∈ I ×ˢ I from ⟨hx,hu⟩), heq (show (z,u) ∈ I ×ˢ I from ⟨hz,hu⟩)]

theorem rowIntegralBound_congr_square {J J' : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (heq : EqOn J' J (I ×ˢ I)) {x H : ℝ} (hx : x ∈ I) :
    RowIntegralBound J' x H ↔ RowIntegralBound J x H := by
  have hmass : EqOn (pooledRowMass J') (pooledRowMass J) I := by
    intro u hu
    unfold pooledRowMass
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => heq ⟨hz,hu⟩
  have hS : I ∩ {u | 0 < pooledRowMass J' u} = I ∩ {u | 0 < pooledRowMass J u} := by
    ext u
    change (u ∈ I ∧ 0 < pooledRowMass J' u) ↔ (u ∈ I ∧ 0 < pooledRowMass J u)
    exact and_congr_right fun hu => by rw [hmass hu]
  have hm : Measurable (pooledRowMass J) := by
    unfold pooledRowMass
    exact measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left').measurable
  have hSm : MeasurableSet (I ∩ {u | 0 < pooledRowMass J u}) :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hm)
  have hq : EqOn (fun u => J' (x,u)^2 / pooledRowMass J' u)
      (fun u => J (x,u)^2 / pooledRowMass J u) (I ∩ {u | 0 < pooledRowMass J u}) := by
    intro u hu
    change J' (x,u)^2 / pooledRowMass J' u = J (x,u)^2 / pooledRowMass J u
    rw [heq (show (x,u) ∈ I ×ˢ I from ⟨hx,hu.1⟩), hmass hu.1]
  dsimp only [RowIntegralBound]
  rw [hS, integrableOn_congr_fun hq hSm, setIntegral_congr_fun hSm hq]

#print axioms nonnegativeVisits_data
#print axioms visitRowIncrement_congr_square
#print axioms rowIntegralBound_congr_square

end GW.LEANFULLC
