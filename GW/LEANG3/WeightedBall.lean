import GW.LEANG3.JointException
import GW.LEANMIX.Hellinger
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANG3

open GW.LEANMIX

/-- Transfer the midpoint ball simultaneously to the squared weighted error
under either of the manuscript's visit-domination hypotheses. -/
theorem weighted_ball_exception {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} (design : Design) (fits : Ω → Set (ℝ → ℝ))
    {G : ℝ → ℝ} (hG : ValidCDF G) (hF : ∀ ω F, F ∈ fits ω → ValidCDF F)
    {C K d budget : ℝ≥0∞}
    (hdom : (∃ N : ℕ, visitMeasure design ≤ C • truncVisitMeasure design N ∧
        2 * C * (4 * N) ≤ K) ∨
      (visitMeasure design ≤ C • (firstMeasure design + lastMeasure design) ∧
        2 * C * 4 ≤ K))
    (hball : Except Q budget (fun ω => ∀ F ∈ fits ω,
      reducedHellingerSq design (fun x => (F x + G x) / 2) G ≤ d)) :
    Except Q budget (fun ω => ∀ F ∈ fits ω,
      (∫⁻ x, sqError F G x ∂rowMeasure design) ≤ K * 16 * d) := by
  refine hball.mono le_rfl ?_
  intro ω hω F hfit
  have hvalid := hF ω F hfit
  have hweighted : (∫⁻ x, sqError F G x ∂rowMeasure design) ≤
      K * reducedHellingerSq design F G := by
    rcases hdom with ⟨N, hN, hK⟩ | ⟨hT, hK⟩
    · exact (weighted_error_le_truncated design N C hvalid hG hN).trans
        (mul_le_mul_right' hK _)
    · exact (weighted_error_le_tails design C hvalid hG hT).trans
        (mul_le_mul_right' hK _)
  rw [mul_assoc]
  exact hweighted.trans (mul_le_mul_left'
    ((hellinger_le_midpoint design hvalid hG).trans (mul_le_mul_left' (hω F hfit) 16)) K)

/-- A pointwise error larger than D persists with magnitude at least D/2
on an interval of length D/2. Positive local row mass makes this incompatible
with the squared weighted ball. -/
theorem coarse_of_weighted_ball {μ : Measure ℝ} {F : ℝ → ℝ} (hF : Monotone F)
    {y d D : ℝ} {c : ℝ≥0∞} (hD : 0 < D) (hmargin : D / 2 ≤ d)
    (hlower : c • volume.restrict (Icc (y - 2*d) (y + 2*d)) ≤ μ)
    (hball : (∫⁻ x, sqError F id x ∂μ) <
      ENNReal.ofReal ((D / 2)^2) * (c * ENNReal.ofReal (D / 2))) :
    GW.LeanHalv.fitsOn F y d D := by
  intro t ht
  by_contra! hbad
  have hhalf : 0 ≤ D / 2 := by positivity
  have hpersist : ∃ a b : ℝ, b - a = D / 2 ∧
      Icc a b ⊆ Icc (y - 2*d) (y + 2*d) ∧
      ∀ x ∈ Icc a b, D / 2 ≤ |F x - x| := by
    rcases (lt_abs.mp hbad).symm with hneg | hpos
    · refine ⟨t - D / 2, t, by ring, ?_, ?_⟩
      · intro x hx
        exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
      · intro x hx
        exact (show D / 2 ≤ -(F x - x) by
          linarith [hx.1, hF hx.2]).trans (neg_le_abs _)
    · refine ⟨t, t + D / 2, by ring, ?_, ?_⟩
      · intro x hx
        exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
      · intro x hx
        exact (show D / 2 ≤ F x - x by
          linarith [hx.2, hF hx.1]).trans (le_abs_self _)
  obtain ⟨a, b, hlen, hsub, hband⟩ := hpersist
  have hmass : c * ENNReal.ofReal (D / 2) ≤ μ (Icc a b) := by
    have h := hlower (Icc a b)
    simpa only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr hsub, Real.volume_Icc, hlen] using h
  have hminor : ∀ x, (Icc a b).indicator (fun _ => ENNReal.ofReal ((D / 2)^2)) x ≤
      sqError F id x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      simpa only [sq_abs, id_eq, sqError] using pow_le_pow_left₀ hhalf (hband x hx) 2
    · rw [indicator_of_not_mem hx]
      exact zero_le _
  have hlimit := lintegral_mono hminor (μ := μ)
  rw [lintegral_indicator_const measurableSet_Icc] at hlimit
  exact (not_lt_of_ge ((mul_le_mul_left' hmass _).trans hlimit)) hball

#print axioms weighted_ball_exception
#print axioms coarse_of_weighted_ball

end GW.LEANG3
