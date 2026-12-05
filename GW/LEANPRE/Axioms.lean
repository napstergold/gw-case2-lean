import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The sole imported empirical-process result, and its dyadic peeling. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANPRE

noncomputable section

/-- Square of the generalized Bernstein norm at scale one. The extended
integral keeps infinitely large norms out of a finite-radius ball. -/
def bernsteinSq {X : Type*} [MeasurableSpace X] (P : Measure X) (g : X → ℝ) :
    ℝ≥0∞ :=
  2 * ∫⁻ x, ENNReal.ofReal (Real.exp |g x| - 1 - |g x|) ∂P

def entropyMajorant {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    (g : ι → X → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ u > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (H u) ∧
    ∃ lo hi : Fin m → X → ℝ,
      (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧
        bernsteinSq P (hi i - lo i) ≤ ENNReal.ofReal (u^2)) ∧
      ∀ i, ∃ j, lo j ≤ g i ∧ g i ≤ hi j

def centeredScore {Ω X : Type*} [MeasurableSpace X] (P : Measure X)
    {n : ℕ} (sample : Fin n → Ω → X) (g : X → ℝ) (ω : Ω) : ℝ :=
  (∑ i, (g (sample i ω) - ∫ x, g x ∂P)) / Real.sqrt n

def deviation {Ω X ι : Type*} [MeasurableSpace X] (P : Measure X)
    {n : ℕ} (sample : Fin n → Ω → X) (g : ι → X → ℝ) (a : ℝ) : Set Ω :=
  {ω | ∃ i, a < |centeredScore P sample (g i) ω|}

/--
Van de Geer, *Empirical Processes in M-Estimation*, Cambridge (2000),
Theorem 5.11, generalized bracketing maximal inequality. This is the
scale-one, countable-class, C₁ = 1 specialization used here. In textbook
notation the remaining conditions are a ≤ √n R², a ≤ 8√n R, and
a ≥ C₀ max(R, ∫[a/(64√n),R] √H(u) du), with C₀² ≥ 2C².
The conclusion bounds the upper-tail probability by C exp(−a²/(2C²R²)).
We absorb C and C₀ into positive universal constants A, B, K and use
an integrable entropy majorant H and the strict deviation event.
-/
axiom vanDeGeer_5_11 :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧
    ∀ {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι]
      (Q : Measure Ω) (P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
      {n : ℕ} (sample : Fin n → Ω → X) (g : ι → X → ℝ) (H : ℝ → ℝ) (R a : ℝ),
      0 < n → (∀ i, Measurable (sample i)) →
      iIndepFun sample Q → (∀ i, Measure.map (sample i) Q = P) →
      (∀ i, Measurable (g i) ∧ Integrable (g i) P ∧
        bernsteinSq P (g i) ≤ ENNReal.ofReal (R^2)) →
      entropyMajorant P g H → (∀ u > 0, 0 ≤ H u) →
      IntervalIntegrable (fun u => Real.sqrt (H u)) volume (a/(64*Real.sqrt n)) R →
      0 < R → 0 < a → a/(64*Real.sqrt n) ≤ R →
      a ≤ Real.sqrt n * R^2 → a ≤ 8 * Real.sqrt n * R →
      K * max R (∫ u in a/(64*Real.sqrt n)..R, Real.sqrt (H u)) ≤ a →
      Q (deviation P sample g a) ≤ ENNReal.ofReal (A * Real.exp (-(a^2)/(B*R^2)))

theorem geometric_shell_sum {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (bad : Set Ω) (shell : ℕ → Set Ω) {A x : ℝ}
    (hA : 0 ≤ A) (hx : Real.log 2 ≤ x)
    (hcover : bad ⊆ ⋃ j, shell j)
    (htail : ∀ j, Q (shell j) ≤ ENNReal.ofReal (A * Real.exp (-(4:ℝ)^j*x))) :
    Q bad ≤ ENNReal.ofReal (2*A*Real.exp (-x)) := by
  have hx₀ : 0 ≤ x := (Real.log_nonneg (by norm_num)).trans hx
  let q := Real.exp (-x)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq : q ≤ 1/2 := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.mpr (neg_le_neg hx)
  have hq₁ : q < 1 := by linarith
  have hpow (j : ℕ) : (j:ℝ)+1 ≤ 4^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have hj : 0 ≤ (j:ℝ) := by positivity
      linarith
  have hterm (j : ℕ) : A * Real.exp (-(4:ℝ)^j*x) ≤ A*q*q^j := by
    rw [mul_assoc, ← pow_succ', show q ^ (j+1) = Real.exp (-(x*((j:ℝ)+1))) by
      dsimp [q]
      rw [← Real.exp_nat_mul, Nat.cast_succ]
      congr 1
      ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    rw [neg_mul, neg_le_neg_iff, mul_comm x]
    exact mul_le_mul_of_nonneg_right (hpow j) hx₀
  calc
    Q bad ≤ Q (⋃ j, shell j) := measure_mono hcover
    _ ≤ ∑' j, Q (shell j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (A*q*q^j) :=
      ENNReal.tsum_le_tsum fun j => (htail j).trans (ENNReal.ofReal_le_ofReal (hterm j))
    _ = ENNReal.ofReal (A*q*(1-q)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one hq₀ hq₁]
    _ ≤ ENNReal.ofReal (2*A*q) := by
      apply ENNReal.ofReal_le_ofReal
      have hinv : (1-q)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1-q)]
        linarith
      calc
        A*q*(1-q)⁻¹ ≤ A*q*2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hA hq₀)
        _ = 2*A*q := by ring

/-- Countable covers may depend on the shell. The violation event itself
may be evaluated by outer measure. -/
theorem bernoulliPeeling {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Countable ι]
    (Q : Measure Ω) (P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (sample : Fin n → Ω → X)
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) :
    ∃ A B K : ℝ, 0 < A ∧ 0 < B ∧ 0 < K ∧
    ∀ (bad : Set Ω) (g : ℕ → ι → X → ℝ) (H : ℝ → ℝ) (c b : ℝ),
      0 < c → 0 < b →
      (∀ u > 0, 0 ≤ H u) →
      (∀ j, entropyMajorant P (g j) H) →
      (∀ j, let d := (2:ℝ)^j*b; let R := c*d; let a := Real.sqrt n*d^2/4
        d ≤ 2 →
        (∀ i, Measurable (g j i) ∧ Integrable (g j i) P ∧
          bernsteinSq P (g j i) ≤ ENNReal.ofReal (R^2)) ∧
        IntervalIntegrable (fun u => Real.sqrt (H u)) volume (a/(64*Real.sqrt n)) R ∧
        a/(64*Real.sqrt n) ≤ R ∧ a ≤ Real.sqrt n * R^2 ∧ a ≤ 8 * Real.sqrt n * R ∧
        K * max R (∫ u in a/(64*Real.sqrt n)..R, Real.sqrt (H u)) ≤ a) →
      (bad ⊆ ⋃ j : ℕ, if (2:ℝ)^j*b ≤ 2 then
        deviation P sample (g j) (Real.sqrt n*((2:ℝ)^j*b)^2/4) else ∅) →
      Real.log 2 ≤ n*b^2/(16*B*c^2) →
      Q bad ≤ ENNReal.ofReal (2*A*Real.exp (-(n*b^2/(16*B*c^2)))) := by
  obtain ⟨A, B, K, hA, hB, hK, hmax⟩ := vanDeGeer_5_11
  refine ⟨A, B, K, hA, hB, hK, ?_⟩
  intro bad g H c b hc hb hH hent hcond hcover hlarge
  apply geometric_shell_sum Q bad _ hA.le hlarge hcover
  intro j
  let d := (2:ℝ)^j*b
  by_cases hj : d ≤ 2
  · rw [if_pos hj]
    obtain ⟨hball, hint, hcut, hupper₁, hupper₂, hlower⟩ := hcond j hj
    have hd : 0 < d := by positivity
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hz : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    refine (hmax Q P sample (g j) H (c*d) (Real.sqrt n*d^2/4)
      hn hs hind hlaw hball (hent j) hH hint (mul_pos hc hd)
      (by positivity) hcut hupper₁ hupper₂ hlower).trans_eq ?_
    apply congrArg (fun t : ℝ => ENNReal.ofReal (A * Real.exp t))
    rw [show (Real.sqrt (n:ℝ) * d^2 / 4)^2 = n*d^4/16 by
      calc
        _ = (Real.sqrt (n:ℝ))^2*d^4/16 := by ring
        _ = _ := by rw [hz]]
    rw [show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    dsimp [d]
    field_simp
    ring
  · rw [if_neg hj, measure_empty]
    exact zero_le _

end
end GW.LEANPRE
