import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Dyadic shell peeling for the midpoint likelihood bound in the GW manuscript. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace GW.LEANEMP

theorem exists_dyadic_shell {r d : ℝ} (hr : 0 < r) (hd : r < d) :
    ∃ j : ℕ, r * 2^j < d ∧ d ≤ 2 * (r * 2^j) := by
  have hex : ∃ k : ℕ, d ≤ r * 2^k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d / r) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, ((div_lt_iff₀ hr).1 hk).le.trans_eq (mul_comm _ _)⟩
  have hfind := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h
    simp [h] at hfind
    exact (not_le_of_gt hd) hfind
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j, lt_of_not_ge (Nat.find_min hex (by omega)), ?_⟩
  rw [hj, pow_succ] at hfind
  nlinarith only [hfind]

/-- Geometric domination of all dyadic shell probabilities, at initial exponent (a ge 1). -/
theorem dyadic_shell_series {C a : ℝ} (hC : 0 ≤ C) (ha : 1 ≤ a) :
    (∑' j : ℕ, ENNReal.ofReal (C * Real.exp (-a * 4^j))) ≤
      ENNReal.ofReal (2 * C * Real.exp (-a)) := by
  have hpow (j : ℕ) : (j : ℝ) + 1 ≤ 4^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      push_cast
      rw [pow_succ]
      nlinarith only [ih, Nat.cast_nonneg (α := ℝ) j]
  let q := Real.exp (-a)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq2 : q ≤ 1 / 2 := by
    have ha' : 2 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    dsimp [q]
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos a), one_mul]
    exact ha'
  have hq1 : q < 1 := by linarith
  calc
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (C * q * q^j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← pow_succ']
      apply mul_le_mul_of_nonneg_left _ hC
      dsimp [q]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      nlinarith only [mul_le_mul_of_nonpos_left (hpow j) (by linarith : -a ≤ 0)]
    _ = ENNReal.ofReal (C * q * (1 - q)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (mul_nonneg hC hq0) (pow_nonneg hq0 _))
          ((summable_geometric_of_lt_one hq0 hq1).mul_left (C * q)),
        tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc 2 C q, mul_comm 2 (C * q)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hq0)
      rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - q)]
      linarith

section
variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Strict score and radius slack let a countable class cover the superlevel event,
even when the original parameter class has no measurable supremum. The per-shell
estimate is the input supplied by a localized maximal inequality. -/
theorem likelihood_peeling
    (μ : Measure Ω) (distance : ι → ℝ) (empirical : ι → Ω → ℝ)
    (population : ι → ℝ) (countableFits : Set ι) (hc : countableFits.Countable)
    (r scale C a : ℝ) (hr : 0 < r) (hs : 0 < scale) (hC : 0 ≤ C) (ha : 1 ≤ a)
    (hmean : ∀ f, population f ≤ -(distance f)^2 / 2)
    (hmeas : ∀ f ∈ countableFits, Measurable (empirical f))
    (approx : ∀ f ω ε, 0 < ε → ∃ g ∈ countableFits,
      distance g < distance f + ε ∧
      empirical f ω - population f < empirical g ω - population g + ε)
    (hshell : ∀ j : ℕ, μ {ω | ∃ g ∈ countableFits, distance g ≤ 3 * (r * 2^j) ∧
        scale * (r * 2^j)^2 / 4 < scale * (empirical g ω - population g)} ≤
      ENNReal.ofReal (C * Real.exp (-a * 4^j))) :
    ∃ cover : Set Ω, MeasurableSet cover ∧
      {ω | ∃ f, r < distance f ∧ 0 ≤ empirical f ω} ⊆ cover ∧
      μ cover ≤ ENNReal.ofReal (2 * C * Real.exp (-a)) := by
  let shell (j : ℕ) := {ω | ∃ g ∈ countableFits, distance g ≤ 3 * (r * 2^j) ∧
    scale * (r * 2^j)^2 / 4 < scale * (empirical g ω - population g)}
  have hmeasShell (j : ℕ) : MeasurableSet (shell j) := by
    have hrewrite : shell j =
        ⋃ g : countableFits, if distance g ≤ 3 * (r * 2^j) then
          {ω | scale * (r * 2^j)^2 / 4 < scale * (empirical g ω - population g)}
          else ∅ := by
      ext ω
      simp only [shell, mem_setOf_eq, mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨g, hg, hd, hdev⟩
        exact ⟨g, hg, by simp [hd, hdev]⟩
      · rintro ⟨g, hg, hmem⟩
        by_cases hd : distance g ≤ 3 * (r * 2^j)
        · exact ⟨g, hg, hd, by simpa [hd] using hmem⟩
        · simp [hd] at hmem
    rw [hrewrite]
    haveI : Countable countableFits := hc.to_subtype
    apply MeasurableSet.iUnion
    intro g
    split
    · exact measurableSet_lt measurable_const
        (measurable_const.mul ((hmeas g g.property).sub measurable_const))
    · exact MeasurableSet.empty
  refine ⟨⋃ j, shell j, MeasurableSet.iUnion hmeasShell, ?_, ?_⟩
  · rintro ω ⟨f, hd, hf⟩
    obtain ⟨j, hj₁, hj₂⟩ := exists_dyadic_shell hr hd
    let δ := r * 2^j
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hm : δ^2 / 2 ≤ empirical f ω - population f := by
      have hsq := pow_le_pow_left₀ hδ.le hj₁.le 2
      linarith [hmean f]
    obtain ⟨g, hg, hgd, hgs⟩ :=
      approx f ω (min δ (δ^2 / 4)) (lt_min hδ (by positivity))
    apply mem_iUnion.2
    refine ⟨j, g, hg, ?_, ?_⟩
    · change distance g ≤ 3 * δ
      change distance f ≤ 2 * δ at hj₂
      linarith [min_le_left δ (δ^2 / 4)]
    · change scale * δ^2 / 4 < scale * (empirical g ω - population g)
      rw [mul_div_assoc, mul_lt_mul_left hs]
      linarith [min_le_right δ (δ^2 / 4)]
  · exact (measure_iUnion_le shell).trans
      ((ENNReal.tsum_le_tsum hshell).trans (dyadic_shell_series hC ha))

end
end GW.LEANEMP
