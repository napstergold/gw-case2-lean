import GW.LEANFULLC.CombGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! The fixed-core elimination uses the same calculation for each link type. -/

open MeasureTheory

namespace GW.LEANFULLC

/-- The coefficient of a second visit in the score of a test on one core. -/
noncomputable def combLinkTest (coreLaw : Measure ℝ) (p v : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x, p x * v x / (u-x) ∂coreLaw

/-- If the test at an eliminated second visit is `Ψ_v/H`, the two terms
in its error cancel. The remaining contribution is the negative product
in the kernel of (S10.4). -/
theorem comb_eliminated_score {H eU psiV psiE : ℝ} (hH : H ≠ 0) :
    -(eU * psiV) + (psiV/H)*(H*eU-psiE) = -(psiE*psiV/H) := by
  field_simp
  ring

/-- Integrating the kernel with its core variable first or its second
visit first gives the same eliminated contribution. The integrability
premise is for the single product to which Fubini is applied. -/
theorem comb_eliminated_fubini {coreLaw linkLaw : Measure ℝ}
    [SFinite coreLaw] [SFinite linkLaw] (p e v H : ℝ → ℝ)
    (hint : Integrable (fun z : ℝ × ℝ =>
      (p z.1 * e z.1 / (z.2-z.1)) * (combLinkTest coreLaw p v z.2 / H z.2))
      (coreLaw.prod linkLaw)) :
    (∫ x, (∫ u, (p x * e x / (u-x)) * (combLinkTest coreLaw p v u / H u) ∂linkLaw) ∂coreLaw) =
      ∫ u, combLinkTest coreLaw p e u * combLinkTest coreLaw p v u / H u ∂linkLaw := by
  have hs := integral_integral_swap (f := fun x u =>
    (p x * e x / (u-x)) * (combLinkTest coreLaw p v u / H u)) hint
  rw [hs]
  apply integral_congr_ae
  filter_upwards with u
  rw [integral_mul_const, mul_div_assoc]
  rfl

/-- At any sample size, the total mass after the first retained stage
is bounded by the inverse square of that stage's construction size. -/
theorem comb_later_stage_mass {D : CombDesign} (h : D.allowed) (j : ℕ) :
    (∑' k : ℕ, D.a (j+k+1)) ≤ (D.n j : ℝ)^(-(2 : ℤ)) := by
  have hseq := h.2.2.2.2.2.2.2.2.2.2.2.1
  let N := (D.n j : ℝ)
  let g (k : ℕ) := (N^(-(2:ℤ))/2) * (1/4:ℝ)^k
  have hN : 0 < N := Nat.cast_pos.mpr (comb_stage_positive h j).2
  have hdouble (k : ℕ) : (2:ℝ)^k * N ≤ (D.n (j+k) : ℝ) := by
    induction k with
    | zero => simp [N]
    | succ k ih =>
      have hs : (2:ℝ)*(D.n (j+k):ℝ) ≤ (D.n (j+k+1):ℝ) := by
        exact_mod_cast (hseq (j+k)).2.2.2.2.1
      rw [pow_succ, mul_right_comm, mul_comm ((2:ℝ)^k*N) 2, ← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans hs
  have hbound (k : ℕ) : D.a (j+k+1) ≤ g k := by
    refine ((hseq (j+k)).2.2.1).trans ?_
    have hNk : 0 < (2:ℝ)^k * N := by positivity
    have hdec := Real.rpow_le_rpow_of_exponent_nonpos hNk (hdouble k) (by norm_num : (-2:ℝ) ≤ 0)
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast, Real.rpow_intCast] at hdec
    refine (div_le_div_of_nonneg_right hdec (by norm_num)).trans_eq ?_
    dsimp [g]
    have hp : ((2:ℝ)^k)^(-(2:ℤ)) = (1/4:ℝ)^k := by
      rw [zpow_neg]
      change (((2:ℝ)^k)^(2:ℕ))⁻¹ = _
      rw [← pow_mul, Nat.mul_comm k 2, pow_mul, ← inv_pow]
      norm_num
    rw [mul_zpow, hp]
    ring
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)).mul_left (N^(-(2:ℤ))/2)
  have ha := Summable.of_nonneg_of_le (fun k => (comb_stage_positive h (j+k+1)).1.le)
    hbound hg.summable
  have hN' : 0 ≤ N^(-(2:ℤ)) := by positivity
  calc
    (∑' k : ℕ, D.a (j+k+1)) ≤ ∑' k, g k := ha.tsum_le_tsum hbound hg.summable
    _ = (N^(-(2:ℤ))/2) * (1-(1/4:ℝ))⁻¹ := hg.tsum_eq
    _ = (2/3 : ℝ) * N^(-(2:ℤ)) := by
      rw [show (1-(1/4:ℝ))⁻¹ = 4/3 by norm_num]
      ring
    _ ≤ 1 * N^(-(2:ℤ)) := mul_le_mul_of_nonneg_right (by norm_num) hN'
    _ = _ := one_mul _

/-- The rule in S10.2 selects the construction stage itself at its
sample size. All earlier sizes lie below the resolution cutoff. -/
theorem comb_construction_stage {D : CombDesign} (h : D.allowed) (j : ℕ) :
    (D.n j : ℝ)^(6/1000 : ℝ) < D.n j ∧
      ∀ k < j, (D.n k : ℝ) ≤ (D.n j : ℝ)^(6/1000 : ℝ) := by
  have hseq := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hpos (i : ℕ) : 0 < (D.n i : ℝ) := Nat.cast_pos.mpr (comb_stage_positive h i).2
  have hlog (i : ℕ) : 0 < Real.log (D.n i : ℝ) := by
    have hN : 1 ≤ D.n i := (comb_stage_positive h i).2
    apply Real.log_pos
    have hN' : 1 < D.n i := by
      by_contra hn
      have heq : D.n i = 1 := by omega
      have ha := (hseq i).1.trans (hseq i).2.1
      rw [heq, Nat.cast_one, Real.one_rpow] at ha
      exact (not_le_of_gt (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
        (by have := Nat.cast_nonneg (α := ℝ) i; linarith))) ha
    exact_mod_cast hN'
  have hstep (i : ℕ) : 2000 * Real.log (D.n i : ℝ) < Real.log (D.n (i+1) : ℝ) := by
    have hlt : (D.n (i+1) : ℝ)^(-(1/1000:ℝ)) < (D.n i : ℝ)^(-(2:ℤ)) :=
      ((hseq (i+1)).1.trans (hseq i).2.2.1).trans_lt
        (by have hp : 0 < (D.n i : ℝ)^(-(2:ℤ)) := zpow_pos (hpos i) _; linarith)
    have hl := Real.log_lt_log (Real.rpow_pos_of_pos (hpos (i+1)) _) hlt
    rw [Real.log_rpow (hpos (i+1)), Real.log_zpow] at hl
    norm_num at hl
    linarith only [hl]
  have hmono : StrictMono D.n := strictMono_nat_of_lt_succ fun i => (hseq i).2.2.2.1
  constructor
  · apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (hpos j) _) (hpos j)).1
    rw [Real.log_rpow (hpos j)]
    linarith only [hlog j]
  · intro k hkj
    have hN : (D.n (k+1) : ℝ) ≤ D.n j := by
      exact_mod_cast hmono.monotone (Nat.succ_le_of_lt hkj)
    have hl := (hstep k).trans_le (Real.log_le_log (hpos (k+1)) hN)
    apply (Real.log_le_log_iff (hpos k) (Real.rpow_pos_of_pos (hpos j) _)).1
    rw [Real.log_rpow (hpos j)]
    linarith only [hl,hlog k]

/-- The threshold at the selected stage controls the threshold factor
at the actual sample size, including sizes between construction stages. -/
theorem comb_between_sizes_threshold {D : CombDesign} (h : D.allowed)
    {m : ℕ} (hm : 0 < m) {j : ℕ} (hj : (m : ℝ)^(6/1000 : ℝ) < D.n j) :
    D.a j * (Real.log m)^(1/3:ℝ) ≤ (6/1000 : ℝ)^(-(1/3:ℝ)) * D.threshold j := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha := (comb_stage_positive h j).1
  have hl := Real.log_lt_log (Real.rpow_pos_of_pos hm' _) hj
  rw [Real.log_rpow hm'] at hl
  have hd : Real.log m ≤ Real.log (D.n j : ℝ)/(6/1000) :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 6/1000)).2 (by linarith only [hl])
  have hlog := Real.log_nonneg hm₁
  have hlogj : 0 ≤ Real.log (D.n j : ℝ) := by
    have hp : (1:ℝ) ≤ D.n j := by exact_mod_cast (comb_stage_positive h j).2
    exact Real.log_nonneg hp
  have hpow := Real.rpow_le_rpow hlog hd (by norm_num : (0:ℝ) ≤ 1/3)
  refine (mul_le_mul_of_nonneg_left hpow ha.le).trans_eq ?_
  rw [Real.div_rpow hlogj (by norm_num), Real.rpow_neg (by norm_num)]
  unfold CombDesign.threshold
  ring

/-- Writing the eliminated kernel as a difference integral leaves the
row margin `M - D1` as the zeroth-order coefficient in (S10.4). -/
theorem comb_core_row_form {μ : Measure ℝ} (M v₀ : ℝ) (D K v : ℝ → ℝ)
    (hD : Integrable D μ) (hDv : Integrable (fun y => D y * v y) μ)
    (hK : Integrable (fun y => K y * (v₀-v y)) μ) :
    M*v₀ - (∫ y, D y*v y ∂μ) + (∫ y, K y*(v₀-v y) ∂μ) =
      (M-(∫ y, D y ∂μ))*v₀ + ∫ y, (D y+K y)*(v₀-v y) ∂μ := by
  have hsplit : (fun y => (D y+K y)*(v₀-v y)) =
      ((fun y => D y*v₀) - (fun y => D y*v y)) + (fun y => K y*(v₀-v y)) := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit, integral_add' ((hD.mul_const v₀).sub hDv) hK,
    integral_sub' (hD.mul_const v₀) hDv, integral_mul_const]
  ring

#print axioms comb_eliminated_score
#print axioms comb_eliminated_fubini
#print axioms comb_later_stage_mass
#print axioms comb_construction_stage
#print axioms comb_between_sizes_threshold
#print axioms comb_core_row_form

end GW.LEANFULLC
