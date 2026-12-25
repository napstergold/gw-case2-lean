import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace GW.LEANFULLD

noncomputable section

def witnessLambda : ℝ := 10 ^ 15
def witnessTheta : ℝ := 10 ^ (-23 : ℤ)
def witnessPeakWidth : ℝ := 10 ^ (-12 : ℤ)
def witnessFiller : ℝ := 10 ^ (-30 : ℤ)

theorem comb_witness_constants :
    8 ≤ witnessLambda ∧ (2 * 10^8 : ℝ) / witnessLambda ≤ (1 / 1000 : ℝ) / 256 ∧
    0 < witnessTheta ∧ witnessTheta ≤ 1 / 8 ∧
    410 * witnessTheta * witnessLambda ≤ (1 / 1000 : ℝ) / 16 ∧
    0 < witnessPeakWidth ∧ witnessPeakWidth ≤ 1 / 100 ∧
    500 * witnessPeakWidth * 1400 ≤ (1 / 1000 : ℝ) / 16 ∧
    0 < witnessFiller ∧ witnessFiller ≤ 1 / 100 ∧
    1028 * Real.sqrt witnessFiller + 205 * witnessFiller * witnessLambda / 4 ≤
      (1 / 1000 : ℝ) / 128 := by
  have hs : Real.sqrt witnessFiller = (10 : ℝ) ^ (-15 : ℤ) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by unfold witnessFiller; positivity) (by positivity)).2
    norm_num [witnessFiller]
  norm_num [hs, witnessLambda, witnessTheta, witnessPeakWidth, witnessFiller]

def witnessMass (p : ℝ) (n : ℕ) : ℝ := Real.log (n : ℝ) ^ (-p)

private def MeetsStage (p : ℝ) (j previous n : ℕ) : Prop :=
  3 ≤ n ∧ previous < n ∧ 2 * previous ≤ n ∧
  (n : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ witnessMass p n ∧
  witnessMass p n ≤ (2 : ℝ) ^ (-(j : ℝ) - 4) ∧
  witnessMass p n ≤ (previous : ℝ) ^ (-(2 : ℤ)) / 2 ∧
  4 ≤ witnessMass p n * (n : ℝ) ^ (1 / 3 : ℝ) / (4 * witnessLambda) ^ (2 / 3 : ℝ)

private theorem eventual_log_pow_le (p q c : ℝ) (hq : 0 < q) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ p ≤ c * (n : ℝ) ^ q := by
  have h := (isLittleO_log_rpow_rpow_atTop p hq).def hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn₁' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn₁') _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hn

private theorem witnessMass_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (witnessMass p) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem exists_stage {p : ℝ} (hp : 0 < p) (j previous : ℕ) (hprev : 0 < previous) :
    ∃ n, MeetsStage p j previous n := by
  let C : ℝ := 4 * (4 * witnessLambda) ^ (2 / 3 : ℝ)
  have hC : 0 < C := by unfold C witnessLambda; positivity
  have hsmall := eventual_log_pow_le p (1 / 1000) 1 (by norm_num) (by norm_num)
  have hcount := eventual_log_pow_le p (1 / 3) C⁻¹ (by norm_num) (inv_pos.mpr hC)
  have hmass := witnessMass_tendsto hp
  have hcap : 0 < (2 : ℝ) ^ (-(j : ℝ) - 4) := by positivity
  have htail : 0 < (previous : ℝ) ^ (-(2 : ℤ)) / 2 := by positivity
  have he : ∀ᶠ n in atTop, MeetsStage p j previous n := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_gt_atTop previous,
      eventually_ge_atTop (2 * previous), hsmall, hmass.eventually_le_const hcap,
      hmass.eventually_le_const htail, hcount] with n hn hgt hdouble hlower hupper hnext hcells
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlpos : 0 < Real.log (n : ℝ) := by
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogp : 0 < Real.log (n : ℝ) ^ p := Real.rpow_pos_of_pos hlpos _
    refine ⟨hn, hgt, hdouble, ?_, hupper, hnext, ?_⟩
    · rw [witnessMass, Real.rpow_neg hnpos.le, Real.rpow_neg hlpos.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hnpos _) hlogp).mpr (by simpa using hlower)
    · have hbase : 0 < (4 * witnessLambda) ^ (2 / 3 : ℝ) := by
        unfold witnessLambda
        positivity
      rw [witnessMass, Real.rpow_neg hlpos.le, inv_mul_eq_div, le_div_iff₀ hbase, le_div_iff₀ hlogp]
      exact (le_inv_mul_iff₀ hC).mp hcells
  exact he.exists

private noncomputable def nextStage {p : ℝ} (hp : 0 < p) (j : ℕ) (previous : ℕ+) :
    ℕ+ := by
  classical
  let h := exists_stage hp j previous.val previous.property
  exact ⟨Nat.find h, lt_of_lt_of_le (by decide : 0 < 3) (Nat.find_spec h).1⟩

private theorem nextStage_spec {p : ℝ} (hp : 0 < p) (j : ℕ) (previous : ℕ+) :
    MeetsStage p j previous.val (nextStage hp j previous).val := by
  classical
  exact Nat.find_spec (exists_stage hp j previous.val previous.property)

private def positiveStages {p : ℝ} (hp : 0 < p) : ℕ → ℕ+
  | 0 => nextStage hp 0 1
  | j + 1 => nextStage hp (j + 1) (positiveStages hp j)

def witnessSize {p : ℝ} (hp : 0 < p) (j : ℕ) : ℕ := (positiveStages hp j).val

private theorem witnessSize_spec {p : ℝ} (hp : 0 < p) (j : ℕ) :
    MeetsStage p j (if j = 0 then 1 else witnessSize hp (j - 1)) (witnessSize hp j) := by
  cases j with
  | zero => exact nextStage_spec hp 0 1
  | succ j => simpa only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using
      nextStage_spec hp (j + 1) (positiveStages hp j)

theorem comb_witness_sequences {p : ℝ} (hp : 0 < p) (j : ℕ) :
    let n := witnessSize hp
    let a := witnessMass p ∘ n
    (n j : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ a j ∧
    a j ≤ (2 : ℝ) ^ (-(j : ℝ) - 4) ∧
    a (j + 1) ≤ (n j : ℝ) ^ (-(2 : ℤ)) / 2 ∧
    n j < n (j + 1) ∧ 2 * n j ≤ n (j + 1) ∧
    4 ≤ a j * (n j : ℝ) ^ (1 / 3 : ℝ) / (4 * witnessLambda) ^ (2 / 3 : ℝ) := by
  have hj := witnessSize_spec hp j
  have hnext := nextStage_spec hp (j + 1) (positiveStages hp j)
  exact ⟨hj.2.2.2.1, hj.2.2.2.2.1, hnext.2.2.2.2.2.1,
    hnext.2.1, hnext.2.2.1, hj.2.2.2.2.2.2⟩

private theorem log_witnessSize_tendsto {p : ℝ} (hp : 0 < p) :
    Tendsto (fun j => Real.log (witnessSize hp j : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (strictMono_nat_of_lt_succ (fun j => (comb_witness_sequences hp j).2.2.2.1)).tendsto_atTop)

theorem witness_threshold_eq {p : ℝ} (hp : 0 < p) (j : ℕ) :
    witnessMass p (witnessSize hp j) * Real.log (witnessSize hp j : ℝ) ^ (1 / 3 : ℝ) =
      Real.log (witnessSize hp j : ℝ) ^ (1 / 3 - p : ℝ) := by
  have hn := (witnessSize_spec hp j).1
  have hlog : 0 < Real.log (witnessSize hp j : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < witnessSize hp j))
  rw [witnessMass, ← Real.rpow_add hlog]
  congr 1
  ring

theorem witness_threshold_zero {p : ℝ} (hp : 0 < p) (hlarge : 1 / 3 < p) :
    Tendsto (fun j => witnessMass p (witnessSize hp j) *
      Real.log (witnessSize hp j : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
  simp only [witness_threshold_eq]
  simpa only [neg_sub] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr hlarge)).comp (log_witnessSize_tendsto hp)

theorem witness_threshold_infinity {p : ℝ} (hp : 0 < p) (hsmall : p < 1 / 3) :
    Tendsto (fun j => witnessMass p (witnessSize hp j) *
      Real.log (witnessSize hp j : ℝ) ^ (1 / 3 : ℝ)) atTop atTop := by
  simp only [witness_threshold_eq]
  exact (tendsto_rpow_atTop (sub_pos.mpr hsmall)).comp (log_witnessSize_tendsto hp)

#print axioms comb_witness_constants
#print axioms comb_witness_sequences
#print axioms witness_threshold_zero
#print axioms witness_threshold_infinity

end
end GW.LEANFULLD
