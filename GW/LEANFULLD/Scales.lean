import GW.LEANFULLD.Statement
import GW.LEANFULLC.CombResolution
import GW.LEANI1.Window

/-! The resolution cutoff selects only late stages. The proof keeps the
sample size distinct from that stage's construction size. -/

open Filter
open scoped Topology

namespace GW.LEANFULLD

open LEANFULLC

theorem comb_sizes_strictMono {D : CombDesign} (hD : D.allowed) : StrictMono D.n :=
  strictMono_nat_of_lt_succ fun j => (hD.2.2.2.2.2.2.2.2.2.2.2.1 j).2.2.2.1

theorem eventually_retained_stage_ge {D : CombDesign} (hD : D.allowed) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ j, (n : ℝ) ^ (6 / 1000 : ℝ) < D.n j → J ≤ j := by
  have hpower := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 6 / 1000)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpower.eventually_ge_atTop (D.n J : ℝ)] with n hn j hj
  by_contra! hj'
  exact (not_lt_of_ge (le_trans (by exact_mod_cast (comb_sizes_strictMono hD).monotone hj'.le)
    hn)) hj

theorem eventually_retained_mass_small {D : CombDesign} (hD : D.allowed)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ j, (n : ℝ) ^ (6 / 1000 : ℝ) < D.n j → D.a j < ε := by
  have hgeom : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hgeom.eventually_lt_const hε)
  filter_upwards [eventually_retained_stage_ge hD J] with n hn j hj
  apply ((hD.2.2.2.2.2.2.2.2.2.2.2.1 j).2.1).trans_lt
  refine lt_of_le_of_lt ?_ (hJ j (hn j hj))
  rw [show (1/2 : ℝ) ^ j = (2 : ℝ) ^ (-(j : ℝ)) by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem retained_threshold_le {D : CombDesign} (hD : D.allowed)
    {n j : ℕ} (hn : 1 < n) (hj : (n : ℝ) ^ (6 / 1000 : ℝ) < D.n j) :
    D.a j * Real.log n ^ (1 / 3 : ℝ) ≤
      ((1000 / 6 : ℝ) ^ (1 / 3 : ℝ)) * D.threshold j := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans hn₁
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hn₀ _) hj
  rw [Real.log_rpow hn₀] at hlog
  have hlog' : Real.log n ≤ (1000 / 6 : ℝ) * Real.log (D.n j) := by linarith
  have hpow := Real.rpow_le_rpow (Real.log_pos hn₁).le hlog' (by norm_num : (0:ℝ) ≤ 1/3)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1000/6)
    (Real.log_natCast_nonneg _)] at hpow
  calc
    _ ≤ D.a j * ((1000 / 6 : ℝ) ^ (1 / 3 : ℝ) * Real.log (D.n j) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (comb_stage_positive hD j).1.le
    _ = _ := by unfold CombDesign.threshold; ring

theorem eventually_retained_threshold_small {D : CombDesign} (hD : D.allowed)
    (hlimit : Tendsto D.threshold atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ j, (n : ℝ) ^ (6 / 1000 : ℝ) < D.n j →
        D.a j * Real.log n ^ (1 / 3 : ℝ) < ε := by
  let C : ℝ := (1000 / 6 : ℝ) ^ (1 / 3 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hlimit.eventually_lt_const (div_pos hε hC))
  filter_upwards [eventually_retained_stage_ge hD J, eventually_gt_atTop (1 : ℕ)] with n hn hn₁ j hj
  have hsmall := hJ j (hn j hj)
  refine (retained_threshold_le hD hn₁ hj).trans_lt ?_
  rwa [show (1000 / 6 : ℝ) ^ (1 / 3 : ℝ) = C from rfl, mul_comm,
    ← lt_div_iff₀ hC]

theorem comb_fit_scale_eq (n : ℕ) (hn : (1 : ℝ) < n) :
    (n : ℝ) ^ (-(1 / 3 : ℝ)) = LEANI1.scale n * Real.log n ^ (1 / 3 : ℝ) := by
  have hpos : 0 < Real.log n ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (Real.log_pos hn) _
  rw [LEANI1.scale, Real.rpow_neg (Nat.cast_nonneg n), Real.mul_rpow (Nat.cast_nonneg n)
    (Real.log_pos hn).le, mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

#print axioms comb_sizes_strictMono
#print axioms eventually_retained_stage_ge
#print axioms eventually_retained_mass_small
#print axioms retained_threshold_le
#print axioms eventually_retained_threshold_small
#print axioms comb_fit_scale_eq

end GW.LEANFULLD
