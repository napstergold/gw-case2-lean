import GW.LEANFULLB.FirstWindow
import GW.LEANFULLB.WindowScales

/-! The probability of missing every independent trial in the growing grid. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

/-- A uniform lower bound on each success probability bounds the chance
that every trial fails. -/
theorem all_windows_fail_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ} (failed : Fin m → Set Ω)
    (hf : ∀ j, MeasurableSet (failed j)) (hi : iIndepSet failed P)
    {p : ℝ} (hp : 0 ≤ p) (hs : ∀ j, ENNReal.ofReal p ≤ P (failed j)ᶜ) :
    P (⋂ j, failed j) ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * p)) := by
  classical
  have heq : P (⋂ j, failed j) = ∏ j, P (failed j) := by
    simpa using hi.meas_biInter Finset.univ
  have hind (j : Fin m) : P (failed j) ≤ ENNReal.ofReal (Real.exp (-p)) := by
    have hprob : p ≤ P.real (failed j)ᶜ := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hp]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hs j)
    have hreal : P.real (failed j) ≤ Real.exp (-p) := by
      rw [← compl_compl (failed j), measureReal_compl (hf j).compl, measureReal_univ_eq_one]
      exact (show 1 - P.real (failed j)ᶜ ≤ 1 - p by linarith).trans (Real.one_sub_le_exp_neg p)
    have he := ENNReal.ofReal_le_ofReal hreal
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (failed j))] using he
  rw [heq]
  calc
    _ ≤ ∏ _j : Fin m, ENNReal.ofReal (Real.exp (-p)) :=
      Finset.prod_le_prod' fun j _ => hind j
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 2
      ring

set_option maxHeartbeats 800000 in
/-- A grid of size at least a positive multiple of `n^(1/12)` has a
successful trial with probability tending to one if each independent
trial has success probability at least `n^(-γ)/2` and `γ < 1/12`. -/
theorem tendsto_all_windows_fail_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (m : ℕ → ℕ)
    (failed : ∀ n, Fin (m n) → Set Ω)
    {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1/12)
    (hm : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1/12 : ℝ) ≤ m n)
    (htrial : ∀ᶠ n : ℕ in atTop, (∀ j, MeasurableSet (failed n j)) ∧
      iIndepSet (failed n) (P n) ∧
      ∀ j, ENNReal.ofReal (((n : ℝ) ^ (-γ)) / 2) ≤ P n (failed n j)ᶜ) :
    Tendsto (fun n => P n (⋂ j, failed n j)) atTop (𝓝 0) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlarge : Tendsto (fun n => (m n : ℝ) * ((n : ℝ) ^ (-γ) / 2)) atTop atTop := by
    have hpow := (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hNat
    refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (half_pos hc) hpow)
    filter_upwards [hm, hNat.eventually_gt_atTop 0] with n hn hn₀
    dsimp only [Function.comp_apply] at hn₀ ⊢
    calc
      _ = (c * (n : ℝ) ^ (1/12 : ℝ)) * ((n : ℝ) ^ (-γ) / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hn₀]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  have hsmall := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlarge)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmall
  simp only [ENNReal.ofReal_zero, Function.comp_apply, neg_mul] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ => zero_le _
  · filter_upwards [htrial] with n hn
    let p : ℝ := (n : ℝ) ^ (-γ) / 2
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have hbound : P n (⋂ j, failed n j) ≤ ENNReal.ofReal (Real.exp (-(m n : ℝ) * p)) :=
      all_windows_fail_le (P n) (failed n) hn.1 hn.2.1 (p := p) hp hn.2.2
    change P n (⋂ j, failed n j) ≤ ENNReal.ofReal (Real.exp (-((m n : ℝ) * p)))
    rwa [neg_mul] at hbound

#print axioms all_windows_fail_le
#print axioms tendsto_all_windows_fail_zero

end GW.LEANFULLB
