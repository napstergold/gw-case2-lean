import GW.LEANFULLD.SignedComparison
import GW.LEANFULLD.TiltBudget

/-! Transfer the sign of the starting moment to the final window
on a subsequence separated from the zero threshold. -/

open Filter
open scoped Topology

namespace GW.LEANFULLD

open LEANFULLC LEANI1

private theorem comb_window_cutoff_formula {n : ℕ} (hn : (1 : ℝ) < n) :
    cutoff (5/12) n = (n : ℝ)^(-(1/3 : ℝ))*Real.log n^(1/12 : ℝ) := by
  have hL := Real.log_pos hn
  rw [show (n : ℝ)^(-(1/3 : ℝ)) = scale n*Real.log n^(1/3 : ℝ) from comb_fit_scale_eq n hn]
  rw [cutoff, mul_assoc, ← Real.rpow_add hL]
  norm_num

theorem comb_window_log_ratio_lower {n : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hL : 1 ≤ Real.log n) :
    1/(4*ξ) ≤ Real.log (1/cutoff (5/12) n)/(ξ*Real.log n) := by
  have hL₀ := zero_lt_one.trans_le hL
  have hn₀ : (0 : ℝ) < n := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg (α := ℝ) n)
    rw [hz,Real.log_zero] at hL
    norm_num at hL
  have hn := (Real.log_pos_iff hn₀.le).mp hL₀
  have hcut := comb_window_cutoff_formula (n := n) hn
  have hh : 0 < (n : ℝ)^(-(1/3 : ℝ)) := Real.rpow_pos_of_pos hn₀ _
  have hp : 0 < Real.log n^(1/12 : ℝ) := Real.rpow_pos_of_pos hL₀ _
  rw [hcut, Real.log_div one_ne_zero (mul_pos hh hp).ne', Real.log_one, zero_sub,
    Real.log_mul hh.ne' hp.ne', Real.log_rpow hn₀, Real.log_rpow hL₀]
  apply (le_div_iff₀ (mul_pos hξ hL₀)).2
  rw [show 1/(4*ξ)*(ξ*Real.log n) = Real.log n/4 by field_simp; ring]
  linarith only [Real.log_le_self hL₀.le]

/-- The cutoff sign transfers to the normalized window tilt. The
coefficient is fixed before the lower threshold bound and the fitting
constants are chosen. -/
theorem eventually_comb_negative_window {ξ c₅ : ℝ} (hξ : 0 < ξ) (hc₅ : 0 < c₅) :
    ∃ c₆ > (0 : ℝ), ∀ {B C Q d : ℝ}, 0 ≤ B → 0 ≤ C → 1 ≤ Q → 0 < d →
      ∀ᶠ n : ℕ in atTop, ∀ T Y a : ℝ,
        let L := Real.log n
        let h := (n : ℝ)^(-(1/3 : ℝ))
        let r := scale n
        let b := cutoff (5/12) n
        d ≤ a*L^(1/3 : ℝ) →
        T ≤ -(c₅*L*a*h) →
        |Y-Real.log (1/b)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+
          (Q*h)*(1+Real.log L)+|T| * Real.log L/L) →
          Y/(r*L) ≤ -(c₆*(a*L^(1/3 : ℝ))) := by
  let β₀ := 1/(4*ξ)
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  let c₆ := β₀/4*c₅
  refine ⟨c₆,by dsimp [c₆]; positivity,?_⟩
  intro B C Q d hB hC hQ hd
  let η := β₀/4*(c₅*d)
  have hη : 0 < η := by dsimp [η]; positivity
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hgeom := eventually_cutoff_geometry (α := 5/12) (y := 1/2) (z := 0) (R := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have hrem := eventual_rough_window_tilt_budget hξ hB hC hQ hη
  have hloss : Tendsto (fun L : ℝ => C*Real.log L/L) atTop (𝓝 0) := by
    have h := (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
      ).const_mul C)
    simpa only [Real.rpow_one,mul_div_assoc,mul_zero] using h
  filter_upwards [hlog.eventually_ge_atTop (max Q 1),
    hnat.eventually_gt_atTop 1, hgeom,hrem,
    (hloss.comp hlog).eventually_le_const (half_pos hβ₀)] with n hL' hn hgeom hrem hloss
  intro T Y a L h r b ha hT hR4
  have hL := (le_max_right Q 1).trans hL'
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hn
  have hh : 0 ≤ h := Real.rpow_nonneg hn₀.le _
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _)
  have hrL : 0 < r*L := mul_pos hr hL₀
  have hβ : β₀ ≤ Real.log (1/b)/(ξ*L) := comb_window_log_ratio_lower hξ hL
  have hlog' : C*Real.log L/L ≤ β₀/2 := hloss
  have hhu : Q*h/L ≤ b := calc
    _ ≤ h := (div_le_iff₀ hL₀).2
      (by rw [mul_comm Q h]; exact mul_le_mul_of_nonneg_left ((le_max_left Q 1).trans hL') hh)
    _ ≤ _ := by
      rw [show b = h*L^(1/12 : ℝ) from comb_window_cutoff_formula hn]
      exact le_mul_of_one_le_right hh (Real.one_le_rpow hL (by norm_num))
  let E := C*(B*h*L^(1/6 : ℝ)+(Q*h)*(1+Real.log L))
  have hE₀ : 0 ≤ E := by
    have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
    have hlog₀ := Real.log_nonneg hL
    dsimp only [E]
    positivity
  have heq : LEANANCH.fitScale n = h := by simp only [LEANANCH.fitScale,h,neg_div]
  have hE : E ≤ η*(r*L) := by
    have hrem' := hrem 0 E b
      (by rw [heq,abs_zero]; exact hh) (by rwa [heq]) (hgeom.2.1.trans (by norm_num))
    have hp : |E-Real.log (1/b)*(0/(ξ*L))| ≤
        C*(B*LEANANCH.fitScale n*L^(1/6 : ℝ)+Q*LEANANCH.fitScale n*(1+Real.log L)+
          |(0 : ℝ)| * Real.log L/L) := by
      simp only [zero_div,zero_mul,mul_zero,sub_zero,abs_zero,add_zero,heq,abs_of_nonneg hE₀,E,le_refl]
    simpa only [abs_of_nonneg hE₀] using hrem' hp
  let m := c₅*(a*L^(1/3 : ℝ))*(r*L)
  have hm : 0 < m := mul_pos (mul_pos hc₅ (hd.trans_le ha)) hrL
  have hT' : T ≤ -m := by
    convert hT using 1
    dsimp only [m]
    rw [show h = r*L^(1/3 : ℝ) from comb_fit_scale_eq n hn]
    ring
  have hE' : E ≤ β₀/4*m := hE.trans (calc
    _ = (β₀/4)*((c₅*d)*(r*L)) := by dsimp only [η]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hc₅.le) hrL.le)
      (div_nonneg hβ₀.le (by norm_num)))
  have hR4' : |Y-(Real.log (1/b)/(ξ*L))*T| ≤ E+(C*Real.log L/L)*|T| := calc
    _ = |Y-Real.log (1/b)*(T/(ξ*L))| := by congr 1; ring
    _ ≤ _ := hR4
    _ = _ := by dsimp only [E]; ring
  have hY := signed_tilt_le_of_negative_start hm.le hβ₀ hβ hT' hlog' hE' hR4'
  apply (div_le_iff₀ hrL).2
  exact hY.trans_eq (by dsimp only [m,c₆]; ring)

#print axioms comb_window_log_ratio_lower
#print axioms eventually_comb_negative_window

end GW.LEANFULLD
