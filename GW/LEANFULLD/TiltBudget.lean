import GW.LEANFULLD.Scales
import GW.LEANFULLC.WindowTiltRate

/-! The signed starting term in (R4) can be larger than the preliminary
cube-root radius. Keep its contribution linear in the starting moment. -/

open Filter
open scoped Topology

namespace GW.LEANFULLD

theorem comb_log_radius_ratio {n ξ Δ u : ℝ} (hn : Real.exp 1 ≤ n)
    (hξ : 0 < ξ) (hΔ : n ^ (-(1/3 : ℝ)) ≤ Δ)
    (hu : Δ / Real.log n ≤ u) (hu₁ : u ≤ 1) :
    0 ≤ Real.log (1/u) / (ξ*Real.log n) ∧
      Real.log (1/u) / (ξ*Real.log n) ≤ 2/ξ := by
  let L := Real.log n
  let h := n ^ (-(1/3 : ℝ))
  have hn₀ : 0 < n := (Real.exp_pos _).trans_le hn
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hlu : h/L ≤ u := (div_le_div_of_nonneg_right hΔ hL₀.le).trans hu
  have hu₀ := (div_pos hh hL₀).trans_le hlu
  have ht₀ : 0 ≤ Real.log (1/u) :=
    Real.log_nonneg ((le_div_iff₀ hu₀).mpr (by simpa only [one_mul] using hu₁))
  have ht₂ : Real.log (1/u) ≤ 2*L := by
    have hl := Real.log_le_log (div_pos hh hL₀) hlu
    rw [Real.log_div hh.ne' hL₀.ne', show Real.log h = -(1/3 : ℝ)*L from Real.log_rpow hn₀ _] at hl
    rw [Real.log_div one_ne_zero hu₀.ne', Real.log_one, zero_sub]
    linarith only [hl, Real.log_le_self hL₀.le, hL]
  change 0 ≤ Real.log (1/u) / (ξ*L) ∧ Real.log (1/u) / (ξ*L) ≤ 2/ξ
  exact ⟨div_nonneg ht₀ (mul_pos hξ hL₀).le,
    (div_le_iff₀ (mul_pos hξ hL₀)).mpr (ht₂.trans_eq (by field_simp; ring))⟩

/-- A common inequality for the halving and final window bounds. It
does not require the stronger starting estimate from the rough-visits
proof. -/
theorem comb_tilt_abs_le {n ξ C Δ T u Y E : ℝ} (hn : Real.exp 1 ≤ n)
    (hξ : 0 < ξ) (hC : 0 ≤ C) (hΔ : n ^ (-(1/3 : ℝ)) ≤ Δ)
    (hu : Δ / Real.log n ≤ u) (hu₁ : u ≤ 1)
    (hR4 : |Y - Real.log (1/u)*(T/(ξ*Real.log n))| ≤
      C*(E+Δ*(1+Real.log (Real.log n))+|T| * Real.log (Real.log n)/Real.log n)) :
    |Y| ≤ (2/ξ+C)*|T|+C*(E+Δ*(1+Real.log (Real.log n))) := by
  let L := Real.log n
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hr₀,hr₂⟩ := comb_log_radius_ratio hn hξ hΔ hu hu₁
  let v := Real.log (1/u)*(T/(ξ*L))
  have hv : |v| ≤ (2/ξ)*|T| := by
    rw [show v = (Real.log (1/u)/(ξ*L))*T by unfold v; ring, abs_mul, abs_of_nonneg hr₀]
    exact mul_le_mul_of_nonneg_right hr₂ (abs_nonneg T)
  have hT : |T| * Real.log L/L ≤ |T| := (div_le_iff₀ hL₀).mpr
    (mul_le_mul_of_nonneg_left (Real.log_le_self hL₀.le) (abs_nonneg T))
  have hY : |Y| ≤ |Y-v|+|v| := by
    simpa only [sub_add_cancel] using abs_add_le (Y-v) v
  calc
    _ ≤ |Y-v|+|v| := hY
    _ ≤ C*(E+Δ*(1+Real.log L)+|T|)+(2/ξ)*|T| :=
      add_le_add (hR4.trans (mul_le_mul_of_nonneg_left (add_le_add_left hT _) hC)) hv
    _ = _ := by ring

/-- A small starting term on the (hL) scale gives a small signed
annular term on every halving scale. -/
theorem eventually_comb_halving_budget {ξ B C : ℝ} (hξ : 0 < ξ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T Y Δ u : ℝ,
      let L := Real.log n
      let h := (n : ℝ) ^ (-(1/3 : ℝ))
      h ≤ Δ → Δ/L ≤ u → u ≤ 1 → |T| ≤ δ*(h*L) →
      |Y-Real.log (1/u)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+
        Δ*(1+Real.log L)+|T| * Real.log L/L) →
      |Y| ≤ θ*(Δ*L) := by
  let M := 2/ξ+C
  have hM : 0 < M := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hξ) hC
  let δ := (θ/2)/M
  refine ⟨δ,div_pos (half_pos hθ) hM,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hsmall := ((LEANFULLC.signed_tilt_halving_budget_tendsto ξ B C 0).comp
    hnat).eventually_le_const (half_pos hθ)
  filter_upwards [hnat.eventually_ge_atTop (Real.exp 1),hsmall] with n hn hsmall
  intro T Y Δ u L h hΔ hu hu₁ hT hR4
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hL₀ := zero_lt_one.trans_le hL
  have hΔ₀ := (Real.rpow_pos_of_pos hn₀ (-(1/3 : ℝ))).trans_le hΔ
  have hterm : M*|T| ≤ (θ/2)*(Δ*L) := calc
    _ ≤ M*(δ*(h*L)) := mul_le_mul_of_nonneg_left hT hM.le
    _ = (θ/2)*(h*L) := by rw [← mul_assoc, mul_comm M δ]; dsimp [δ]; rw [div_mul_cancel₀ _ hM.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ hL₀.le) (half_pos hθ).le
  have hrest : C*(B*h*L^(1/6 : ℝ)+Δ*(1+Real.log L)) ≤ (θ/2)*(Δ*L) := by
    have h' : C*((B*L^(1/6 : ℝ)+(1+Real.log L))/L) ≤ θ/2 := by
      simpa only [Function.comp_apply, L, zero_div, mul_zero, zero_mul, zero_add, add_zero] using hsmall
    calc
      _ ≤ C*(B*Δ*L^(1/6 : ℝ)+Δ*(1+Real.log L)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hB)
            (Real.rpow_nonneg hL₀.le _)) _) hC
      _ = (C*((B*L^(1/6 : ℝ)+(1+Real.log L))/L))*(Δ*L) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (mul_pos hΔ₀ hL₀).le
  exact (comb_tilt_abs_le hn hξ hC hΔ hu hu₁ hR4).trans
    ((add_le_add hterm hrest).trans_eq (by ring))

/-- After halving, the smaller starting bound on the (rL) scale
makes the tilt negligible on the fixed and growing windows. -/
theorem eventually_comb_window_budget {ξ B C Q : ℝ} (hξ : 0 < ξ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hQ : 1 ≤ Q) {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ T Y u : ℝ,
      let L := Real.log n
      let h := (n : ℝ) ^ (-(1/3 : ℝ))
      let Δ := Q*h
      Δ/L ≤ u → u ≤ 1 → |T| ≤ δ*(LEANI1.scale n*L) →
      |Y-Real.log (1/u)*(T/(ξ*L))| ≤ C*(B*h*L^(1/6 : ℝ)+
        Δ*(1+Real.log L)+|T| * Real.log L/L) →
      |Y| ≤ θ*(LEANI1.scale n*L) := by
  let M := 2/ξ+C
  have hM : 0 < M := add_pos_of_pos_of_nonneg (div_pos (by norm_num) hξ) hC
  let δ := (θ/2)/M
  refine ⟨δ,div_pos (half_pos hθ) hM,?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually_ge_atTop (Real.exp 1),
    LEANFULLC.eventual_rough_window_tilt_budget hξ hB hC hQ (half_pos hθ)] with n hn hbudget
  intro T Y u L h Δ hu hu₁ hT hR4
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans_le hn
  have hL : 1 ≤ L := by simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hΔ : h ≤ Δ := le_mul_of_one_le_left (Real.rpow_nonneg hn₀.le _) hQ
  have hterm : M*|T| ≤ (θ/2)*(LEANI1.scale n*L) := calc
    _ ≤ M*(δ*(LEANI1.scale n*L)) := mul_le_mul_of_nonneg_left hT hM.le
    _ = _ := by rw [← mul_assoc, mul_comm M δ]; dsimp [δ]; rw [div_mul_cancel₀ _ hM.ne']
  let E := C*(B*h*L^(1/6 : ℝ)+Δ*(1+Real.log L))
  have hE : 0 ≤ E := by
    have hh : 0 ≤ h := Real.rpow_nonneg hn₀.le _
    have hd : 0 ≤ Δ := hh.trans hΔ
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hlog := Real.log_nonneg hL
    dsimp only [E]
    positivity
  have heq : LEANANCH.fitScale n = h := by simp only [LEANANCH.fitScale,h,neg_div]
  have hrest : E ≤ (θ/2)*(LEANI1.scale n*L) := by
    have hu' : Q*LEANANCH.fitScale n/L ≤ u := by simpa only [heq,Δ] using hu
    have hb : |E-Real.log (1/u)*(0/(ξ*L))| ≤
        C*(B*LEANANCH.fitScale n*L^(1/6 : ℝ)+Q*LEANANCH.fitScale n*(1+Real.log L)+
          |(0 : ℝ)| * Real.log L/L) := by simp only [zero_div,mul_zero,sub_zero,abs_zero,zero_mul,add_zero,heq,abs_of_nonneg hE,E,Δ,le_refl]
    simpa only [abs_of_nonneg hE] using hbudget 0 E u
      (by rw [heq,abs_zero]; positivity) hu' hu₁ hb
  exact (comb_tilt_abs_le hn hξ hC hΔ hu hu₁ hR4).trans
    ((add_le_add hterm hrest).trans_eq (by ring))

#print axioms comb_log_radius_ratio
#print axioms comb_tilt_abs_le
#print axioms eventually_comb_halving_budget
#print axioms eventually_comb_window_budget

end GW.LEANFULLD
