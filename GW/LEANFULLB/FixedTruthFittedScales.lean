import GW.LEANFULLB.FixedTruthTrueScales

/-! Normalization of the fitted middle scores in the zero-diagonal comparison. -/

open Filter
open scoped Topology

namespace GW.LEANFULLB

open private eventual_true_shell_factor from GW.LEANFULLB.FixedTruthTrueScales

private theorem fixed_truth_comparison_units {n : ℕ} (hn : (2 : ℝ) ≤ n) :
    let h := slowerRate n
    let U := (n : ℝ)*h^2
    0 < h ∧ Real.log n = h*U ∧ 20*Real.log ((n : ℝ)+1) ≤ 40*Real.log n := by
  have hn₁ : (1 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn
  have hn₀ := zero_lt_one.trans hn₁
  have hh : 0 < slowerRate n :=
    mul_pos (Real.rpow_pos_of_pos hn₀ _) (Real.rpow_pos_of_pos (Real.log_pos hn₁) _)
  have hsq : (n : ℝ)+1 ≤ (n : ℝ)^2 := by
    have hnn : 0 ≤ (n : ℝ)-2 := by linarith only [hn]
    nlinarith only [mul_nonneg hnn hn₀.le, hn]
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ)+1) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  refine ⟨hh, ?_, by linarith only [hlog]⟩
  rw [← fixed_truth_slower_rate_cube hn₁]
  ring

private theorem eventual_fixed_truth_near_remainder (K B η C : ℝ) :
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
      let q := 4*E/ρ
      192*K*(η*B)^2*Real.sqrt ρ + 768*K*(η*B)*(ρ^2*q/slowerRate n) + (960/B)*q ≤ ε := by
  intro ε hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hρ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp hN
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hρ
  have hqO := isLittleO_log_rpow_rpow_atTop (s := (1/45 : ℝ))  (1/9) (by positivity)
  have hq := (hqO.tendsto_div_nhds_zero.comp hN).const_mul (4*C)
  have hp := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4/45 by norm_num)).comp hN
  have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2/9 by norm_num)).comp hL
  have hprod := (hp.mul ht).const_mul (4*C)
  have hsum := ((hroot.const_mul (192*K*(η*B)^2)).add
    (hprod.const_mul (768*K*(η*B)))).add (hq.const_mul (960/B))
  simp only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] at hsum
  filter_upwards [hN.eventually_gt_atTop 1, hsum.eventually_le_const hε] with n hn hsum
  change (1 : ℝ) < n at hn
  have hn₀ := zero_lt_one.trans hn
  have hL₀ := Real.log_pos hn
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let E := C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)
  let q := 4*E/ρ
  have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hqeq : q = (4*C)*(Real.log n^(1/9 : ℝ)/(n : ℝ)^(1/45 : ℝ)) := by
    dsimp only [q,E,ρ]
    rw [show 4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))/(n : ℝ)^(-(1/5) : ℝ) =
      (4*C)*(((n : ℝ)^(-(2/9) : ℝ)/(n : ℝ)^(-(1/5) : ℝ))*Real.log n^(1/9 : ℝ)) by ring,
      ← Real.rpow_sub hn₀, show (-(2/9) : ℝ) - -(1/5) = -(1/45) by norm_num,
      Real.rpow_neg hn₀.le, ← div_eq_inv_mul]
  have hpeq : ρ^2*q/slowerRate n = (4*C)*((n : ℝ)^(-(4/45) : ℝ)*Real.log n^(-(2/9) : ℝ)) := by
    rw [show ρ^2*q = 4*ρ*E by dsimp only [q]; field_simp; ring]
    dsimp only [ρ,E,slowerRate,cubeRate]
    rw [show 4*((n : ℝ)^(-(1/5) : ℝ))*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ)) /
        ((n : ℝ)^(-(1/3) : ℝ)*Real.log n^(1/3 : ℝ)) =
        (4*C)*((((n : ℝ)^(-(1/5) : ℝ)*(n : ℝ)^(-(2/9) : ℝ))/(n : ℝ)^(-(1/3) : ℝ))*
          (Real.log n^(1/9 : ℝ)/Real.log n^(1/3 : ℝ))) by
      have hnp := (Real.rpow_pos_of_pos hn₀ (-(1/3) : ℝ)).ne'
      have hlp := (Real.rpow_pos_of_pos hL₀ (1/3 : ℝ)).ne'
      field_simp; ring]
    rw [← Real.rpow_add hn₀, ← Real.rpow_sub hn₀, ← Real.rpow_sub hL₀]
    norm_num
  change 192*K*(η*B)^2*Real.sqrt ρ+768*K*(η*B)*(ρ^2*q/slowerRate n)+(960/B)*q ≤ ε
  rw [hpeq,hqeq]
  exact hsum

/-- Each nearby orientation has one leading term, from the logarithmic
part of the shell count multiplied by the block width over the gap squared. -/
theorem eventual_fixed_truth_near_envelope_scale {K B η C ε : ℝ}
    (hK : 0 ≤ K) (hB : 0 < B) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let h := slowerRate n
      let ρ := (n : ℝ)^(-(1/5) : ℝ)
      let δ := B*h
      let ℓ := η*δ
      let q := 4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))/ρ
      let u := 20*Real.log ((n : ℝ)+1)
      let N := 12*K*n
      ∀ k : ℕ, ((k : ℝ)-1)*Real.log 2 ≤ Real.log ((2*ρ)/(2*δ)) →
        8*N*ℓ^2*(2*ρ)*k+16*N*ℓ*(2*ρ)^2*q+48*u*ℓ/(2*δ)^2+48*u*q/(2*δ) ≤
          (480*η/B+ε)*((n : ℝ)*h^2) := by
  have hn₂ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2
  filter_upwards [hn₂, eventual_true_shell_factor (show 0 < B/2 by positivity),
    eventual_fixed_truth_near_remainder K B η C hε] with n hn hshell hrem
  change (2 : ℝ) ≤ n at hn
  let h := slowerRate n
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let δ := B*h
  let ℓ := η*δ
  let q := 4*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))/ρ
  let u := 20*Real.log ((n : ℝ)+1)
  let N := 12*K*n
  let U := (n : ℝ)*h^2
  obtain ⟨hh,hLU,hu⟩ := fixed_truth_comparison_units hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn]
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hn₀ _
  have hρ₁ : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  have hδ : 0 < δ := mul_pos hB hh
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hℓ : 0 ≤ ℓ := mul_nonneg hη hδ.le
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  change ∀ k : ℕ, ((k : ℝ)-1)*Real.log 2 ≤ Real.log ((2*ρ)/(2*δ)) → _
  intro k hk
  have hklog : ((k : ℝ)-1)*Real.log 2 ≤ Real.log (1/δ) := by
    rw [show (2*ρ)/(2*δ) = ρ/δ by ring] at hk
    exact hk.trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hρ₁ hδ.le))
  have hk' : (k : ℝ) ≤ 1+Real.log (1/δ)/Real.log 2 := by
    linarith only [(le_div_iff₀ hlog₂).mpr hklog]
  have hkρ : (k : ℝ)*ρ ≤ Real.sqrt ρ := by
    change (1+Real.log (1/(2*((B/2)*h)))/Real.log 2)*Real.sqrt ρ ≤ 1 at hshell
    rw [show 2*((B/2)*h) = δ by dsimp only [δ]; ring] at hshell
    have ha := (mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg ρ)).trans hshell
    have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg ρ)
    rwa [mul_assoc, ← sq, Real.sq_sqrt hρ.le, one_mul] at hb
  have hfirst : 8*N*ℓ^2*(2*ρ)*k ≤ (192*K*(η*B)^2*Real.sqrt ρ)*U := calc
    _ = (192*K*(η*B)^2*U)*((k : ℝ)*ρ) := by dsimp only [N,ℓ,δ,U]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hkρ (by positivity)).trans_eq (by ring)
  have hsecond : 16*N*ℓ*(2*ρ)^2*q = (768*K*(η*B)*(ρ^2*q/h))*U := by
    dsimp only [N,ℓ,δ,U]
    field_simp
    ring
  have hthird : 48*u*ℓ/(2*δ)^2 ≤ (480*η/B)*U := calc
    _ ≤ 48*(40*Real.log n)*ℓ/(2*δ)^2 := by gcongr
    _ = _ := by rw [show Real.log n = h*U from hLU]; dsimp only [ℓ,δ]; field_simp; ring
  have hfourth : 48*u*q/(2*δ) ≤ ((960/B)*q)*U := calc
    _ ≤ 48*(40*Real.log n)*q/(2*δ) := by gcongr
    _ = _ := by rw [show Real.log n = h*U from hLU]; dsimp only [δ]; field_simp; ring
  change 192*K*(η*B)^2*Real.sqrt ρ+768*K*(η*B)*(ρ^2*q/h)+(960/B)*q ≤ ε at hrem
  have hremU := mul_le_mul_of_nonneg_right hrem hU
  change 8*N*ℓ^2*(2*ρ)*k+16*N*ℓ*(2*ρ)^2*q+48*u*ℓ/(2*δ)^2+48*u*q/(2*δ) ≤
    (480*η/B+ε)*U
  linarith only [hfirst,hsecond,hthird,hfourth,hremU]

#print axioms eventual_fixed_truth_near_envelope_scale

end GW.LEANFULLB
