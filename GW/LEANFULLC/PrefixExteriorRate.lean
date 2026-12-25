import GW.LEANFULLC.PrefixDefectRate
import GW.LEANFULLA.ExteriorRates

/-! Absorb the rough prefix costs on the preliminary halving scales. -/

open Filter Set
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANCH LEANJ4A

set_option maxHeartbeats 950000 in
/-- The smooth predecessor's larger counting budget also absorbs the
distant term from (R2). The rough density and mark-gap cost is paid from
the same allowance as the signed tilt. -/
theorem eventual_rough_exterior_budget {g D B C M f ε : ℝ} {A γ : ℝ≥0}
    (hg : 0 < g) (hB : 0 ≤ B) (hM : 0 ≤ M) (hf : 0 < f) (hε : 0 < ε) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fitScale n) (coarseRadius n),
      ∀ E ∈ Icc 0 (preliminaryRadius B n), ∀ len ∈ Icc 0 (4*Δ),
      ∀ τ ≤ ε/16*(Δ*Real.log n),
      let L := Real.log (n:ℝ)
      let U := 20*Real.log ((n:ℝ)+1)
      let a := Δ*L^(2/5:ℝ)
      let b := g/L
      let ℓ := len*(Real.sqrt C*(Real.sqrt 2*E))
      let remainder (s err : ℝ) := 2*(12*err*(3*Δ+err)*(3*M*len)/s)
      let moment := Δ*Real.log (b/a)+(E/Real.sqrt f)/Real.sqrt b
      let pop := remainder a Δ+remainder b (coarseRadius n)+
        len*((2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a)*(2*moment))
      let far := ((7*D/8)^2)⁻¹*(2*Real.sqrt (U*(n*ℓ))+5*U+n*ℓ)
      let centered (s err : ℝ) := 11*Real.sqrt (U*err*n*(10*M*Δ)/s)+18*U/s
      n*(len*τ+pop)+2*far+2*centered a Δ+2*centered b (coarseRadius n) ≤
        ε*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1)) := by
  let R := Real.sqrt C*Real.sqrt 2
  let M' := max M R
  have hR : 0 ≤ R := by positivity
  have hM' : 0 ≤ M' := hM.trans (le_max_left _ _)
  have hε' : 0 < ε/16 := by positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hrad : Tendsto (fun x : ℝ => B*(x^(-(1/3):ℝ)*(Real.log x)^(1/6:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (LeanHalv.power_log_vanishes (by norm_num : (-(1/3):ℝ) < 0) (1/6)).const_mul B
  filter_upwards [eventually_gt_atTop (1:ℕ), (hrad.comp hn).eventually_le_const one_pos,
    eventual_rough_prefix_defect_small (A := A) hg hB hf hM hε' hγ,
    LEANFULLA.mixed_preliminary_exterior_budget_eventually (D := D) (L := 0) hg hB
      (show 0 ≤ 2*R by positivity) hM' (le_refl (0:ℝ)) hε] with n hn₁ hEr hdefect hprevious
  rintro Δ hΔ E hE len hlen τ hτ L U a b ℓ remainder moment pop far centered
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn' : (1:ℝ) < n := by exact_mod_cast hn₁
  have hL : 0 < L := Real.log_pos hn'
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn₀ _).trans_le hΔ.1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := div_pos hg hL
  have hm : 0 < coarseRadius n := hΔ₀.trans_le hΔ.2
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hlen₀ : 0 ≤ len := hlen.1
  have hE₁ : E ≤ 1 := hE.2.trans (by
    simpa only [Function.comp_def, preliminaryRadius, mul_assoc] using hEr)
  let err := (2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a)*(2*moment)
  have hτ' : τ+err ≤ ε/8*(Δ*L) := by
    have herr : err ≤ ε/16*(Δ*L) := hdefect Δ hΔ E hE.2
    linarith only [herr,hτ]
  have hprev := hprevious Δ hΔ E hE.2 len hlen (τ+err) hτ'
  let pop' (s e : ℝ) := 2*(12*e*(3*Δ+e)*(3*M'*len)/s)+2*len*((0+M')*(3*Δ)*e/s)
  let far' := ((7*D/8)^2)⁻¹*((n:ℝ)*((2*R)*(2*Δ)*E) +
    8*(2*Real.sqrt ((n:ℝ)*((3*M')*(8*Δ))*U)+5*U))
  let centered' (s e : ℝ) := 11*Real.sqrt (U*e*n*(10*M'*Δ)/s)+18*U/s
  change (n:ℝ)*(len*(τ+err)+pop' a Δ+pop' b (coarseRadius n))+
    2*far'+2*centered' a Δ+2*centered' b (coarseRadius n) ≤ _ at hprev
  have hpop (s e : ℝ) (hs : 0 < s) (he : 0 ≤ e) : remainder s e ≤ pop' s e := by
    dsimp only [remainder,pop']
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have h := mul_le_mul_of_nonneg_right (le_max_left M R)
      (show 0 ≤ (72:ℝ)*e*(3*Δ+e)*len/s by positivity)
    convert h using 1 <;> ring
  have hcenter (s e : ℝ) (hs : 0 < s) (he : 0 ≤ e) : centered s e ≤ centered' s e := by
    dsimp only [centered,centered']
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    have h := mul_le_mul_of_nonneg_right (le_max_left M R)
      (show 0 ≤ U*e*(n:ℝ)*(10*Δ)/s by positivity)
    convert h using 1 <;> ring
  have hℓ : ℓ = len*R*E := by dsimp [ℓ,R]; ring
  have hℓ₁ : ℓ ≤ (3*M')*(8*Δ) := by
    rw [hℓ]
    calc
      _ ≤ len*R := mul_le_of_le_one_right (by positivity) hE₁
      _ ≤ (4*Δ)*M' := mul_le_mul hlen.2 (le_max_right _ _) hR (by positivity)
      _ ≤ (3*M')*(8*Δ) := by nlinarith only [mul_nonneg hM' hΔ₀.le]
  have hℓ₂ : ℓ ≤ (2*R)*(2*Δ)*E := by
    rw [hℓ,show 2*R*(2*Δ) = (4*Δ)*R by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen.2 hR) hE.1
  have hroot : Real.sqrt (U*((n:ℝ)*ℓ)) ≤ Real.sqrt ((n:ℝ)*((3*M')*(8*Δ))*U) := by
    apply Real.sqrt_le_sqrt
    convert mul_le_mul_of_nonneg_left hℓ₁ (show 0 ≤ (n:ℝ)*U by positivity) using 1 <;> ring
  have hfar : far ≤ far' := by
    dsimp only [far,far']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hlin := mul_le_mul_of_nonneg_left hℓ₂ hn₀.le
    have hnneg : 0 ≤ Real.sqrt ((n:ℝ)*((3*M')*(8*Δ))*U) := Real.sqrt_nonneg _
    linarith only [hroot,hlin,hnneg,hU]
  have hp : (n:ℝ)*(len*τ+pop) ≤ (n:ℝ)*(len*(τ+err)+pop' a Δ+pop' b (coarseRadius n)) := by
    apply mul_le_mul_of_nonneg_left _ hn₀.le
    change len*τ+(remainder a Δ+remainder b (coarseRadius n)+len*err) ≤ _
    rw [mul_add]
    linarith only [hpop a Δ ha hΔ₀.le,hpop b (coarseRadius n) hb hm.le]
  apply le_trans _ hprev
  linarith only [hp,hfar,hcenter a Δ ha hΔ₀.le,hcenter b (coarseRadius n) hb hm.le]

#print axioms eventual_rough_exterior_budget

end GW.LEANFULLC
