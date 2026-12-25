import GW.LEANFULLC.PrefixMoment
import GW.LEANANCH.Scales
import GW.LEANJ4A.Coarse

/-! Uniform absorption of the density and mark-gap costs of the
two-annulus halving comparison. -/

open Filter Set
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANCH LEANJ4A

set_option maxHeartbeats 500000 in
/-- At the preliminary cutoffs, the additional population cost per unit
prefix length is `o(Δ * log n)`, uniformly above the cubic floor. -/
theorem eventual_rough_prefix_defect_small {g B f M η : ℝ} {A γ : ℝ≥0}
    (hg : 0 < g) (hB : 0 ≤ B) (hf : 0 < f) (hM : 0 ≤ M) (hη : 0 < η) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ Δ ∈ Icc (fitScale n) (coarseRadius n), ∀ E ≤ preliminaryRadius B n,
      let L := Real.log (n : ℝ)
      let a := Δ*L^(2/5:ℝ)
      let b := g/L
      let moment := Δ*Real.log (b/a)+(E/Real.sqrt f)/Real.sqrt b
      (2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a)*(2*moment) ≤ η*(Δ*L) := by
  let G := (1+B/Real.sqrt f/Real.sqrt g)*2
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨hpow,hdom⟩ := prefix_holder_power_budget (NNReal.coe_pos.2 hγ)
    (show (0:ℝ) < 1/5 by norm_num) (show (0:ℝ) ≤ 3 by norm_num) 0
  let H (x : ℝ) := 3^(γ : ℝ)*(x^(-(1/5*(γ : ℝ)))*(Real.log x)^(0:ℝ))
  change Tendsto H atTop (𝓝 0) at hpow
  have hlog := Real.tendsto_log_atTop
  have hlogpow := LeanHalv.log_power_vanishes (show (-2/5:ℝ) < 0 by norm_num)
  have hsmall : Tendsto (fun x => (2*(A : ℝ)*H x+3*M*(Real.log x)^(-2/5:ℝ))*G)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul] using
      (((hpow.const_mul (2*(A : ℝ))).add (hlogpow.const_mul (3*M))).mul_const G)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1:ℕ), (hlog.comp hn).eventually_ge_atTop (max 1 g),
    (hsmall.comp hn).eventually_le_const hη] with n hn₁ hlarge hsmall Δ hΔ E hE
  intro L a b moment
  have hn' : (1:ℝ) < n := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans hn'
  have hL : 1 ≤ L := (le_max_left _ _).trans hlarge
  have hLg : g ≤ L := (le_max_right _ _).trans hlarge
  have hL₀ := zero_lt_one.trans_le hL
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn₀ _).trans_le hΔ.1
  have hΔa : Δ ≤ a := le_mul_of_one_le_right hΔ₀.le (Real.one_le_rpow hL (by norm_num))
  have ha₀ := hΔ₀.trans_le hΔa
  have hb₀ : 0 < b := div_pos hg hL₀
  have hb₁ : b ≤ 1 := (div_le_one hL₀).2 hLg
  have hlogb : Real.log (b/a) ≤ L := by
    have hratio : b/a ≤ (n:ℝ)/1 := by
      rw [div_one]
      apply (div_le_iff₀ ha₀).2
      calc
        b ≤ 1 := hb₁
        _ ≤ (n:ℝ)^((2:ℝ)/3) := Real.one_le_rpow hn'.le (by norm_num)
        _ = (n:ℝ)*fitScale n := by
          rw [fitScale, show (n:ℝ)*(n:ℝ)^(-1/3:ℝ) =
            (n:ℝ)^(1:ℝ)*(n:ℝ)^(-1/3:ℝ) by rw [Real.rpow_one], ← Real.rpow_add hn₀]
          norm_num
        _ ≤ (n:ℝ)*a :=
          mul_le_mul_of_nonneg_left (hΔ.1.trans hΔa) hn₀.le
    rw [div_one] at hratio
    exact Real.log_le_log (div_pos hb₀ ha₀) hratio
  have hfloor : (n:ℝ)^(-(1/3):ℝ) ≤ Δ := by simpa only [fitScale,neg_div] using hΔ.1
  have hE' : E/Real.sqrt f ≤ (B/Real.sqrt f)*Δ*L^(1/6:ℝ) := by
    have hEp : E ≤ B*Δ*L^(1/6:ℝ) := hE.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor hB) (by positivity))
    exact (div_le_div_of_nonneg_right hEp (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hmoment : 2*moment ≤ G*(Δ*L) := by
    have h := prefix_halving_first_moment_budget hΔ₀.le hg hL (div_nonneg hB (Real.sqrt_nonneg _)) hlogb hE'
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [G]; ring)
  have hH : (3*Δ)^(γ : ℝ) ≤ H n := by
    have h := hdom n hn' (3*Δ) ⟨by positivity, by
      change 3*Δ ≤ 3*(n:ℝ)^(-(1/5):ℝ)
      exact mul_le_mul_of_nonneg_left hΔ.2 (by norm_num)⟩
    simpa only [H, Real.rpow_zero, mul_one] using h
  have hgap : M*(3*Δ)/a = 3*M*L^(-2/5:ℝ) := by
    have ha' : a = Δ*L^(2/5:ℝ) := rfl
    rw [ha', show (-2/5:ℝ) = -(2/5:ℝ) by ring, Real.rpow_neg hL₀.le (2/5 : ℝ)]
    field_simp [hΔ₀.ne', (Real.rpow_pos_of_pos hL₀ (2/5:ℝ)).ne']
    ring
  let factor := 2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a
  have hfactor : factor ≤ 2*(A : ℝ)*H n+3*M*L^(-2/5:ℝ) := by
    dsimp only [factor]
    rw [hgap]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hH (by positivity)) _
  calc
    _ ≤ factor*(G*(Δ*L)) := mul_le_mul_of_nonneg_left hmoment (by dsimp [factor]; positivity)
    _ = (factor*G)*(Δ*L) := by ring
    _ ≤ η*(Δ*L) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hfactor hG).trans hsmall) (by positivity)

#print axioms eventual_rough_prefix_defect_small

end GW.LEANFULLC
