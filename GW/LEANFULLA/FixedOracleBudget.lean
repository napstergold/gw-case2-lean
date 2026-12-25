import GW.LEANFULLA.FixedOracleCovariance

/-! Bounds for the second and fourth moments on a fixed window's subintervals. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff)
open private scale_pos from GW.LEANJ2.SecondMoment
open private eventually_fixed_oracle_cell from GW.LEANFULLA.FixedOracleSecond

/-- The moment bounds are simultaneous over all subintervals. The fourth
moment has the extra square of the maximal scaled mark. -/
theorem eventually_mixed_oracle_subinterval_moments {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y α : ℝ} (hy : y ∈ Ioo 0 1) (hα : 1/3 < α) {R : ℝ} (hR : 0 ≤ R) (z : ℝ) :
    let K := |2*J (y,y)/3|+1
    ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, -R ≤ s → s ≤ t → t ≤ R →
      (n:ℝ)*(∫ c, mixedOracleIncrement y α z s t n c ^ 2 ∂cellLaw μ) ≤ K*(t-s) ∧
      (n:ℝ)*(∫ c, mixedOracleIncrement y α z s t n c ^ 4 ∂cellLaw μ) ≤
        (2*LEANI1.scale n/cutoff α n)^2*(K*(t-s)) := by
  intro K
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  let C := R+|z|+1
  let width := fun n => C*cutoff (1/3) n
  have hα₀ : 0 < α := by linarith
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C) hα
  have hgeom := eventually_fixed_oracle_cell hy (α := α) hα₀ C
    (s := -R) (t := R) (z := z)
    (by rw [abs_neg,abs_of_nonneg hR]; dsimp [C]; linarith [abs_nonneg z])
    (by rw [abs_of_nonneg hR]; dsimp [C]; linarith [abs_nonneg z])
    (by dsimp [C]; linarith)
  have hinfo := uniform_mixed_oracle_second_on_strip hμ hy hα₀ width hwidth hratio
  filter_upwards [hgeom,hinfo 1 zero_lt_one,
    hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)]
    with n ⟨hn,hb,hy₀,hy₁,hx,hW⟩ hinfo hstrip s t hs hst ht
  let r := LEANI1.scale n
  let L := Real.log n
  let b := cutoff α n
  let x := y+r*z
  let W := Ioc (y+r*s) (y+r*t)
  let d := mixedOracleMomentDensity s₀ s₁ J y b (fun _ => x) 1
  have hr : 0 < r := scale_pos hn
  have hL : 0 < L := Real.log_pos hn
  have hstrip' : width n ≤ b/2 := by
    have hh := (div_le_iff₀ hb).mp hstrip
    change C*cutoff (1/3) n ≤ cutoff α n/2
    linarith only [hh]
  have hW₁ u (hu : u ∈ W) : |u-y| ≤ width n :=
    hW u ⟨(add_le_add_left (mul_le_mul_of_nonneg_left hs hr.le) _).trans_lt hu.1,
      hu.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left ht hr.le) _)⟩
  have hW₂ u (hu : u ∈ W) : |u-y| ≤ b/2 := (hW₁ u hu).trans hstrip'
  have hU : W ⊆ Ioo 0 1 := fun u hu =>
    ⟨by linarith [(abs_le.mp (hW₂ u hu)).1],by linarith [(abs_le.mp (hW₂ u hu)).2]⟩
  have hx' : |x-y| ≤ b/2 := hx.trans hstrip'
  obtain ⟨hm,_⟩ := mixed_retained_moment hμ hb hy₀ hy₁ measurableSet_Ioc hU hW₂
    measurable_const (fun _ _ => hx') 1
  have hI u (hu : u ∈ W) : |d u/L| ≤ K := by
    have hi : |d u/L-2*J (y,y)/3| ≤ 1 := hinfo x u hx (hW₁ u hu)
    have h := (abs_add_le (d u/L-2*J (y,y)/3) (2*J (y,y)/3)).trans
      (add_le_add_right hi _)
    rw [sub_add_cancel,add_comm] at h
    exact h
  have hvol : volume.real W = r*(t-s) := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) _))]
    ring
  have hbnd : (∫ u in W, d u/L) ≤ K*(r*(t-s)) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u => d u/L)
      (s := W) measure_Ioc_lt_top (fun u hu => by rw [Real.norm_eq_abs]; exact hI u hu)
    rw [Real.norm_eq_abs,hvol] at h
    exact (le_abs_self _).trans h
  have hnorm : (n:ℝ)*r^3*L = 1 := by
    simpa only [r,LEANI1.scale] using LEANG4.cube_root_normalization (zero_lt_one.trans hn) hL
  have hinv : (n:ℝ)*r^2*L = 1/r := by
    apply (eq_div_iff hr.ne').mpr
    convert hnorm using 1
    ring
  have hcancel : (∫ u in W, d u) = (∫ u in W, d u/L)*L := by
    rw [integral_div, div_mul_cancel₀ _ hL.ne']
  let Y := mixedMovingOracle y b W (fun _ => x)
  have htwo : (n:ℝ)*(r^2*(∫ c, Y c ^ 2 ∂cellLaw μ)) ≤ K*(t-s) := by
    change (n:ℝ)*(r^2*(∫ c, mixedMovingOracle y b W (fun _ => x) c ^ 2 ∂cellLaw μ)) ≤ _
    rw [hm,hcancel,show ∀ a : ℝ, (n:ℝ)*(r^2*(a*L)) = ((n:ℝ)*r^2*L)*a by intro; ring,hinv]
    calc
      _ ≤ (1/r)*(K*(r*(t-s))) := mul_le_mul_of_nonneg_left hbnd (by positivity)
      _ = _ := by field_simp; ring
  constructor
  · simpa only [mixedOracleIncrement,mul_pow,integral_const_mul,Y,r,b,W,x] using htwo
  · have h := mixed_retained_fourth_le_second (μ := μ) hb hy₀ hy₁
      (S := W) measurableSet_Ioc (w := fun _ => x) measurable_const (fun _ _ => hx')
    simp only [mixedOracleIncrement,mul_pow,integral_const_mul]
    change (n:ℝ)*(r^4*∫ c, Y c ^ 4 ∂cellLaw μ) ≤ _
    calc
      _ ≤ (n:ℝ)*(r^4*((2/b)^2*∫ c, Y c ^ 2 ∂cellLaw μ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = (2*r/b)^2*((n:ℝ)*(r^2*∫ c, Y c ^ 2 ∂cellLaw μ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htwo (sq_nonneg _)

#print axioms eventually_mixed_oracle_subinterval_moments

end GW.LEANFULLA
