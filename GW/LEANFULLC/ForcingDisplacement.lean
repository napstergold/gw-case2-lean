import GW.LEANFULLC.RoughCoefficients
import GW.LEANFULLC.ReflectedAverage

/-! The forcing only uses the regular strip. Clip the reciprocal at the
inner cutoff before comparing two values. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval

private theorem product_abs_increment (a b c d : ℝ) :
    |a*c-b*d| ≤ |a| * |c-d|+|a-b| * |d| := by
  rw [show a*c-b*d = a*(c-d)+(a-b)*d by ring]
  simpa only [abs_mul] using abs_add_le (a*(c-d)) ((a-b)*d)

private theorem cutoffWeight_bounds {χ ω : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I) (d : ℝ) :
    (max S d)⁻¹ * (χ (d/S)*ω d) ∈ Icc 0 S⁻¹ := by
  have hr : 0 ≤ (max S d)⁻¹ := inv_nonneg.mpr (hS.le.trans (le_max_left _ _))
  refine ⟨mul_nonneg hr (mul_nonneg (hχ _).1 (hω _).1), ?_⟩
  exact (mul_le_of_le_one_right hr (mul_le_one₀ (hχ _).2 (hω _).1 (hω _).2)).trans
    ((inv_le_inv₀ (hS.trans_le (le_max_left _ _)) hS).mpr (le_max_left _ _))

private theorem cutoffWeight_lipschitz {χ ω : ℝ → ℝ} {Lχ Lω : ℝ≥0} {S : ℝ}
    (hS : 0 < S) (hS₁ : S ≤ 1)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hlχ : LipschitzWith Lχ χ) (hlω : LipschitzWith Lω ω) (d e : ℝ) :
    |(max S d)⁻¹*(χ (d/S)*ω d) - (max S e)⁻¹*(χ (e/S)*ω e)| ≤
      (1+(Lχ : ℝ)+(Lω : ℝ))/S^2 * |d-e| := by
  have hp (r : ℝ) : 0 < max S r := hS.trans_le (le_max_left _ _)
  have hr (r : ℝ) : (max S r)⁻¹ ≤ S⁻¹ := (inv_le_inv₀ (hp r) hS).mpr (le_max_left _ _)
  have hm := ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).const_max S).dist_le_mul d e
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] at hm
  have hrecip : |(max S d)⁻¹-(max S e)⁻¹| ≤ (S⁻¹*|d-e|)*S⁻¹ := by
    rw [inv_sub_inv' (hp d).ne' (hp e).ne', abs_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (hp d).le), abs_of_nonneg (inv_nonneg.mpr (hp e).le)]
    rw [abs_sub_comm (max S e)]
    exact mul_le_mul (mul_le_mul (hr d) hm (abs_nonneg _) (by positivity)) (hr e)
      (by positivity) (by positivity)
  have hχdiff := hlχ.dist_le_mul (d/S) (e/S)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hS] at hχdiff
  have hωdiff := hlω.dist_le_mul d e
  rw [Real.dist_eq, Real.dist_eq] at hωdiff
  have hprod : |χ (d/S)*ω d-χ (e/S)*ω e| ≤ (Lω : ℝ)*|d-e| + (Lχ : ℝ)*(|d-e|/S) := by
    refine (product_abs_increment ..).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (hχ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ _).2).trans hωdiff
    · rw [abs_of_nonneg (hω _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hω _).2).trans hχdiff
  refine (product_abs_increment ..).trans ?_
  rw [abs_of_nonneg (inv_nonneg.mpr (hp d).le),
    abs_of_nonneg (mul_nonneg (hχ _).1 (hω _).1)]
  calc
    _ ≤ S⁻¹*((Lω : ℝ)*|d-e|+(Lχ : ℝ)*(|d-e|/S)) + (S⁻¹*|d-e|)*S⁻¹ :=
      add_le_add (mul_le_mul (hr d) hprod (abs_nonneg _) (by positivity))
        ((mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (hχ _).2 (hω _).1 (hω _).2)).trans hrecip)
    _ ≤ _ := by
      have h : (Lω : ℝ)*(|d-e| * S) ≤ (Lω : ℝ)*|d-e| :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hS₁) Lω.coe_nonneg
      calc
        _ = (|d-e|+(Lχ : ℝ)*|d-e|+(Lω : ℝ)*(|d-e| * S))/S^2 := by
          field_simp [hS.ne']
          ring
        _ ≤ (|d-e|+(Lχ : ℝ)*|d-e|+(Lω : ℝ)*|d-e|)/S^2 :=
          div_le_div_of_nonneg_right (add_le_add_left h _) (sq_nonneg _)
        _ = _ := by ring

theorem roughForcing_abs_shift {J : ℝ × ℝ → ℝ} {χ ω : ℝ → ℝ}
    {M C γ y D S x z : ℝ} {Lχ Lω : ℝ≥0}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hC : 0 ≤ C) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hy : y ∈ I) (hx : x ∈ I) (hz : z ∈ I) (hS : 0 < S) (hS₁ : S ≤ 1)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ₀ : ∀ d ∈ I, χ d = 0) (hω₀ : ∀ d, 2*D < d → ω d = 0)
    (hlχ : LipschitzWith Lχ χ) (hlω : LipschitzWith Lω ω)
    (hJγ : ∀ u ∈ I, ∀ v ∈ I, |u-y| ≤ 2*D → |v-y| ≤ 2*D →
      |J (y,u)-J (y,v)| ≤ C*|u-v|^γ) :
    |cutoffForcing (fun t u => J (t,u)) χ ω y S x -
      cutoffForcing (fun t u => J (t,u)) χ ω y S z| ≤
      (M*((1+(Lχ : ℝ)+(Lω : ℝ))/S^2) + C/S)*|x-z|^γ := by
  let w (d : ℝ) := (max S d)⁻¹*(χ (d/S)*ω d)
  have heq (u : ℝ) : cutoffForcing (fun t v => J (t,v)) χ ω y S u = J (y,u)*w |u-y| := by
    by_cases hd : |u-y| ≤ S
    · have hzero := hχ₀ (|u-y|/S) ⟨div_nonneg (abs_nonneg _) hS.le, (div_le_one hS).mpr hd⟩
      simp [cutoffForcing, w, hzero]
    · simp only [cutoffForcing, w, max_eq_right (le_of_not_ge hd), div_eq_mul_inv]
      ring
  have hM₀ := (hM (y,x) ⟨hy,hx⟩).1.trans (hM (y,x) ⟨hy,hx⟩).2
  let L := (1+(Lχ : ℝ)+(Lω : ℝ))/S^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hdist : |(|x-y|) - (|z-y|)| ≤ |x-z| := by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-y) (z-y)
  have hdist₁ : |x-z| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hz.2],by linarith [hx.2,hz.1]⟩
  have hpow : |x-z| ≤ |x-z|^γ := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hdist₁ hγ₀ hγ₁
  have hdw : |w (|x-y|) - w (|z-y|)| ≤ L*|x-z|^γ :=
    (cutoffWeight_lipschitz hS hS₁ hχ hω hlχ hlω _ _).trans
      (mul_le_mul_of_nonneg_left (hdist.trans hpow) hL)
  have hsmall : M*(L*|x-z|^γ) ≤ (M*L+C/S)*|x-z|^γ := by
    rw [add_mul, ← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hjx := hM (y,x) ⟨hy,hx⟩
  have hjz := hM (y,z) ⟨hy,hz⟩
  rw [heq, heq]
  by_cases hzx : 2*D < |z-y|
  · have hwz : w |z-y| = 0 := by simp [w, hω₀ _ hzx]
    refine (product_abs_increment ..).trans ?_
    rw [abs_of_nonneg hjx.1, hwz, abs_zero, mul_zero, add_zero]
    rw [hwz] at hdw
    exact (mul_le_mul hjx.2 hdw (abs_nonneg _) hM₀).trans hsmall
  by_cases hxx : 2*D < |x-y|
  · have hwx : w |x-y| = 0 := by simp [w, hω₀ _ hxx]
    rw [abs_sub_comm]
    refine (product_abs_increment ..).trans ?_
    rw [abs_of_nonneg hjz.1, hwx, abs_zero, mul_zero, add_zero]
    rw [abs_sub_comm] at hdw
    rw [hwx] at hdw
    exact (mul_le_mul hjz.2 hdw (abs_nonneg _) hM₀).trans hsmall
  have hwz := cutoffWeight_bounds hS hχ hω |z-y|
  refine (product_abs_increment ..).trans ?_
  rw [abs_of_nonneg hjx.1, abs_of_nonneg hwz.1]
  exact (add_le_add (mul_le_mul hjx.2 hdw (abs_nonneg _) hM₀)
    (mul_le_mul (hJγ x hx z hz (le_of_not_gt hxx) (le_of_not_gt hzx)) hwz.2 hwz.1
      (by positivity))).trans_eq (by dsimp [L]; ring)

theorem roughForcing_reflected_uniform {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {χ ω : ℝ → ℝ} {M C γ y D S δ x : ℝ} {Lχ Lω : ℝ≥0}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hC : 0 ≤ C) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hy : y ∈ I) (hx : x ∈ I) (hS : 0 < S) (hS₁ : S ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ₀ : ∀ d ∈ I, χ d = 0) (hω₀ : ∀ d, 2*D < d → ω d = 0)
    (hlχ : LipschitzWith Lχ χ) (hlω : LipschitzWith Lω ω)
    (hJγ : ∀ u ∈ I, ∀ v ∈ I, |u-y| ≤ 2*D → |v-y| ≤ 2*D →
      |J (y,u)-J (y,v)| ≤ C*|u-v|^γ) :
    let g := cutoffForcing (fun t u => J (t,u)) χ ω y S
    |reflectedSmooth δ g x - g x| ≤ (M*((1+(Lχ : ℝ)+(Lω : ℝ))/S^2)+C/S)*δ^γ := by
  intro g
  let A := M*((1+(Lχ : ℝ)+(Lω : ℝ))/S^2)+C/S
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨hgm,hgb⟩ := rough_cutoff_data hJ hM₀ hM hy hS hlχ.continuous.measurable
    hlω.continuous.measurable hχ hω hχ₀
  have hi (v) (hv : v ∈ I) : |g v| ≤ M/S :=
    (abs_of_nonneg (hgb v hv).1).trans_le (hgb v hv).2
  have hdiff (v) (hv : v ∈ I) : |(|g v-g x|)| ≤ M/S := by
    rw [abs_abs]
    exact abs_le.mpr ⟨by linarith [(hgb v hv).1,(hgb x hx).2],
      by linarith [(hgb v hv).2,(hgb x hx).1]⟩
  have hmono := reflectedSmooth_mono (x := x) (b := fun v => |g v-g x|)
    (c := fun _ => A*δ^γ) (C := |A*δ^γ|) hδ (hgm.sub_const (g x)).abs measurable_const
    hdiff (fun _ _ => le_rfl) fun z hz => by
      have hh := reflectUnit_displacement hx (hz.le.trans hδ₁)
      exact (roughForcing_abs_shift hM hC hγ₀ hγ₁ hy (reflectUnit_mem _) hx hS hS₁
        hχ hω hχ₀ hω₀ hlχ hlω hJγ).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hh.trans hz.le) hγ₀) hA)
  rw [reflectedSmooth_const hδ] at hmono
  exact (reflectedSmooth_abs_difference_le hgm hδ hi).trans hmono

#print axioms roughForcing_abs_shift
#print axioms roughForcing_reflected_uniform

end GW.LEANFULLC
