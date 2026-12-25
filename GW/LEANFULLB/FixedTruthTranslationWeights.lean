import GW.LEANFULLB.FixedTruthTranslation
import GW.LEANFULLB.FixedTruthDensityRoot

/-! The gap or tail factor and the Jacobian in each translated square-root density. -/

open Set

namespace GW.LEANFULLB

/-- A relative error of the nonnegative weight remains a relative
error after taking square roots, including at a zero weight. -/
theorem fixed_truth_translation_weight_root {w v α : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v)
    (h : |v - w| ≤ α * w) :
    |√v - √w| ≤ α * √w := by
  rcases hw.eq_or_lt with rfl | hw
  · simp only [mul_zero, sub_zero, abs_of_nonneg hv] at h
    simp [le_antisymm h hv]
  have hwroot : 0 < √w := Real.sqrt_pos.2 hw
  have hsum : √w ≤ √v + √w := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have he : |√v - √w| * (√v + √w) = |v - w| := by
    rw [← abs_of_nonneg (show 0 ≤ √v + √w by positivity), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt hv, Real.sq_sqrt hw.le]
  have hmul : |√v - √w| * √w ≤ (α * √w) * √w := calc
    _ ≤ |√v - √w| * (√v + √w) :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |v - w| := he
    _ ≤ α * w := h
    _ = (α * √w) * √w := by rw [mul_assoc, Real.mul_self_sqrt hw.le]
  by_contra! hcontra
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_right hcontra hwroot)

/-- Compare pointwise the roots of the original and changed marked weights.
For a tail there is one Jacobian factor, so the second can be set to one. -/
theorem fixed_truth_translation_mark_root {p p' w w' a b K τ L G D : ℝ}
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hK : p ≤ K)
    (hw : w ∈ Icc 0 1) (hw' : w' ∈ Icc 0 1)
    (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2)
    (hτ : 0 ≤ τ) (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hpdrift : |√p' - √p| ≤ L * τ)
    (hwdrift : |w' - w| ≤ (G * τ) * w)
    (hadrift : |a - 1| ≤ D * τ) (hbdrift : |b - 1| ≤ D * τ) :
    |√(p' * (w' * (a * b))) - √(p * w)| ≤ (4 * L + √K * (4 * G + 3 * D)) * τ := by
  have ha' : √a ≤ 2 := (Real.sqrt_le_sqrt ha.2).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hb' : √b ≤ 2 := (Real.sqrt_le_sqrt hb.2).trans
    (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hw₁ : √w ≤ 1 := by simpa using Real.sqrt_le_sqrt hw.2
  have hw₁' : √w' ≤ 1 := by simpa using Real.sqrt_le_sqrt hw'.2
  have hab : √a * √b ≤ 4 := by
    exact (mul_le_mul ha' hb' (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by norm_num)
  have hab₀ : 0 ≤ √a * √b := by positivity
  have hwa' : |√w' - √w| ≤ G * τ :=
    (fixed_truth_translation_weight_root hw.1 hw'.1 hwdrift).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hw₁ (mul_nonneg hG hτ))
  have hja : |√a - 1| ≤ D * τ := by
    simpa only [Real.sqrt_one, mul_one] using
      fixed_truth_translation_weight_root zero_le_one ha.1
        (show |a - 1| ≤ (D * τ) * 1 by simpa using hadrift)
  have hjb : |√b - 1| ≤ D * τ := by
    simpa only [Real.sqrt_one, mul_one] using
      fixed_truth_translation_weight_root zero_le_one hb.1
        (show |b - 1| ≤ (D * τ) * 1 by simpa using hbdrift)
  have haberr : |√a * √b - 1| ≤ 3 * (D * τ) := by
    rw [show √a * √b - 1 = (√a - 1) * √b + (√b - 1) by ring]
    calc
      _ ≤ |(√a - 1) * √b| + |√b - 1| := abs_add_le _ _
      _ ≤ (D * τ) * 2 + D * τ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg b)]
        exact add_le_add (mul_le_mul hja hb' (Real.sqrt_nonneg _) (mul_nonneg hD hτ)) hjb
      _ = _ := by ring
  have hgeom : |√w' * (√a * √b) - √w| ≤ 4 * (G * τ) + 3 * (D * τ) := by
    rw [show √w' * (√a * √b) - √w =
        (√w' - √w) * (√a * √b) + √w * (√a * √b - 1) by ring]
    calc
      _ ≤ |(√w' - √w) * (√a * √b)| + |√w * (√a * √b - 1)| := abs_add_le _ _
      _ ≤ (G * τ) * 4 + 1 * (3 * (D * τ)) := by
        rw [abs_mul (√w' - √w) (√a * √b), abs_mul (√w) (√a * √b - 1),
          abs_of_nonneg hab₀, abs_of_nonneg (Real.sqrt_nonneg w)]
        exact add_le_add (mul_le_mul hwa' hab hab₀ (mul_nonneg hG hτ))
          (mul_le_mul hw₁ haberr (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hsize : √w' * (√a * √b) ≤ 4 :=
    ((mul_le_mul_of_nonneg_right hw₁' hab₀).trans_eq (one_mul _)).trans hab
  rw [Real.sqrt_mul hp', Real.sqrt_mul hw'.1, Real.sqrt_mul ha.1, Real.sqrt_mul hp,
    show √p' * (√w' * (√a * √b)) - √p * √w =
      (√p' - √p) * (√w' * (√a * √b)) + √p * (√w' * (√a * √b) - √w) by ring]
  calc
    _ ≤ |(√p' - √p) * (√w' * (√a * √b))| + |√p * (√w' * (√a * √b) - √w)| :=
      abs_add_le _ _
    _ ≤ (L * τ) * 4 + √K * (4 * (G * τ) + 3 * (D * τ)) := by
      rw [abs_mul (√p' - √p) (√w' * (√a * √b)),
        abs_mul (√p) (√w' * (√a * √b) - √w), abs_of_nonneg (Real.sqrt_nonneg p),
        abs_of_nonneg (show 0 ≤ √w' * (√a * √b) by positivity)]
      exact add_le_add (mul_le_mul hpdrift hsize (by positivity) ((abs_nonneg _).trans hpdrift))
        (mul_le_mul (Real.sqrt_le_sqrt hK) hgeom (abs_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- The same displacement bound controls the square-root density through
either tail and through the middle mark. The only density estimates used
here are nonnegativity, boundedness, and square-root displacement. -/
theorem fixed_truth_translation_three_mark_roots {ψ : ℝ ≃o ℝ}
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) {τ G D : ℝ} (hτ : 0 ≤ τ)
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hsmall : D * τ ≤ 1)
    (hderiv : ∀ x, |deriv ψ x - 1| ≤ D * τ)
    (hgap : ∀ t u, |(ψ u - ψ t) - (u - t)| ≤ G * τ * |u - t|)
    (htails : ∀ x ∈ Icc 0 1, |ψ x - x| ≤ G * τ * x ∧
      |(1 - ψ x) - (1 - x)| ≤ G * τ * (1 - x))
    {s₀ s₁ : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {K L : ℝ}
    (hs₀ : ∀ x ∈ Icc 0 1, s₀ x ∈ Icc 0 K)
    (hs₁ : ∀ x ∈ Icc 0 1, s₁ x ∈ Icc 0 K)
    (hJ : ∀ t ∈ Icc 0 1, ∀ u ∈ Icc 0 1, t ≤ u → J t u ∈ Icc 0 K)
    (hroot₀ : ∀ x ∈ Icc 0 1, |√(s₀ (ψ x)) - √(s₀ x)| ≤ L * τ)
    (hroot₁ : ∀ x ∈ Icc 0 1, |√(s₁ (ψ x)) - √(s₁ x)| ≤ L * τ)
    (hrootJ : ∀ t ∈ Icc 0 1, ∀ u ∈ Icc 0 1, t ≤ u →
      |√(J (ψ t) (ψ u)) - √(J t u)| ≤ L * τ) :
    (∀ x ∈ Icc 0 1,
      |√(s₀ (ψ x) * (ψ x * deriv ψ x)) - √(s₀ x * x)| ≤
        (4 * L + √K * (4 * G + 3 * D)) * τ) ∧
    (∀ x ∈ Icc 0 1,
      |√(s₁ (ψ x) * ((1 - ψ x) * deriv ψ x)) - √(s₁ x * (1 - x))| ≤
        (4 * L + √K * (4 * G + 3 * D)) * τ) ∧
    (∀ t ∈ Icc 0 1, ∀ u ∈ Icc 0 1, t ≤ u →
      |√(J (ψ t) (ψ u) * ((ψ u - ψ t) * (deriv ψ t * deriv ψ u))) -
          √(J t u * (u - t))| ≤ (4 * L + √K * (4 * G + 3 * D)) * τ) := by
  have hψ {x : ℝ} (hx : x ∈ Icc 0 1) : ψ x ∈ Icc 0 1 :=
    ⟨h0 ▸ ψ.monotone hx.1, h1 ▸ ψ.monotone hx.2⟩
  have htwo x : deriv ψ x ∈ Icc 0 2 := by
    have h := abs_le.mp ((hderiv x).trans hsmall)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hcomp {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩
  have hunit : (1 : ℝ) ∈ Icc 0 2 := by constructor <;> norm_num
  have hunit' : |(1 : ℝ) - 1| ≤ D * τ := by simpa using mul_nonneg hD hτ
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa only [mul_one] using fixed_truth_translation_mark_root (hs₀ x hx).1
      (hs₀ (ψ x) (hψ hx)).1 (hs₀ x hx).2 hx (hψ hx) (htwo x) hunit hτ hG hD
      (hroot₀ x hx) (htails x hx).1 (hderiv x) hunit'
  · intro x hx
    simpa only [mul_one] using fixed_truth_translation_mark_root (hs₁ x hx).1
      (hs₁ (ψ x) (hψ hx)).1 (hs₁ x hx).2 (hcomp hx) (hcomp (hψ hx)) (htwo x)
      hunit hτ hG hD (hroot₁ x hx) (htails x hx).2 (hderiv x) hunit'
  · intro t ht u hu htu
    have hgap_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
        (hab : a ≤ b) : b - a ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hab, (sub_le_self b ha.1).trans hb.2⟩
    have htu' := ψ.monotone htu
    exact fixed_truth_translation_mark_root (hJ t ht u hu htu).1
      (hJ (ψ t) (hψ ht) (ψ u) (hψ hu) htu').1 (hJ t ht u hu htu).2
      (hgap_mem ht hu htu) (hgap_mem (hψ ht) (hψ hu) htu') (htwo t) (htwo u)
      hτ hG hD (hrootJ t ht u hu htu)
      (by simpa only [abs_of_nonneg (sub_nonneg.mpr htu)] using hgap t u)
      (hderiv t) (hderiv u)

#print axioms fixed_truth_translation_weight_root
#print axioms fixed_truth_translation_mark_root
#print axioms fixed_truth_translation_three_mark_roots

end GW.LEANFULLB
