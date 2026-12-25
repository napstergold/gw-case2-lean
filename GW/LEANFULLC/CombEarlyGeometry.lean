import GW.LEANFULLC.CombGeometry

/-! Lengths and test levels for a construction cell in S10.4. -/

open Set

namespace GW.LEANFULLC

theorem comb_early_cell_tests {D : CombDesign} (hD : D.allowed) (j : ℕ) (i : Fin (D.cells j)) :
    let s := D.spacing j
    let z := D.center j i
    let y := z-s/4
    y ∈ Icc (4/5 : ℝ) (69/80) ∧ z ∈ Icc (4/5 : ℝ) (69/80) := by
  intro s z y
  have ha := (comb_stage_positive hD j).1
  have hK : 0 < (D.cells j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hs : 0 < s := div_pos (div_pos ha (by norm_num)) hK
  have hsK : s*(D.cells j : ℝ) = D.length j := div_mul_cancel₀ _ hK.ne'
  have hi₀ : (0:ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi₁ : (i.val : ℝ)+1 ≤ (D.cells j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hlo := (comb_stage_locations hD j).1
  have hhi := (comb_stage_locations hD j).2.1.trans_le (comb_stage_locations hD j).2.2
  have hpos := mul_nonneg hi₀ hs.le
  have hbound := mul_le_mul_of_nonneg_right hi₁ hs.le
  constructor
  · change D.start j + ((i.val : ℝ)+1/2)*s-s/4 ∈ _
    exact ⟨by nlinarith only [hlo, hpos, hs], by nlinarith only [hsK, hhi, hbound, hs]⟩
  · change D.start j + ((i.val : ℝ)+1/2)*s ∈ _
    exact ⟨by nlinarith only [hlo, hpos, hs], by nlinarith only [hsK, hhi, hbound, hs]⟩

theorem comb_early_cell_offsets {D : CombDesign} (hD : D.allowed) (j : ℕ) (i : Fin (D.cells j)) :
    let s := D.spacing j
    let w := D.stripWidth j
    let z := D.center j i
    let y := z-s/4
    let a := z-s/2+s/8
    let b := z-2*w
    0 ≤ 2*w ∧ a = y-s/8 ∧ y+3*s/16 ≤ b ∧
    (∀ u ∈ Icc a b, |u-y| ≤ s/2) ∧
    (∀ u ∈ Icc (z-2*w) (z+2*w), |u-z| ≤ 2*w) := by
  intro s w z y a b
  have ⟨hw, hw', _⟩ := comb_strip_inside_cell hD j i
  change 0 < w at hw
  change 2*w ≤ s/16 at hw'
  have ha : a = y-s/8 := by dsimp only [a,y]; ring
  have hb : y+3*s/16 ≤ b := by dsimp only [y,b]; linarith only [hw']
  refine ⟨by positivity,ha,hb,?_ ,?_⟩
  · intro u hu
    have hl : y-s/8 ≤ u := ha ▸ hu.1
    have hu' : u ≤ z-2*w := hu.2
    apply abs_le.2
    dsimp only [y] at hl ⊢
    constructor <;> linarith only [hw,hw',hl,hu']
  · intro u hu
    exact abs_le.2 ⟨by linarith only [hu.1], by linarith only [hu.2]⟩

/-- At the construction sample size the rounded count gives the
spacing inequalities used in both outgoing and incoming bounds. -/
theorem comb_early_cell_scale {D : CombDesign} (hD : D.allowed) (j : ℕ) :
    let N := (D.n j : ℝ)*D.a j/D.cells j
    0 < N ∧ D.lambda ≤ D.spacing j*Real.sqrt N ∧
      D.spacing j*Real.sqrt N ≤ 2*D.lambda ∧
      (2*D.stripWidth j)*Real.sqrt N ≤ D.theta*D.lambda := by
  intro N
  let s := D.spacing j
  let a := D.a j
  let n := (D.n j : ℝ)
  let K := (D.cells j : ℝ)
  let lam := D.lambda
  let q := a*n^(1/3:ℝ)/(4*lam)^(2/3:ℝ)
  have hround : 4 ≤ D.cells j ∧ 3*q/4 ≤ K ∧ K ≤ q := comb_cells_rounded hD j
  have hlam : 0 < lam := by have := hD.1; dsimp [lam]; linarith
  have hn : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have ha : 0 < a := (comb_stage_positive hD j).1
  have hK : 0 < K := Nat.cast_pos.2 (by have := hround.1; omega)
  have hN : 0 < N := div_pos (mul_pos hn ha) hK
  have hs : 0 < s := div_pos (div_pos ha (by norm_num)) hK
  have hb : 0 < 4*lam := by positivity
  have hq : q^3*(4*lam)^2 = a^3*n := by
    have h1 : (n^(1/3:ℝ))^3 = n := by
      rw [← Real.rpow_mul_natCast hn.le]
      norm_num
    have h2 : ((4*lam)^(2/3:ℝ))^3 = (4*lam)^2 := by
      rw [← Real.rpow_mul_natCast hb.le]
      norm_num
    dsimp only [q]
    rw [div_pow, mul_pow, h1, h2, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  have hmain : s^2*N*(16*K^3) = a^3*n := by
    change (a/4/K)^2*(n*a/K)*(16*K^3) = _
    field_simp [hK.ne']
    ring
  have hq₀ : 0 ≤ q := hK.le.trans hround.2.2
  have hlow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK.le hround.2.2 3)
    (sq_nonneg (4*lam))
  have hup := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 3*q/4) hround.2.1 3) (sq_nonneg (4*lam))
  have hden : 0 < 16*K^3 := by positivity
  have hsq₀ : lam^2 ≤ s^2*N :=
    le_of_mul_le_mul_right (by nlinarith only [hlow,hq,hmain]) hden
  have hsq₁ : s^2*N ≤ (2*lam)^2 :=
    le_of_mul_le_mul_right (by
      nlinarith only [hup,hq,hmain,mul_nonneg (sq_nonneg lam) (pow_nonneg hK.le 3)]) hden
  have hy : 0 ≤ s*Real.sqrt N := by positivity
  have hyeq : (s*Real.sqrt N)^2 = s^2*N := by rw [mul_pow, Real.sq_sqrt hN.le]
  have hlo : lam ≤ s*Real.sqrt N := by
    rw [← sq_le_sq₀ hlam.le hy, hyeq]
    exact hsq₀
  have hhi : s*Real.sqrt N ≤ 2*lam := by
    rw [← sq_le_sq₀ hy (by positivity), hyeq]
    exact hsq₁
  refine ⟨hN,hlo,hhi,?_⟩
  have ht := mul_le_mul_of_nonneg_left hhi hD.2.2.1.le
  change (2*(D.theta*s/4))*Real.sqrt N ≤ D.theta*lam
  nlinarith only [ht]

#print axioms comb_early_cell_tests
#print axioms comb_early_cell_offsets
#print axioms comb_early_cell_scale

end GW.LEANFULLC
