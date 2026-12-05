import GW.LEANM1.Masked

/-! Bounded endpoints and a joint entropy budget for the score and both cuts. -/

open MeasureTheory Set
open scoped ENNReal Classical

namespace GW.LEANBRK

open GW.LEANPRE (bernsteinSq entropyMajorant)

noncomputable section

def jointEntropy (R W δ : ℝ) : ℝ := (360*W+16) * max 1 (R/δ)

theorem jointEntropy_dyadic {R W : ℝ} (hR : 0 < R) (hW : 1/2 ≤ W) (j : ℕ) :
    0 ≤ jointEntropy R W (R*(1/2)^j) ∧
      jointEntropy R W (R*(1/2)^j) ≤ (360*W+16)*3^j := by
  have hp : (0 : ℝ) < (1/2)^j := by positivity
  have he : R/(R*(1/2)^j) = (2 : ℝ)^j := by
    rw [div_mul_eq_div_div, div_self hR.ne', one_div, ← inv_pow]
    norm_num
  rw [jointEntropy, he, max_eq_right (one_le_pow₀ (by norm_num))]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by linarith)⟩

private theorem cut_count_le {M δ T : ℝ} {N : ℕ}
    (hT : 1 ≤ T)
    (hMT : M/δ^2 ≤ T^2) (hN : (N : ℝ)+1 ≤ 8*M/δ^2+3) :
    ((N : ℝ)+1)*((N : ℝ)+1) ≤ Real.exp (16*T) := by
  have hMδ : 8*M/δ^2 = 8*(M/δ^2) := by ring
  have hNt : (N : ℝ)+1 ≤ (4*T)^2 := by
    rw [hMδ] at hN
    nlinarith [sq_nonneg (T-1)]
  have ht : 0 ≤ 4*T := by linarith
  have hte : 4*T ≤ Real.exp (4*T) := by linarith [Real.add_one_le_exp (4*T)]
  have hpow := pow_le_pow_left₀ ht hte 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  have hnn : 0 ≤ (N : ℝ)+1 := by positivity
  calc
    _ ≤ (4*T)^2 * (4*T)^2 := mul_le_mul hNt hNt hnn (by positivity)
    _ = (4*T)^4 := by ring
    _ ≤ _ := by simpa only [show 4 * (4*T) = 16*T by ring] using hpow

/-- Pair finite profile brackets with both half-open cut brackets. The two
marginal dominations are of the eligible rows, with mass bound `R²`. -/
theorem masked_decoded_brackets {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    {E : Set X} (hE : MeasurableSet E)
    {τ σ : X → ℝ} (hτ : Measurable τ) (hσ : Measurable σ)
    {a ℓ R W : ℝ} (hℓ : 0 < ℓ) (hR : 0 < R) (hW : 1/2 ≤ W)
    (hτdom : (P.restrict E).map τ ≤ ENNReal.ofReal (R^2/ℓ) • volume)
    (hσdom : (P.restrict E).map σ ≤
      ENNReal.ofReal (R^2) • (volume.restrict (Icc (0 : ℝ) 1)))
    (D : X → ℝ → ℝ) (hD : Measurable (fun p : X × ℝ => D p.1 p.2))
    (hLip : ∀ x ∈ E, ∀ l u, l ≤ u → 0 ≤ D x u - D x l ∧ D x u - D x l ≤ W*(u-l))
    (hBound : ∀ x q, |D x q| ≤ 1/2)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i))
    (hf01 : ∀ i q, f i q ∈ Icc (0 : ℝ) 1)
    (s t : ι → ℝ) (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a+ℓ) :
    entropyMajorant P (fun i => (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator
      (fun x => D x (f i (σ x)))) (jointEntropy R W) := by
  intro δ hδ
  let K := 4*W*R
  let e := min 1 (δ/K)
  let T := max 1 (R/δ)
  have hW0 : 0 < W := by linarith
  have hK : 0 < K := by positivity
  have he : 0 < e := lt_min one_pos (div_pos hδ hK)
  have hT : 1 ≤ T := le_max_left _ _
  have hRT : R/δ ≤ T := le_max_right _ _
  have hKe : K*e ≤ δ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right 1 (δ/K)) hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at h
  have hinv : 1/e ≤ 4*W*T := by
    by_cases h : δ/K ≤ 1
    · change 1 / min 1 (δ/K) ≤ _
      rw [min_eq_right h, one_div_div, show K/δ = 4*W*(R/δ) by dsimp [K]; ring]
      exact mul_le_mul_of_nonneg_left hRT (by positivity)
    · change 1 / min 1 (δ/K) ≤ _
      rw [min_eq_left (le_of_not_ge h), div_one]
      nlinarith [mul_le_mul_of_nonneg_left hT hW0.le]
  obtain ⟨m, hm, l, u, hb, hcover⟩ := GW.LEANJ4A.monotone_brackets he (min_le_left _ _)
  let L j := E.indicator (fun x => D x (l j (σ x)))
  let U j := E.indicator (fun x => D x (u j (σ x)))
  let g i := E.indicator (fun x => D x (f i (σ x)))
  have hprofiles : ∀ j, Measurable (L j) ∧ Measurable (U j) ∧
      (∀ x, -(1/2 : ℝ) ≤ L j x ∧ U j x ≤ 1/2) ∧
      bernsteinSq P (U j-L j) ≤ ENNReal.ofReal (δ^2/2) := by
    intro j
    obtain ⟨hl, hu, hlu, _, hwidth⟩ := hb j
    refine ⟨(hD.comp (measurable_id.prodMk (hl.measurable.comp hσ))).indicator hE,
      (hD.comp (measurable_id.prodMk (hu.comp hσ))).indicator hE, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ E
      · simpa only [L, U, indicator_of_mem hx] using
          And.intro (abs_le.mp (hBound x (l j (σ x)))).1 (abs_le.mp (hBound x (u j (σ x)))).2
      · simp [L, U, hx]
    let q (v : ℝ) := ENNReal.ofReal ((u j v-l j v)^2)
    have hq : Measurable q := ((hu.sub hl.measurable).pow_const 2).ennreal_ofReal
    have hp (x : X) : ENNReal.ofReal (Real.exp |(U j-L j) x| - 1 - |(U j-L j) x|) ≤
        E.indicator (fun x => ENNReal.ofReal (W^2) * q (σ x)) x := by
      by_cases hx : x ∈ E
      · simp only [L, U, Pi.sub_apply, indicator_of_mem hx]
        have hh := hLip x hx _ _ (hlu (σ x))
        rw [abs_of_nonneg hh.1, ← ENNReal.ofReal_mul (sq_nonneg W), ← mul_pow]
        apply ENNReal.ofReal_le_ofReal
        have hsmall : |D x (u j (σ x)) - D x (l j (σ x))| ≤ 1 := by
          rw [abs_of_nonneg hh.1]
          linarith [(abs_le.mp (hBound x (u j (σ x)))).2,
            (abs_le.mp (hBound x (l j (σ x)))).1]
        exact ((le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hsmall)).trans
          (pow_le_pow_left₀ hh.1 hh.2 2)
      · simp [L, U, hx]
    unfold bernsteinSq
    refine (mul_le_mul_left' (lintegral_mono hp) _).trans ?_
    rw [lintegral_indicator hE, lintegral_const_mul _ (show Measurable (fun x => q (σ x)) from hq.comp hσ),
      ← lintegral_map hq hσ]
    have hmeasure : (∫⁻ v, q v ∂(P.restrict E).map σ) ≤
        ENNReal.ofReal (R^2) * ENNReal.ofReal (e^2) := by
      refine (lintegral_mono' hσdom le_rfl).trans ?_
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_left' hwidth _
    refine (mul_le_mul_left' (mul_le_mul_left' hmeasure _) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg R), ← ENNReal.ofReal_mul (sq_nonneg W),
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hsq := pow_le_pow_left₀ (mul_nonneg hK.le he.le) hKe 2
    calc
      _ = (K*e)^2/8 := by dsimp [K]; ring
      _ ≤ δ^2/2 := by nlinarith [sq_nonneg δ]
  have hcov : ∀ i, ∃ j, L j ≤ g i ∧ g i ≤ U j := by
    intro i
    obtain ⟨j, hl, hu⟩ := hcover (f i) (hf i) (hf01 i)
    refine ⟨j, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ E
      · simpa [L, g, hx] using sub_nonneg.mp (hLip x hx _ _ (hl (σ x))).1
      · simp [L, g, hx]
    · by_cases hx : x ∈ E
      · simpa [g, U, hx] using sub_nonneg.mp (hLip x hx _ _ (hu (σ x))).1
      · simp [g, U, hx]
  obtain ⟨N, Δ, hΔ, hNΔ, hcost, hNcount⟩ :=
    GW.LEANM1.moving_cut_mesh (L := ℓ) (C := R^2/ℓ) hℓ (by positivity) hδ
  have hcuts' : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a+N*Δ := by
    intro i; rw [hNΔ]; exact hcuts i
  obtain ⟨lo, hi, hbr, hcov'⟩ := GW.LEANM1.moving_slab_cover P hE hτ hτdom hΔ
    hcuts' L U hprofiles hcov
  refine ⟨m*((N+1)*(N+1)), ?_, lo, hi, ?_, ?_⟩
  · have hcount : (N : ℝ)+1 ≤ 8*R^2/δ^2+3 := by
      have heq : 8*(R^2/ℓ)*ℓ/δ^2 = 8*R^2/δ^2 := by field_simp
      rwa [heq] at hNcount
    have hgrid := cut_count_le hT
      (show R^2/δ^2 ≤ T^2 by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hRT 2)
      hcount
    have hm' : (m : ℝ) ≤ Real.exp (360*W*T) := hm.trans (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 90)
      linarith only [h, show 90/e = 90*(1/e) by ring]))
    change ((m*((N+1)*(N+1)) : ℕ) : ℝ) ≤ Real.exp ((360*W+16)*T)
    rw [show (360*W+16)*T = 360*W*T + 16*T by ring, Real.exp_add]
    push_cast
    exact mul_le_mul hm' hgrid (by positivity) (Real.exp_pos _).le
  · intro j
    refine ⟨(hbr j).1, (hbr j).2.1, (hbr j).2.2.trans ?_⟩
    have h₀ : 0 ≤ R^2/ℓ * Δ := by positivity
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R^2/ℓ), ← ENNReal.ofReal_add h₀ h₀,
      ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hcost])
  · intro i
    have heq : (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (g i) =
        (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun x => D x (f i (σ x))) := by
      ext x
      by_cases hx : x ∈ E ∩ τ ⁻¹' Ioc (s i) (t i)
      · simp [g, hx, hx.1]
      · simp [hx]
    obtain ⟨j, hlow, hhigh⟩ := hcov' i
    refine ⟨j, ?_, ?_⟩
    · change lo j ≤ (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun x => D x (f i (σ x)))
      simpa only [← heq] using hlow
    · change (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun x => D x (f i (σ x))) ≤ hi j
      simpa only [← heq] using hhigh

/-- A finite entropy cover that also records the uniform endpoint bound. -/
def boundedEntropyMajorant {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    (g : ι → X → ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ δ > 0, ∃ m : ℕ, (m : ℝ) ≤ Real.exp (H δ) ∧ ∃ lo hi : Fin m → X → ℝ,
    (∀ j, Measurable (lo j) ∧ Measurable (hi j) ∧
      bernsteinSq P (hi j - lo j) ≤ ENNReal.ofReal (δ^2) ∧
      ∀ x, |lo j x| ≤ 1/2 ∧ |hi j x| ≤ 1/2) ∧
    ∀ i, ∃ j, lo j ≤ g i ∧ g i ≤ hi j

theorem boundedEntropyMajorant.toEntropy {X ι : Type*} [MeasurableSpace X]
    {P : Measure X} {g : ι → X → ℝ} {H : ℝ → ℝ}
    (h : boundedEntropyMajorant P g H) : entropyMajorant P g H := by
  intro δ hδ
  obtain ⟨m, hm, l, u, hbr, hc⟩ := h δ hδ
  exact ⟨m, hm, l, u, fun j => ⟨(hbr j).1, (hbr j).2.1, (hbr j).2.2.1⟩, hc⟩

/-- Clipping a cover of bounded scores preserves coverage and Bernstein width. -/
theorem bounded_brackets {X ι : Type*} [MeasurableSpace X]
    {P : Measure X} {g : ι → X → ℝ} {H : ℝ → ℝ}
    (h : entropyMajorant P g H) (hg : ∀ i x, |g i x| ≤ 1/2) :
    boundedEntropyMajorant P g H := by
  let clip (q : ℝ) := min (1/2) (max (-(1/2)) q)
  have hmclip : Measurable clip := measurable_const.min (measurable_const.max measurable_id)
  have hmono : Monotone clip := fun _ _ hab => min_le_min le_rfl (max_le_max le_rfl hab)
  have hclip (a b : ℝ) (hab : a ≤ b) : clip b - clip a ≤ b-a := by
    simpa [clip] using (GW.LEANL1.clipped_affine_score 1 0 a b zero_le_one hab).2.2.2
  have habs (a b : ℝ) : |clip b - clip a| ≤ |b-a| := by
    rcases le_total a b with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hclip a b hle
    · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hle)), abs_of_nonpos (sub_nonpos.mpr hle),
        neg_sub, neg_sub]
      exact hclip b a hle
  have hφ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
    have he : 1 ≤ Real.exp a := Real.one_le_exp ha
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, show a+(b-a) = b by ring] at hmul
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr he)]
  have hbound (q : ℝ) : |clip q| ≤ 1/2 :=
    abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have hfix {q : ℝ} (hq : |q| ≤ 1/2) : clip q = q := by
    dsimp [clip]
    rw [max_eq_right (abs_le.mp hq).1, min_eq_right (abs_le.mp hq).2]
  intro δ hδ
  obtain ⟨m, hm, lo, hi, hbr, hcov⟩ := h δ hδ
  refine ⟨m, hm, fun j => clip ∘ lo j, fun j => clip ∘ hi j, ?_, ?_⟩
  · intro j
    obtain ⟨hl, hu, hw⟩ := hbr j
    refine ⟨hmclip.comp hl, hmclip.comp hu, le_trans ?_ hw, fun x => ⟨hbound _, hbound _⟩⟩
    unfold bernsteinSq
    exact mul_le_mul_left' (lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (hφ (abs_nonneg _) (habs (lo j x) (hi j x)))) _
  · intro i
    obtain ⟨j, hl, hu⟩ := hcov i
    refine ⟨j, fun x => ?_, fun x => ?_⟩
    · simpa only [Function.comp_apply, hfix (hg i x)] using hmono (hl x)
    · simpa only [Function.comp_apply, hfix (hg i x)] using hmono (hu x)

#print axioms boundedEntropyMajorant.toEntropy
#print axioms bounded_brackets
#print axioms jointEntropy_dyadic
#print axioms masked_decoded_brackets

end
end GW.LEANBRK
