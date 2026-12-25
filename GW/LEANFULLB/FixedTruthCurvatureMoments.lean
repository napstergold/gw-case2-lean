import GW.LEANFULLB.FixedTruthShortGap

/-! One-row bounds for the closed half-windows in ESM S15.5. -/

open MeasureTheory Set
open scoped ENNReal Interval

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private measurePreserving_first_gap measurePreserving_second_gap from GW.LEANFULLB.MarkedIntensity

noncomputable section

/-- Closed windows retain an observation at the left edge of the
random block. Either orientation has length `α`. -/
def fixedTruthCurvatureHalf (y α : ℝ) (right : Bool) : Set ℝ :=
  if right then Icc y (y+α) else Icc (y-α) y

private theorem measurableSet_curvatureHalf (y α : ℝ) (right : Bool) :
    MeasurableSet (fixedTruthCurvatureHalf y α right) := by
  cases right <;> exact measurableSet_Icc

private theorem volume_curvatureHalf (y α : ℝ) (right : Bool) :
    volume (fixedTruthCurvatureHalf y α right) = ENNReal.ofReal α := by
  cases right <;> simp [fixedTruthCurvatureHalf, Real.volume_Icc]

private theorem abs_sub_le_of_curvatureHalf {y α x : ℝ} {right : Bool}
    (hx : x ∈ fixedTruthCurvatureHalf y α right) : |x-y| ≤ α := by
  cases right
  · change x ∈ Icc (y-α) y at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    linarith [hx.1]
  · change x ∈ Icc y (y+α) at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]

/-- The pair region with a hit in the closed half-window and a gap
in the specified range. A pair that hits both sides is counted once. -/
def fixedTruthCurvaturePairs (y α : ℝ) (right : Bool) (G : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.2-p.1 ∈ G ∧
    (p.1 ∈ fixedTruthCurvatureHalf y α right ∨ p.2 ∈ fixedTruthCurvatureHalf y α right)}

theorem measurableSet_fixedTruthCurvaturePairs {y α : ℝ} {right : Bool}
    {G : Set ℝ} (hG : MeasurableSet G) :
    MeasurableSet (fixedTruthCurvaturePairs y α right G) :=
  ((measurable_snd.sub measurable_fst) hG).inter
    ((measurable_fst (measurableSet_curvatureHalf ..)).union
      (measurable_snd (measurableSet_curvatureHalf ..)))

/-- A gap statistic supported on the middle mark and on the chosen
half-window and gap range. -/
def fixedTruthCurvatureWeight (y α : ℝ) (right : Bool) (G : Set ℝ)
    (q : ℝ → ℝ≥0∞) : Cell → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim
    ((fixedTruthCurvaturePairs y α right G).indicator (fun p => q (p.2-p.1))) (fun _ => 0))

theorem measurable_fixedTruthCurvatureWeight {y α : ℝ} {right : Bool} {G : Set ℝ}
    (hG : MeasurableSet G) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    Measurable (fixedTruthCurvatureWeight y α right G q) :=
  measurable_const.sumElim
    (((hq.comp (measurable_snd.sub measurable_fst)).indicator
      (measurableSet_fixedTruthCurvaturePairs hG)).sumElim measurable_const)

/-- Integrate a one-dimensional envelope by using each endpoint in
turn. The observed gap already appears as a factor in the row density. -/
theorem fixed_truth_curvature_gap_budget {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y α K : ℝ} (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1-y| + (p.2-p.1)) ∧ J p ≤ K * (|p.2-y| + (p.2-p.1)))
    (right : Bool) {G : Set ℝ} (hG : MeasurableSet G) {q H : ℝ → ℝ≥0∞}
    (hq : Measurable q) (hH : Measurable H)
    (henv : ∀ d ∈ G, 0 < d → d ≤ 1 →
      ENNReal.ofReal (K*(α+d)*d) * q d ≤ H d) :
    (∫⁻ c, fixedTruthCurvatureWeight y α right G q c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      2 * (ENNReal.ofReal α * ∫⁻ d in G, H d) := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let W := fixedTruthCurvatureHalf y α right
  let S := fixedTruthCurvaturePairs y α right G
  let U : ℝ → ℝ≥0∞ := W.indicator 1
  let V : ℝ → ℝ≥0∞ := G.indicator H
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => U p.1 * V p.2
  have hW : MeasurableSet W := measurableSet_curvatureHalf ..
  have hU : Measurable U := measurable_const.indicator hW
  have hV : Measurable V := hH.indicator hG
  have hf : Measurable f := (hU.comp measurable_fst).mul (hV.comp measurable_snd)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hdens : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1)))
      (volume.restrict T) :=
    (((hμ.2.2.2.2.2.1.continuousOn.mono hsub).aemeasurable hT).mul
      (measurable_snd.sub measurable_fst).aemeasurable).ennreal_ofReal
  have hstat : Measurable (S.indicator (fun p : ℝ × ℝ => q (p.2-p.1))) :=
    (hq.comp (measurable_snd.sub measurable_fst)).indicator (measurableSet_fixedTruthCurvaturePairs hG)
  unfold fixedTruthCurvatureWeight
  rw [mixed_middle_lintegral hμ hstat, lintegral_withDensity_eq_lintegral_mul₀ hdens hstat.aemeasurable]
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, f (p.1, p.2-p.1) + f (p.2, p.2-p.1) := by
      refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
      filter_upwards [ae_restrict_mem (μ := volume) hT] with p hp
      change ENNReal.ofReal (J p * (p.2-p.1)) *
        S.indicator (fun z => q (z.2-z.1)) p ≤ _
      by_cases hS : p ∈ S
      · have hd : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
        have hd₁ : p.2-p.1 ≤ 1 := by linarith [hp.1.1, hp.2.1.2]
        have hg : p.2-p.1 ∈ G := hS.1
        have hhit : p.1 ∈ W ∨ p.2 ∈ W := hS.2
        have hb {x : ℝ} (hx : x ∈ W) (h : J p ≤ K*(|x-y|+(p.2-p.1))) :
            ENNReal.ofReal (J p*(p.2-p.1)) * q (p.2-p.1) ≤ H (p.2-p.1) := by
          have hm := h.trans (mul_le_mul_of_nonneg_left
            (add_le_add_right (abs_sub_le_of_curvatureHalf hx) _) hK)
          exact (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hm hd.le)) _).trans (henv _ hg hd hd₁)
        rw [indicator_of_mem hS]
        rcases hhit with hl | hr
        · have he : f (p.1, p.2-p.1) = H (p.2-p.1) := by simp [f, U, V, hl, hg]
          rw [he]
          exact (hb hl (hlocal p (hsub hp)).1).trans (le_add_right le_rfl)
        · have he : f (p.2, p.2-p.1) = H (p.2-p.1) := by simp [f, U, V, hr, hg]
          rw [he]
          exact (hb hr (hlocal p (hsub hp)).2).trans (le_add_left le_rfl)
      · simp [hS]
    _ = 2 * (∫⁻ p, f p) := by
      have hl : Measurable (fun p : ℝ × ℝ => f (p.1, p.2-p.1)) :=
        hf.comp measurePreserving_first_gap.measurable
      rw [lintegral_add_left hl,
        measurePreserving_first_gap.lintegral_comp hf,
        measurePreserving_second_gap.lintegral_comp hf, two_mul]
    _ = _ := by
      change _ * (∫⁻ p, U p.1 * V p.2 ∂(volume : Measure ℝ).prod volume) = _
      rw [lintegral_prod_mul hU.aemeasurable hV.aemeasurable,
        lintegral_indicator_one hW, lintegral_indicator hG, volume_curvatureHalf]

/-- The one-row chance of a gap at or below the cutoff is bounded by
the half-window length, the gap-density envelope, and the cutoff area. -/
theorem fixed_truth_curvature_short_gap {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y α γ K : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1-y| + (p.2-p.1)) ∧ J p ≤ K * (|p.2-y| + (p.2-p.1)))
    (right : Bool) :
    (∫⁻ c, fixedTruthCurvatureWeight y α right (Icc 0 γ) 1 c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      ENNReal.ofReal (2*K*α*(α+γ)*γ^2) := by
  let C := K*(α+γ)*γ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine (fixed_truth_curvature_gap_budget hμ hK hlocal right measurableSet_Icc
    (q := 1) (H := fun _ => ENNReal.ofReal C) measurable_const measurable_const ?_).trans ?_
  · intro d hd hd₀ _
    change ENNReal.ofReal (K*(α+d)*d) * 1 ≤ ENNReal.ofReal C
    rw [mul_one]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left hd.2 α) hK)
        hd.2 hd₀.le (by positivity))
  · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; ring_nf; rfl)

private theorem ofReal_integral_on_Icc {γ : ℝ} {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc γ 1)) (hm : Measurable g)
    (hn : ∀ d ∈ Icc γ 1, 0 ≤ g d) :
    (∫⁻ d in Icc γ 1, ENNReal.ofReal (g d)) =
      ENNReal.ofReal (∫ d in Icc γ 1, g d) := by
  have hae : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc γ 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
    exact hn d hd
  rw [integral_eq_lintegral_of_nonneg_ae hae hm.aestronglyMeasurable, ENNReal.ofReal_toReal]
  exact ((hasFiniteIntegral_iff_ofReal hae).mp hc.integrableOn_Icc.hasFiniteIntegral).ne

/-- The mean of the inverse-square gap statistic on the marked row
law. The factor `α` in the density times the inverse gap produces
the only logarithm. -/
theorem fixed_truth_curvature_second_moment {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y α γ K : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1-y| + (p.2-p.1)) ∧ J p ≤ K * (|p.2-y| + (p.2-p.1)))
    (right : Bool) :
    (∫⁻ c, fixedTruthCurvatureWeight y α right (Icc γ 1)
      (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      ENNReal.ofReal (2*K*α*(1 + α*Real.log (1/γ))) := by
  let g : ℝ → ℝ := fun d => K*(α*d⁻¹+1)
  have hm : Measurable g := (((measurable_const.mul measurable_id.inv).add_const _).const_mul _)
  have hinv : ContinuousOn (fun d : ℝ => d⁻¹) (Icc γ 1) :=
    continuousOn_id.inv₀ fun d hd => (hγ.trans_le hd.1).ne'
  have hc : ContinuousOn g (Icc γ 1) :=
    continuousOn_const.mul ((continuousOn_const.mul hinv).add continuousOn_const)
  refine (fixed_truth_curvature_gap_budget hμ hK hlocal right measurableSet_Icc
    ((measurable_id.inv.pow_const 2).ennreal_ofReal) hm.ennreal_ofReal ?_).trans ?_
  · intro d _ hd _
    rw [← ENNReal.ofReal_mul (show 0 ≤ K*(α+d)*d by positivity)]
    apply le_of_eq
    congr 1
    dsimp [g]
    field_simp [hd.ne']
    ring
  · have hi : (∫ d in Icc γ 1, g d) = K*(α*Real.log (1/γ)+(1-γ)) := by
      have hu : ContinuousOn (fun d : ℝ => d⁻¹) [[γ, (1 : ℝ)]] := by
        rwa [uIcc_of_le hγ₁]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hγ₁]
      simp only [g]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hu.intervalIntegrable.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hγ zero_lt_one]
      simp
    rw [ofReal_integral_on_Icc hc hm (fun d hd => by
      have hd₀ : 0 < d := hγ.trans_le hd.1
      dsimp [g]
      positivity), hi, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2*K*α)*(α*Real.log (1/γ)+(1-γ)) := by ring
      _ ≤ (2*K*α)*(1+α*Real.log (1/γ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem inverse_gap_power_integrals {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) :
    (∫ d in γ..(1 : ℝ), d⁻¹ ^ 2) = γ⁻¹-1 ∧
    (∫ d in γ..(1 : ℝ), d⁻¹ ^ 3) = (γ⁻¹ ^ 2-1)/2 := by
  have hz : (0 : ℝ) ∉ [[γ, 1]] := by
    rw [uIcc_of_le hγ₁]
    exact fun h => (not_le.mpr hγ) h.1
  constructor
  · have he := integral_zpow (a := γ) (b := (1 : ℝ)) (n := (-2 : ℤ))
      (Or.inr ⟨by norm_num, hz⟩)
    have he' : (∫ d in γ..(1 : ℝ), d⁻¹ ^ 2) = (1-γ⁻¹)/(-1) := by
      simpa [zpow_neg, inv_pow, show (-2 : ℝ)+1 = -1 by norm_num] using he
    rw [he']
    ring
  · have he := integral_zpow (a := γ) (b := (1 : ℝ)) (n := (-3 : ℤ))
      (Or.inr ⟨by norm_num, hz⟩)
    have he' : (∫ d in γ..(1 : ℝ), d⁻¹ ^ 3) = (1-γ⁻¹ ^ 2)/(-2) := by
      simpa [zpow_neg, inv_pow, show (-3 : ℝ)+1 = -2 by norm_num] using he
    rw [he']
    ring

/-- The fourth inverse-gap moment bounds the variance of the
truncated inverse-square sum. -/
theorem fixed_truth_curvature_fourth_moment {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y α γ K : ℝ}
    (hα : 0 ≤ α) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1-y| + (p.2-p.1)) ∧ J p ≤ K * (|p.2-y| + (p.2-p.1)))
    (right : Bool) :
    (∫⁻ c, fixedTruthCurvatureWeight y α right (Icc γ 1)
      (fun d => ENNReal.ofReal (d⁻¹ ^ 4)) c
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      ENNReal.ofReal (2*K*α*(α*γ⁻¹ ^ 2 + γ⁻¹)) := by
  let g : ℝ → ℝ := fun d => K*(α*d⁻¹ ^ 3+d⁻¹ ^ 2)
  have hm : Measurable g := (((measurable_id.inv.pow_const 3).const_mul _).add
    (measurable_id.inv.pow_const 2)).const_mul _
  have hinv : ContinuousOn (fun d : ℝ => d⁻¹) (Icc γ 1) :=
    continuousOn_id.inv₀ fun d hd => (hγ.trans_le hd.1).ne'
  have hc : ContinuousOn g (Icc γ 1) :=
    continuousOn_const.mul ((continuousOn_const.mul (hinv.pow 3)).add (hinv.pow 2))
  refine (fixed_truth_curvature_gap_budget hμ hK hlocal right measurableSet_Icc
    ((measurable_id.inv.pow_const 4).ennreal_ofReal) hm.ennreal_ofReal ?_).trans ?_
  · intro d _ hd _
    rw [← ENNReal.ofReal_mul (show 0 ≤ K*(α+d)*d by positivity)]
    apply le_of_eq
    congr 1
    dsimp [g]
    field_simp [hd.ne']
    ring
  · obtain ⟨h₂, h₃⟩ := inverse_gap_power_integrals hγ hγ₁
    have hi : (∫ d in Icc γ 1, g d) = K*(α*((γ⁻¹ ^ 2-1)/2)+(γ⁻¹-1)) := by
      have hu : ContinuousOn (fun d : ℝ => d⁻¹) [[γ, (1 : ℝ)]] := by
        rwa [uIcc_of_le hγ₁]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hγ₁]
      simp only [g]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((hu.pow 3).intervalIntegrable.const_mul _) (hu.pow 2).intervalIntegrable,
        intervalIntegral.integral_const_mul, h₂, h₃]
    rw [ofReal_integral_on_Icc hc hm (fun d hd => by
      have hd₀ : 0 < d := hγ.trans_le hd.1
      dsimp [g]
      positivity), hi, ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (2*K*α)*(α*((γ⁻¹ ^ 2-1)/2)+(γ⁻¹-1)) := by ring
      _ ≤ (2*K*α)*(α*γ⁻¹ ^ 2+γ⁻¹) := by
        gcongr
        · nlinarith only [sq_nonneg γ⁻¹]
        · linarith

/-- The short-gap integral with unit weight is the probability of
a middle row in the specified pair region. -/
theorem fixed_truth_curvature_short_event (P : Measure Cell) (y α γ : ℝ) (right : Bool) :
    (∫⁻ c, fixedTruthCurvatureWeight y α right (Icc 0 γ) 1 c ∂P) =
      P ((fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) ''
        fixedTruthCurvaturePairs y α right (Icc 0 γ)) := by
  classical
  let S := fixedTruthCurvaturePairs y α right (Icc 0 γ)
  let A := (fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) '' S
  have hA' : A = Sum.inr '' (Sum.inl '' S) := (image_image ..).symm
  have hA : MeasurableSet A := by
    rw [hA']
    exact measurableSet_inr_image.mpr
      (measurableSet_inl_image.mpr (measurableSet_fixedTruthCurvaturePairs measurableSet_Icc))
  have he : fixedTruthCurvatureWeight y α right (Icc 0 γ) 1 = A.indicator 1 := by
    funext c
    rcases c with x | p | x
    · simp [fixedTruthCurvatureWeight, hA']
    · have hp : Sum.inr (Sum.inl p) ∈ A ↔ p ∈ S := by
        simp [A, Function.Injective.mem_set_image, Sum.inl_injective, Sum.inr_injective]
      by_cases h : p ∈ S <;> simp [fixedTruthCurvatureWeight, S, hp, h]
    · simp [fixedTruthCurvatureWeight, hA']
  rw [he, lintegral_indicator_one hA]

/-- Squaring the truncated inverse square keeps the same row and
gap support, giving the inverse fourth power on that support. -/
theorem fixed_truth_curvature_weight_sq (y α γ : ℝ) (right : Bool) (c : Cell) :
    (fixedTruthCurvatureWeight y α right (Icc γ 1)
      (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c)^2 =
    fixedTruthCurvatureWeight y α right (Icc γ 1)
      (fun d => ENNReal.ofReal (d⁻¹ ^ 4)) c := by
  classical
  rcases c with x | p | x
  · simp [fixedTruthCurvatureWeight]
  · by_cases h : p ∈ fixedTruthCurvaturePairs y α right (Icc γ 1)
    · simp only [fixedTruthCurvatureWeight, Sum.elim_inr, Sum.elim_inl, indicator_of_mem h]
      rw [← ENNReal.ofReal_pow (sq_nonneg _)]
      congr 1
      ring
    · simp [fixedTruthCurvatureWeight, h]
  · simp [fixedTruthCurvatureWeight]

/-- The zero diagonal gives one constant for all three estimates
in both orientations and at every admissible window and cutoff. -/
theorem fixed_truth_curvature_model_moments {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Icc 0 1)
    (hzero : J (y,y) = 0) :
    let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (right : Bool) {α γ : ℝ}, 0 ≤ α → 0 < γ → γ ≤ 1 →
      P ((fun p : ℝ × ℝ => (Sum.inr (Sum.inl p) : Cell)) ''
        fixedTruthCurvaturePairs y α right (Icc 0 γ)) ≤
          ENNReal.ofReal (2*K*α*(α+γ)*γ^2) ∧
      (∫⁻ c, fixedTruthCurvatureWeight y α right (Icc γ 1)
        (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c ∂P) ≤
          ENNReal.ofReal (2*K*α*(1+α*Real.log (1/γ))) ∧
      (∫⁻ c, (fixedTruthCurvatureWeight y α right (Icc γ 1)
        (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) c)^2 ∂P) ≤
          ENNReal.ofReal (2*K*α*(α*γ⁻¹ ^ 2+γ⁻¹)) := by
  dsimp only
  obtain ⟨K, hK, hlocal⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 hy hzero
  refine ⟨K, hK, fun right _ _ hα hγ hγ₁ => ⟨?_, ?_, ?_⟩⟩
  · rw [← fixed_truth_curvature_short_event]
    exact fixed_truth_curvature_short_gap hμ hα hγ.le hK hlocal right
  · exact fixed_truth_curvature_second_moment hμ hα hγ hγ₁ hK hlocal right
  · simp_rw [fixed_truth_curvature_weight_sq]
    exact fixed_truth_curvature_fourth_moment hμ hα hγ hγ₁ hK hlocal right

end
end GW.LEANFULLB
