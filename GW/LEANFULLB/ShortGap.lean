import GW.LEANFULLB.MixedBand
import GW.BT3L_GAUSS.BoundedScore

/-! The number of discarded short middle marks on the grid of S8. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private measurePreserving_first_gap measurePreserving_second_gap from GW.LEANFULLB.MarkedIntensity
open private mixed_density_caps from GW.LEANFULLB.MixedBand

noncomputable section

def shortGapWeight (a h b : ℝ) : Cell → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim ((retainedWindow a h 0 b).indicator (fun _ => 1)) (fun _ => 0))

theorem measurable_shortGapWeight (a h b : ℝ) : Measurable (shortGapWeight a h b) :=
  measurable_const.sumElim
    ((measurable_const.indicator (measurableSet_retainedWindow _ _ _ _)).sumElim measurable_const)

theorem shortGapWeight_bounds (a h b : ℝ) (x : Cell) : shortGapWeight a h b x ∈ Icc 0 1 := by
  classical
  rcases x with t | p | t
  · exact ⟨le_rfl, zero_le_one⟩
  · by_cases hp : p ∈ retainedWindow a h 0 b
    · simp [shortGapWeight, hp]
    · simp [shortGapWeight, hp]
  · exact ⟨le_rfl, zero_le_one⟩

/-- Under the marked law the gap contributes one factor of `b`, and
the length of the short-gap interval contributes the other. -/
theorem mixed_short_gap_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {a h b C : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C) :
    (∫ x, shortGapWeight a h b x ∂(cellBase μ).withDensity
      (fun x => ENNReal.ofReal (cellMass id x))) ≤ 8*C*h*b^2 := by
  classical
  let T := orderedTriangle (0 : ℝ) 1
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let w := shortGapWeight a h b
  let S := retainedWindow a h 0 b
  let I := Ioc (a-2*h) (a+2*h)
  let R := I ×ˢ Icc (0 : ℝ) b
  let f : ℝ × ℝ → ℝ≥0∞ := R.indicator (fun _ => ENNReal.ofReal (C*b))
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Icc
  have hf : Measurable f := measurable_const.indicator hR
  have hm := measurable_shortGapWeight a h b
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hsub : T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hdens : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (J p * (p.2-p.1))) (volume.restrict T) :=
    (((hμ.2.2.2.2.2.1.continuousOn.mono hsub).mul
      (continuous_snd.sub continuous_fst).continuousOn).aemeasurable hT).ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_retainedWindow _ _ _ _
  have hweight : (fun x => ENNReal.ofReal (w x)) =
      Sum.elim (fun _ => 0) (Sum.elim (S.indicator (fun _ => 1)) (fun _ => 0)) := by
    funext x
    rcases x with t | p | t
    · simp [w, shortGapWeight]
    · by_cases hp : p ∈ S <;> simp [w, shortGapWeight, S] at hp ⊢ <;> simp [hp]
    · simp [w, shortGapWeight]
  change (∫ x, w x ∂P) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (shortGapWeight_bounds a h b x).1)
    hm.aestronglyMeasurable, hweight, mixed_middle_lintegral hμ (measurable_const.indicator hS)]
  rw [← ENNReal.toReal_ofReal (show 0 ≤ 8*C*h*b^2 by positivity)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdens (measurable_const.indicator hS).aemeasurable]
  calc
    _ ≤ ∫⁻ p, f (p.1,p.2-p.1) + f (p.2,p.2-p.1) ∂volume.restrict T := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hT (μ := volume)] with p hp
      change ENNReal.ofReal (J p*(p.2-p.1)) * S.indicator (fun _ => 1) p ≤ _
      by_cases hs : p ∈ S
      · rw [indicator_of_mem hs, mul_one]
        have hg : 0 ≤ p.2-p.1 := hs.1.1
        have hu : p.2-p.1 ≤ b := hs.1.2
        have hcost := ENNReal.ofReal_le_ofReal (mul_le_mul (hcap p hp) hu hg hC)
        rcases hs.2 with hl | hr
        · rw [show f (p.1,p.2-p.1) = ENNReal.ofReal (C*b) from indicator_of_mem (show (p.1,p.2-p.1) ∈ R from ⟨hl, hs.1⟩) _]
          exact hcost.trans le_self_add
        · rw [show f (p.2,p.2-p.1) = ENNReal.ofReal (C*b) from indicator_of_mem (show (p.2,p.2-p.1) ∈ R from ⟨hr, hs.1⟩) _]
          exact hcost.trans le_add_self
      · rw [indicator_of_not_mem hs, mul_zero]
        exact zero_le _
    _ ≤ ∫⁻ p, f (p.1,p.2-p.1) + f (p.2,p.2-p.1) ∂volume :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = 2 * (∫⁻ p, f p ∂volume) := by
      have hl : Measurable (fun p : ℝ × ℝ => f (p.1,p.2-p.1)) :=
        hf.comp measurePreserving_first_gap.measurable
      rw [lintegral_add_left hl,
        measurePreserving_first_gap.lintegral_comp hf,
        measurePreserving_second_gap.lintegral_comp hf, two_mul]
    _ = _ := by
      rw [show f = R.indicator (fun _ => ENNReal.ofReal (C*b)) from rfl,
        lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ]
      change 2 * (ENNReal.ofReal (C*b) * ((volume : Measure ℝ).prod volume) R) = _
      rw [show R = I ×ˢ Icc (0 : ℝ) b from rfl, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
        sub_zero,
        ← ENNReal.ofReal_mul (show 0 ≤ (a+2*h)-(a-2*h) by linarith),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C*b), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- Exponential Markov bound for iid scores between zero and one.
The parameter may depend on the cutoff and on the sample size. -/
theorem fixed_bounded_weight_tail {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] {n : ℕ} {f : α → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1)
    {s B : ℝ} (hs : 0 ≤ s) (hB : (∫ x, f x ∂P) ≤ B) (t : ℝ) :
    (Measure.pi fun _ : Fin n => P) {x | t ≤ ∑ i, f (x i)} ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)*(Real.exp s-1)*B - s*t)) := by
  let D := Measure.pi fun _ : Fin n => P
  let K := (n : ℝ)*(Real.exp s-1)*B
  let g : (Fin n → α) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (s * (∑ i, f (x i)) - K))
  have hg : Measurable g :=
    ((((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).const_mul s).sub_const K).exp).ennreal_ofReal
  have hbound := GW.BT3L_GAUSS.bounded_score_exp P (n := n) hf hf₀ hf₁ hs hB
  have ht : 0 < Real.exp (s*t-K) := Real.exp_pos _
  calc
    _ ≤ D {x | ENNReal.ofReal (Real.exp (s*t-K)) ≤ g x} := by
      apply measure_mono
      intro x hx
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (sub_le_sub_right (mul_le_mul_of_nonneg_left hx hs) K))
    _ ≤ (∫⁻ x, g x ∂D) / ENNReal.ofReal (Real.exp (s*t-K)) :=
      meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    _ ≤ 1 / ENNReal.ofReal (Real.exp (s*t-K)) := ENNReal.div_le_div_right hbound _
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos ht, one_div, ← Real.exp_neg]
      congr 2
      ring

/-- Every fixed positive fraction of the score scale dominates all
short-gap counts on the grid with probability tending to one. -/
theorem mixed_short_gap_grid {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u ε δ : ℝ} (hlu : l < u)
    (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      mixedSamples μ n (⋃ j : Fin (windowCount l u n), {row |
        δ * ((n : ℝ)*h^3*L) ≤ ∑ i : Fin n, shortGapWeight (windowCenter l n j) h b (row i)}))
      atTop (𝓝 0) := by
  let P := (cellBase μ).withDensity (fun x => ENNReal.ofReal (cellMass id x))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  obtain ⟨C, hC, _, _, hcap⟩ := mixed_density_caps hμ
  let s : ℝ := 2/(δ*ε^3)
  have hs : 0 < s := by dsimp only [s]; positivity
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (11/12 : ℝ))).comp hNat).const_mul ((u-l)/3)
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le _) ?_
  let M := (Real.exp s-1)*(8*C*ε^3)
  have hsqrt := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
    (Real.tendsto_log_atTop.comp hNat)
  filter_upwards [hNat.eventually_gt_atTop 1, hsqrt.eventually_ge_atTop M] with n hn hlarge
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let H := (n : ℝ)*h^3*L
  let t := δ*H
  let B := 8*C*h*b^2
  let W := fun j : Fin (windowCount l u n) => {row : Rows Cell n |
    t ≤ ∑ i : Fin n, shortGapWeight (windowCenter l n j) h b (row i)}
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL : 0 < L := Real.log_pos hn
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hεH : (n : ℝ)*h^3 = ε^3 := window_cube_normalization (Nat.cast_pos.mp hn₀)
  have hpower : (L ^ (1/4 : ℝ))*(L ^ (1/4 : ℝ)) = L ^ (1/2 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  have hmean : (n : ℝ)*B = (8*C*ε^3)*L ^ (1/2 : ℝ) := by
    calc
      _ = (8*C)*((n : ℝ)*h^3)*((L ^ (1/4 : ℝ))*(L ^ (1/4 : ℝ))) := by
        dsimp only [B, b]
        ring
      _ = _ := by rw [hεH, hpower]
  have hmarkov : (n : ℝ)*(Real.exp s-1)*B ≤ L := by
    have hlarge' : M ≤ L ^ (1/2 : ℝ) := hlarge
    have h := mul_le_mul_of_nonneg_right hlarge' (Real.rpow_nonneg hL.le (1/2 : ℝ))
    rw [← Real.rpow_add hL, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one] at h
    rw [mul_comm (n : ℝ), mul_assoc, hmean, ← mul_assoc]
    exact h
  have hst : s*t = 2*L := by
    change (2/(δ*ε^3)) * (δ*(((n : ℝ)*h^3)*L)) = _
    rw [hεH]
    field_simp
    ring
  have hp (j : Fin (windowCount l u n)) : mixedSamples μ n (W j) ≤ ENNReal.ofReal ((n : ℝ)⁻¹) := by
    let a := windowCenter l n j
    refine (fixed_bounded_weight_tail P (measurable_shortGapWeight a h b)
      (fun x => (shortGapWeight_bounds a h b x).1) (fun x => (shortGapWeight_bounds a h b x).2)
      hs.le (mixed_short_gap_mean hμ hh.le hb hC hcap) t).trans ?_
    apply ENNReal.ofReal_le_ofReal
    change Real.exp ((n : ℝ)*(Real.exp s-1)*B-s*t) ≤ (n : ℝ)⁻¹
    have hInv : (n : ℝ)⁻¹ = Real.exp (-L) := by
      rw [Real.exp_neg, show Real.exp L = n from Real.exp_log hn₀]
    rw [hInv, hst]
    exact Real.exp_le_exp.mpr (by linarith only [hmarkov])
  have hm : (windowCount l u n : ℝ) ≤ ((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ) :=
    Nat.floor_le (mul_nonneg (div_nonneg (sub_nonneg.mpr hlu.le) (by norm_num)) (Real.rpow_nonneg hn₀.le _))
  change mixedSamples μ n (⋃ j, W j) ≤ ENNReal.ofReal (((u-l)/3)*(n : ℝ) ^ (-(11/12) : ℝ))
  calc
    _ ≤ ∑ j, mixedSamples μ n (W j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin (windowCount l u n), ENNReal.ofReal ((n : ℝ)⁻¹) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = ENNReal.ofReal ((windowCount l u n : ℝ)*(n : ℝ)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((u-l)/3) * (n : ℝ) ^ (1/12 : ℝ) * (n : ℝ)⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hn₀.le))
    _ = _ := by rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hn₀]; congr 2; norm_num

#print axioms measurable_shortGapWeight
#print axioms shortGapWeight_bounds
#print axioms mixed_short_gap_mean
#print axioms fixed_bounded_weight_tail
#print axioms mixed_short_gap_grid

end
end GW.LEANFULLB
