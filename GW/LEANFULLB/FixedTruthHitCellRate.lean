import GW.LEANFULLB.FixedTruthHitCells

/-! The mesh and score scales in the expected hit-cell fraction. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Design visitMeasure)
open LEANG3 (Except)

noncomputable section

/-- The floor keeps at least half the available mesh for large samples. -/
theorem eventual_hitCell_mesh {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) < n ∧ 0 < precedingCellCount n ∧
      M ≤ (precedingCellCount n : ℝ) ∧
      Real.sqrt (c/2)*(n : ℝ)^(7/36 : ℝ) ≤
        Real.sqrt (c*((n : ℝ)*precedingCellWidth n))*Real.sqrt (precedingCellCount n) := by
  let R := max 2 (M+1)
  have hR : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _)
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmesh := isLittleO_log_rpow_rpow_atTop (s := (1/18 : ℝ)) 2 (by norm_num)
  have hsmall := (hmesh.tendsto_div_nhds_zero.comp hN).eventually_le_const
    (show 0 < 1/R by positivity)
  filter_upwards [hN.eventually_gt_atTop 1, hsmall] with n hn hsmall
  have hn₀ := zero_lt_one.trans hn
  have hlog : 0 < Real.log n := Real.log_pos hn
  let s := precedingCellWidth n
  let w := precedingWindowWidth n
  let m := precedingCellCount n
  have hs : 0 < s := by dsimp [s, precedingCellWidth]; positivity
  have hns : 0 < (n : ℝ)*s := mul_pos hn₀ hs
  have hquot : w/s = (n : ℝ)^(1/18 : ℝ) / Real.log n^2 := by
    dsimp [w, s, precedingWindowWidth, precedingCellWidth]
    rw [← div_div, ← Real.rpow_sub hn₀]
    norm_num
  have hlow : R ≤ w/s := by
    rw [hquot, le_div_iff₀ (sq_pos_of_pos hlog)]
    have hsmall : Real.log n^(2 : ℝ)/(n : ℝ)^(1/18 : ℝ) ≤ 1/R := hsmall
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _) hR] at hsmall
    simpa only [one_mul, mul_comm] using hsmall
  have hfloor : w/s < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hm₂ : (1 : ℝ) < m := by linarith only [le_max_left 2 (M+1), hlow, hfloor]
  have hM : M ≤ (m : ℝ) := by linarith only [le_max_right 2 (M+1), hlow, hfloor]
  have hhalf : (w/s)/2 ≤ (m : ℝ) := by linarith only [hm₂, hfloor]
  have hhalf' : w/2 ≤ (m : ℝ)*s := by
    apply (div_le_iff₀ hs).mp
    convert hhalf using 1
    ring
  have hw : (n : ℝ)*w = (n : ℝ)^(7/18 : ℝ) := by
    dsimp [w, precedingWindowWidth]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn₀]
    norm_num
  refine ⟨hn, Nat.cast_pos.mp (zero_lt_one.trans hm₂), hM, ?_⟩
  have hprod : (c/2)*((n : ℝ)*w) ≤ (c*((n : ℝ)*s))*(m : ℝ) := calc
    _ = (c*(n : ℝ))*(w/2) := by ring
    _ ≤ (c*(n : ℝ))*((m : ℝ)*s) :=
      mul_le_mul_of_nonneg_left hhalf' (mul_nonneg hc.le hn₀.le)
    _ = _ := by ring
  have hbound := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (by positivity : 0 ≤ c/2), hw,
    Real.sqrt_mul (mul_nonneg hc.le hns.le)] at hbound
  have hpow : Real.sqrt ((n : ℝ)^(7/18 : ℝ)) = (n : ℝ)^(7/36 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le]
    norm_num
  rwa [hpow] at hbound

private def jumpScoreBudget (n : ℕ) (K C : ℝ) : ℝ :=
  K*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))*Real.log n*
    ((n : ℝ)*precedingWindowWidth n)

/-- Both contributions to the pair tolerance are smaller than the
square root of the expected record count across the full window. -/
theorem tendsto_hitCell_tolerance (K C : ℝ) :
    Tendsto (fun n : ℕ => (jumpScoreBudget n K C + 4*precedingOscillationLevel n + 1) /
      (n : ℝ)^(7/36 : ℝ)) atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hfitO := isLittleO_log_rpow_rpow_atTop (s := (1/36 : ℝ)) (10/9) (by norm_num)
  have hoscO := isLittleO_log_rpow_rpow_atTop (s := (1/36 : ℝ)) 2 (by norm_num)
  have hfit := (hfitO.tendsto_div_nhds_zero.comp hN).const_mul (K*C)
  have hosc := (hoscO.tendsto_div_nhds_zero.comp hN).const_mul (4 : ℝ)
  have hone := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7/36)).comp hN
  have hlim := (hfit.add hosc).add hone
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 1] with n hn
  have hn₀ := zero_lt_one.trans hn
  have hw : (n : ℝ)*precedingWindowWidth n = (n : ℝ)^(7/18 : ℝ) := by
    unfold precedingWindowWidth
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn₀]
    norm_num
  have hfitPow : (n : ℝ)^(-(2/9) : ℝ)*(n : ℝ)^(7/18 : ℝ) = (n : ℝ)^(1/6 : ℝ) := by
    rw [← Real.rpow_add hn₀]
    norm_num
  have hlogPow : Real.log n^(1/9 : ℝ)*Real.log n = Real.log n^(10/9 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (Real.log n)]
    rw [← Real.rpow_add (Real.log_pos hn)]
    norm_num
  have hdiv : (n : ℝ)^(1/6 : ℝ)/(n : ℝ)^(7/36 : ℝ) = 1/(n : ℝ)^(1/36 : ℝ) := by
    rw [← Real.rpow_sub hn₀, show (1/6 : ℝ)-7/36 = -(1/36) by norm_num,
      Real.rpow_neg hn₀.le]
    exact (one_div _).symm
  have hfitEq : jumpScoreBudget n K C =
      K*C*((n : ℝ)^(1/6 : ℝ)*Real.log n^(10/9 : ℝ)) := by
    unfold jumpScoreBudget
    rw [hw, show K*(C*(n : ℝ)^(-(2/9) : ℝ)*Real.log n^(1/9 : ℝ))*Real.log n*
        (n : ℝ)^(7/18 : ℝ) =
        K*C*(((n : ℝ)^(-(2/9) : ℝ)*(n : ℝ)^(7/18 : ℝ))*
          (Real.log n^(1/9 : ℝ)*Real.log n)) by ring, hfitPow, hlogPow]
  simp only [Function.comp_apply, Pi.add_apply, ← Real.rpow_natCast]
  rw [add_div, add_div, hfitEq, precedingOscillationLevel, Real.rpow_neg hn₀.le]
  rw [show (K*C*((n : ℝ)^(1/6 : ℝ)*Real.log n^(10/9 : ℝ)))/(n : ℝ)^(7/36 : ℝ) =
      K*C*(((n : ℝ)^(1/6 : ℝ)/(n : ℝ)^(7/36 : ℝ))*Real.log n^(10/9 : ℝ)) by ring,
    show 4*((n : ℝ)^(1/6 : ℝ)*Real.log n ^ 2)/(n : ℝ)^(7/36 : ℝ) =
      4*(((n : ℝ)^(1/6 : ℝ)/(n : ℝ)^(7/36 : ℝ))*Real.log n ^ 2) by ring, hdiv]
  have hlogSq : Real.log n ^ (2 : ℝ) = Real.log n ^ (2 : ℕ) := by norm_cast
  simp only [hlogSq]
  ring

/-- Under the paper's zero-diagonal assumptions the expected fraction
of hit cells tends to zero under the original marked sample law. -/
theorem eventual_fixed_truth_hitCell_average {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    (hvisit : VisitsBoundedBelow (visitMeasure μ)) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hzero : J (y,y) = 0) (htail : 0 < s₀ y+s₁ y) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      0 < precedingCellCount n ∧
      (∑ i ∈ Finset.range (precedingCellCount n),
        (mixedSamples μ n).real (precedingCellHit y n (i+1))) / precedingCellCount n ≤ ε := by
  intro ε hε
  have hε₁₂ : 0 < ε/12 := by positivity
  obtain ⟨c,hc,C,hC,hcount⟩ := eventual_fixed_truth_record_count_event hμ hy htail
  obtain ⟨K,hK,hfit⟩ := eventual_fixed_truth_recorded_score_between_jumps hμ hvisit hy hzero htail
  obtain ⟨B,hB,hfitted⟩ := hfit (ε/12) hε₁₂
  obtain ⟨A,hA,hpairs⟩ := eventual_fixed_truth_close_endpoint_pairs hμ hy htail
  have hsmall := (tendsto_hitCell_tolerance K B).eventually_le_const
    (show 0 < (ε^2/32)*Real.sqrt (c/2)/(2*A) by positivity)
  filter_upwards [hcount (ε/12) hε₁₂, hfitted, hpairs,
    eventual_fixed_truth_recorded_prefix_oscillation hμ hy htail hzero (ε/12) hε₁₂,
    eventual_hitCell_mesh hc (16/ε^2), hsmall] with n hcount hfit hpairs hosc hmesh hsmall
  obtain ⟨hn,hm,hmε,hmesh⟩ := hmesh
  letI : Fact ((∑' j, μ j univ) = 1) := ⟨hμ.1⟩
  let m := precedingCellCount n
  let E := jumpScoreBudget n K B
  let L := precedingOscillationLevel n
  let H := E+4*L
  let b := c*((n : ℝ)*precedingCellWidth n)
  have hn₀ := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb : 0 < b := by dsimp [b, precedingCellWidth]; positivity
  have hH : 0 ≤ H := by dsimp [H,E,L,jumpScoreBudget,precedingWindowWidth,precedingOscillationLevel]; positivity
  have havg := hitCell_average_le (mixedSamples μ n) y c C E L (ε/4) (ε/4)
    (by positivity) (by positivity) hn hm (by
      refine ((hcount.union hosc).union hfit).mono ?_ ?_
      · rw [← ENNReal.ofReal_add hε₁₂.le hε₁₂.le,
          ← ENNReal.ofReal_add (add_nonneg hε₁₂.le hε₁₂.le) hε₁₂.le]
        apply ENNReal.ofReal_le_ofReal
        linarith only
      · rintro row ⟨⟨hr,ho⟩,hf⟩
        exact ⟨⟨hr, fun j hj hj₀ x hx => (ho j hj hj₀ x hx).2.le⟩, hf⟩)
  let pairs := ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m-i),
      (mixedSamples μ n).real (precedingClosePair y n c C H i k)
  have hp : pairs ≤ (2*A*(H+1) / Real.sqrt b) * m * Real.sqrt m :=
    hpairs c C H hc hH
  have hεsq : 0 < ε^2 := sq_pos_of_pos hε
  have hfirst : 1/(m : ℝ) ≤ ε^2/16 := by
    apply (div_le_iff₀ hm').mpr
    have h := (div_le_iff₀ hεsq).mp hmε
    linarith only [h]
  have hterm : 2*A*(H+1) ≤ (ε^2/32)*(Real.sqrt b*Real.sqrt m) := by
    have hpow : 0 < (n : ℝ)^(7/36 : ℝ) := Real.rpow_pos_of_pos hn₀ _
    have hh : (H+1)/(n : ℝ)^(7/36 : ℝ) ≤ (ε^2/32)*Real.sqrt (c/2)/(2*A) := hsmall
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hpow).mp hh)
      (show 0 ≤ 2*A by positivity)
    have hA₂ : 2*A ≠ 0 := by positivity
    calc
      _ ≤ (2*A)*(((ε^2/32)*Real.sqrt (c/2)/(2*A))*(n : ℝ)^(7/36 : ℝ)) := h
      _ = (ε^2/32)*(Real.sqrt (c/2)*(n : ℝ)^(7/36 : ℝ)) := by
        field_simp [hA₂]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmesh (by positivity)
  have hterm' : (2*A*(H+1)/Real.sqrt b)*Real.sqrt m ≤ (ε^2/32)*(m : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    calc
      _ ≤ ((ε^2/32)*(Real.sqrt b*Real.sqrt m))*Real.sqrt m :=
        mul_le_mul_of_nonneg_right hterm (Real.sqrt_nonneg _)
      _ = (ε^2/32)*Real.sqrt b*(Real.sqrt m)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hm'.le]; ring
  have hp' : pairs / (m : ℝ)^2 ≤ ε^2/32 := by
    apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
    calc
      _ ≤ (2*A*(H+1) / Real.sqrt b) * m * Real.sqrt m := hp
      _ = ((2*A*(H+1) / Real.sqrt b)*Real.sqrt m)*m := by ring
      _ ≤ ((ε^2/32)*m)*m := mul_le_mul_of_nonneg_right hterm' hm'.le
      _ = _ := by ring
  refine ⟨hm, havg.trans ?_⟩
  change ε/4 + (m+2*pairs)/((ε/4)*(m : ℝ)^2)+ε/4 ≤ ε
  have hcombined : (m+2*pairs)/((ε/4)*(m : ℝ)^2) ≤ ε/2 := calc
    _ = (1/(m : ℝ)+2*(pairs/(m : ℝ)^2))/(ε/4) := by
      field_simp [hm'.ne', hε.ne']
      ring
    _ ≤ (ε^2/8)/(ε/4) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hfirst,hp']
    _ = _ := by
      field_simp [hε.ne']
      ring
  linarith only [hcombined]

#print axioms eventual_hitCell_mesh
#print axioms tendsto_hitCell_tolerance
#print axioms eventual_fixed_truth_hitCell_average

end

end GW.LEANFULLB
