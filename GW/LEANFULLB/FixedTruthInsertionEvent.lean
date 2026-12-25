import GW.LEANFULLB.FixedTruthInsertionCount

/-! The insertion count at the scales of the zero-diagonal escape argument. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design reduced_mass_univ validCDF_id)
open LEANG3 (Except)
open private rowLaw from GW.LEANFULLB.FixedTruthReplacementModel

def fixedTruthInsertionRows (S : Set ℝ) : Set (Cell × Cell) :=
  fixedTruthRightRows ×ˢ fixedTruthLeftRows S

private theorem measurableSet_fixedTruthInsertionRows {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (fixedTruthInsertionRows S) :=
  measurableSet_fixedTruthRightRows.prod (measurableSet_fixedTruthLeftRows hS)

private theorem fixedTruthInsertionRows_mono : Monotone fixedTruthInsertionRows :=
  fun _ _ h _ hp => ⟨hp.1, image_mono h hp.2⟩

private theorem insertion_mass_lower {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {a b k θ : ℝ} (hab : a ≤ b) (hk : 0 ≤ k) (hθ : 0 ≤ θ)
    {Z : Set ℝ} (hZ : Z ⊆ Ioo 0 1) (hI : Ico a b ⊆ Z)
    (hpos : ∀ x ∈ Z, k ≤ s₀ x * x)
    [IsProbabilityMeasure (fixedTruthReplacement (rowLaw μ) fixedTruthRightRows
      (fixedTruthLeftRows Z) (ENNReal.ofReal θ))] :
    θ*k*(b-a) ≤ (fixedTruthReplacement (rowLaw μ) fixedTruthRightRows
      (fixedTruthLeftRows Z) (ENNReal.ofReal θ)).real (fixedTruthInsertionRows (Ico a b)) := by
  let P := fixedTruthReplacement (rowLaw μ) fixedTruthRightRows
    (fixedTruthLeftRows Z) (ENNReal.ofReal θ)
  have hl : ENNReal.ofReal (k*(b-a)) ≤ densityOn (Ioo 0 1) (fun x => s₀ x * x) (Ico a b) := by
    rw [densityOn, withDensity_apply _ measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      inter_eq_left.mpr (hI.trans hZ)]
    rw [ENNReal.ofReal_mul hk, ← Real.volume_Ico, ← Measure.restrict_apply_univ, ← lintegral_const]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ico).mono
      fun x hx => ENNReal.ofReal_le_ofReal (hpos x (hI hx)))
  have h := mul_le_mul_left' hl (ENNReal.ofReal θ)
  rw [← ENNReal.ofReal_mul hθ, ← fixed_truth_replacement_model_insertion hμ measurableSet_Ico hI] at h
  change ENNReal.ofReal (θ*(k*(b-a))) ≤ P (fixedTruthInsertionRows (Ico a b)) at h
  have hr := ENNReal.toReal_mono (measure_ne_top P _) h
  rw [ENNReal.toReal_ofReal (mul_nonneg hθ (mul_nonneg hk (sub_nonneg.mpr hab))), ← mul_assoc] at hr
  exact hr

/-- The mean at the shortest block length has exactly the logarithmic
power used in the mesh union bound. -/
theorem fixed_truth_insertion_mean_scale {n : ℕ} (hn : 1 < (n : ℝ)) (K : ℝ) :
    (n : ℝ)*(K/logScale n)*precedingCellWidth n = K*Real.log n^(5/3 : ℝ) := by
  have hn₀ := zero_lt_one.trans hn
  have hL := Real.log_pos hn
  rw [logScale, precedingCellWidth, div_eq_mul_inv, ← Real.rpow_neg (mul_nonneg hn₀.le hL.le),
    Real.mul_rpow hn₀.le hL.le]
  calc
    _ = K * (((n : ℝ)^(1 : ℝ) * (n : ℝ)^(-(1/3) : ℝ)) * (n : ℝ)^(-(2/3) : ℝ)) *
        (Real.log n^(-(1/3) : ℝ) * Real.log n^(2 : ℝ)) := by
      rw [Real.rpow_one, Real.rpow_two]
      ring
    _ = _ := by
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hL]
      norm_num

private theorem eventually_insertion_geometry (B r : ℝ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, let w := cubeRate n * Real.log n^(1/2 : ℝ)
      let δ := B * slowerRate n
      w ≤ r ∧ 3*δ ≤ w ∧ 4/((n^2 : ℕ) : ℝ) ≤ precedingCellWidth n := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hsmall := isLittleO_log_rpow_rpow_atTop (s := (1/3 : ℝ)) (1/2) (by norm_num)
  have hw := (hsmall.tendsto_div_nhds_zero.comp hN).eventually_le_const hr
  have hratio := (tendsto_rpow_atTop (by norm_num : 0 < (1/6 : ℝ))).comp hL
  filter_upwards [hN.eventually_gt_atTop 1, hL.eventually_ge_atTop 2,
    hratio.eventually_ge_atTop (3*B), hw] with n hn hlog hratio hw
  change (1 : ℝ) < n at hn
  change (2 : ℝ) ≤ Real.log n at hlog
  have hn₀ := zero_lt_one.trans hn
  have hL₀ := Real.log_pos hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hn.le
    (show (-2 : ℝ) ≤ -(2/3) by norm_num)
  have hsq : (4 : ℝ) ≤ Real.log n^2 := by nlinarith only [hlog, sq_nonneg (Real.log n-2)]
  refine ⟨?_, ?_, ?_⟩
  · change Real.log n^(1/2 : ℝ)/(n : ℝ)^(1/3 : ℝ) ≤ r at hw
    simpa [cubeRate, Real.rpow_neg hn₀.le, div_eq_mul_inv, mul_comm] using hw
  · change 3*B ≤ Real.log n^(1/6 : ℝ) at hratio
    have hc := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ cubeRate n * Real.log n^(1/3 : ℝ) by unfold cubeRate; positivity)
    have he : Real.log n^(1/6 : ℝ) * (cubeRate n * Real.log n^(1/3 : ℝ)) =
        cubeRate n * Real.log n^(1/2 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hL₀]
      norm_num
    rw [he] at hc
    simpa only [slowerRate, mul_assoc] using hc
  · change 4/((n^2 : ℕ) : ℝ) ≤ precedingCellWidth n
    rw [Nat.cast_pow, div_eq_mul_inv, ← Real.rpow_two (n : ℝ), ← Real.rpow_neg hn₀.le]
    unfold precedingCellWidth
    calc
      _ ≤ 4*((n : ℝ)^(-(2/3) : ℝ)) := by exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = (n : ℝ)^(-(2/3) : ℝ)*4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- In the orientation with positive left intensity, the insertion
count holds simultaneously on every anchored interval in S15.5. -/
theorem eventual_fixed_truth_insertion_event {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hleft : 0 < s₀ y) :
    ∃ c > 0, ∀ (K B ε : ℝ), 0 < K → 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        let w := cubeRate n * Real.log n^(1/2 : ℝ)
        let δ := B * slowerRate n
        let θ := K/logScale n
        let Γ := fixedTruthReplacement (rowLaw μ) fixedTruthRightRows
          (fixedTruthLeftRows (Icc (y-w) (y+w))) (ENNReal.ofReal θ)
        Except (Measure.pi fun _ : Fin n => Γ) (ENNReal.ofReal ε)
          (fun row => ∀ a ∈ Icc (y-3*δ) (y-precedingCellWidth n),
            ∀ b ∈ Ioc y (y+3*δ),
              c*θ*(n : ℝ)*(b-a) ≤ fixedTruthCount (fixedTruthInsertionRows (Ico a b)) row) := by
  let k := s₀ y * y / 2
  have hk : 0 < k := by dsimp [k]; exact half_pos (mul_pos hleft hy.1)
  have hc : ContinuousOn (fun x => s₀ x * x) (Icc 0 1) :=
    hμ.2.1.continuousOn.mul continuous_id.continuousOn
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 y := mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self
  have hcont := (hc y (Ioo_subset_Icc_self hy)).continuousAt hI
  have hnear : {x | x ∈ Ioo (0 : ℝ) 1 ∧ k < s₀ x*x} ∈ 𝓝 y :=
    inter_mem (Ioo_mem_nhds hy.1 hy.2) (hcont (Ioi_mem_nhds (by dsimp [k]; linarith only [mul_pos hleft hy.1])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let P := rowLaw μ
  let R := fixedTruthRightRows
  have hpR : 0 < P.real R := fixed_truth_replacement_right_pos hμ
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hPR : P R ≠ 0 := fun hz => by simp [measureReal_def, hz] at hpR
  refine ⟨k/4, by positivity, fun K B ε hK hε => ?_⟩
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hScale : Tendsto logScale atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).comp (hN.atTop_mul_atTop₀ hL)
  have hLpow := (tendsto_rpow_atTop (by norm_num : 0 < (2/3 : ℝ))).comp hL
  have hbudget := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 hN) (a := (2 : ℝ))
  filter_upwards [hN.eventually_ge_atTop 2, hScale.eventually_ge_atTop (K/P.real R),
    hLpow.eventually_ge_atTop (2000/(k*K)), hbudget.eventually_le_const hε,
    eventually_insertion_geometry B (r/2) (half_pos hr)] with n hn hs hp hb hgeom
  intro w δ θ Γ
  change (2 : ℝ) ≤ n at hn
  have hn₁ : 1 < (n : ℝ) := by linarith
  have hn₀ := zero_lt_one.trans hn₁
  have hL₀ := Real.log_pos hn₁
  have hscl : 0 < logScale n := Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _
  have hθ : 0 < θ := div_pos hK hscl
  change w ≤ r/2 ∧ 3*δ ≤ w ∧ 4/((n^2 : ℕ) : ℝ) ≤ precedingCellWidth n at hgeom
  let Z := Icc (y-w) (y+w)
  have hZ' (x : ℝ) (hx : x ∈ Z) : x ∈ Ioo 0 1 ∧ k ≤ s₀ x*x := by
    change y-w ≤ x ∧ x ≤ y+w at hx
    have hx' : x ∈ Metric.ball y r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [hx.1, hgeom.1, hr], by linarith only [hx.2, hgeom.1, hr]⟩
    exact ⟨(hball hx').1, (hball hx').2.le⟩
  have hZ : Z ⊆ Ioo 0 1 := fun x hx => (hZ' x hx).1
  have hθR : θ ≤ P.real R := by
    apply (div_le_iff₀ hscl).mpr
    simpa [mul_comm] using (div_le_iff₀ hpR).mp hs
  have hθE : ENNReal.ofReal θ ≤ P R := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P R)]
    exact ENNReal.ofReal_le_ofReal hθR
  have hprob : fixedTruthReplacementProbability P R (fixedTruthLeftRows Z) (ENNReal.ofReal θ) ≤ 1 := calc
    _ ≤ (P R / P R) * P (fixedTruthLeftRows Z) :=
      mul_le_mul_right' (ENNReal.div_le_div_right hθE _) _
    _ ≤ _ := by rw [ENNReal.div_self hPR (measure_ne_top _ _), one_mul]; exact prob_le_one
  have hprojection := (fixed_truth_replacement_marginals P measurableSet_fixedTruthRightRows hPR hprob).1
  letI : IsProbabilityMeasure Γ := ⟨by
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] using
      congrArg (fun m : Measure Cell => m univ) hprojection |>.trans (measure_univ (μ := P))⟩
  let u := 5*Real.log ((n : ℝ)+1)
  have hu : 0 < u := mul_pos (by norm_num) (Real.log_pos (by linarith))
  have huL : u ≤ 10*Real.log n := by
    have hlog := Real.log_le_log (show 0 < (n : ℝ)+1 by positivity)
      (show (n : ℝ)+1 ≤ (n : ℝ)^2 by nlinarith [sq_nonneg ((n : ℝ)-2)])
    rw [Real.log_pow] at hlog
    norm_num at hlog
    dsimp [u]
    linarith
  have hsize : 100*u ≤ (n : ℝ)*(θ*k)*(precedingCellWidth n/2) := by
    change 2000/(k*K) ≤ Real.log n^(2/3 : ℝ) at hp
    have hp' := (div_le_iff₀ (mul_pos hk hK)).mp hp
    have hq := mul_le_mul_of_nonneg_right hp' hL₀.le
    have he : Real.log n^(2/3 : ℝ) * Real.log n = Real.log n^(5/3 : ℝ) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (Real.log n)]
      rw [← Real.rpow_add hL₀]
      norm_num
    have hq' : 2000*Real.log n ≤ k*(K*Real.log n^(5/3 : ℝ)) := by
      rw [← he]
      nlinarith only [hq]
    have he' : (n : ℝ)*(θ*k)*(precedingCellWidth n/2) =
        k*(K*Real.log n^(5/3 : ℝ))/2 := by
      rw [← fixed_truth_insertion_mean_scale hn₁ K]
      change _ = k*((n : ℝ)*θ*precedingCellWidth n)/2
      ring
    rw [he']
    linarith only [hq', huL]
  have hn₂ : 0 < n^2 := pow_pos (Nat.cast_pos.mp hn₀) _
  have hmesh : 4/((n^2 : ℕ) : ℝ) ≤ precedingCellWidth n := hgeom.2.2
  have he := fixed_truth_interval_count_event Γ n hn₂
    fixedTruthInsertionRows (fun _ _ => measurableSet_fixedTruthInsertionRows measurableSet_Ico)
    fixedTruthInsertionRows_mono (mul_nonneg hθ.le hk.le) hu hmesh
    (fun _ _ hab hI => insertion_mass_lower hμ hab hk.le hθ.le hZ hI (fun x hx => (hZ' x hx).2))
    hsize
  have herr : (((n^2+1 : ℕ) : ℝ)^2 * (2 * Real.exp (-u))) ≤ ε := by
    have hq : (n : ℝ)^2+1 ≤ ((n : ℝ)+1)^2 := by nlinarith
    have he : Real.exp (-u) = (((n : ℝ)+1)^5)⁻¹ := by
      change Real.exp (-(5*Real.log ((n : ℝ)+1))) = _
      rw [Real.exp_neg, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    push_cast
    rw [he]
    calc
      _ ≤ (((n : ℝ)+1)^2)^2 * (2 * (((n : ℝ)+1)^5)⁻¹) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 2) (by positivity)
      _ = 2 / ((n : ℝ)+1) := by field_simp; ring
      _ ≤ ε := hb
  apply he.mono (ENNReal.ofReal_le_ofReal herr)
  intro row hrow a ha b hb
  have hw₀ : 0 ≤ w := by dsimp [w, cubeRate]; positivity
  have hlen : precedingCellWidth n ≤ b-a := by linarith only [ha.2, hb.1]
  have hpos : 0 < precedingCellWidth n := (div_pos (by norm_num) (Nat.cast_pos.mpr hn₂)).trans_le hmesh
  have haZ : a ∈ Z := ⟨by linarith only [hgeom.2.1, ha.1],
    by linarith only [ha.2, hpos, hw₀]⟩
  have hbZ : b ∈ Z := ⟨by linarith only [hb.1, hw₀],
    by linarith only [hb.2, hgeom.2.1]⟩
  have hsub : Ico a b ⊆ Z := fun x hx => ⟨haZ.1.trans hx.1, hx.2.le.trans hbZ.2⟩
  have hh := hrow a b (Ioo_subset_Icc_self (hZ haZ)) (Ioo_subset_Icc_self (hZ hbZ)) hsub hlen
  calc
    _ = (θ*k)*((n : ℝ)*(b-a))/4 := by ring
    _ ≤ _ := hh

#print axioms fixed_truth_insertion_mean_scale
#print axioms eventual_fixed_truth_insertion_event

end GW.LEANFULLB
