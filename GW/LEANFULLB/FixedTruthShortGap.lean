import GW.LEANFULLB.MarkedLaw
import GW.LEANFULLB.MarkedIntensity
import GW.LEANHALV.Scales
import GW.BT3L_GAUSS.Gaussian
import Mathlib.Analysis.Calculus.MeanValue

/-! Short middle records near a zero diagonal in ESM S15.3. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open private measurePreserving_first_gap measurePreserving_second_gap from GW.LEANFULLB.MarkedIntensity

noncomputable section

/-- The zero trace and the smoothness on the closed triangle control the
density from either endpoint of an ordered pair. -/
theorem fixed_truth_diagonal_density {J : ℝ × ℝ → ℝ} {y : ℝ}
    (hJ : ContDiffOn ℝ 2 J (closedTriangle 0 1))
    (hy : y ∈ Icc 0 1) (hzero : J (y, y) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1 - y| + (p.2 - p.1)) ∧
      J p ≤ K * (|p.2 - y| + (p.2 - p.1)) := by
  let T := closedTriangle 0 1
  have hRepr : T = (Icc 0 1 ×ˢ Icc 0 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    simp only [T, closedTriangle, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
  have hC : Convex ℝ T := by
    rw [hRepr]
    apply ((convex_Icc _ _).prod (convex_Icc _ _)).inter
    intro p hp q hq a b ha hb _
    exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
  have hK : IsCompact T := by
    rw [hRepr]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hOpen : IsOpen (orderedTriangle (0 : ℝ) 1) :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_fst continuous_snd))
  have hSub : orderedTriangle (0 : ℝ) 1 ⊆ T :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  have hU : UniqueDiffOn ℝ T :=
    uniqueDiffOn_convex hC
      ⟨(1/3, 2/3), (interior_maximal hSub hOpen) (by norm_num [orderedTriangle])⟩
  have hDiff : DifferentiableOn ℝ J T := hJ.differentiableOn (by norm_num)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hJ.continuousOn_fderivWithin hU (by norm_num))
  let K : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K J T :=
    hC.lipschitzOnWith_of_nnnorm_fderivWithin_le hDiff
      (fun p hp => (hB p hp).trans (le_max_left _ _))
  refine ⟨K, K.2, fun p hp => ?_⟩
  have hpY : (y, y) ∈ T := ⟨hy, hy, le_rfl⟩
  have hMain := hLip.dist_le_mul p hp (y, y) hpY
  rw [Real.dist_eq, hzero, sub_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hMain
  have hg : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2
  have h21 : |p.2 - y| ≤ |p.1 - y| + (p.2 - p.1) := by
    simpa only [abs_of_nonneg hg, add_comm] using abs_sub_le p.2 p.1 y
  have h12 : |p.1 - y| ≤ |p.2 - y| + (p.2 - p.1) := by
    simpa only [abs_sub_comm p.1 p.2, abs_of_nonneg hg, add_comm] using abs_sub_le p.1 p.2 y
  exact ⟨(le_abs_self _).trans (hMain.trans (mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right hg) h21) K.2)),
    (le_abs_self _).trans (hMain.trans (mul_le_mul_of_nonneg_left
      (max_le h12 (le_add_of_nonneg_right hg)) K.2))⟩

/-- A middle record hits the closed window and has a short true gap. -/
def fixedTruthShortPairs (y w D : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 - p.1 ∈ Icc 0 D ∧
    (p.1 ∈ Icc (y-w) (y+w) ∨ p.2 ∈ Icc (y-w) (y+w))}

def fixedTruthShortCells (y w D : ℝ) : Set Cell :=
  Sum.inr '' (Sum.inl '' fixedTruthShortPairs y w D)

private theorem measurableSet_fixedTruthShortPairs (y w D : ℝ) :
    MeasurableSet (fixedTruthShortPairs y w D) :=
  ((measurable_snd.sub measurable_fst) measurableSet_Icc).inter
    ((measurable_fst measurableSet_Icc).union (measurable_snd measurableSet_Icc))

theorem measurableSet_fixedTruthShortCells (y w D : ℝ) :
    MeasurableSet (fixedTruthShortCells y w D) :=
  measurableSet_inr_image.mpr (measurableSet_inl_image.mpr (measurableSet_fixedTruthShortPairs y w D))

/-- Both endpoint-to-gap changes of variables charge a rectangle of
area `2*w*D`. The marked density supplies another factor of `D`. -/
theorem fixed_truth_short_gap_one_record {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y w D K : ℝ}
    (hw : 0 ≤ w) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1 - y| + (p.2 - p.1)) ∧
      J p ≤ K * (|p.2 - y| + (p.2 - p.1))) :
    (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      (fixedTruthShortCells y w D) ≤ ENNReal.ofReal (4*K*w*(w+D)*D^2) := by
  let T := orderedTriangle (0 : ℝ) 1
  let S := fixedTruthShortPairs y w D
  let R := Icc (y-w) (y+w) ×ˢ Icc (0 : ℝ) D
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (J p * (p.2-p.1))
  let g := ENNReal.ofReal (K*(w+D)*D)
  have hS : MeasurableSet S := measurableSet_fixedTruthShortPairs y w D
  have hCells := measurableSet_fixedTruthShortCells y w D
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hEndpoints : S =
      (fun p : ℝ × ℝ => (p.1, p.2-p.1)) ⁻¹' R ∪
        (fun p : ℝ × ℝ => (p.2, p.2-p.1)) ⁻¹' R := by
    ext p
    simp only [S, R, fixedTruthShortPairs, mem_setOf_eq, mem_union, mem_preimage, mem_prod]
    tauto
  have hArea : volume R = ENNReal.ofReal (2*w*D) := by
    change ((volume : Measure ℝ).prod volume) R = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (show 0 ≤ (y+w)-(y-w) by linarith)]
    congr 1
    ring
  have hVol : volume S ≤ ENNReal.ofReal (4*w*D) := by
    calc
      _ ≤ volume ((fun p : ℝ × ℝ => (p.1,p.2-p.1)) ⁻¹' R) +
          volume ((fun p : ℝ × ℝ => (p.2,p.2-p.1)) ⁻¹' R) := by
        rw [hEndpoints]
        exact measure_union_le _ _
      _ = _ := by
        rw [measurePreserving_first_gap.measure_preimage hR.nullMeasurableSet,
          measurePreserving_second_gap.measure_preimage hR.nullMeasurableSet, hArea,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hpre₁ : Sum.inl ⁻¹' fixedTruthShortCells y w D = (∅ : Set ℝ) := by
    ext x
    simp [fixedTruthShortCells]
  have hpre₂ : (fun p => (Sum.inr (Sum.inl p) : Cell)) ⁻¹'
      fixedTruthShortCells y w D = S := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩
      exact (Sum.inl_injective (Sum.inr_injective h)) ▸ hq
    · intro hp
      exact ⟨Sum.inl p, ⟨p, hp, rfl⟩, rfl⟩
  have hpre₃ : (fun x : ℝ => (Sum.inr (Sum.inr x) : Cell)) ⁻¹'
      fixedTruthShortCells y w D = ∅ := by
    ext x
    simp [fixedTruthShortCells]
  rw [mixed_marked_law hμ, Measure.add_apply, Measure.add_apply,
    Measure.map_apply measurable_inl hCells,
    Measure.map_apply (f := fun p => Sum.inr (Sum.inl p))
      (measurable_inr.comp measurable_inl) hCells,
    Measure.map_apply (f := fun x => Sum.inr (Sum.inr x))
      (measurable_inr.comp measurable_inr) hCells,
    hpre₁, hpre₂, hpre₃, measure_empty, measure_empty, zero_add, add_zero]
  change ((volume.restrict T).withDensity f) S ≤ _
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hTS : MeasurableSet (S ∩ T) :=
    hS.inter ((measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd)))
  calc
    _ ≤ ∫⁻ _ in S ∩ T, g := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) hTS] with p hp
      have hclosed : p ∈ closedTriangle 0 1 :=
        ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2.1, hp.2.2.2.le⟩
      have hg : p.2 - p.1 ∈ Icc 0 D := hp.1.1
      have habs {x : ℝ} (hx : x ∈ Icc (y-w) (y+w)) : |x-y| ≤ w :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hJ : J p ≤ K*(w+D) := by
        rcases hp.1.2 with hleft | hright
        · exact (hlocal p hclosed).1.trans
            (mul_le_mul_of_nonneg_left (add_le_add (habs hleft) hg.2) hK)
        · exact (hlocal p hclosed).2.trans
            (mul_le_mul_of_nonneg_left (add_le_add (habs hright) hg.2) hK)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hJ hg.2 hg.1 (by positivity))
    _ = g * volume (S ∩ T) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ g * ENNReal.ofReal (4*w*D) :=
      mul_le_mul_left' ((measure_mono inter_subset_left).trans hVol) _
    _ = _ := by
      dsimp only [g]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The exponent in the leading union bound is `-1/15`. The
additional term from the gap in the density bound decays faster. -/
theorem fixed_truth_short_gap_scale (B K : ℝ) :
    Tendsto (fun n : ℕ =>
      let w := (n : ℝ) ^ (-(1/5) : ℝ)
      let D := 4*B*slowerRate n
      (n : ℝ)*(4*K*w*(w+D)*D^2)) atTop (𝓝 0) := by
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := ((GW.LeanHalv.power_log_vanishes (by norm_num : (-(1/15) : ℝ) < 0)
    (2/3)).comp hNat).const_mul (4*K*(4*B)^2)
  have h₂ := ((GW.LeanHalv.power_log_vanishes (by norm_num : (-(1/5) : ℝ) < 0)
    1).comp hNat).const_mul (4*K*(4*B)^3)
  have h := h₁.add h₂
  simp only [Function.comp_apply, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hNat.eventually_gt_atTop 1] with n hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hlog := Real.log_nonneg hn.le
  let w := (n : ℝ) ^ (-(1/5) : ℝ)
  let D := 4*B*slowerRate n
  change _ = (n : ℝ)*(4*K*w*(w+D)*D^2)
  have hpow₂ :
      (n : ℝ) * w^2 * D^2 =
        (4*B)^2 * ((n : ℝ) ^ (-(1/15) : ℝ) * Real.log n ^ (2/3 : ℝ)) := by
    dsimp only [w, D, slowerRate, cubeRate]
    simp only [mul_pow]
    rw [← Real.rpow_mul_natCast hlog, ← Real.rpow_mul_natCast hn₀.le,
      ← Real.rpow_mul_natCast hn₀.le]
    simp only [Nat.cast_ofNat]
    have hpow : (n : ℝ) * (n : ℝ) ^ ((-(1/5) : ℝ)*2) *
        (n : ℝ) ^ ((-(1/3) : ℝ)*2) = (n : ℝ) ^ (-(1/15) : ℝ) := by
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
      congr 1
      norm_num
    rw [show (1/3 : ℝ) * 2 = 2/3 by norm_num, ← hpow]
    ring
  have hpow₃ :
      (n : ℝ) * w * D^3 =
        (4*B)^3 * ((n : ℝ) ^ (-(1/5) : ℝ) * Real.log n ^ (1 : ℝ)) := by
    dsimp only [w, D, slowerRate, cubeRate]
    simp only [mul_pow]
    rw [← Real.rpow_mul_natCast hlog, ← Real.rpow_mul_natCast hn₀.le]
    simp only [Nat.cast_ofNat]
    have hpow : (n : ℝ) * (n : ℝ) ^ ((-(1/3) : ℝ)*3) = 1 := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn₀, show (1 : ℝ) + -(1/3)*3 = 0 by norm_num, Real.rpow_zero]
    rw [show (1/3 : ℝ) * 3 = 1 by norm_num]
    linear_combination
      (4*B)^3 * (n : ℝ) ^ (-(1/5) : ℝ) * Real.log n ^ (1 : ℝ) * hpow
  rw [show (n : ℝ)*(4*K*w*(w+D)*D^2) =
    4*K*((n : ℝ)*w^2*D^2) + 4*K*((n : ℝ)*w*D^3) by ring, hpow₂, hpow₃]
  ring

/-- With probability tending to one, no observed middle row touching
the closed window of radius `n^(-1/5)` has true gap at most `4δ`. -/
theorem fixed_truth_short_gap_event {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y B : ℝ} (hy : y ∈ Icc 0 1)
    (hzero : J (y,y) = 0) (hB : 0 ≤ B) :
    Tendsto (fun n : ℕ => mixedSamples μ n {row | ∃ i : Fin n,
      row i ∈ fixedTruthShortCells y ((n : ℝ) ^ (-(1/5) : ℝ)) (4*B*slowerRate n)})
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hlocal⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 hy hzero
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (fixed_truth_short_gap_scale B K)
  simp only [Function.comp_apply, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  let w := (n : ℝ) ^ (-(1/5) : ℝ)
  let D := 4*B*slowerRate n
  let S := fixedTruthShortCells y w D
  have hS : MeasurableSet S := measurableSet_fixedTruthShortCells ..
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0 ≤ D := by
    dsimp only [D, slowerRate, cubeRate]
    positivity
  have hUnion : {row : Rows Cell n | ∃ i : Fin n, row i ∈ S} =
      ⋃ i : Fin n, (fun row : Rows Cell n => row i) ⁻¹' S := by
    ext row
    simp
  change mixedSamples μ n {row : Rows Cell n | ∃ i : Fin n, row i ∈ S} ≤
    ENNReal.ofReal ((n : ℝ) * (4*K*w*(w+D)*D^2))
  rw [hUnion]
  calc
    _ ≤ ∑ i : Fin n, mixedSamples μ n ((fun row : Rows Cell n => row i) ⁻¹' S) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (4*K*w*(w+D)*D^2) := by
      apply Finset.sum_le_sum
      intro i _
      change (Measure.pi fun _ : Fin n => P) ((fun row => row i) ⁻¹' S) ≤ _
      rw [← Measure.map_apply (measurable_pi_apply i) hS, GW.BT3L_GAUSS.map_eval_pi]
      exact fixed_truth_short_gap_one_record hμ hw hD hK hlocal
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

#print axioms fixed_truth_diagonal_density
#print axioms fixed_truth_short_gap_one_record
#print axioms fixed_truth_short_gap_scale
#print axioms fixed_truth_short_gap_event

end
end GW.LEANFULLB
