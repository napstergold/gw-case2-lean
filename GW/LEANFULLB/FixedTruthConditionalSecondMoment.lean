import GW.LEANFULLB.FixedTruthConditionalDensity
import GW.LEANFULLB.FixedTruthShortGap
import GW.LEANFULLB.FixedTruthCounts
import GW.LEANFULLB.FixedTruthRecordedBudgets

/-! A uniform second moment for the conditional score at a zero
diagonal. On a retained gap, the density is at most a constant times
the squared gap, which cancels the squared reciprocal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory Topology

namespace GW.LEANFULLB

open LEANMIX (Design)
open LEANFULLA (cellLaw)
open LEANG1 (orderedTriangle)
open private fixed_truth_local_tail_intensity from GW.LEANFULLB.FixedTruthCounts
open private precedingWindowWidth_le_cutoff from GW.LEANFULLB.FixedTruthRecordedBudgets

noncomputable section

def fixedTruthScoreSquare (z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (z^2)

private theorem measurable_fixedTruthScoreSquare : Measurable fixedTruthScoreSquare :=
  (measurable_id.pow_const 2).ennreal_ofReal

private theorem middle_square_bound {J : ℝ × ℝ → ℝ} {W : Set ℝ} {D w K y : ℝ}
    (hwD : w ≤ D) (hD : 0 < D) (hK : 0 ≤ K)
    (hJ : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (upper : Bool) (p : ℝ × ℝ) (hx : |(if upper then p.2 else p.1)-y| ≤ w) :
    fixedTruthMiddleDensity J p * fixedTruthMiddleTest W D fixedTruthScoreSquare upper p ≤
      (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2*K))
        (if upper then p.1 else p.2) := by
  by_cases hp : p ∈ orderedTriangle (0 : ℝ) 1
  · have hpC : p ∈ closedTriangle 0 1 :=
      ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩
    have hv : (if upper then p.1 else p.2) ∈ Ioo (0 : ℝ) 1 := by
      cases upper
      · exact hp.2.1
      · exact hp.1
    rw [indicator_of_mem hv]
    by_cases hpartner : (if upper then p.1 else p.2) ∈ W
    · simp [fixedTruthMiddleTest, hpartner]
    by_cases hgap : D < p.2-p.1
    · have hpos := hD.trans hgap
      have hj : J p ≤ K*(|(if upper then p.2 else p.1)-y|+(p.2-p.1)) := by
        cases upper
        · exact (hJ p hpC).1
        · exact (hJ p hpC).2
      have hj' : J p ≤ (2*K)*(p.2-p.1) := by
        calc
          _ ≤ K*(|(if upper then p.2 else p.1)-y|+(p.2-p.1)) := hj
          _ ≤ K*((p.2-p.1)+(p.2-p.1)) :=
            mul_le_mul_of_nonneg_left (add_le_add_right (hx.trans (hwD.trans hgap.le)) _) hK
          _ = _ := by ring
      have hsq : ((if upper then (1:ℝ) else -1)/(p.2-p.1))^2 = 1/(p.2-p.1)^2 := by
        cases upper <;> simp [div_pow]
      have hc : J p*(p.2-p.1)*(1/(p.2-p.1)^2) = J p/(p.2-p.1) := by
        field_simp [hpos.ne']; ring
      rw [fixedTruthMiddleDensity, indicator_of_mem hp, fixedTruthMiddleTest,
        if_neg hpartner, if_pos hgap, fixedTruthScoreSquare, hsq, ← ENNReal.ofReal_mul' (by positivity),
        hc]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr hj')
    · simp [fixedTruthMiddleTest, hpartner, hgap, fixedTruthScoreSquare]
  · simp [fixedTruthMiddleDensity, hp]

private theorem tail_square_bound {s : ℝ → ℝ} {η K x : ℝ}
    (hη : 0 < η) (hx : x ∈ Icc η (1-η)) (hs : s x ≤ K) (right : Bool) :
    fixedTruthScoreTailDensity s right x *
        fixedTruthScoreSquare ((if right then -1 else 1)/(if right then 1-x else x)) ≤
      ENNReal.ofReal (K/η) := by
  let q := if right then 1-x else x
  have hq : η ≤ q := by
    cases right
    · exact hx.1
    · change η ≤ 1-x
      linarith [hx.2]
  have hp := hη.trans_le hq
  have hu : x ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans_le hx.1, by linarith [hx.2]⟩
  have hsq : ((if right then (-1:ℝ) else 1)/q)^2 = 1/q^2 := by
    cases right <;> simp [div_pow]
  have hc : s x*q*(1/q^2) = s x/q := by field_simp [hp.ne']; ring
  change fixedTruthScoreTailDensity s right x * fixedTruthScoreSquare
    ((if right then -1 else 1)/q) ≤ _
  rw [fixedTruthScoreTailDensity, indicator_of_mem hu, fixedTruthScoreSquare, hsq,
    ← ENNReal.ofReal_mul' (by positivity)]
  change ENNReal.ofReal (s x*q*(1/q^2)) ≤ _
  rw [hc]
  by_cases hK : 0 ≤ K
  · exact ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right hs hp.le).trans (div_le_div_of_nonneg_left hK hη hq))
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (hs.trans (le_of_not_ge hK)) hp.le),
      ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hK) hη.le)]

/-- The second-moment numerator is bounded uniformly in the cutoff
as long as it is at least the window radius. -/
theorem fixed_truth_conditional_second_moment_density_le
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} {W : Set ℝ} {η D w K L y x : ℝ}
    (hη : 0 < η) (hwD : w ≤ D) (hD : 0 < D) (hK : 0 ≤ K)
    (hx : x ∈ W) (hxu : x ∈ Icc η (1-η)) (hxy : |x-y| ≤ w)
    (h₀ : s₀ x ≤ L) (h₁ : s₁ x ≤ L)
    (hJ : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) :
    fixedTruthRecordDensity s₀ s₁ J W D fixedTruthScoreSquare x ≤
      ENNReal.ofReal (L/η) + ENNReal.ofReal (2*K) + ENNReal.ofReal (2*K) +
        ENNReal.ofReal (L/η) := by
  have ht₀ := tail_square_bound hη hxu h₀ false
  have ht₁ := tail_square_bound hη hxu h₁ true
  let B := (Ioo (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal (2*K))
  have hb : (∫⁻ v, B v) = ENNReal.ofReal (2*K) := by
    rw [show B = _ from rfl, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hm₀ : (∫⁻ v, fixedTruthMiddleDensity J (x,v) *
      fixedTruthMiddleTest W D fixedTruthScoreSquare false (x,v)) ≤ ENNReal.ofReal (2*K) := by
    rw [← hb]
    exact lintegral_mono (fun v => middle_square_bound hwD hD hK hJ false (x,v) hxy)
  have hm₁ : (∫⁻ v, fixedTruthMiddleDensity J (v,x) *
      fixedTruthMiddleTest W D fixedTruthScoreSquare true (v,x)) ≤ ENNReal.ofReal (2*K) := by
    rw [← hb]
    exact lintegral_mono (fun v => middle_square_bound hwD hD hK hJ true (v,x) hxy)
  rw [fixedTruthRecordDensity, indicator_of_mem hx]
  exact add_le_add (add_le_add (add_le_add ht₀ hm₀) hm₁) ht₁

/-- The locally abundant tail supplies a positive lower bound on the
record density for all cutoffs and either orientation. -/
theorem fixed_truth_record_density_lower {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) :
    ∃ r > 0, ∃ k > 0, ∀ (W : Set ℝ) (D x : ℝ), x ∈ W → x ∈ Icc (y-r) (y+r) →
      ENNReal.ofReal k ≤ fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1) x := by
  obtain ⟨right,r,hr,k,hk,hlocal⟩ := fixed_truth_local_tail_intensity hμ hy htail
  refine ⟨r,hr,k,hk,fun W D x hx hx' => ?_⟩
  obtain ⟨hxu, hbound⟩ := hlocal x hx'
  rw [fixedTruthRecordDensity, indicator_of_mem hx]
  cases right
  · simp only [fixedTruthTailDensity, Bool.false_eq_true, if_false] at hbound
    have hb : ENNReal.ofReal k ≤ fixedTruthScoreTailDensity s₀ false x := by
      simpa [fixedTruthScoreTailDensity, hxu] using ENNReal.ofReal_le_ofReal hbound
    exact hb.trans (by simp only [mul_one]; exact le_self_add.trans (le_self_add.trans le_self_add))
  · simp only [fixedTruthTailDensity, if_true] at hbound
    have hb : ENNReal.ofReal k ≤ fixedTruthScoreTailDensity s₁ true x := by
      simpa [fixedTruthScoreTailDensity, hxu] using ENNReal.ofReal_le_ofReal hbound
    exact hb.trans (by simp only [mul_one]; exact le_add_self)

/-- The conditional second moments stay uniformly bounded for all
sufficiently local windows whose radius is at most the cutoff. The
almost-everywhere statement is under the real-record law. -/
theorem fixed_truth_conditional_second_moment {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    ∃ r > 0, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ {W : Set ℝ} {w D : ℝ},
      MeasurableSet W → W ⊆ Icc (y-r) (y+r) → W ⊆ Icc (y-w) (y+w) →
      w ≤ D → 0 < D →
      let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
      ∀ᵐ x ∂(volume.withDensity d),
        (∫⁻ z, fixedTruthScoreSquare z ∂fixedTruthScoreKernel μ W D (.inl x)) ≤ C := by
  obtain ⟨r₀,hr₀,k,hk,hden⟩ := fixed_truth_record_density_lower hμ hy htail
  obtain ⟨K,hK,hJ⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 (Ioo_subset_Icc_self hy) hzero
  obtain ⟨L₀,hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.1.continuousOn
  obtain ⟨L₁,hL₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.2.1.continuousOn
  let L := max L₀ L₁
  let η := min y (1-y)/2
  have hη : 0 < η := half_pos (lt_min hy.1 (sub_pos.mpr hy.2))
  let r := min r₀ η
  have hr₁ : r ≤ r₀ := min_le_left _ _
  have hr₂ : r ≤ η := min_le_right _ _
  have hη₀ : 2*η ≤ y := by dsimp [η]; linarith [min_le_left y (1-y)]
  have hη₁ : 2*η ≤ 1-y := by dsimp [η]; linarith [min_le_right y (1-y)]
  let M := ENNReal.ofReal (L/η) + ENNReal.ofReal (2*K) + ENNReal.ofReal (2*K) +
    ENNReal.ofReal (L/η)
  have hfin : M < ∞ := by simp [M, ENNReal.add_lt_top]
  have hk₀ : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.mpr hk).ne'
  refine ⟨r,lt_min hr₀ hη,M/ENNReal.ofReal k,
    ENNReal.div_lt_top hfin.ne hk₀,fun {W w D} hW hW₁ hW₂ hwD hD => ?_⟩
  let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
  have heq := (withDensity_absolutelyContinuous volume d).ae_le
    (fixed_truth_conditional_lintegral_density hμ hW D measurable_fixedTruthScoreSquare)
  filter_upwards [fixed_truth_record_density_ae_pos_finite hμ hW D, heq] with x hx he
  obtain ⟨hx,h0,htop⟩ := hx
  have hxr := hW₁ hx
  have hxu : x ∈ Icc η (1-η) :=
    ⟨by linarith [hxr.1], by linarith [hxr.2]⟩
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hη.le.trans hxu.1, by linarith [hxu.2]⟩
  have hxw := hW₂ hx
  have hxy : |x-y| ≤ w := abs_le.mpr ⟨by linarith [hxw.1], by linarith [hxw.2]⟩
  have hs₀' : |s₀ x| ≤ L₀ := by simpa only [Real.norm_eq_abs] using hL₀ x hxI
  have hs₁' : |s₁ x| ≤ L₁ := by simpa only [Real.norm_eq_abs] using hL₁ x hxI
  have hs₀ : s₀ x ≤ L := (le_abs_self _).trans (hs₀'.trans (le_max_left _ _))
  have hs₁ : s₁ x ≤ L := (le_abs_self _).trans (hs₁'.trans (le_max_right _ _))
  have hdx : ENNReal.ofReal k ≤ d x := hden W D x hx
    ⟨by linarith [hxr.1], by linarith [hxr.2]⟩
  rw [(ENNReal.eq_div_iff h0 htop).mpr he]
  exact (ENNReal.div_le_div_right (fixed_truth_conditional_second_moment_density_le
    hη hwD hD hK hx hxu hxy hs₀ hs₁ hJ) _).trans (ENNReal.div_le_div_left hdx M)

/-- At the window and cutoff of S15.4 the ordinary second moments
exist and have one bound for all sufficiently large sample sizes. -/
theorem eventual_fixed_truth_conditional_second_moment {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (htail : 0 < s₀ y+s₁ y) (hzero : J (y,y) = 0) :
    letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
      rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
        LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      let W := Ioc (y-precedingWindowWidth n) y
      let D := precedingGapCutoff n
      let d := fixedTruthRecordDensity s₀ s₁ J W D (fun _ => 1)
      ∀ᵐ x ∂(volume.withDensity d),
        Integrable (fun z => z^2) (fixedTruthScoreKernel μ W D (.inl x)) ∧
        (∫ z, z^2 ∂fixedTruthScoreKernel μ W D (.inl x)) ≤ C := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied,
      LEANMIX.reduced_mass_univ μ LEANMIX.validCDF_id, hμ.1]⟩
  obtain ⟨r,hr,C,hCf,h⟩ := fixed_truth_conditional_second_moment hμ hy htail hzero
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hw : Tendsto precedingWindowWidth atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11/18)).comp hN
  refine ⟨C.toReal+1,by positivity,?_⟩
  filter_upwards [hw.eventually_le_const hr, eventually_ge_atTop (1 : ℕ)] with n hw hn
  let w := precedingWindowWidth n
  let W := Ioc (y-w) y
  let D := precedingGapCutoff n
  have hw₀ : 0 ≤ w := by unfold w precedingWindowWidth; positivity
  have hD : 0 < D := Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans_le hn)) _
  have hW₁ : W ⊆ Icc (y-r) (y+r) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hW₂ : W ⊆ Icc (y-w) (y+w) := fun x hx =>
    ⟨hx.1.le, by linarith [hx.2]⟩
  filter_upwards [h measurableSet_Ioc hW₁ hW₂ (precedingWindowWidth_le_cutoff hn) hD] with x hx
  let Q := fixedTruthScoreKernel μ W D (.inl x)
  have hm : AEStronglyMeasurable (fun z : ℝ => z^2) Q :=
    (measurable_id.pow_const 2).aestronglyMeasurable
  have hpos : 0 ≤ᵐ[Q] (fun z : ℝ => z^2) := ae_of_all _ (fun _ => sq_nonneg _)
  have hfinite : (∫⁻ z, fixedTruthScoreSquare z ∂Q) < ∞ := hx.trans_lt hCf
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hpos).mpr hfinite⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpos hm]
  exact (ENNReal.toReal_mono hCf.ne hx).trans (le_add_of_nonneg_right zero_le_one)

#print axioms eventual_fixed_truth_conditional_second_moment
#print axioms fixed_truth_conditional_second_moment
#print axioms fixed_truth_record_density_lower
#print axioms fixed_truth_conditional_second_moment_density_le

end
end GW.LEANFULLB
