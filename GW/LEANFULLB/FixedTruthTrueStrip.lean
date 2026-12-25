import GW.LEANFULLB.FixedTruthTrueRetained
import GW.LEANFULLB.MarkedPartner

/-! The signed population score removed by the short-gap truncation. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellMass)
open LEANG1 (orderedTriangle)
open LEANFULLA (cellLaw legalCells taggedCell)
open private middle_integral_of_tagged_law from GW.LEANFULLB.MarkedPartner

/-- In either orientation, precisely one coordinate lies in the block
and the other lies just outside it, at distance strictly below `s`. -/
def fixedTruthDiscardedRegion (a b s : ℝ) (upper : Bool) : Set (ℝ × ℝ) :=
  if upper then Ioo (a-s) a ×ˢ Ico a b else Ico a b ×ˢ Ico b (b+s)

theorem measurableSet_fixedTruthDiscardedRegion (a b s : ℝ) (upper : Bool) :
    MeasurableSet (fixedTruthDiscardedRegion a b s upper) := by
  cases upper
  · exact measurableSet_Ico.prod measurableSet_Ico
  · exact measurableSet_Ioo.prod measurableSet_Ico

noncomputable def fixedTruthDiscardedScore (a b s : ℝ) (upper : Bool) (c : Cell) : ℝ :=
  ({(1 : Fin 3)} ×ˢ fixedTruthDiscardedRegion a b s upper).indicator
    (fixedTruthMiddleWeight upper) (taggedCell c)

/-- Decompose a legal row before centering. At the cutoff itself,
the row belongs to the retained part. -/
theorem fixed_truth_true_row_score_split {a b s : ℝ} (hs : 0 < s)
    {c : Cell} (hc : c ∈ legalCells) :
    blockRowScore (Ico a b) id c =
      fixedTruthTrueTailScore a b c +
      (fixedTruthRetainedEvent a b s true).indicator (fixedTruthMiddleWeight true) (taggedCell c) +
      (fixedTruthRetainedEvent a b s false).indicator (fixedTruthMiddleWeight false) (taggedCell c) +
      fixedTruthDiscardedScore a b s true c + fixedTruthDiscardedScore a b s false c := by
  classical
  rcases c with x | ⟨t,u⟩ | x
  · simp [fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
      taggedCell, indicator_apply]
  · change (t,u) ∈ orderedTriangle 0 1 at hc
    have htag : taggedCell (.inr (.inl (t,u))) = (1,(t,u)) := rfl
    have ht₀ : 0 ≤ t ∧ t ≤ 1 := Ioo_subset_Icc_self hc.1
    have hu₀ : 0 ≤ u ∧ u ≤ 1 := Ioo_subset_Icc_self hc.2.1
    have hsign : t-u = -(u-t) := by ring
    by_cases ht : t ∈ Ico a b
    · have ht' : a ≤ t ∧ t < b := ht
      by_cases hu : u ∈ Ico a b
      · have hu' : a ≤ u ∧ u < b := hu
        have h₁ : ¬ s ≤ a-t := by linarith [ht.1]
        have h₂ : ¬ s ≤ u-b := by linarith [hu.2]
        have h₃ : t ∉ Ioo (a-s) a := fun h => (not_lt_of_ge ht.1) h.2
        have h₄ : u ∉ Ico b (b+s) := fun h => (not_lt_of_ge h.1) hu.2
        have h₃' : ¬ (a-s < t ∧ t < a) := h₃
        have h₄' : ¬ (b ≤ u ∧ u < b+s) := h₄
        simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
          fixedTruthDiscardedRegion, remoteShellDistance, indicator_apply, blockRowScore,
          blockDirection, cellSlope, ht, hu, ht', hu', h₁, h₂, h₃', h₄']
      · have hu' : ¬ (a ≤ u ∧ u < b) := hu
        have hbu : b ≤ u := by
          by_contra! h
          exact hu ⟨ht.1.trans hc.2.2.le,h⟩
        have he : u ∈ Ico b (b+s) ↔ ¬ s ≤ u-b := by
          simp only [mem_Ico, hbu, true_and, not_le]
          constructor <;> intro h <;> linarith
        have he' : (b ≤ u ∧ u < b+s) ↔ ¬ s ≤ u-b := he
        by_cases h : s ≤ u-b <;>
          simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
            fixedTruthDiscardedRegion, fixedTruthMiddleWeight, remoteShellDistance, indicator_apply,
            blockRowScore, blockDirection, cellSlope, cellMass, ht, hu, ht', hu', hu₀, he', h] <;>
          rw [hsign, inv_neg] <;> simp only [neg_div, one_div]
    · have ht' : ¬ (a ≤ t ∧ t < b) := ht
      by_cases hu : u ∈ Ico a b
      · have hu' : a ≤ u ∧ u < b := hu
        have hta : t < a := by
          by_contra! h
          exact ht ⟨h,hc.2.2.trans hu.2⟩
        have he : t ∈ Ioo (a-s) a ↔ ¬ s ≤ a-t := by
          simp only [mem_Ioo, hta, and_true, not_le]
          constructor <;> intro h <;> linarith
        have he' : (a-s < t ∧ t < a) ↔ ¬ s ≤ a-t := he
        by_cases h : s ≤ a-t <;>
          simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
            fixedTruthDiscardedRegion, fixedTruthMiddleWeight, remoteShellDistance, indicator_apply,
            blockRowScore, blockDirection, cellSlope, cellMass, ht, hu, ht', hu', ht₀, he', h]
      · have hu' : ¬ (a ≤ u ∧ u < b) := hu
        simp [htag, fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
          fixedTruthDiscardedRegion, indicator_apply, blockRowScore, blockDirection, cellSlope, ht, hu, ht', hu']
  · simp [fixedTruthTrueTailScore, fixedTruthRetainedEvent, fixedTruthDiscardedScore,
      taggedCell, indicator_apply]

/-- The mark probability cancels the denominator of the true score.
The region then costs its area times the inspection-density bound. -/
theorem fixed_truth_true_middle_discarded_mean {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {a b s y ρ K : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hA : ∀ x ∈ Ico a b, |x-y| ≤ ρ)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (upper : Bool) (n : ℕ) :
    |∫ p in {(1 : Fin 3)} ×ˢ fixedTruthDiscardedRegion a b s upper,
      fixedTruthMiddleWeight upper p ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)| ≤
      (n : ℝ)*K*(ρ+(b-a)+s)*(b-a)*s := by
  let S := fixedTruthDiscardedRegion a b s upper
  let T := orderedTriangle (0 : ℝ) 1
  let M := K*(ρ+(b-a)+s)
  let w : ℝ × ℝ → ℝ := fun p => if upper then 1/(p.2-p.1) else 1/(p.1-p.2)
  let f := fun p : ℝ × ℝ => J p*(p.2-p.1)*w p
  have hS : MeasurableSet S := measurableSet_fixedTruthDiscardedRegion a b s upper
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hw : Measurable w := by
    cases upper
    · exact measurable_const.div (measurable_fst.sub measurable_snd)
    · exact measurable_const.div (measurable_snd.sub measurable_fst)
  have hclosed : S ∩ T ⊆ closedTriangle 0 1 := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2.1, hp.2.2.2.le⟩
  have hbound (p) (hp : p ∈ S ∩ T) : |f p| ≤ M := by
    have hg : 0 < p.2-p.1 := sub_pos.mpr hp.2.2.2
    have hJn := hμ.2.2.2.2.2.2.1 p (hclosed hp)
    cases upper
    · have hbox : p ∈ Ico a b ×ˢ Ico b (b+s) := hp.1
      have hf : f p = -J p := by
        change J p*(p.2-p.1)*(1/(p.1-p.2)) = -J p
        rw [show p.1-p.2 = -(p.2-p.1) by ring, div_neg, mul_neg, mul_assoc,
          mul_one_div_cancel hg.ne', mul_one]
      rw [hf, abs_neg, abs_of_nonneg hJn]
      exact ((hdensity p (hclosed hp)).1).trans
        (mul_le_mul_of_nonneg_left (by linarith [hA p.1 hbox.1, hbox.1.1, hbox.2.2]) hK)
    · have hbox : p ∈ Ioo (a-s) a ×ˢ Ico a b := hp.1
      have hf : f p = J p := by
        change J p*(p.2-p.1)*(1/(p.2-p.1)) = J p
        rw [mul_assoc, mul_one_div_cancel hg.ne', mul_one]
      rw [hf, abs_of_nonneg hJn]
      exact ((hdensity p (hclosed hp)).2).trans
        (mul_le_mul_of_nonneg_left (by linarith [hA p.2 hbox.2, hbox.1.1, hbox.2.2]) hK)
  have harea : (volume : Measure (ℝ × ℝ)).real S = (b-a)*s := by
    cases upper
    · change ((volume : Measure ℝ).prod volume).real (Ico a b ×ˢ Ico b (b+s)) = _
      rw [measureReal_prod_prod, Real.volume_real_Ico_of_le hab,
        Real.volume_real_Ico_of_le (show b ≤ b+s by linarith)]
      ring
    · change ((volume : Measure ℝ).prod volume).real (Ioo (a-s) a ×ˢ Ico a b) = _
      rw [measureReal_prod_prod, Real.volume_real_Ioo_of_le (show a-s ≤ a by linarith),
        Real.volume_real_Ico_of_le hab]
      ring
  have hfin : (volume : Measure (ℝ × ℝ)) S < ∞ := by
    have hsub : S ⊆ if upper then Icc (a-s) a ×ˢ Icc a b else Icc a b ×ˢ Icc b (b+s) := by
      cases upper
      · exact prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
      · exact prod_mono Ioo_subset_Icc_self Ico_subset_Icc_self
    refine (measure_mono hsub).trans_lt ?_
    cases upper <;> exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hfinST : (volume : Measure (ℝ × ℝ)) (S ∩ T) < ∞ :=
    (measure_mono inter_subset_left).trans_lt hfin
  have hℓ : 0 ≤ b-a := sub_nonneg.mpr hab
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hconst : IntegrableOn (fun _ : ℝ × ℝ => M) (S ∩ T) := integrableOn_const.mpr (Or.inr hfinST)
  have hfi : IntegrableOn f (S ∩ T) := by
    refine hconst.mono' ?_ ?_
    · exact ((((hμ.2.2.2.2.2.1.continuousOn.mono hclosed).aemeasurable (hS.inter hT)).mul
        (measurable_snd.sub measurable_fst).aemeasurable).mul hw.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hS.inter hT)] with p hp
      simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hbound p hp
  change |∫ p in {(1 : Fin 3)} ×ˢ S, w p.2 ∂((n : ℝ≥0∞) • (cellLaw μ).map taggedCell)| ≤ _
  rw [middle_integral_of_tagged_law hμ n hS hw, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ (n : ℝ) * (∫ p in S ∩ T, |f p|) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := (volume : Measure (ℝ × ℝ)).restrict (S ∩ T)) f))
      (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * (∫ _ in S ∩ T, M) := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hfi.abs hconst (hS.inter hT) hbound) (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * (∫ _ in S, M) := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (integrableOn_const.mpr (Or.inr hfin))
        (Filter.Eventually.of_forall (fun _ => hM)) (Filter.Eventually.of_forall inter_subset_left))
      (Nat.cast_nonneg n)
    _ = _ := by rw [setIntegral_const, smul_eq_mul, harea]; dsimp only [M]; ring

#print axioms fixed_truth_true_row_score_split
#print axioms fixed_truth_true_middle_discarded_mean

end GW.LEANFULLB
