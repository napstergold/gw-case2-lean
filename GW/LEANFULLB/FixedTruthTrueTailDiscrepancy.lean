import GW.LEANFULLB.FixedTruthTrueTailWeight
import GW.LEANFULLB.FixedTruthTrueRetained
import GW.LEANFULLB.FixedTruthRemoteIntegral
import GW.LEANFULLB.FixedTruthCounts

/-! Center the two tail marks of the true score in S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (originalDesign)
open LEANFULLA (RectangleCounts cellLaw taggedCell tailDensity mixed_marked_strip)
open LEANEMP2 (TaggedRectangle)
open private bounded_design from GW.LEANFULLA.Coarse
open private countingSample countingSample_integral countingSample_real from GW.LEANANN.Localized
open private remotePartner shell_suffix_rectangle from GW.LEANFULLB.FixedTruthRemoteIntegral
open private upper_set_on_interval from GW.LEANFULLB.FixedTruthRemoteWeight

def fixedTruthTailEvent (a b : ℝ) (right : Bool) : Set (Fin 3 × (ℝ × ℝ)) :=
  {fixedTruthTailTag right} ×ˢ (Ico a b ×ˢ Ico a b)

/-- The true tail score is the negative of the two contributions
written with increasing weights. The middle mark contributes zero. -/
theorem fixed_truth_true_tail_score_of_tags (a b : ℝ) (c : Cell) :
    fixedTruthTrueTailScore a b c =
      - (fixedTruthTailEvent a b false).indicator
        (fun p => fixedTruthIncreasingTailWeight false p.2.1) (taggedCell c) -
      (fixedTruthTailEvent a b true).indicator
        (fun p => fixedTruthIncreasingTailWeight true p.2.1) (taggedCell c) := by
  classical
  rcases c with x | p | x
  · by_cases hx : a ≤ x ∧ x < b <;>
      simp [fixedTruthTrueTailScore, fixedTruthTailEvent, fixedTruthTailTag,
        fixedTruthIncreasingTailWeight, taggedCell, indicator_apply, blockRowScore,
        blockDirection, cellSlope, cellMass, hx]
  · simp [fixedTruthTrueTailScore, fixedTruthTailEvent, fixedTruthTailTag,
      taggedCell, indicator_apply]
  · by_cases hx : a ≤ x ∧ x < b <;>
      simp [fixedTruthTrueTailScore, fixedTruthTailEvent, fixedTruthTailTag,
        fixedTruthIncreasingTailWeight, taggedCell, indicator_apply, blockRowScore,
        blockDirection, cellSlope, cellMass, neg_div, hx]

/-- The rectangle event bounds the discrepancy for each true tail
weight on the block. The constant depends on how far the block is
from the ends of the unit interval. -/
theorem fixed_truth_true_tail_discrepancy {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ M ≥ (0 : ℝ), ∀ {n : ℕ} {row : Rows Cell n}, RectangleCounts μ row →
      ∀ {a b m : ℝ}, 0 < m → m ≤ a → a ≤ b → b ≤ 1-m → ∀ right : Bool,
      let u := 20*Real.log ((n : ℝ)+1)
      let S := fixedTruthTailEvent a b right
      let w := fun p : Fin 3 × (ℝ × ℝ) => fixedTruthIncreasingTailWeight right p.2.1
      |(∑ i, S.indicator w (taggedCell (row i))) -
        (n : ℝ)*(∫ p in S, w p ∂(cellLaw μ).map taggedCell)| ≤
        (2/m)*(2*Real.sqrt (n*(3*M*(b-a))*u)+5*u) := by
  have hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)) := by
    obtain ⟨_,_,_,_,_,_,_,h₀,h₁,hJ,_⟩ := hμ
    rw [cellBase_split, h₀, hJ, h₁]
    rfl
  obtain ⟨M,hM,hm₀,hm₁,hmJ⟩ := bounded_design hμ.2.1.continuousOn hμ.2.2.1.continuousOn
    hμ.2.2.2.2.2.1.continuousOn
  refine ⟨M,hM,?_⟩
  intro n row hrect a b m hm hma hab hmb right
  dsimp only
  letI : IsProbabilityMeasure (cellLaw μ) := by
    constructor
    rw [cellLaw, LEANFULLA.withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]
  let P₀ := (cellLaw μ).map taggedCell
  let N := (n : ℝ≥0∞) • P₀
  let z := taggedCell ∘ row
  letI : IsFiniteMeasure P₀ := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure N := P₀.smul_finite (by simp)
  letI : IsFiniteMeasure (countingSample z) := by unfold countingSample; infer_instance
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hab, by linarith⟩
  let P : TaggedRectangle 3 :=
    ⟨fixedTruthTailTag right,a,b,a,b,ha,hb,ha,hb,Ico a b ×ˢ Ico a b,
      measurableSet_Ico.prod measurableSet_Ico,prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self,
      prod_mono Ico_subset_Icc_self Ico_subset_Icc_self⟩
  have hP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  let u := 20*Real.log ((n : ℝ)+1)
  let A := 2*Real.sqrt (n*(3*M*(b-a))*u)+5*u
  let x := fun p : Fin 3 × (ℝ × ℝ) => (projIcc a b hab p.2.1 : ℝ)
  let w := fixedTruthIncreasingTailWeight right
  have hx : Measurable x := measurable_const.max
    (measurable_const.min (measurable_fst.comp measurable_snd))
  have hxP (p) (hp : p ∈ P.event) : x p = p.2.1 :=
    congrArg Subtype.val (projIcc_of_mem hab (P.outer hp.2).1)
  have hxI (p) : x p ∈ Icc a b := (projIcc a b hab p.2.1).2
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmass := (mixed_marked_strip μ hbase hM hm₀ hm₁ hmJ (fixedTruthTailTag right) hab).1
  have hcount (closed : Bool) (t : ℝ) (ht : t ∈ Icc a b) :
      let S := if closed then Ici t else Ioi t
      |((countingSample z).restrict P.event).real (x ⁻¹' S) -
        (N.restrict P.event).real (x ⁻¹' S)| ≤ A := by
    let S := if closed then Ici t else Ioi t
    change |((countingSample z).restrict P.event).real (x ⁻¹' S) -
        (N.restrict P.event).real (x ⁻¹' S)| ≤ A
    have hS : MeasurableSet S := by cases closed <;> simp [S, measurableSet_Ici, measurableSet_Ioi]
    obtain ⟨R, htag, hsub, heq⟩ := shell_suffix_rectangle P true closed ht
    have hR : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
    have hxR : (x ⁻¹' S) ∩ P.event = R.event := by
      rw [heq]
      ext p
      exact ⟨fun h => ⟨by simpa only [mem_preimage, hxP p h.2] using h.1, h.2⟩,
        fun h => ⟨by simpa only [mem_preimage, hxP p h.2] using h.1, h.2⟩⟩
    have hscale : N.real R.event = n*P₀.real R.event := by
      simp [N, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rw [measureReal_restrict_apply (hx hS), measureReal_restrict_apply (hx hS), hxR,
      countingSample_real z hR, hscale]
    have hmassR : P₀.real R.event ≤ 3*M*(b-a) := by
      refine (measureReal_mono ?_).trans hmass
      intro p hp
      exact ⟨by simpa only [mem_singleton_iff, htag] using hp.1,
        Ico_subset_Icc_self (hsub hp.2).1, mem_univ _⟩
    exact (hrect R).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmassR (Nat.cast_nonneg n)) hu)) (by norm_num)) _)
  obtain ⟨hvar,hsize⟩ := fixed_truth_true_tail_weight_variation hm hma hab hmb right
  have hdisc := GW.LEANP13.bounded_variation_integral_discrepancy
    ((countingSample z).restrict P.event) (N.restrict P.event) (D := A) hab hx hxI hvar
  have hthreshold (S : Set ℝ)
      (hS : ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, t ≤ v → t ∈ S → v ∈ S) :
      |((countingSample z).restrict P.event).real (x ⁻¹' S) -
        (N.restrict P.event).real (x ⁻¹' S)| ≤ A := by
    rcases upper_set_on_interval hS with hemp | ⟨t,ht,hclosed | hopen⟩
    · have heq : x ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro p hp
        have h : x p ∈ S ∩ Icc a b := ⟨hp,hxI p⟩
        rwa [hemp] at h
      simp [heq,hA]
    · have heq : x ⁻¹' S = x ⁻¹' Ici t := by
        ext p
        exact ⟨fun h => (show x p ∈ Ici t ∩ Icc a b from hclosed ▸ ⟨h,hxI p⟩).1,
          fun h => (show x p ∈ S ∩ Icc a b from hclosed.symm ▸ ⟨h,hxI p⟩).1⟩
      rw [heq]
      exact hcount true t ht
    · have heq : x ⁻¹' S = x ⁻¹' Ioi t := by
        ext p
        exact ⟨fun h => (show x p ∈ Ioi t ∩ Icc a b from hopen ▸ ⟨h,hxI p⟩).1,
          fun h => (show x p ∈ S ∩ Icc a b from hopen.symm ▸ ⟨h,hxI p⟩).1⟩
      rw [heq]
      exact hcount false t ht
  have h := (hdisc hthreshold).trans (mul_le_mul_of_nonneg_right hsize hA)
  have heq (σ : Measure (Fin 3 × (ℝ × ℝ))) :
      (∫ p in P.event, w (x p) ∂σ) = ∫ p in P.event, w p.2.1 ∂σ :=
    setIntegral_congr_fun hP (fun p hp => congrArg w (hxP p hp))
  change |(∫ p in P.event, w (x p) ∂countingSample z) -
    (∫ p in P.event, w (x p) ∂N)| ≤ (2/m)*A at h
  rw [heq,heq,← integral_indicator hP,countingSample_integral,
    show N = (n : ℝ≥0∞) • P₀ from rfl, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_natCast, smul_eq_mul] at h
  exact h

#print axioms fixed_truth_true_tail_score_of_tags
#print axioms fixed_truth_true_tail_discrepancy

end GW.LEANFULLB
