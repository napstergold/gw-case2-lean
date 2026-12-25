import GW.LEANFULLB.FixedTruthTrueCenter
import GW.LEANFULLB.FixedTruthTrueMean
import GW.LEANFULLB.FixedTruthTrueStrip
import GW.LEANFULLB.FixedTruthTrueTailDiscrepancy

/-! Center the full true block score after truncating the middle marks. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX (Design Cell cellMass reduced_mass_univ validCDF_id)
open LEANFULLA (RectangleCounts ae_legalCells cellLaw legalCells
  measurable_taggedCell taggedCell withDensity_eq_occupied)

private abbrev Tagged := Fin 3 × (ℝ × ℝ)

private def discardedEvent (a b s : ℝ) (upper : Bool) : Set Tagged :=
  {(1 : Fin 3)} ×ˢ fixedTruthDiscardedRegion a b s upper

private noncomputable def tailWeight (right : Bool) (p : Tagged) : ℝ :=
  fixedTruthIncreasingTailWeight right p.2.1

private theorem measurable_tailWeight (right : Bool) : Measurable (tailWeight right) := by
  have hx : Measurable (fun p : Tagged => p.2.1) := measurable_fst.comp measurable_snd
  cases right
  · exact (measurable_const.div hx).neg
  · exact measurable_const.div (measurable_const.sub hx)

private theorem measurable_tailEvent (a b : ℝ) (right : Bool) :
    MeasurableSet (fixedTruthTailEvent a b right) :=
  (measurableSet_singleton _).prod (measurableSet_Ico.prod measurableSet_Ico)

private theorem integrable_middle_mask {μ : Design} {a b : ℝ} {S : Set Tagged}
    (hS : MeasurableSet S) (upper : Bool)
    (hcross : ∀ p ∈ S, p.1 = 1 ∧
      (if upper then p.2.2 ∈ Ico a b ∧ p.2.1 ∉ Ico a b
        else p.2.1 ∈ Ico a b ∧ p.2.2 ∉ Ico a b))
    (hscore : Integrable (blockRowScore (Ico a b) id) (cellLaw μ)) :
    Integrable (fun c => S.indicator (fixedTruthMiddleWeight upper) (taggedCell c)) (cellLaw μ) := by
  refine hscore.norm.mono' (((measurable_fixedTruthMiddleWeight upper).indicator hS).comp
    measurable_taggedCell).aestronglyMeasurable ?_
  refine ae_of_all _ fun c => ?_
  by_cases hc : taggedCell c ∈ S
  · rw [indicator_of_mem hc]
    obtain ⟨htag, hpair⟩ := hcross _ hc
    rcases c with x | ⟨t,u⟩ | x
    · simp [taggedCell] at htag
    · cases upper
      · change t ∈ Ico a b ∧ u ∉ Ico a b at hpair
        obtain ⟨ht,hu⟩ := hpair
        simp only [taggedCell, Sum.elim_inr, Sum.elim_inl, Prod.snd, Prod.fst, fixedTruthMiddleWeight,
          Bool.false_eq_true, if_false,
          blockRowScore, cellSlope, blockDirection, indicator_of_mem ht,
          indicator_of_not_mem hu, cellMass, id_eq, zero_sub, neg_div]
        rw [show t-u = -(u-t) by ring, div_neg]
      · change u ∈ Ico a b ∧ t ∉ Ico a b at hpair
        obtain ⟨hu,ht⟩ := hpair
        simp [taggedCell, fixedTruthMiddleWeight, blockRowScore, cellSlope,
          blockDirection, indicator_of_mem hu, indicator_of_not_mem ht, cellMass]
    · simp [taggedCell] at htag
  · rw [indicator_of_not_mem hc, norm_zero]
    exact norm_nonneg _

private theorem retained_crossing {a b s : ℝ} (hs : 0 < s) (upper : Bool)
    (p : Tagged) (hp : p ∈ fixedTruthRetainedEvent a b s upper) :
    p.1 = 1 ∧ (if upper then p.2.2 ∈ Ico a b ∧ p.2.1 ∉ Ico a b
      else p.2.1 ∈ Ico a b ∧ p.2.2 ∉ Ico a b) := by
  refine ⟨hp.1, ?_⟩
  cases upper
  · change p.2.1 ∈ Ico a b ∧ p.2.2 ∉ Ico a b
    refine ⟨hp.2.1, fun hu => ?_⟩
    have hd : s ≤ p.2.2-b := hp.2.2.2
    linarith [hu.2]
  · change p.2.2 ∈ Ico a b ∧ p.2.1 ∉ Ico a b
    refine ⟨hp.2.1, fun ht => ?_⟩
    have hd : s ≤ a-p.2.1 := hp.2.2.2
    linarith [ht.1]

private theorem discarded_crossing {a b s : ℝ} (upper : Bool)
    (p : Tagged) (hp : p ∈ discardedEvent a b s upper) :
    p.1 = 1 ∧ (if upper then p.2.2 ∈ Ico a b ∧ p.2.1 ∉ Ico a b
      else p.2.1 ∈ Ico a b ∧ p.2.2 ∉ Ico a b) := by
  refine ⟨hp.1, ?_⟩
  cases upper
  · have hr : p.2 ∈ Ico a b ×ˢ Ico b (b+s) := hp.2
    exact ⟨hr.1, fun hu => (not_lt_of_ge hr.2.1) hu.2⟩
  · have hr : p.2 ∈ Ioo (a-s) a ×ˢ Ico a b := hp.2
    exact ⟨hr.2, fun ht => (not_lt_of_ge ht.1) hr.1.2⟩

private theorem integrable_true_tail {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {a b m : ℝ} (hm : 0 < m) (hma : m ≤ a) (hmb : b ≤ 1-m) (right : Bool) :
    Integrable (fun c => (fixedTruthTailEvent a b right).indicator (tailWeight right)
      (taggedCell c)) (cellLaw μ) := by
  refine (integrable_const (1/m : ℝ)).mono' (((measurable_tailWeight right).indicator
    (measurable_tailEvent a b right)).comp measurable_taggedCell).aestronglyMeasurable ?_
  refine ae_of_all _ fun c => ?_
  let p := taggedCell c
  change ‖(fixedTruthTailEvent a b right).indicator (tailWeight right) p‖ ≤ 1/m
  by_cases hp : p ∈ fixedTruthTailEvent a b right
  · rw [indicator_of_mem hp, Real.norm_eq_abs]
    have hx : p.2.1 ∈ Ico a b := hp.2.1
    cases right
    · change |-(1/p.2.1)| ≤ 1/m
      have h := hma.trans hx.1
      rw [abs_neg, abs_of_nonneg (one_div_nonneg.mpr (hm.le.trans h))]
      exact one_div_le_one_div_of_le hm h
    · change |1/(1-p.2.1)| ≤ 1/m
      have h : m ≤ 1-p.2.1 := by linarith [hx.2]
      rw [abs_of_nonneg (one_div_nonneg.mpr (hm.le.trans h))]
      exact one_div_le_one_div_of_le hm h
  · rw [indicator_of_not_mem hp, norm_zero]
    exact one_div_nonneg.mpr hm.le

/-- Integrate the signed partition under the occupied law. The two
discarded integrals are the entire population correction. -/
theorem fixed_truth_true_block_population_balance {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) [IsFiniteMeasure (cellLaw μ)]
    {a b s m : ℝ} (hab : a ≤ b) (hs : 0 < s) (hm : 0 < m)
    (hma : m ≤ a) (hmb : b ≤ 1-m) :
    let P := (cellLaw μ).map taggedCell
    let T := fun right => (∫ p in fixedTruthTailEvent a b right, tailWeight right p ∂P)
    let R := fun upper => ∫ p, (fixedTruthRetainedEvent a b s upper).indicator
      (fixedTruthMiddleWeight upper) p ∂P
    let D := fun upper => (∫ p in discardedEvent a b s upper, fixedTruthMiddleWeight upper p ∂P)
    (-T false - T true + R true + R false + D true + D false) = 0 := by
  dsimp only
  obtain ⟨hscore,hmean⟩ := fixed_truth_true_block_score_mean hμ hab
  let P := (cellLaw μ).map taggedCell
  let T := fun right : Bool => (fixedTruthTailEvent a b right).indicator (tailWeight right)
  let R := fun upper : Bool => (fixedTruthRetainedEvent a b s upper).indicator
    (fixedTruthMiddleWeight upper)
  let D := fun upper : Bool => (discardedEvent a b s upper).indicator (fixedTruthMiddleWeight upper)
  have ht (right) : Measurable (T right) :=
    (measurable_tailWeight right).indicator (measurable_tailEvent a b right)
  have hr (upper) : Measurable (R upper) :=
    (measurable_fixedTruthMiddleWeight upper).indicator
      (measurableSet_fixedTruthRetainedEvent a b s upper)
  have hdS (upper) : MeasurableSet (discardedEvent a b s upper) :=
    (measurableSet_singleton _).prod (measurableSet_fixedTruthDiscardedRegion a b s upper)
  have hd (upper) : Measurable (D upper) :=
    (measurable_fixedTruthMiddleWeight upper).indicator (hdS upper)
  have hTi (right) : Integrable (T right ∘ taggedCell) (cellLaw μ) :=
    integrable_true_tail hm hma hmb right
  have hRi (upper) : Integrable (R upper ∘ taggedCell) (cellLaw μ) :=
    integrable_middle_mask (measurableSet_fixedTruthRetainedEvent a b s upper) upper
      (retained_crossing hs upper) hscore
  have hDi (upper) : Integrable (D upper ∘ taggedCell) (cellLaw μ) :=
    integrable_middle_mask (hdS upper) upper (discarded_crossing upper) hscore
  have hsplit : blockRowScore (Ico a b) id =ᵐ[cellLaw μ]
      -(T false ∘ taggedCell) - (T true ∘ taggedCell) + (R true ∘ taggedCell) +
        (R false ∘ taggedCell) + (D true ∘ taggedCell) + (D false ∘ taggedCell) := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_legalCells μ)] with c hc
    rw [fixed_truth_true_row_score_split hs hc, fixed_truth_true_tail_score_of_tags]
    rfl
  have hmap {f : Tagged → ℝ} (hf : Measurable f) :
      (∫ c, (f ∘ taggedCell) c ∂cellLaw μ) = ∫ p, f p ∂P :=
    (integral_map measurable_taggedCell.aemeasurable hf.aestronglyMeasurable).symm
  rw [integral_congr_ae hsplit,
    integral_add' (((((hTi false).neg.sub (hTi true)).add (hRi true)).add
      (hRi false)).add (hDi true)) (hDi false),
    integral_add' ((((hTi false).neg.sub (hTi true)).add (hRi true)).add (hRi false)) (hDi true),
    integral_add' (((hTi false).neg.sub (hTi true)).add (hRi true)) (hRi false),
    integral_add' ((hTi false).neg.sub (hTi true)) (hRi true),
    integral_sub' (hTi false).neg (hTi true), integral_neg',
    hmap (ht false), hmap (ht true), hmap (hr true), hmap (hr false), hmap (hd true), hmap (hd false),
    integral_indicator (measurable_tailEvent a b false),
    integral_indicator (measurable_tailEvent a b true),
    integral_indicator (hdS true), integral_indicator (hdS false)] at hmean
  exact hmean

/-- On the rectangle and short-gap events the true score is bounded
by the four centered discrepancies and the two discarded strip means. -/
theorem fixed_truth_true_block_score_bound {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ M ≥ (0 : ℝ), ∀ {n : ℕ} {row : Rows Cell n}, RectangleCounts μ row →
      ∀ {a b y ρ δ K m : ℝ}, 0 ≤ K → 0 ≤ ρ → 0 < δ → 2*δ ≤ 1 →
      0 < m → m ≤ a → a ≤ b → b ≤ 1-m → b-a ≤ δ →
      Ico a b ⊆ Icc (y-ρ) (y+ρ) →
      (∀ p ∈ closedTriangle 0 1,
        J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) →
      (∀ i, row i ∈ legalCells) →
      (∀ i, row i ∉ fixedTruthShortCells y ρ (4*δ)) →
      let u := 20*Real.log ((n : ℝ)+1)
      let s := 2*δ
      |∑ i, blockRowScore (Ico a b) id (row i)| ≤
        2*(24*Real.sqrt (9*K*(b-a)*n*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) +
          120*u/s) +
        2*((2/m)*(2*Real.sqrt (n*(3*M*(b-a))*u)+5*u)) +
        2*((n : ℝ)*K*(ρ+(b-a)+s)*(b-a)*s) := by
  classical
  letI : IsProbabilityMeasure (cellLaw μ) :=
    ⟨by rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  obtain ⟨M,hM,htail⟩ := fixed_truth_true_tail_discrepancy hμ
  refine ⟨M,hM,?_⟩
  intro n row hrect a b y ρ δ K m hK hρ hδ hs₁ hm hma hab hmb hℓ hA hdensity hlegal hshort
  dsimp only
  let s := 2*δ
  let P := (cellLaw μ).map taggedCell
  let t := fun right => ∑ i, (fixedTruthTailEvent a b right).indicator
    (tailWeight right) (taggedCell (row i))
  let T := fun right => (∫ p in fixedTruthTailEvent a b right, tailWeight right p ∂P)
  let r := fun upper => ∑ i, (fixedTruthRetainedEvent a b s upper).indicator
    (fixedTruthMiddleWeight upper) (taggedCell (row i))
  let R := fun upper => ∫ p, (fixedTruthRetainedEvent a b s upper).indicator
    (fixedTruthMiddleWeight upper) p ∂P
  let D := fun upper => (∫ p in discardedEvent a b s upper, fixedTruthMiddleWeight upper p ∂P)
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hab, by linarith⟩
  have hA' (x : ℝ) (hx : x ∈ Ico a b) : |x-y| ≤ ρ := by
    obtain ⟨hlo,hhi⟩ := hA hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hR := fixed_truth_retained_middle_discrepancy hμ hrect hK hρ hs hs₁ ha hb hab
    (hℓ.trans (by dsimp [s]; linarith)) hA' hdensity
  have hT := htail hrect hm hma hab hmb
  have hD (upper) : |(n : ℝ)*D upper| ≤ (n : ℝ)*K*(ρ+(b-a)+s)*(b-a)*s := by
    have h := fixed_truth_true_middle_discarded_mean hμ hab hs.le hK hρ hA' hdensity upper n
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at h
    exact h
  have hpop : -T false-T true+R true+R false+D true+D false = 0 :=
    fixed_truth_true_block_population_balance hμ hab hs hm hma hmb
  rw [fixed_truth_true_block_score_retained hδ hℓ hA hlegal hshort]
  simp_rw [fixed_truth_true_tail_score_of_tags]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  change |-t false-t true+r true+r false| ≤ _
  have heq : -t false-t true+r true+r false =
      -(t false-n*T false) - (t true-n*T true) +
        (r true-n*R true) + (r false-n*R false) - n*D true - n*D false := by
    linear_combination (n : ℝ)*hpop
  rw [heq]
  calc
    _ ≤ |t false-n*T false| + |t true-n*T true| +
          |r true-n*R true| + |r false-n*R false| + |n*D true| + |n*D false| := by
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      simpa only [abs_neg] using abs_sub (-(t false-n*T false)) (t true-n*T true)
    _ ≤ _ := by
      let u := 20*Real.log ((n : ℝ)+1)
      let A := 24*Real.sqrt (9*K*(b-a)*n*u)*((1+Real.log (1/s)/Real.log 2)*Real.sqrt ρ+6) + 120*u/s
      let B := (2/m)*(2*Real.sqrt (n*(3*M*(b-a))*u)+5*u)
      let E := (n : ℝ)*K*(ρ+(b-a)+s)*(b-a)*s
      have hR' (upper) : |r upper-n*R upper| ≤ A := hR upper
      have hT' (right) : |t right-n*T right| ≤ B := hT right
      change _ ≤ 2*A+2*B+2*E
      calc
        _ ≤ B+B+A+A+E+E := add_le_add
          (add_le_add (add_le_add (add_le_add (add_le_add (hT' false) (hT' true))
            (hR' true)) (hR' false)) (hD true)) (hD false)
        _ = _ := by ring

#print axioms fixed_truth_true_block_population_balance
#print axioms fixed_truth_true_block_score_bound

end GW.LEANFULLB
