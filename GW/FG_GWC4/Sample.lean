import GW.FG_GWC4.Levelset
import GW.LEANJ4A.Rectangle
import GW.LEANBRK.Band
import GW.LEANEMP.PeelingStopped

/-!
# The centered level-set estimate on the finite sample law

`Levelset.lean` proves the level-set inequality for two abstract finite
measures linked by a rectangle deviation hypothesis.  This file supplies that
hypothesis from the simultaneous rectangle event of the compact sampling law
(`GW.LEANJ4A.compact_rectangle_exception`) and states the result for the
actual rows:

* `eligible_count_of_rectangles` — on the rectangle event, the number of
  middle rows whose local visit lies in an order-connected set `X` and whose
  partner lies in an order-connected set `Y` deviates from its mean by at most
  `2 √(n p u) + 5 u`, in both orientations, with arbitrary endpoints;
* `centered_levelset_of_counts` — the deterministic step: such count bounds
  give the centered bound for the exact signed score difference of every
  monotone fit and every monotone level;
* `centered_levelset_exception` — the statement on the sample law: outside one
  event of probability at most `12 / (n+1)^4`, the centered signed
  fitted-minus-oracle sum over any slab and any partner band is bounded for
  all monotone fits, all monotone levels, all slabs and all bands at once.

The fit is quantified after the event; no expectation of a supremum and no
net over fits is used.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.FG_GWC4

open GW.LEANG1 GW.LEANMIX GW.LEANBRK
open GW.LEANEMP (centeredCount)

noncomputable section

/-! ### Order-connected sets as tagged rectangles -/

/-- An order-connected subset of the unit interval lies between the open and
the closed interval spanned by its infimum and supremum. -/
theorem ordConnected_hull {X : Set ℝ} (hX : X.OrdConnected) (h01 : X ⊆ Icc (0 : ℝ) 1) :
    ∃ a b : ℝ, a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ Ioo a b ⊆ X ∧ X ⊆ Icc a b := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by simp, by simp⟩
  have hbelow : BddBelow X := ⟨0, fun x hx => (h01 hx).1⟩
  have habove : BddAbove X := ⟨1, fun x hx => (h01 hx).2⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨sInf X, sSup X,
    ⟨le_csInf ⟨x₀, hx₀⟩ fun x hx => (h01 hx).1, csInf_le_of_le hbelow hx₀ (h01 hx₀).2⟩,
    ⟨le_csSup_of_le habove hx₀ (h01 hx₀).1, csSup_le ⟨x₀, hx₀⟩ fun x hx => (h01 hx).2⟩,
    ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hx.1
    obtain ⟨q, hq, hxq⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hx.2
    exact hX.out hp hq ⟨hpx.le, hxq.le⟩
  · intro x hx
    exact ⟨csInf_le hbelow hx, le_csSup habove hx⟩

/-- Every product of two order-connected subsets of the unit interval is the
region of a tagged rectangle, whatever its endpoint conventions. -/
theorem exists_taggedRectangle {X Y : Set ℝ} (hX : X.OrdConnected) (hY : Y.OrdConnected)
    (hX01 : X ⊆ Icc (0 : ℝ) 1) (hY01 : Y ⊆ Icc (0 : ℝ) 1) (tag : Fin 3) :
    ∃ R : LEANEMP2.TaggedRectangle 3, R.event = ({tag} : Set (Fin 3)) ×ˢ (X ×ˢ Y) := by
  obtain ⟨a, b, ha, hb, hin, hout⟩ := ordConnected_hull hX hX01
  obtain ⟨c, d, hc, hd, hin', hout'⟩ := ordConnected_hull hY hY01
  exact ⟨{ tag := tag, a := a, b := b, c := c, d := d, ha := ha, hb := hb, hc := hc, hd := hd,
           region := X ×ˢ Y,
           measurable_region := hX.measurableSet.prod hY.measurableSet,
           inner := prod_mono hin hin', outer := prod_mono hout hout' }, rfl⟩

/-- Both visits of a row lie in the unit interval. -/
theorem visitPair_mem_unit (v : Schedule 1) :
    (visitPair v).1 ∈ Icc (0 : ℝ) 1 ∧ (visitPair v).2 ∈ Icc (0 : ℝ) 1 :=
  ⟨Ioo_subset_Icc_self (v.2.2 0), Ioo_subset_Icc_self (v.2.2 1)⟩

/-- Membership in an eligible set, in the coordinates of the rectangle
theorem.  For the upper orientation the local visit is the second coordinate
of the visit pair. -/
theorem mem_eligible_iff_tagged (upper : Bool) (X Y : Set ℝ) (o : Observation) :
    o ∈ eligible upper X Y ↔
      LEANJ4A.tagged o ∈ ({1} : Set (Fin 3)) ×ˢ
        (if upper then (Y ∩ Icc (0 : ℝ) 1) ×ˢ (X ∩ Icc (0 : ℝ) 1)
          else (X ∩ Icc (0 : ℝ) 1) ×ˢ (Y ∩ Icc (0 : ℝ) 1)) := by
  have hu := visitPair_mem_unit o.1
  cases upper
  · simp only [eligible, visits, orient, LEANJ4A.tagged, mem_setOf_eq, mem_prod,
      mem_singleton_iff, mem_inter_iff, Bool.false_eq_true, if_false]
    tauto
  · simp only [eligible, visits, orient, LEANJ4A.tagged, mem_setOf_eq, mem_prod,
      mem_singleton_iff, mem_inter_iff, if_true, Prod.fst_swap, Prod.snd_swap]
    tauto

/-- On the rectangle event the eligible counts obey the Bernstein-type bound
for all order-connected local and partner sets, in both orientations. -/
theorem eligible_count_of_rectangles (P : Measure Observation) {n : ℕ} (row : Sample n)
    {u : ℝ}
    (hrow : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (LEANJ4A.tagged (row i))) -
          n * (P.map LEANJ4A.tagged).real R.event| ≤
        2 * Real.sqrt (n * (P.map LEANJ4A.tagged).real R.event * u) + 5 * u)
    (upper : Bool) {X Y : Set ℝ} (hX : X.OrdConnected) (hY : Y.OrdConnected) :
    |(∑ i, (eligible upper X Y).indicator (fun _ => (1 : ℝ)) (row i)) -
        n * P.real (eligible upper X Y)| ≤
      2 * Real.sqrt (n * P.real (eligible upper X Y) * u) + 5 * u := by
  classical
  have ht : Measurable LEANJ4A.tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  have h01 : (Icc (0 : ℝ) 1).OrdConnected := ordConnected_Icc
  have hXu := hX.inter h01
  have hYu := hY.inter h01
  obtain ⟨R, hR⟩ : ∃ R : LEANEMP2.TaggedRectangle 3, R.event = ({1} : Set (Fin 3)) ×ˢ
      (if upper then (Y ∩ Icc (0 : ℝ) 1) ×ˢ (X ∩ Icc (0 : ℝ) 1)
        else (X ∩ Icc (0 : ℝ) 1) ×ˢ (Y ∩ Icc (0 : ℝ) 1)) := by
    cases upper
    · simpa using exists_taggedRectangle hXu hYu inter_subset_right inter_subset_right 1
    · simpa using exists_taggedRectangle hYu hXu inter_subset_right inter_subset_right 1
  have hpre : LEANJ4A.tagged ⁻¹' R.event = eligible upper X Y := by
    ext o
    rw [mem_preimage, hR]
    exact (mem_eligible_iff_tagged upper X Y o).symm
  have hsum : (∑ i, R.event.indicator (fun _ => (1 : ℝ)) (LEANJ4A.tagged (row i))) =
      ∑ i, (eligible upper X Y).indicator (fun _ => (1 : ℝ)) (row i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpre]
    rfl
  have hRm : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
  have hreal : (P.map LEANJ4A.tagged).real R.event = P.real (eligible upper X Y) := by
    rw [map_measureReal_apply ht hRm, hpre]
  have h := hrow R
  rwa [hsum, hreal] at h

/-! ### The deterministic step -/

/-- Refining an eligible set by a second rectangle. -/
theorem eligible_inter (upper : Bool) (S V S' A : Set ℝ) :
    eligible upper S V ∩ visits upper ⁻¹' (S' ×ˢ A) = eligible upper (S ∩ S') (V ∩ A) := by
  ext o
  simp only [eligible, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_prod]
  tauto

/-- Change of variables for the oriented, restricted and rescaled row law. -/
theorem integral_rowLaw (P : Measure Observation) (upper : Bool) (E : Set Observation)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂((n : ℝ≥0∞) • (P.restrict E).map (visits upper)) =
      n * ∫ o in E, f (visits upper o) ∂P := by
  rw [integral_smul_measure,
    integral_map (measurable_visits upper).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- **Deterministic centered estimate.**  If the eligible counts of a sample
obey the rectangle bound with unit `U`, then for every monotone fit `F` and
every monotone level `w` the centered sum of the exact signed score difference
over the rows with local visit in `S` and partner in `V` is bounded through
`U`, the length of the value hull `[lo, hi]` of the band, the gap `g` between
hull and levels, and the mean `L¹` error of the fit on those rows. -/
theorem centered_levelset_of_counts (P : Measure Observation) [IsFiniteMeasure P] {n : ℕ}
    (row : Sample n) {U : ℝ} (hU : 0 ≤ U)
    (hcount : ∀ (upper : Bool) (X Y : Set ℝ), X.OrdConnected → Y.OrdConnected →
      |(∑ i, (eligible upper X Y).indicator (fun _ => (1 : ℝ)) (row i)) -
          n * P.real (eligible upper X Y)| ≤
        2 * Real.sqrt (n * P.real (eligible upper X Y) * U) + 5 * U)
    (upper : Bool) {S V : Set ℝ} (hS : S.OrdConnected) (hV : V.OrdConnected)
    {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w) {g lo hi : ℝ} (hg : 0 < g)
    (hlohi : lo ≤ hi) (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (hband : ∀ v ∈ V, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    |centeredCount P row ((eligible upper S V).indicator fun o =>
        (w (visits upper o).1 - F (visits upper o).2)⁻¹ -
          (w (visits upper o).1 - (visits upper o).2)⁻¹)| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (hi - lo) *
          (n * ∫ o in eligible upper S V,
            |F (visits upper o).2 - (visits upper o).2| ∂P)) +
        5 * U * (hi - lo)) := by
  classical
  have hEm : MeasurableSet (eligible upper S V) :=
    measurable_eligible upper hS.measurableSet hV.measurableSet
  have hvis : Measurable (visits upper) := measurable_visits upper
  let s : Finset (Fin n) := Finset.univ.filter fun i => row i ∈ eligible upper S V
  let q : Fin n → ℝ × ℝ := fun i => visits upper (row i)
  let ν : Measure (ℝ × ℝ) := (n : ℝ≥0∞) • (P.restrict (eligible upper S V)).map (visits upper)
  haveI : IsFiniteMeasure ((P.restrict (eligible upper S V)).map (visits upper)) :=
    Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure ν := Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have hψ : Measurable fun p : ℝ × ℝ => (w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹ :=
    ((hw.measurable.comp measurable_fst).sub (hF.measurable.comp measurable_snd)).inv.sub
      ((hw.measurable.comp measurable_fst).sub measurable_snd).inv
  have herr : Measurable fun p : ℝ × ℝ => |F p.2 - p.2| :=
    ((hF.measurable.comp measurable_snd).sub measurable_snd).abs
  have h₁ : ∀ i ∈ s, (q i).2 ∈ Icc lo hi ∧ F (q i).2 ∈ Icc lo hi := by
    intro i hi
    have hi' : row i ∈ eligible upper S V := (Finset.mem_filter.mp hi).2
    exact hband _ hi'.2.2
  have h₂ : ∀ᵐ p ∂ν, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi := by
    refine Measure.ae_smul_measure ?_ _
    have hmem : ∀ᵐ p ∂(P.restrict (eligible upper S V)).map (visits upper), p ∈ S ×ˢ V :=
      (ae_map_iff hvis.aemeasurable (p := fun p => p ∈ S ×ˢ V)
        (hS.measurableSet.prod hV.measurableSet)).mpr
        ((ae_restrict_mem hEm).mono fun o ho => ho.2)
    exact hmem.mono fun p hp => hband _ hp.2
  have hνreal : ∀ S' A : Set ℝ, S'.OrdConnected → A.OrdConnected →
      ν.real (S' ×ˢ A) = n * P.real (eligible upper (S ∩ S') (V ∩ A)) := by
    intro S' A hS' hA
    have hm : MeasurableSet (S' ×ˢ A) := hS'.measurableSet.prod hA.measurableSet
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_natCast, map_measureReal_apply hvis hm,
      measureReal_restrict_apply (hvis hm), inter_comm, eligible_inter]
  have hrect : ∀ S' A : Set ℝ, S'.OrdConnected → A.OrdConnected →
      |(∑ i ∈ s, (S' ×ˢ A).indicator (fun _ => (1 : ℝ)) (q i)) - ν.real (S' ×ˢ A)| ≤
        2 * Real.sqrt (U * ν.real (S' ×ˢ A)) + 5 * U := by
    intro S' A hS' hA
    have hsum : (∑ i ∈ s, (S' ×ˢ A).indicator (fun _ => (1 : ℝ)) (q i)) =
        ∑ i, (eligible upper (S ∩ S') (V ∩ A)).indicator (fun _ => (1 : ℝ)) (row i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← eligible_inter]
      by_cases hi : row i ∈ eligible upper S V
      · by_cases hq : visits upper (row i) ∈ S' ×ˢ A
        · have hmem : row i ∈ eligible upper S V ∩ visits upper ⁻¹' (S' ×ˢ A) := ⟨hi, hq⟩
          rw [if_pos hi, indicator_of_mem hq, indicator_of_mem hmem]
        · have hnot : row i ∉ eligible upper S V ∩ visits upper ⁻¹' (S' ×ˢ A) :=
            fun h => hq h.2
          rw [if_pos hi, indicator_of_not_mem hq, indicator_of_not_mem hnot]
      · have hnot : row i ∉ eligible upper S V ∩ visits upper ⁻¹' (S' ×ˢ A) :=
          fun h => hi h.1
        rw [if_neg hi, indicator_of_not_mem hnot]
    rw [hsum, hνreal S' A hS' hA]
    have h := hcount upper (S ∩ S') (V ∩ A) (hS.inter hS') (hV.inter hA)
    have e : U * (n * P.real (eligible upper (S ∩ S') (V ∩ A))) =
        n * P.real (eligible upper (S ∩ S') (V ∩ A)) * U := by ring
    rw [e]
    exact h
  have key := levelset_inequality_moving_sample s q hF hw hg hlohi hU hgap h₁ h₂ hrect
  have esum : (∑ i, (eligible upper S V).indicator (fun o =>
      (w (visits upper o).1 - F (visits upper o).2)⁻¹ -
        (w (visits upper o).1 - (visits upper o).2)⁻¹) (row i)) =
      ∑ i ∈ s, ((w (q i).1 - F (q i).2)⁻¹ - (w (q i).1 - (q i).2)⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : row i ∈ eligible upper S V
    · rw [if_pos hi, indicator_of_mem hi]
    · rw [if_neg hi, indicator_of_not_mem hi]
  have eint : (n : ℝ) * ∫ o, (eligible upper S V).indicator (fun o =>
      (w (visits upper o).1 - F (visits upper o).2)⁻¹ -
        (w (visits upper o).1 - (visits upper o).2)⁻¹) o ∂P =
      ∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂ν := by
    rw [integral_indicator hEm]
    exact (integral_rowLaw P upper (eligible upper S V) n hψ).symm
  have eerr : ∫ p, |F p.2 - p.2| ∂ν =
      n * ∫ o in eligible upper S V, |F (visits upper o).2 - (visits upper o).2| ∂P :=
    integral_rowLaw P upper (eligible upper S V) n herr
  unfold centeredCount
  rw [esum, eint, ← eerr]
  exact key

/-! ### The statement on the sample law -/

/-- **The centered estimate under the compact sampling law.**  Outside one
event of probability at most `12 / (n+1)^4`, simultaneously for both
orientations, all order-connected slabs `S` and partner bands `V` (any
endpoints, sample-dependent ones included), all nondecreasing fits `F` and all
nondecreasing levels `w`: the centered signed fitted-minus-oracle sum over the
middle rows with local visit in `S` and partner in `V` is at most
`g⁻² (2 √(u (hi - lo) · n ∫ |F - id|) + 5 u (hi - lo))`, where `[lo, hi]`
contains the band and its image, `g` is the distance from the levels to that
hull, and `u = 20 log (n + 1)`.  The fit enters only through its mean `L¹`
error on the rows of the cell. -/
theorem centered_levelset_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, j p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8 * M ≤ (n : ℝ) ^ 3) :
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4))
      (fun row => ∀ (upper : Bool) (S V : Set ℝ) (F w : ℝ → ℝ) (g lo hi : ℝ),
        S.OrdConnected → V.OrdConnected → Monotone F → Monotone w → 0 < g → lo ≤ hi →
        (∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|) →
        (∀ v ∈ V, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) →
        |centeredCount (observationLaw μ id) row ((eligible upper S V).indicator fun o =>
            (w (visits upper o).1 - F (visits upper o).2)⁻¹ -
              (w (visits upper o).1 - (visits upper o).2)⁻¹)| ≤
          (g ^ 2)⁻¹ * (2 * Real.sqrt (20 * Real.log ((n : ℝ) + 1) * (hi - lo) *
              (n * ∫ o in eligible upper S V,
                |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id)) +
            5 * (20 * Real.log ((n : ℝ) + 1)) * (hi - lo))) := by
  letI := observationLaw_probability μ validCDF_id
  have hU : 0 ≤ 20 * Real.log ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1)
  have hrect : LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12 / ((n : ℝ) + 1) ^ 4))
      (fun row => ∀ R : LEANEMP2.TaggedRectangle 3,
        |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (LEANJ4A.tagged (row i))) -
            n * ((observationLaw μ id).map LEANJ4A.tagged).real R.event| ≤
          2 * Real.sqrt (n * ((observationLaw μ id).map LEANJ4A.tagged).real R.event *
            (20 * Real.log ((n : ℝ) + 1))) + 5 * (20 * Real.log ((n : ℝ) + 1))) :=
    LEANJ4A.compact_rectangle_exception μ hj hμ hM₀ hM hn hlarge
  refine hrect.mono le_rfl ?_
  intro row hrow upper S V F w g lo hi hS hV hF hw hg hlohi hgap hband
  exact centered_levelset_of_counts (observationLaw μ id) row hU
    (fun up X Y hX hY => eligible_count_of_rectangles (observationLaw μ id) row hrow up hX hY)
    upper hS hV hF hw hg hlohi hgap hband

end

#print axioms ordConnected_hull
#print axioms exists_taggedRectangle
#print axioms eligible_count_of_rectangles
#print axioms centered_levelset_of_counts
#print axioms centered_levelset_exception

end GW.FG_GWC4
