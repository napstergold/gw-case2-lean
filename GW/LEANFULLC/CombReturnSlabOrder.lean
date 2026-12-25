import GW.LEANFULLC.CombReturnSlabTransfer
import GW.LEANI2.Geometry

/-! The two slab orders depend only on the retained labels and second visits. -/

open MeasureTheory Set Function
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

/-- A backward order starts at or below the right cut. A forward
order starts strictly above the left cut. -/
def combReturnSlabSide (backward : Bool) (cut v : ℝ) : Prop :=
  if backward then v ≤ cut else cut < v

def combReturnSlabKey (backward : Bool) (v : ℝ) : ℝ :=
  if backward then -v else v

theorem comb_return_slab_key_injective (backward : Bool) :
    Injective (combReturnSlabKey backward) := by
  cases backward
  · exact injective_id
  · exact neg_injective

def combReturnSlabRows {n : ℕ} (backward : Bool) (cut : ℝ)
    (label : Fin n → Option (Fin 3)) (v : Fin n → ℝ) : Set (Fin n) :=
  {j | (label j).isSome ∧ v j ∈ combCheckpointBand ∧ combReturnSlabSide backward cut (v j)}

abbrev CombReturnSlabRank (n : ℕ) := Σ m : Fin (n+1), Fin m.val ↪ Fin n

def combReturnSlabOrder {n : ℕ} (backward : Bool) (cut : ℝ)
    (label : Fin n → Option (Fin 3)) (v : Fin n → ℝ) (r : CombReturnSlabRank n) : Prop :=
  range r.2 = combReturnSlabRows backward cut label v ∧
    StrictMono (fun j => combReturnSlabKey backward (v (r.2 j)))

theorem comb_return_slab_order_exists {n : ℕ} (backward : Bool) (cut : ℝ)
    (label : Fin n → Option (Fin 3)) (v : Fin n → ℝ)
    (hv : InjOn v (combReturnSlabRows backward cut label v)) :
    ∃ r, combReturnSlabOrder backward cut label v r := by
  classical
  let R := combReturnSlabRows backward cut label v
  let f : R → ℝ := fun j => combReturnSlabKey backward (v j)
  have hf : Injective f := fun a b hab =>
    Subtype.ext (hv a.2 b.2 (comb_return_slab_key_injective backward hab))
  let s := Finset.univ.image f
  have hs : s.card = Fintype.card R := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let e₁ : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  let e₂ : R ≃ s := Equiv.ofBijective
    (fun a => ⟨f a, Finset.mem_image_of_mem f (Finset.mem_univ a)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun b => by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.1 b.2
      exact ⟨a, Subtype.ext ha⟩⟩
  let e := e₁.trans e₂.symm
  have hm : s.card < n+1 := by
    rw [hs]
    exact Nat.lt_succ_of_le (by simpa using
      Fintype.card_le_of_injective (Subtype.val : R → Fin n) Subtype.val_injective)
  refine ⟨⟨⟨s.card, hm⟩, e.toEmbedding.trans (Function.Embedding.subtype R)⟩, ?_, ?_⟩
  · exact Set.ext fun j => ⟨fun ⟨a, ha⟩ => ha ▸ (e a).2,
      fun hj => ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)⟩⟩
  · intro a b hab
    have hkey (j : Fin s.card) : f (e j) = (e₁ j).1 :=
      congrArg Subtype.val (e₂.apply_symm_apply (e₁ j))
    change f (e a) < f (e b)
    rw [hkey, hkey]
    exact (s.orderEmbOfFin rfl).strictMono hab

/-- Once the range and direction are fixed, there is only one strictly
ordered enumeration. This is what makes the measurable strata disjoint. -/
theorem comb_return_slab_order_unique {n : ℕ} {backward : Bool} {cut : ℝ}
    {label : Fin n → Option (Fin 3)} {v : Fin n → ℝ} {r q : CombReturnSlabRank n}
    (hr : combReturnSlabOrder backward cut label v r)
    (hq : combReturnSlabOrder backward cut label v q) : r = q := by
  classical
  obtain ⟨a, e⟩ := r
  obtain ⟨b, g⟩ := q
  have hrg : range e = range g := hr.1.trans hq.1.symm
  have hn : a = b := by
    apply Fin.ext
    have he := Equiv.ofInjective e e.injective
    have hg := Equiv.ofInjective g g.injective
    rw [← Fintype.card_fin a.val, ← Fintype.card_fin b.val,
      Fintype.card_congr he, Fintype.card_congr hg]
    exact Fintype.card_congr (Equiv.setCongr hrg)
  subst b
  have hval : (fun j => combReturnSlabKey backward (v (e j))) =
      (fun j => combReturnSlabKey backward (v (g j))) := by
    apply (hr.2.range_inj hq.2).mp
    change range ((combReturnSlabKey backward ∘ v) ∘ e) =
      range ((combReturnSlabKey backward ∘ v) ∘ g)
    rw [range_comp, range_comp, hrg]
  have heg : e = g := by
    apply Function.Embedding.ext
    intro j
    obtain ⟨k, hk⟩ : e j ∈ range g := hrg ▸ mem_range_self j
    have hke : k = j := hq.2.injective (by rw [hk]; exact congrFun hval j)
    simpa [hke] using hk.symm
  subst g
  rfl

theorem measurableSet_combReturnSlabOrder {n : ℕ} (backward : Bool)
    (label : Fin n → Option (Fin 3)) (r : CombReturnSlabRank n) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | combReturnSlabOrder backward p.1 label p.2 r} := by
  have hcoord (j : Fin n) : Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hside (j : Fin n) :
      MeasurableSet {p : ℝ × (Fin n → ℝ) | combReturnSlabSide backward p.1 (p.2 j)} := by
    cases backward
    · exact measurableSet_lt measurable_fst (hcoord j)
    · exact measurableSet_le (hcoord j) measurable_fst
  have hkey (j : Fin n) : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      combReturnSlabKey backward (p.2 j)) := by
    cases backward
    · exact hcoord j
    · exact (hcoord j).neg
  have hrows (j : Fin n) : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      j ∈ combReturnSlabRows backward p.1 label p.2} :=
    (MeasurableSet.const _).inter (((hcoord j) measurableSet_Icc).inter (hside j))
  apply MeasurableSet.inter
  · change MeasurableSet {p : ℝ × (Fin n → ℝ) |
      range r.2 = combReturnSlabRows backward p.1 label p.2}
    simp only [Set.ext_iff, setOf_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ∈ range r.2
    · simpa only [hj, true_iff] using hrows j
    · simpa only [hj, false_iff] using (hrows j).compl
  · change MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i j : Fin r.1.val, i < j →
      combReturnSlabKey backward (p.2 (r.2 i)) < combReturnSlabKey backward (p.2 (r.2 j))}
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i : Fin r.1.val => MeasurableSet.iInter fun j : Fin r.1.val =>
      MeasurableSet.iInter fun _ : i < j => measurableSet_lt (hkey (r.2 i)) (hkey (r.2 j))

theorem comb_return_slab_order_ae_exists {D : CombDesign}
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ backward cut, ∃ r, combReturnSlabOrder backward cut
      (fun j => combReturnLabel D (w j)) (fun j => (visitPair (w j).1).2) r := by
  have hdist := LEANI2.ae_distinct_visits μ hμ n
  filter_upwards [hdist] with w hw backward cut
  exact comb_return_slab_order_exists backward cut _ _
    (fun i _ j _ hij => by
      by_contra hn
      exact hw i j hn 1 1 hij)

#print axioms comb_return_slab_key_injective
#print axioms comb_return_slab_order_exists
#print axioms comb_return_slab_order_unique
#print axioms measurableSet_combReturnSlabOrder
#print axioms comb_return_slab_order_ae_exists

end

end GW.LEANFULLC
