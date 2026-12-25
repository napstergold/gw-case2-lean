import GW.LEANFULLC.CombReturnSlabOrder

/-! Measurable crossings for the ordinary sample, with no choice of fit. -/

open MeasureTheory Set Function
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private measurable_combReturnPrefixProcess_joint from GW.LEANFULLC.CombReturnSlabTransfer

noncomputable section

private def slabLabel {n : ℕ} (l : Fin n → Option (Fin 3))
    (r : CombReturnSlabRank n) (j : Fin r.1.val) : Fin 3 :=
  (l (r.2 j)).getD 0

private def slabOrderStratum {n : ℕ} (D : CombDesign) (backward : Bool) (cut : ℝ)
    (l : Fin n → Option (Fin 3)) (r : CombReturnSlabRank n) : Set (Sample n) :=
  {w | (∀ j, combReturnLabel D (w j) = l j) ∧
    combReturnSlabOrder backward cut l (fun j => (combReturnObserved (w j)).1) r}

private def slabPrefixCrosses {n : ℕ} (D : CombDesign) (x : ℝ) (H : ℕ)
    (l : Fin n → Option (Fin 3)) (r : CombReturnSlabRank n) (w : Sample n) : Prop :=
  ∃ k : Fin (r.1.val+1), H ≤ k.val ∧ ∃ which : Option (Fin 3), (k.val : ℝ)*(x/12) ≤
    combReturnPrefixProcess D which (slabLabel l r)
      (fun j => (combReturnObserved (w (r.2 j))).1) k
      (fun j => (combReturnObserved (w (r.2 j))).2)

def combReturnSlabCrossing {n : ℕ} (D : CombDesign) (backward : Bool) (cut x : ℝ) (H : ℕ) :
    Set (Sample n) :=
  ⋃ a : (Fin n → Option (Fin 3)) × CombReturnSlabRank n,
    slabOrderStratum D backward cut a.1 a.2 ∩ {w | slabPrefixCrosses D x H a.1 a.2 w}

/-- A crossing in an actual ordered prefix belongs to the sample event. -/
theorem comb_return_slab_crossing_mem {n : ℕ} (D : CombDesign) (backward : Bool)
    {cut x : ℝ} {H : ℕ} {w : Sample n} {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder backward cut (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r) {k : Fin (r.1.val+1)}
    (hk : H ≤ k.val) (which : Option (Fin 3))
    (hcross : (k.val : ℝ)*(x/12) ≤ combReturnPrefixProcess D which
      (fun j => (combReturnLabel D (w (r.2 j))).getD 0)
      (fun j => (combReturnObserved (w (r.2 j))).1) k
      (fun j => (combReturnObserved (w (r.2 j))).2)) :
    w ∈ combReturnSlabCrossing D backward cut x H :=
  mem_iUnion.2 ⟨⟨fun j => combReturnLabel D (w j), r⟩,
    ⟨fun _ => rfl, hr⟩, k, hk, which, hcross⟩

private theorem measurableSet_slabOrderStratum_preimage {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : CombDesign} (h : D.allowed) (backward : Bool)
    {cut : Ω → ℝ} {w : Ω → Sample n} (hc : Measurable cut) (hw : Measurable w)
    (l : Fin n → Option (Fin 3)) (r : CombReturnSlabRank n) :
    MeasurableSet {p | w p ∈ slabOrderStratum D backward (cut p) l r} := by
  have hrow (j : Fin n) : Measurable (fun p => w p j) := (measurable_pi_apply j).comp hw
  apply MeasurableSet.inter
  · change MeasurableSet {p | ∀ j, combReturnLabel D (w p j) = l j}
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro j
    letI : MeasurableSpace (Option (Fin 3)) := ⊤
    exact hrow j (measurable_combReturnLabel h (by trivial : MeasurableSet {l j}))
  · exact (hc.prodMk (measurable_pi_iff.2 fun j =>
      (measurable_combReturnObserved.fst.comp (hrow j))))
      (measurableSet_combReturnSlabOrder backward l r)

set_option maxHeartbeats 1600000 in
/-- The radius and cut can vary measurably with the sample or with
other integration variables. The minimum prefix length may vary as well. -/
theorem measurableSet_combReturnSlabCrossing_preimage {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : CombDesign} (h : D.allowed) (backward : Bool)
    {cut x : Ω → ℝ} {H : Ω → ℕ} {w : Ω → Sample n}
    (hc : Measurable cut) (hx : Measurable x) (hH : Measurable H) (hw : Measurable w) :
    MeasurableSet {p | w p ∈ combReturnSlabCrossing D backward (cut p) (x p) (H p)} := by
  classical
  simp only [combReturnSlabCrossing, mem_iUnion, mem_inter_iff, mem_setOf_eq, setOf_exists]
  apply MeasurableSet.iUnion
  rintro ⟨l, r⟩
  apply (measurableSet_slabOrderStratum_preimage h backward hc hw l r).inter
  have hrec (j : Fin r.1.val) :
      Measurable (fun p => combReturnObserved (w p (r.2 j))) :=
    measurable_combReturnObserved.comp ((measurable_pi_apply (r.2 j)).comp hw)
  let record (p : Ω) : (Fin r.1.val → ℝ) × (Fin r.1.val → ℝ × Bool) :=
    (fun j => (combReturnObserved (w p (r.2 j))).1,
      fun j => (combReturnObserved (w p (r.2 j))).2)
  have hvec : Measurable record := (measurable_pi_iff.2 fun j => (hrec j).fst).prodMk
    (measurable_pi_iff.2 fun j => (hrec j).snd)
  change MeasurableSet {p | ∃ k : Fin (r.1.val+1), H p ≤ k.val ∧
    ∃ which : Option (Fin 3), (k.val : ℝ)*(x p/12) ≤
      combReturnPrefixProcess D which (slabLabel l r) (record p).1 k (record p).2}
  simp only [setOf_exists, setOf_and]
  apply MeasurableSet.iUnion
  intro k
  apply (measurableSet_le hH (measurable_const : Measurable (fun _ : Ω => k.val))).inter
  apply MeasurableSet.iUnion
  intro which
  have hleft : Measurable (fun p : Ω => (k.val : ℝ)*(x p/12)) :=
    measurable_const.mul (hx.div_const 12)
  have hright : Measurable (fun p : Ω =>
      combReturnPrefixProcess D which (slabLabel l r) (record p).1 k (record p).2) :=
    (measurable_combReturnPrefixProcess_joint D which (slabLabel l r) k).comp hvec
  exact measurableSet_le hleft hright

/-- The two choices of direction each cost one conditional tail bound.
The number of possible visit orders does not enter the bound. -/
theorem comb_return_slab_crossing_probability {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n H : ℕ} (hH : 0 < H) (backward : Bool) (cut : ℝ) {x : ℝ} (hx : 0 < x) :
    sampleLaw μ id n (combReturnSlabCrossing D backward cut x H) ≤
      ENNReal.ofReal (240*Real.exp (-((H : ℝ)*x^2/518400))) := by
  classical
  let ι := (Fin n → Option (Fin 3)) × CombReturnSlabRank n
  let S (a : ι) := slabOrderStratum D backward cut a.1 a.2
  let E (a : ι) := S a ∩ {w | slabPrefixCrosses D x H a.1 a.2 w}
  let c := ENNReal.ofReal (240*Real.exp (-((H : ℝ)*x^2/518400)))
  have hS (a : ι) : MeasurableSet (S a) :=
    measurableSet_slabOrderStratum_preimage h backward measurable_const measurable_id a.1 a.2
  have hdis : Pairwise (Disjoint on S) := by
    rintro ⟨l, r⟩ ⟨l', r'⟩ hne
    apply Set.disjoint_left.2
    intro w hw hw'
    have eq : l = l' := funext fun j => (hw.1 j).symm.trans (hw'.1 j)
    subst l'
    exact hne (Prod.ext rfl (comb_return_slab_order_unique hw.2 hw'.2))
  have hE (a : ι) : sampleLaw μ id n (E a) ≤ c * sampleLaw μ id n (S a) := by
    obtain ⟨l, r⟩ := a
    let B : Set (Fin n → ℝ) := {v | combReturnSlabOrder backward cut l v r}
    have hB : MeasurableSet B :=
      (measurable_const.prodMk measurable_id) (measurableSet_combReturnSlabOrder backward l r)
    have hb (v : Fin n → ℝ) (hv : v ∈ B) (j : Fin r.1.val) :
        v (r.2 j) ∈ combCheckpointBand :=
      ((show combReturnSlabOrder backward cut l v r from hv).1 ▸ mem_range_self j).2.1
    by_cases hlabel : ∀ j : Fin r.1.val, l (r.2 j) = some (slabLabel l r j)
    · have hz (w : Sample n) (j : Fin r.1.val) :
          (combReturnSampleRecord (l (r.2 j)) (w (r.2 j))).2 =
          (combReturnObserved (w (r.2 j))).2 := by
        rw [hlabel j]
        rfl
      have hu (w : Sample n) (j : Fin n) :
          (combReturnSampleRecord (l j) (w j)).1 = (combReturnObserved (w j)).1 := rfl
      have hEq : E (l,r) = {w | (∀ j, combReturnLabel D (w j) = l j) ∧
          (fun j => (combReturnObserved (w j)).1) ∈ B ∧ slabPrefixCrosses D x H l r w} := by
        ext w
        exact and_assoc
      rw [hEq]
      simpa only [S, slabOrderStratum, slabPrefixCrosses, hu, hz, B, c] using
        comb_return_slab_rank_stratum h μ hμ l r.2 (slabLabel l r) hlabel hB hb hH hx
    · have hSempty : S (l,r) = ∅ := by
        apply Set.subset_empty_iff.1
        intro w hw
        apply hlabel
        intro j
        have hm : r.2 j ∈ combReturnSlabRows backward cut l
            (fun j => (combReturnObserved (w j)).1) := hw.2.1 ▸ mem_range_self j
        have hsome : (l (r.2 j)).isSome := hm.1
        cases hj : l (r.2 j) with
        | none => simp [hj] at hsome
        | some i => simp [slabLabel, hj]
      simp [E, hSempty]
  letI := sampleLaw_probability μ validCDF_id n
  exact (comb_return_slab_union_strata hS hdis hE).trans
    (by simpa only [measure_univ, mul_one] using
      mul_le_mul_left' (measure_mono (μ := sampleLaw μ id n) (subset_univ (⋃ a, S a))) c)

#print axioms comb_return_slab_crossing_mem
#print axioms measurableSet_combReturnSlabCrossing_preimage
#print axioms comb_return_slab_crossing_probability

end

end GW.LEANFULLC
