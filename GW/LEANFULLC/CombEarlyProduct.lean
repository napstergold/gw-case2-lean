import GW.LEANFULLC.CombEarlyPrefixMean
import Mathlib.Probability.Independence.Basic

/-! Restrict a conditional product to an ordered list of distinct ranks.
Functions of two disjoint rank sets are independent under this product. -/

open MeasureTheory ProbabilityTheory Finset Set

namespace GW.LEANFULLC

noncomputable section

theorem comb_early_product_projection {ι α Ω : Type*} [Fintype ι] [Fintype α]
    [MeasurableSpace Ω] (ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (e : α ↪ ι) :
    MeasurePreserving (fun (w : ι → Ω) (a : α) => w (e a))
      (Measure.pi ν) (Measure.pi fun a => ν (e a)) := by
  classical
  let p (i : ι) := i ∈ Set.range e
  letI : Fintype (Subtype p) := Subtype.fintype p
  let er : α ≃ Subtype p := Equiv.ofInjective e e.injective
  have hsplit : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Ω) p)
      (Measure.pi ν)
      ((Measure.pi fun i : Subtype p => ν i).prod (Measure.pi fun i : {i // ¬p i} => ν i)) :=
    measurePreserving_piEquivPiSubtypeProd ν p
  have hfst : MeasurePreserving Prod.fst
      ((Measure.pi fun i : Subtype p => ν i).prod (Measure.pi fun i : {i // ¬p i} => ν i))
      (Measure.pi fun i : Subtype p => ν i) := ⟨measurable_fst, by simp⟩
  have hreindex := (measurePreserving_piCongrLeft (fun i : Subtype p => ν i) er).symm
    (MeasurableEquiv.piCongrLeft (fun _ : Subtype p => Ω) er)
  have hproj : MeasurePreserving (fun (w : ι → Ω) (i : Subtype p) => w i)
      (Measure.pi ν) (Measure.pi fun i : Subtype p => ν i) := hfst.comp hsplit
  exact hreindex.comp hproj

theorem comb_early_indep_coordinates {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    iIndepFun (fun i (w : ι → Ω) => w i) (Measure.pi ν) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).2
  have he (i : ι) : (Measure.pi ν).map (fun w : ι → Ω => w i) = ν i := by
    classical
    let e : Unit ↪ ι := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
    have hp := comb_early_product_projection ν e
    have hi := measurePreserving_piUnique (fun _ : Unit => ν i)
    exact (hi.comp hp).map_eq
  change (Measure.pi ν).map id = Measure.pi fun i => (Measure.pi ν).map (fun w => w i)
  simp only [he, Measure.map_id]

/-- Agreement on the indicated rank sets suffices, even for a maximum
whose formula uses a larger ambient tuple. -/
theorem comb_early_indep_of_agree {ι Ω β γ : Type*} [Fintype ι] [MeasurableSpace Ω]
    [Inhabited Ω] [MeasurableSpace β] [MeasurableSpace γ]
    (ν : ι → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    {A B : Finset ι} (hAB : Disjoint A B)
    {X : (ι → Ω) → β} {Y : (ι → Ω) → γ} (hX : Measurable X) (hY : Measurable Y)
    (hXA : ∀ w w', (∀ i ∈ A, w i = w' i) → X w = X w')
    (hYB : ∀ w w', (∀ i ∈ B, w i = w' i) → Y w = Y w') :
    IndepFun X Y (Measure.pi ν) := by
  classical
  let fill (S : Finset ι) (w : S → Ω) (i : ι) := if hi : i ∈ S then w ⟨i,hi⟩ else default
  have hfill (S : Finset ι) : Measurable (fill S) := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ S
    · simpa only [fill,dif_pos hi] using (measurable_pi_apply (⟨i,hi⟩ : S) :
        Measurable (fun w : S → Ω => w ⟨i,hi⟩))
    · simpa only [fill,dif_neg hi] using (measurable_const (a := (default : Ω)) :
        Measurable (fun _ : S → Ω => (default : Ω)))
  have h := (comb_early_indep_coordinates ν).indepFun_finset A B hAB
    (fun i => measurable_pi_apply i)
  have h' := h.comp (hX.comp (hfill A)) (hY.comp (hfill B))
  have hx : X ∘ fill A ∘ (fun w (i : A) => w i) = X := by
    funext w
    exact hXA _ _ fun i hi => dif_pos hi
  have hy : Y ∘ fill B ∘ (fun w (i : B) => w i) = Y := by
    funext w
    exact hYB _ _ fun i hi => dif_pos hi
  exact hx ▸ hy ▸ h'

#print axioms comb_early_product_projection
#print axioms comb_early_indep_coordinates
#print axioms comb_early_indep_of_agree

end

end GW.LEANFULLC
