import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-! Finite products of conditional row laws and the corresponding
identity for the joint law of the observed and latent variables. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private def consEquiv (β : Type*) [MeasurableSpace β] (n : ℕ) :
    (Fin (n+1) → β) ≃ᵐ (β × (Fin n → β)) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => β) 0

/-- Independent draws from the row kernels at a common conditioning value. -/
def combReturnPiKernel : {n : ℕ} → (Fin n → Kernel α β) → Kernel α (Fin n → β)
  | 0, _ => Kernel.deterministic (fun _ i => i.elim0) measurable_const
  | n+1, κ =>
    ((κ 0).prod (combReturnPiKernel (fun i => κ i.succ))).map (consEquiv β n).symm

theorem comb_return_pi_kernel_apply {n : ℕ} (κ : Fin n → Kernel α β)
    (hκ : ∀ i, IsMarkovKernel (κ i)) (a : α) :
    combReturnPiKernel κ a = Measure.pi (fun i => κ i a) := by
  induction n generalizing a with
  | zero =>
    letI (i : Fin 0) := hκ i
    rw [combReturnPiKernel, Kernel.deterministic_apply]
    symm
    apply Measure.pi_eq
    intro s _
    have he : univ.pi s = univ := by simp [Set.eq_univ_iff_forall, Set.mem_pi]
    simp [he]
  | succ n ih =>
    letI (i : Fin (n+1)) := hκ i
    have hp v := ih (fun i => κ i.succ) (fun i => hκ i.succ) v
    haveI : IsMarkovKernel (combReturnPiKernel (fun i : Fin n => κ i.succ)) :=
      ⟨fun v => by
        rw [hp v]
        infer_instance⟩
    rw [combReturnPiKernel, Kernel.map_apply _ (consEquiv β n).symm.measurable,
      Kernel.prod_apply, hp a]
    exact ((measurePreserving_piFinSuccAbove (fun i => κ i a) (0 : Fin (n+1))).symm
      (consEquiv β n)).map_eq

theorem comb_return_pi_kernel_markov {n : ℕ} (κ : Fin n → Kernel α β)
    (hκ : ∀ i, IsMarkovKernel (κ i)) :
    IsMarkovKernel (combReturnPiKernel κ) := by
  letI (i : Fin n) := hκ i
  constructor
  intro a
  rw [comb_return_pi_kernel_apply κ hκ a]
  infer_instance

/-- Tonelli for products of row functions, with a separate finite
measure in each coordinate. -/
private theorem lintegral_rows {n : ℕ} (ν : Fin n → Measure α)
    [∀ i, IsFiniteMeasure (ν i)] (f : Fin n → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ a : Fin n → α, ∏ i, f i (a i) ∂Measure.pi ν) =
      ∏ i, ∫⁻ x, f i x ∂ν i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := consEquiv α n
    have he := (measurePreserving_piFinSuccAbove ν 0).symm e
    have htail : Measurable (fun a : Fin n → α => ∏ i, f i.succ (a i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    calc
      _ = ∫⁻ p : α × (Fin n → α), f 0 p.1 * (∏ i, f i.succ (p.2 i))
            ∂(ν 0).prod (Measure.pi (fun i => ν i.succ)) := by
        rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
        simp only [e, consEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
          Fin.succAbove_zero, cast_eq]
      _ = _ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable htail.aemeasurable,
          ih _ _ (fun i => hf i.succ), Fin.prod_univ_succ]

/-- The rearranged product of row joint laws disintegrates over the
vector of observed values, with product conditional law at that vector. -/
theorem comb_return_sample_series {n : ℕ} (ν : Fin n → Measure α)
    [∀ i, IsFiniteMeasure (ν i)] (κ : Fin n → Kernel α β)
    (hκ : ∀ i, IsMarkovKernel (κ i)) :
    (Measure.pi (fun i => (ν i).compProd (κ i))).map
        (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) =
      (Measure.pi ν).compProd (combReturnPiKernel
        (fun i => (κ i).comap (fun a : Fin n → α => a i) (measurable_pi_apply i))) := by
  letI (i : Fin n) := hκ i
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  let η (i : Fin n) := (κ i).comap (fun a : Fin n → α => a i) (measurable_pi_apply i)
  have hη (i : Fin n) : IsMarkovKernel (η i) := by dsimp [η]; infer_instance
  letI := comb_return_pi_kernel_markov η hη
  let P := (Measure.pi ν).compProd (combReturnPiKernel η)
  change (Measure.pi (fun i => (ν i).compProd (κ i))).map e = P
  suffices H : P.map e.symm = Measure.pi (fun i => (ν i).compProd (κ i)) by
    rw [← H, Measure.map_map e.measurable e.symm.measurable]
    simp
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : MeasurableSet (e.symm ⁻¹' univ.pi s) :=
    e.symm.measurable (MeasurableSet.univ_pi hs)
  change (Measure.pi ν).compProd (combReturnPiKernel η) (e.symm ⁻¹' univ.pi s) = _
  rw [Measure.compProd_apply hpre]
  have hsection (a : Fin n → α) :
      Prod.mk a ⁻¹' (e.symm ⁻¹' univ.pi s) =
        univ.pi (fun i => Prod.mk (a i) ⁻¹' s i) := by
    ext b
    rfl
  have hrow (i : Fin n) : Measurable (fun a => κ i a (Prod.mk a ⁻¹' s i)) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ i) (hs i)
  simp_rw [hsection, comb_return_pi_kernel_apply η hη, Measure.pi_pi, η, Kernel.comap_apply]
  rw [lintegral_rows ν _ hrow]
  simp_rw [Measure.compProd_apply (hs _)]

#print axioms comb_return_pi_kernel_apply
#print axioms comb_return_pi_kernel_markov
#print axioms comb_return_sample_series

end

end GW.LEANFULLC
