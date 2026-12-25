import GW.KMONL_5B.WindowLaw

/-! Finite common samples for transferring from a Poisson count to a
fixed count. A deterministic prefix also covers the whole band of
records used to bound the score change. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GW.LEANFULLB

open GW.KMONL_5B (Configuration markedPoisson)

noncomputable section

variable {α : Type*} [MeasurableSpace α]

private theorem map_iid_restrict {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (e : ι ↪ κ) :
    (Measure.pi fun _ : κ => P).map (fun x i => x (e i)) = Measure.pi fun _ : ι => P := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  let q (j : κ) : Set α := if hj : j ∈ range e then s ((Equiv.ofInjective e e.injective).symm ⟨j, hj⟩)
    else univ
  have hq (i : ι) : q (e i) = s i := by
    unfold q
    rw [dif_pos (mem_range_self i)]
    exact congrArg s ((Equiv.ofInjective e e.injective).symm_apply_apply i)
  have hm : Measurable (fun (x : κ → α) (i : ι) => x (e i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  have heq : (fun (x : κ → α) (i : ι) => x (e i)) ⁻¹' pi univ s = pi univ q := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro hx j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hq]
        exact hx i
      · rw [show q j = univ from dif_neg hj]
        exact mem_univ _
    · intro hx i
      simpa only [hq] using hx (e i)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), heq, Measure.pi_pi]
  calc
    (∏ j, P (q j)) = ∏ j ∈ Finset.univ.map e, P (q j) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnr : j ∉ range e := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [show q j = univ from dif_neg hnr, measure_univ]
    _ = ∏ i, P (s i) := by simp only [Finset.prod_map, hq]

/-- A random size and a row long enough for both sample prefixes. -/
abbrev CommonRows (α : Type*) (n : ℕ) := Σ m : ℕ, Fin (max n m) → α

private theorem measurable_common_mk (n m : ℕ) :
    Measurable (fun x : Fin (max n m) → α => (⟨m, x⟩ : CommonRows α n)) := by
  intro s hs
  exact (MeasurableSpace.measurableSet_iInf.mp hs) m

private theorem measurable_common_fun {n : ℕ} {β : Type*} [MeasurableSpace β]
    {f : CommonRows α n → β} (hf : ∀ m, Measurable fun x => f ⟨m, x⟩) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr (fun m => hf m hs)

/-- The common law uses the Poisson mass at each size and the iid row law
conditional on that size. -/
def commonCountLaw (P : Measure α) (rate : ℝ≥0) (n : ℕ) : Measure (CommonRows α n) :=
  Measure.sum fun m : ℕ => poissonPMF rate m •
    (Measure.pi fun _ : Fin (max n m) => P).map (Sigma.mk m)

def commonFixedRow {n : ℕ} (w : CommonRows α n) : Fin n → α :=
  fun i => w.2 (Fin.castLE (le_max_left n w.1) i)

def commonPoissonRow {n : ℕ} (w : CommonRows α n) : Configuration α :=
  ⟨w.1, fun i => w.2 (Fin.castLE (le_max_right n w.1) i)⟩

/-- The two projections have the ordinary iid and the Poissonized iid
laws, respectively, and agree at all indices they share. -/
theorem commonCountLaw_marginals (P : Measure α) [IsProbabilityMeasure P]
    (rate : ℝ≥0) (n : ℕ) :
    (commonCountLaw P rate n).map commonFixedRow = Measure.pi (fun _ : Fin n => P) ∧
    (commonCountLaw P rate n).map commonPoissonRow = markedPoisson rate P := by
  have hfixed : Measurable (@commonFixedRow α n) := measurable_common_fun fun m =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castLE (le_max_left n m) i)
  have hpoisson : Measurable (@commonPoissonRow α n) := measurable_common_fun fun m =>
    (GW.KMONL_5B.measurable_configuration_mk m).comp (measurable_pi_lambda _ fun i =>
      measurable_pi_apply (Fin.castLE (le_max_right n m) i))
  constructor
  · ext s hs
    rw [Measure.map_apply hfixed hs, commonCountLaw, Measure.sum_apply _ (hfixed hs)]
    simp only [Measure.smul_apply, smul_eq_mul]
    have hstratum (m : ℕ) : ((Measure.pi fun _ : Fin (max n m) => P).map (Sigma.mk m))
        (commonFixedRow ⁻¹' s) = Measure.pi (fun _ : Fin n => P) s := by
      rw [Measure.map_apply (measurable_common_mk n m) (hfixed hs)]
      let e := Fin.castLEEmb (le_max_left n m)
      have hm : Measurable (fun (x : Fin (max n m) → α) (i : Fin n) => x (e i)) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
      change (Measure.pi fun _ : Fin (max n m) => P) ((fun x i => x (e i)) ⁻¹' s) = _
      rw [← Measure.map_apply hm hs, map_iid_restrict P e]
    simp_rw [hstratum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · unfold commonCountLaw markedPoisson
    rw [Measure.map_sum hpoisson.aemeasurable]
    congr 1
    funext m
    let e := Fin.castLEEmb (le_max_right n m)
    have hm : Measurable (fun (x : Fin (max n m) → α) (i : Fin m) => x (e i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
    rw [Measure.map_smul, Measure.map_map hpoisson (measurable_common_mk n m)]
    change poissonPMF rate m • (Measure.pi fun _ : Fin (max n m) => P).map
      (Sigma.mk (β := fun j : ℕ => Fin j → α) m ∘ fun x i => x (e i)) = _
    rw [← Measure.map_map (GW.KMONL_5B.measurable_configuration_mk m) hm, map_iid_restrict P e]

/-- Any fixed prefix inside the deterministic band also has the iid law. -/
theorem commonCountLaw_prefix (P : Measure α) [IsProbabilityMeasure P]
    (rate : ℝ≥0) {k n : ℕ} (hk : k ≤ n) :
    (commonCountLaw P rate n).map (fun w i => commonFixedRow w (Fin.castLE hk i)) =
      Measure.pi (fun _ : Fin k => P) := by
  let e := Fin.castLEEmb hk
  have hf : Measurable (@commonFixedRow α n) := measurable_common_fun fun m =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castLE (le_max_left n m) i)
  have hm : Measurable (fun (x : Fin n → α) (i : Fin k) => x (e i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  change (commonCountLaw P rate n).map ((fun x i => x (e i)) ∘ commonFixedRow) = _
  rw [← Measure.map_map hm hf, (commonCountLaw_marginals P rate n).1, map_iid_restrict P e]

omit [MeasurableSpace α] in
/-- Below both cutoffs the two projected samples are the same record. -/
theorem commonCountLaw_shared_record {n k : ℕ} (w : CommonRows α n)
    (hn : k < n) (hm : k < w.1) : commonFixedRow w ⟨k, hn⟩ = (commonPoissonRow w).2 ⟨k, hm⟩ := rfl

#print axioms commonCountLaw_marginals
#print axioms commonCountLaw_prefix
#print axioms commonCountLaw_shared_record

end
end GW.LEANFULLB
