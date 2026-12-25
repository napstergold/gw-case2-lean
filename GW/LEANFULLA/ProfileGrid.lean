import GW.LEANFULLA.JointGrid

/-! Exact reduction of the free and pinned likelihood to the occupied grid. -/

open Filter Function MeasureTheory ProbabilityTheory Set

noncomputable section

namespace GW.LEANFULLA

open private jointCoord jointPattern jointFeasible jointLikelihood jointLikelihood_eq
  jointFeasible_of_CDF exists_CDF_of_jointFeasible jointCoord_interior measurable_jointPattern
  measurable_occupiedCell from GW.LEANFULLA.JointGrid

/-- The target has a single extra label in the profile grid. -/
def profilePattern {a b : ℝ} {n : ℕ} (w : Sample a b n) (t : ℝ) : JointPattern n 1 :=
  jointPattern (occupiedCell ∘ w) (fun _ => t)

def gridLogProfile {n : ℕ} (k : JointPattern n 1) (pin : Option ℝ) : EReal :=
  sSup {L | ∃ v, jointFeasible k v ∧ (∀ a ∈ pin, v (.inr 0) = a) ∧
    L = logLikelihood (jointLikelihood k v)}

private theorem logProfile_eq_grid {a b : ℝ} {n : ℕ} (w : Sample a b n)
    {t : ℝ} (ht : t ∈ Ioo a b) (pin : Option ℝ) :
    (⨆ F : {F : ℝ → ℝ // IsCDF F ∧ ∀ l ∈ pin, F t = l}, logLikelihood (likelihood w F)) =
      gridLogProfile (profilePattern w t) pin := by
  let row := occupiedCell ∘ w
  let x (_ : Fin 1) := t
  let k := profilePattern w t
  have hlike (F : ℝ → ℝ) : jointLikelihood k (F ∘ jointCoord row x) = likelihood w F :=
    jointLikelihood_eq row x F
  apply le_antisymm
  · apply iSup_le
    rintro ⟨F,hF,hpin⟩
    apply le_sSup
    refine ⟨F ∘ jointCoord row x, jointFeasible_of_CDF row x hF, hpin, ?_⟩
    rw [hlike]
  · apply sSup_le
    rintro _ ⟨v,hv,hpin,rfl⟩
    obtain ⟨F,hF,h⟩ := exists_CDF_of_jointFeasible (ht.1.trans ht.2)
      (jointCoord_interior w (t := x) (fun _ => ht)) hv
    have hpinF (l : ℝ) (hl : l ∈ pin) : F t = l :=
      (congrFun h (.inr 0)).trans (hpin l hl)
    rw [← h, hlike]
    exact le_iSup (fun F : {F : ℝ → ℝ // IsCDF F ∧ ∀ l ∈ pin, F t = l} =>
      logLikelihood (likelihood w F)) ⟨F,hF,hpinF⟩

/-- The free log likelihood and the one on the augmented grid agree. -/
theorem freeProfile_eq_grid {a b : ℝ} {n : ℕ} (w : Sample a b n) {t : ℝ}
    (ht : t ∈ Ioo a b) : freeProfile w = gridLogProfile (profilePattern w t) none := by
  rw [← logProfile_eq_grid w ht]
  apply le_antisymm
  · apply iSup_le
    intro F
    exact le_iSup (fun G : {G : ℝ → ℝ // IsCDF G ∧ ∀ l ∈ (none : Option ℝ), G t = l} =>
      logLikelihood (likelihood w G)) ⟨F,F.property, by simp⟩
  · apply iSup_le
    intro F
    exact le_iSup (fun G : {G : ℝ → ℝ // IsCDF G} => logLikelihood (likelihood w G)) ⟨F,F.property.1⟩

/-- The pinned identity includes levels at which all products are zero. -/
theorem pinnedProfile_eq_grid {a b : ℝ} {n : ℕ} (w : Sample a b n) {t : ℝ}
    (ht : t ∈ Ioo a b) (l : ℝ) :
    pinnedProfile w t l = gridLogProfile (profilePattern w t) (some l) := by
  rw [← logProfile_eq_grid w ht]
  apply le_antisymm
  · apply iSup_le
    intro F
    exact le_iSup (fun G : {G : ℝ → ℝ // IsCDF G ∧ ∀ a ∈ (some l : Option ℝ), G t = a} =>
      logLikelihood (likelihood w G)) ⟨F,F.property.1,by simpa using F.property.2⟩
  · apply iSup_le
    intro F
    exact le_iSup (fun G : {G : ℝ → ℝ // IsCDF G ∧ G t = l} => logLikelihood (likelihood w G))
      ⟨F,F.property.1,F.property.2 l (by simp)⟩

/-- A fixed-level likelihood ratio is a function of the finite order pattern. -/
theorem measurable_fixed_likelihoodRatio {a b : ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo a b) (l : ℝ) :
    Measurable (fun w : Sample a b n => likelihoodRatio w t l) := by
  let z (k : JointPattern n 1) :=
    (gridLogProfile k none - gridLogProfile k (some l)) +
      (gridLogProfile k none - gridLogProfile k (some l))
  have hp : Measurable (fun w : Sample a b n => profilePattern w t) :=
    (measurable_jointPattern _).comp
      (measurable_pi_lambda _ fun i => measurable_occupiedCell.comp (measurable_pi_apply i))
  convert (measurable_of_finite z).comp hp using 1
  funext w
  simp only [likelihoodRatio, freeProfile_eq_grid w ht, pinnedProfile_eq_grid w ht, z, comp_apply]

/-- The true pin has finite log likelihood on every strict interior sample. -/
theorem bot_lt_true_pinnedProfile {a b t : ℝ} (ht : t ∈ Ioo a b)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f)
    {n : ℕ} (w : Sample a b n) :
    ⊥ < pinnedProfile w t (cdf ν t) := by
  have hc : IsCDF (cdf ν) :=
    ⟨monotone_cdf ν,(cdf ν).right_continuous,tendsto_cdf_atBot ν,tendsto_cdf_atTop ν⟩
  have hpos := likelihood_truth_pos (ht.1.trans ht.2) hν w
  have hp : ⊥ < logLikelihood (likelihood w (cdf ν)) := by
    rw [logLikelihood, if_pos hpos]
    exact EReal.bot_lt_coe _
  exact hp.trans_le (le_iSup
    (fun G : {G : ℝ → ℝ // IsCDF G ∧ G t = cdf ν t} => logLikelihood (likelihood w G))
    ⟨cdf ν,hc,rfl⟩)

#print axioms freeProfile_eq_grid
#print axioms pinnedProfile_eq_grid
#print axioms measurable_fixed_likelihoodRatio
#print axioms bot_lt_true_pinnedProfile

end GW.LEANFULLA
