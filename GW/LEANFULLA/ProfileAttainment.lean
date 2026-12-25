import GW.LEANFULLA.ProfileGrid

/-! Attainment of the finite-grid profile, including at a zero product. -/

open Filter Function MeasureTheory ProbabilityTheory Set

noncomputable section

namespace GW.LEANFULLA

open private jointCoord jointFeasible jointLikelihood jointLikelihood_eq
  jointFeasible_of_CDF exists_CDF_of_jointFeasible jointCoord_interior from GW.LEANFULLA.JointGrid

private def pinnedVectors {n : ℕ} (k : JointPattern n 1) (pin : Option ℝ) :
    Set (JointLabel n 1 → ℝ) :=
  {v | jointFeasible k v ∧ ∀ l ∈ pin, v (.inr 0) = l}

private theorem isCompact_pinnedVectors {n : ℕ} (k : JointPattern n 1) (pin : Option ℝ) :
    IsCompact (pinnedVectors k pin) := by
  have hK : pinnedVectors k pin = (univ.pi fun _ => Icc 0 1) ∩
      (⋂ i : JointLabel n 1, ⋂ j : JointLabel n 1, ⋂ _ : k.2 i j = true, {v : JointLabel n 1 → ℝ | v i ≤ v j}) ∩
      ⋂ l : ℝ, ⋂ _ : l ∈ pin, {v : JointLabel n 1 → ℝ | v (.inr 0) = l} := by
    ext v
    simp only [pinnedVectors, jointFeasible, mem_setOf_eq, mem_inter_iff, Set.mem_pi,
      mem_univ, true_implies, mem_iInter, and_assoc]
  rw [hK]
  apply IsCompact.inter_right _ (isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply (Sum.inr 0 : JointLabel n 1)) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j))

private theorem continuous_grid_likelihood {n : ℕ} (k : JointPattern n 1) :
    Continuous (jointLikelihood k) := by
  apply continuous_finset_prod
  intro i _
  split_ifs
  · exact continuous_apply _
  · exact (continuous_apply _).sub (continuous_apply _)
  · exact continuous_const.sub (continuous_apply _)

private theorem monotone_logLikelihood : Monotone logLikelihood := by
  intro p q hpq
  by_cases hp : 0 < p
  · have hq := hp.trans_le hpq
    simp only [logLikelihood, if_pos hp, if_pos hq, EReal.coe_le_coe_iff]
    exact (Real.log_le_log_iff hp hq).2 hpq
  · simp [logLikelihood,hp]

/-- A free or pinned grid optimum attains the log profile whenever its
feasible set is nonempty. It also maximizes the ordinary product. -/
theorem gridLogProfile_attains {n : ℕ} (k : JointPattern n 1) (pin : Option ℝ)
    (hp : ∀ l ∈ pin, l ∈ Icc (0 : ℝ) 1) :
    ∃ v ∈ pinnedVectors k pin,
      IsMaxOn (jointLikelihood k) (pinnedVectors k pin) v ∧
      gridLogProfile k pin = logLikelihood (jointLikelihood k v) := by
  have hne : (pinnedVectors k pin).Nonempty := by
    cases pin with
    | none =>
      exact ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl,zero_le_one⟩, fun _ _ _ => le_rfl⟩, by simp⟩
    | some l =>
      exact ⟨fun _ => l, ⟨fun _ => hp l (by simp), fun _ _ _ => le_rfl⟩, by simp⟩
  obtain ⟨v,hv,hm⟩ := (isCompact_pinnedVectors k pin).exists_isMaxOn hne
    (continuous_grid_likelihood k).continuousOn
  refine ⟨v,hv,hm,le_antisymm ?_ ?_⟩
  · apply sSup_le
    rintro _ ⟨u,hu,hu',rfl⟩
    exact monotone_logLikelihood (hm (show u ∈ pinnedVectors k pin from ⟨hu,hu'⟩))
  · exact le_sSup ⟨v,hv.1,hv.2,rfl⟩

/-- Every level in the CDF range has an ordinary pinned optimizer. -/
theorem pinnedProfile_attains {a b : ℝ} {n : ℕ} (w : Sample a b n)
    {t : ℝ} (ht : t ∈ Ioo a b) {l : ℝ} (hl : l ∈ Icc 0 1) :
    ∃ F, IsCDF F ∧ F t = l ∧ logLikelihood (likelihood w F) = pinnedProfile w t l := by
  obtain ⟨v,hv,_,hlog⟩ := gridLogProfile_attains (profilePattern w t) (some l)
    (by simpa using hl)
  obtain ⟨F,hF,he⟩ := exists_CDF_of_jointFeasible (ht.1.trans ht.2)
    (jointCoord_interior w (t := fun _ : Fin 1 => t) (fun _ => ht)) hv.1
  have hv' : F t = l := (congrFun he (.inr 0)).trans (hv.2 l (by simp))
  have hlike : jointLikelihood (profilePattern w t) v = likelihood w F := by
    rw [← he]
    exact jointLikelihood_eq _ _ F
  exact ⟨F,hF,hv', by rw [pinnedProfile_eq_grid w ht, hlog, hlike]⟩

#print axioms gridLogProfile_attains
#print axioms pinnedProfile_attains

end GW.LEANFULLA
