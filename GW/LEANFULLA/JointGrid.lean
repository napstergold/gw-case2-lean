import GW.LEANFULLA.Experiment
import GW.LEANFULLB.FixedTruthOrderType

/-! The finite likelihood grid with all evaluation points included. -/

open Filter Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (Cell cellMass reducedLikelihood)
open LEANFULLB (VisitLabel labelledCoord labelledMark)
open private measurable_labelledCoord from GW.LEANFULLB.FixedTruthOrderType

abbrev JointLabel (n d : ℕ) := VisitLabel n ⊕ Fin d
abbrev JointPattern (n d : ℕ) := (Fin n → Fin 3) × (JointLabel n d → JointLabel n d → Bool)

private def jointCoord {n d : ℕ} (w : Fin n → Cell) (t : Fin d → ℝ) : JointLabel n d → ℝ :=
  Sum.elim (fun i => labelledCoord (w i.1) i.2) t

private def jointPattern {n d : ℕ} (w : Fin n → Cell) (t : Fin d → ℝ) : JointPattern n d :=
  (fun i => labelledMark (w i), fun i j => decide (jointCoord w t i ≤ jointCoord w t j))

private theorem measurable_jointPattern {n d : ℕ} (t : Fin d → ℝ) :
    Measurable (fun w : Fin n → Cell => jointPattern w t) := by
  have hm : Measurable labelledMark :=
    measurable_const.sumElim (measurable_const.sumElim measurable_const)
  have hc (i : JointLabel n d) : Measurable (fun w : Fin n → Cell => jointCoord w t i) := by
    rcases i with i | j
    · exact (measurable_labelledCoord i.2).comp (measurable_pi_apply i.1)
    · exact measurable_const
  refine (measurable_pi_lambda _ fun i => hm.comp (measurable_pi_apply i)).prodMk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  exact measurable_const.piecewise (measurableSet_le (hc i) (hc j)) measurable_const

private def jointFeasible {n d : ℕ} (k : JointPattern n d) (v : JointLabel n d → ℝ) : Prop :=
  (∀ i, v i ∈ Icc 0 1) ∧ ∀ i j, k.2 i j = true → v i ≤ v j

private def jointLikelihood {n d : ℕ} (k : JointPattern n d) (v : JointLabel n d → ℝ) : ℝ :=
  ∏ i : Fin n, if k.1 i = 0 then v (.inl (i, false)) else
    if k.1 i = 1 then v (.inl (i, true)) - v (.inl (i, false)) else 1 - v (.inl (i, true))

private def jointMaximizes {n d : ℕ} (k : JointPattern n d) (v : JointLabel n d → ℝ) : Prop :=
  jointFeasible k v ∧ ∀ u, jointFeasible k u → jointLikelihood k u ≤ jointLikelihood k v

private theorem jointLikelihood_eq {n d : ℕ} (w : Fin n → Cell) (t : Fin d → ℝ) (F : ℝ → ℝ) :
    jointLikelihood (jointPattern w t) (F ∘ jointCoord w t) = reducedLikelihood w F := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [jointPattern, comp_apply, jointCoord, Sum.elim_inl]
  rcases w i with x | ⟨x,y⟩ | y <;>
    simp [labelledMark, labelledCoord, cellMass, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem jointFeasible_of_CDF {n d : ℕ} (w : Fin n → Cell) (t : Fin d → ℝ)
    {F : ℝ → ℝ} (hF : IsCDF F) : jointFeasible (jointPattern w t) (F ∘ jointCoord w t) := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j h => hF.1 (of_decide_eq_true h)⟩
  · exact le_of_tendsto hF.2.2.1 ((eventually_le_atBot _).mono fun _ hx => hF.1 hx)
  · exact ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop _).mono fun _ hx => hF.1 hx)

private theorem exists_CDF_of_jointFeasible {n d : ℕ} {w : Fin n → Cell} {t : Fin d → ℝ}
    {a b : ℝ} (hab : a < b) (hcoord : ∀ i, jointCoord w t i ∈ Ioo a b)
    {v : JointLabel n d → ℝ} (hv : jointFeasible (jointPattern w t) v) :
    ∃ F, IsCDF F ∧ F ∘ jointCoord w t = v := by
  classical
  let g := jointCoord w t
  let V := Finset.univ.image g
  let e (x : ℝ) := if h : ∃ i, g i = x then v h.choose else 0
  have horder (i j : JointLabel n d) (h : g i ≤ g j) : v i ≤ v j :=
    hv.2 i j (decide_eq_true h)
  have he (i : JointLabel n d) : e (g i) = v i := by
    have h : ∃ j, g j = g i := ⟨i, rfl⟩
    rw [show e (g i) = v h.choose by simp only [e, dif_pos h]]
    exact le_antisymm (horder _ _ h.choose_spec.le) (horder _ _ h.choose_spec.ge)
  have hV (x : ℝ) : x ∈ V ↔ ∃ i, g i = x := by simp [V]
  obtain ⟨G, ⟨ν, hν, hG⟩, hGe⟩ := LEANFULLB.exists_cdf_eqOn_finset hab V
    (fun x hx => by obtain ⟨i,rfl⟩ := (hV x).mp hx; exact hcoord i)
    (F := e) (fun x hx y hy hxy => by
      obtain ⟨i,rfl⟩ := (hV x).mp hx
      obtain ⟨j,rfl⟩ := (hV y).mp hy
      rw [he,he]
      exact horder i j hxy)
    (fun x hx => by obtain ⟨i,rfl⟩ := (hV x).mp hx; rw [he]; exact hv.1 i)
  letI := hν
  have hcdf : IsCDF G := by
    rw [hG]
    exact ⟨ProbabilityTheory.monotone_cdf ν, (ProbabilityTheory.cdf ν).right_continuous,
      ProbabilityTheory.tendsto_cdf_atBot ν, ProbabilityTheory.tendsto_cdf_atTop ν⟩
  exact ⟨G, hcdf, funext fun i => (hGe ((hV _).mpr ⟨i,rfl⟩)).trans (he i)⟩

private theorem jointMaximizers_eq {a b : ℝ} {n d : ℕ} {w : Fin n → Cell} {t : Fin d → ℝ}
    (hab : a < b) (hcoord : ∀ i, jointCoord w t i ∈ Ioo a b) :
    (fun F => F ∘ jointCoord w t) '' maximizingFits reducedLikelihood w =
      {v | jointMaximizes (jointPattern w t) v} := by
  ext v
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨jointFeasible_of_CDF w t hF.1, fun u hu => ?_⟩
    obtain ⟨G,hG,rfl⟩ := exists_CDF_of_jointFeasible hab hcoord hu
    simpa only [jointLikelihood_eq] using hF.2 G hG
  · intro hv
    obtain ⟨F,hF,rfl⟩ := exists_CDF_of_jointFeasible hab hcoord hv.1
    refine ⟨F, ⟨hF, fun G hG => ?_⟩, rfl⟩
    simpa only [jointLikelihood_eq] using hv.2 _ (jointFeasible_of_CDF w t hG)

private theorem jointMaximizers_image {n d : ℕ} (w : Fin n → Cell) (t : Fin d → ℝ) :
    (fun F => F ∘ jointCoord w t) '' maximizingFits reducedLikelihood w =
      {v | jointMaximizes (jointPattern w t) v} := by
  obtain ⟨a,ha⟩ := (finite_range (jointCoord w t)).bddBelow
  obtain ⟨b,hb⟩ := (finite_range (jointCoord w t)).bddAbove
  apply jointMaximizers_eq (a := min a b - 1) (b := max a b + 1)
  · linarith [min_le_max (a := a) (b := b)]
  · intro j
    have hl := ha (mem_range_self j)
    have hu := hb (mem_range_self j)
    exact ⟨by linarith [min_le_left a b], by linarith [le_max_right a b]⟩

private theorem exists_jointMaximizer {n d : ℕ} (k : JointPattern n d) :
    ∃ v, jointMaximizes k v := by
  let K : Set (JointLabel n d → ℝ) := {v | jointFeasible k v}
  have hc : IsCompact K := by
    have hK : K = (univ.pi fun _ => Icc 0 1) ∩
        ⋂ i : JointLabel n d, ⋂ j : JointLabel n d, ⋂ _ : k.2 i j = true, {v | v i ≤ v j} := by
      ext v
      simp only [K, mem_setOf_eq, mem_inter_iff, Set.mem_pi, mem_univ, true_implies, mem_iInter, jointFeasible]
    rw [hK]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j))
  have hL : Continuous (jointLikelihood k) := by
    apply continuous_finset_prod
    intro i _
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).sub (continuous_apply _)
    · exact continuous_const.sub (continuous_apply _)
  obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨fun _ => 0, ⟨fun _ => ⟨le_rfl,zero_le_one⟩, fun _ _ _ => le_rfl⟩⟩
    hL.continuousOn
  exact ⟨v,hv,fun _ hu => hmax hu⟩

private theorem measurable_occupiedCell {a b : ℝ} :
    Measurable (occupiedCell : Observation a b → Cell) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  let get (s : OriginalSchedule a b m × Fin (m + 2)) : Cell := occupiedCell ⟨m,s⟩
  have hm (j : Fin (m + 1)) : Measurable fun s : OriginalSchedule a b m => s.val j :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  have he : Measurable get := by
    apply measurable_from_prod_countable
    intro j
    induction j using Fin.cases with
    | zero => exact measurable_inl.comp (hm 0)
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        simp only [get, occupiedCell, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last]
        exact measurable_inr.comp (measurable_inr.comp (hm (Fin.last m)))
      | cast j =>
        simp only [get, occupiedCell, Fin.cases_succ, Fin.lastCases_castSucc]
        exact measurable_inr.comp (measurable_inl.comp ((hm j.castSucc).prodMk (hm j.succ)))
  exact he hS

private theorem labelledCoord_occupiedCell {a b : ℝ} (o : Observation a b) (u : Bool) :
    labelledCoord (occupiedCell o) u ∈ Ioo a b := by
  rcases o with ⟨m,s,i⟩
  induction i using Fin.cases with
  | zero => exact s.property.2 0
  | succ i =>
    induction i using Fin.lastCases with
    | last => simpa only [occupiedCell, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last, labelledCoord] using s.property.2 (Fin.last m)
    | cast i =>
      cases u
      · simpa [occupiedCell, labelledCoord] using s.property.2 i.castSucc
      · simpa [occupiedCell, labelledCoord] using s.property.2 i.succ

private theorem jointCoord_interior {a b : ℝ} {n d : ℕ} (w : Sample a b n)
    {t : Fin d → ℝ} (ht : ∀ j, t j ∈ Ioo a b) (i : JointLabel n d) :
    jointCoord (occupiedCell ∘ w) t i ∈ Ioo a b := by
  rcases i with i | j
  · exact labelledCoord_occupiedCell (w i.1) i.2
  · exact ht j

/-- The ordinary likelihood has a maximizing interpolation on every sample. -/
theorem maximizingFits_nonempty {a b : ℝ} (hab : a < b) {n : ℕ} (w : Sample a b n) :
    (maximizingFits likelihood w).Nonempty := by
  let t : Fin 0 → ℝ := Fin.elim0
  obtain ⟨v,hv⟩ := exists_jointMaximizer (jointPattern (occupiedCell ∘ w) t)
  have h : v ∈ {v | jointMaximizes (jointPattern (occupiedCell ∘ w) t) v} := hv
  rw [← jointMaximizers_eq hab (jointCoord_interior w (fun j => Fin.elim0 j))] at h
  obtain ⟨F,hF,-⟩ := h
  exact ⟨F,hF⟩

/-- The occupied cells determine both events. The weak order records ties
between visits and targets as well as their order. -/
theorem measurableSet_joint_cell_fitting_events {n d : ℕ} (t x : Fin d → ℝ) :
    MeasurableSet {w : Fin n → Cell | ∀ F ∈ maximizingFits reducedLikelihood w, ∀ j, F (t j) ≤ x j} ∧
    MeasurableSet {w : Fin n → Cell | ∃ F ∈ maximizingFits reducedLikelihood w, ∀ j, F (t j) ≤ x j} := by
  let pat (w : Fin n → Cell) := jointPattern w t
  have hp : Measurable pat := measurable_jointPattern t
  let A : Set (JointPattern n d) := {k | ∀ v, jointMaximizes k v → ∀ j, v (.inr j) ≤ x j}
  let B : Set (JointPattern n d) := {k | ∃ v, jointMaximizes k v ∧ ∀ j, v (.inr j) ≤ x j}
  have he (w : Fin n → Cell) (F : ℝ → ℝ) :
      F ∈ maximizingFits reducedLikelihood w →
        jointMaximizes (pat w) (F ∘ jointCoord w t) := by
    intro hF
    change _ ∈ {v | jointMaximizes (pat w) v}
    rw [← jointMaximizers_image w t]
    exact ⟨F,hF,rfl⟩
  have hback (w : Fin n → Cell) (v : JointLabel n d → ℝ) (hv : jointMaximizes (pat w) v) :
      ∃ F ∈ maximizingFits reducedLikelihood w, F ∘ jointCoord w t = v := by
    change v ∈ {v | jointMaximizes (pat w) v} at hv
    rw [← jointMaximizers_image w t] at hv
    exact hv
  have ha : {w : Fin n → Cell | ∀ F ∈ maximizingFits reducedLikelihood w, ∀ j, F (t j) ≤ x j} = pat ⁻¹' A := by
    ext w
    constructor
    · intro hw v hv
      obtain ⟨F,hF,rfl⟩ := hback w v hv
      exact hw F hF
    · intro hw F hF
      exact hw _ (he w F hF)
  have hb : {w : Fin n → Cell | ∃ F ∈ maximizingFits reducedLikelihood w, ∀ j, F (t j) ≤ x j} = pat ⁻¹' B := by
    ext w
    constructor
    · rintro ⟨F,hF,hx⟩
      exact ⟨_, he w F hF, hx⟩
    · rintro ⟨v,hv,hx⟩
      obtain ⟨F,hF,rfl⟩ := hback w v hv
      exact ⟨F,hF,hx⟩
  rw [ha,hb]
  exact ⟨hp MeasurableSet.of_discrete, hp MeasurableSet.of_discrete⟩

/-- The two fitting events are measurable on the original schedules. -/
theorem measurableSet_joint_fitting_events {a b : ℝ} {n d : ℕ} (t x : Fin d → ℝ) :
    MeasurableSet {w : Sample a b n | ∀ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j} ∧
    MeasurableSet {w : Sample a b n | ∃ F ∈ maximizingFits likelihood w, ∀ j, F (t j) ≤ x j} := by
  have hrow : Measurable (fun w : Sample a b n => occupiedCell ∘ w) :=
    measurable_pi_lambda _ fun i => measurable_occupiedCell.comp (measurable_pi_apply i)
  obtain ⟨ha,hb⟩ := measurableSet_joint_cell_fitting_events (n := n) t x
  exact ⟨hrow ha, hrow hb⟩

#print axioms maximizingFits_nonempty
#print axioms measurableSet_joint_cell_fitting_events
#print axioms measurableSet_joint_fitting_events

end GW.LEANFULLA
