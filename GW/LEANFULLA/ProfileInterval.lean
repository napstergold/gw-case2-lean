import GW.LEANFULLA.ProfileAttainment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology

/-! A positive likelihood superlevel on the occupied grid projects to an interval. -/

open Filter Function MeasureTheory ProbabilityTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (cellMass)
open LEANFULLB (labelledMark labelledCoord)
open private jointCoord jointPattern jointFeasible jointLikelihood jointLikelihood_eq
  jointFeasible_of_CDF exists_CDF_of_jointFeasible jointCoord_interior from GW.LEANFULLA.JointGrid
open private pinnedVectors isCompact_pinnedVectors continuous_grid_likelihood
  from GW.LEANFULLA.ProfileAttainment

private def gridFactor {n : ℕ} (k : JointPattern n 1) (v : JointLabel n 1 → ℝ) (i : Fin n) : ℝ :=
  if k.1 i = 0 then v (.inl (i, false)) else
    if k.1 i = 1 then v (.inl (i, true)) - v (.inl (i, false)) else 1 - v (.inl (i, true))

private theorem gridFactor_cell {n : ℕ} (w : Fin n → LEANMIX.Cell) (t : Fin 1 → ℝ)
    (F : ℝ → ℝ) (i : Fin n) :
    gridFactor (jointPattern w t) (F ∘ jointCoord w t) i = cellMass F (w i) := by
  simp only [gridFactor, jointPattern, comp_apply, jointCoord, Sum.elim_inl]
  rcases w i with x | ⟨x,y⟩ | y <;>
    simp [labelledMark, labelledCoord, cellMass, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem occupiedCell_middle_order {a b x y : ℝ} (o : Observation a b)
    (h : occupiedCell o = .inr (.inl (x,y))) : x ≤ y := by
  rcases o with ⟨m,s,j⟩
  induction j using Fin.cases with
  | zero => simp [occupiedCell] at h
  | succ j =>
    induction j using Fin.lastCases with
    | last => simp only [occupiedCell, ← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last,
        Sum.inr.injEq, reduceCtorEq] at h
    | cast j =>
      simp only [occupiedCell, Fin.cases_succ, Fin.lastCases_castSucc,
        Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact (s.property.1 (Fin.castSucc_lt_succ j)).le

private theorem gridFactor_nonneg {a b t : ℝ} {n : ℕ} (w : Sample a b n) (ht : t ∈ Ioo a b)
    {v : JointLabel n 1 → ℝ} (hv : jointFeasible (profilePattern w t) v) (i : Fin n) :
    0 ≤ gridFactor (profilePattern w t) v i := by
  let x (_ : Fin 1) := t
  obtain ⟨F,hF,he⟩ := exists_CDF_of_jointFeasible (ht.1.trans ht.2)
    (jointCoord_interior w (t := x) (fun _ => ht)) hv
  rw [← he]
  change 0 ≤ gridFactor (jointPattern (occupiedCell ∘ w) x)
    (F ∘ jointCoord (occupiedCell ∘ w) x) i
  rw [gridFactor_cell]
  change 0 ≤ cellMass F (occupiedCell (w i))
  rcases h : occupiedCell (w i) with l | ⟨l,u⟩ | u
  · exact le_of_tendsto hF.2.2.1 ((eventually_le_atBot l).mono fun _ hz => hF.1 hz)
  · exact sub_nonneg.mpr (hF.1 (occupiedCell_middle_order (w i) h))
  · exact sub_nonneg.mpr (ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop u).mono fun _ hz => hF.1 hz))

private theorem gridFactor_combo {n : ℕ} (k : JointPattern n 1) (v w : JointLabel n 1 → ℝ)
    (a b : ℝ) (hab : a + b = 1) (i : Fin n) :
    gridFactor k (a • v + b • w) i = a * gridFactor k v i + b * gridFactor k w i := by
  unfold gridFactor
  split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · ring
  · nlinarith

private theorem convex_grid_superlevel {a b t : ℝ} {n : ℕ} (w : Sample a b n) (ht : t ∈ Ioo a b)
    {q : ℝ} (hq : 0 < q) :
    Convex ℝ (pinnedVectors (profilePattern w t) none ∩ {v | q ≤ jointLikelihood (profilePattern w t) v}) := by
  let k := profilePattern w t
  intro u hu v hv a b ha hb hab
  have hfu : jointFeasible k u := hu.1.1
  have hfv : jointFeasible k v := hv.1.1
  have hpu : 0 < ∏ i, gridFactor k u i := hq.trans_le hu.2
  have hpv : 0 < ∏ i, gridFactor k v i := hq.trans_le hv.2
  have hposu (i : Fin n) : 0 < gridFactor k u i :=
    lt_of_le_of_ne (gridFactor_nonneg w ht hfu i)
      ((Finset.prod_ne_zero_iff.mp hpu.ne' i (Finset.mem_univ i)).symm)
  have hposv (i : Fin n) : 0 < gridFactor k v i :=
    lt_of_le_of_ne (gridFactor_nonneg w ht hfv i)
      ((Finset.prod_ne_zero_iff.mp hpv.ne' i (Finset.mem_univ i)).symm)
  have hpos (i : Fin n) : 0 < gridFactor k (a • u + b • v) i := by
    rw [gridFactor_combo k u v a b hab]
    have hu := hposu i
    have hv := hposv i
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos hb' hv)
  refine ⟨⟨⟨?_,?_⟩, by simp⟩,?_⟩
  · intro i
    exact convex_Icc 0 1 (hfu.1 i) (hfv.1 i) ha hb hab
  · intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hfu.2 i j hij) ha)
      (mul_le_mul_of_nonneg_left (hfv.2 i j hij) hb)
  · have hprod : 0 < ∏ i, gridFactor k (a • u + b • v) i := Finset.prod_pos (fun i _ => hpos i)
    change q ≤ ∏ i, gridFactor k (a • u + b • v) i
    apply (Real.log_le_log_iff hq hprod).mp
    have hu' := (Real.log_le_log_iff hq hpu).mpr hu.2
    have hv' := (Real.log_le_log_iff hq hpv).mpr hv.2
    have hmass (i : Fin n) :
        a * Real.log (gridFactor k u i) + b * Real.log (gridFactor k v i) ≤
          Real.log (gridFactor k (a • u + b • v) i) := by
      rw [gridFactor_combo k u v a b hab]
      exact strictConcaveOn_log_Ioi.concaveOn.2 (hposu i) (hposv i) ha hb hab
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmass i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Real.log_prod _ _ (fun i _ => (hposu i).ne'),
      ← Real.log_prod _ _ (fun i _ => (hposv i).ne'),
      ← Real.log_prod _ _ (fun i _ => (hpos i).ne')] at hs
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hu' ha) (mul_le_mul_of_nonneg_left hv' hb)
    calc
      Real.log q = a * Real.log q + b * Real.log q := by
        rw [← add_mul, hab, one_mul]
      _ ≤ _ := hcomb.trans hs

private theorem ratio_le_iff_product {p q c : ℝ} (hp : 0 < p) :
    (logLikelihood p - logLikelihood q) + (logLikelihood p - logLikelihood q) ≤ (c : EReal) ↔
      Real.exp (Real.log p - c / 2) ≤ q := by
  by_cases hq : 0 < q
  · rw [logLikelihood, if_pos hp, logLikelihood, if_pos hq,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, ← Real.le_log_iff_exp_le hq]
    constructor <;> intro h <;> linarith
  · simp only [logLikelihood, if_pos hp, if_neg hq, EReal.coe_sub_bot, EReal.top_add_top,
      top_le_iff, EReal.coe_ne_top, false_iff]
    exact not_le_of_gt ((le_of_not_gt hq).trans_lt (Real.exp_pos _))

/-- For a finite nonnegative cutoff, every strict interior sample has a
nonempty closed likelihood-ratio confidence interval. -/
theorem confidenceSet_is_nonempty_Icc {a b t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hν : SmoothEventLaw a b ν f) (ht : t ∈ Ioo a b)
    {n : ℕ} (w : Sample a b n) {c : ℝ} (hc : 0 ≤ c) :
    ∃ l u : ℝ, l ≤ u ∧ confidenceSet w t c = Icc l u := by
  let k := profilePattern w t
  obtain ⟨v,hv,hm,hlog⟩ := gridLogProfile_attains k none (by simp)
  let p := jointLikelihood k v
  have hp : 0 < p := by
    let x (_ : Fin 1) := t
    have hF : IsCDF (cdf ν) := ⟨monotone_cdf ν,(cdf ν).right_continuous,
      tendsto_cdf_atBot ν,tendsto_cdf_atTop ν⟩
    have hfv := jointFeasible_of_CDF (occupiedCell ∘ w) x hF
    have he : jointLikelihood k (cdf ν ∘ jointCoord (occupiedCell ∘ w) x) = likelihood w (cdf ν) :=
      jointLikelihood_eq (occupiedCell ∘ w) x (cdf ν)
    exact (likelihood_truth_pos (ht.1.trans ht.2) hν w).trans_le (by
      rw [← he]
      exact hm (show cdf ν ∘ jointCoord (occupiedCell ∘ w) x ∈ pinnedVectors k none from ⟨hfv,by simp⟩))
  have hf : freeProfile w = logLikelihood p := (freeProfile_eq_grid w ht).trans hlog
  let q := Real.exp (Real.log p - c / 2)
  have hq : 0 < q := Real.exp_pos _
  have hqp : q ≤ p := (Real.le_log_iff_exp_le hp).1 (by linarith)
  let K := pinnedVectors k none ∩ {v | q ≤ jointLikelihood k v}
  let eval (u : JointLabel n 1 → ℝ) := u (.inr 0)
  have hne : K.Nonempty := ⟨v,hv,hqp⟩
  have hcompact : IsCompact K := (isCompact_pinnedVectors k none).inter_right
    (isClosed_le continuous_const (continuous_grid_likelihood k))
  have heval : Continuous eval := continuous_apply (Sum.inr 0 : JointLabel n 1)
  have himage : confidenceSet w t c = eval '' K := by
    ext l
    constructor
    · rintro ⟨hl,hr⟩
      obtain ⟨u,hu,_,hpin⟩ := gridLogProfile_attains k (some l) (by simpa using hl)
      have hpl : pinnedProfile w t l = logLikelihood (jointLikelihood k u) :=
        (pinnedProfile_eq_grid w ht l).trans hpin
      have hq' : q ≤ jointLikelihood k u := by
        unfold likelihoodRatio at hr
        rw [hf,hpl] at hr
        exact (ratio_le_iff_product hp).1 hr
      exact ⟨u,⟨⟨hu.1,by simp⟩, hq'⟩, hu.2 l (by simp)⟩
    · rintro ⟨u,hu,rfl⟩
      have hl : eval u ∈ Icc 0 1 := hu.1.1.1 (.inr 0)
      obtain ⟨v',_,hm',hpin⟩ := gridLogProfile_attains k (some (eval u)) (by simpa using hl)
      have hpl : pinnedProfile w t (eval u) = logLikelihood (jointLikelihood k v') :=
        (pinnedProfile_eq_grid w ht (eval u)).trans hpin
      refine ⟨hl,?_⟩
      unfold likelihoodRatio
      rw [hf,hpl]
      apply (ratio_le_iff_product hp).2
      exact hu.2.trans (hm' (show u ∈ pinnedVectors k (some (eval u)) from ⟨hu.1.1, by simp [eval]⟩))
  rw [himage]
  have hconn := ((convex_grid_superlevel w ht hq).isConnected hne).image _ heval.continuousOn
  have hcomp := hcompact.image heval
  obtain ⟨x,hx⟩ := hconn.nonempty
  refine ⟨sInf (eval '' K),sSup (eval '' K), ?_, eq_Icc_of_connected_compact hconn hcomp⟩
  exact (csInf_le hcomp.bddBelow hx).trans (le_csSup hcomp.bddAbove hx)

#print axioms confidenceSet_is_nonempty_Icc

end GW.LEANFULLA
