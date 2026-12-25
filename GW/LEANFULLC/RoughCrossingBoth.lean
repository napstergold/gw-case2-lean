import GW.LEANFULLC.RoughCrossing
import GW.LEANFULLC.PrefixReflection
import GW.LEANUNIF.Reflection
import GW.LEANINT8.Main

/-! The same local model gives both boundary crossings and the slab budget. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLC

open LEANFBALL LEANG1 LEANH4 LEANINT7 LEANINT8 LEANJ4A LEANJ5B LEANMIX LEANQR LEANTILT LEANUNIF
open private reflect_involutive from GW.LEANH4.Reflection
open private measurable_reflect_obs from GW.LEANJ5B.Reflection

private abbrev I := Icc (0 : ℝ) 1

noncomputable section

/-- The single original joint event also supplies the reflected joint
event. This keeps the final sampling premise on just the original law. -/
theorem rough_window_fitting_reflect (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hsym : ∀ x u, J (x,u) = J (u,x))
    {y D : ℝ} (h : WindowFittingAndTilt μ J y D) :
    WindowFittingAndTilt (μ.map reverseVisits) (fun p => J (1-p.2,1-p.1)) (1-y) D := by
  intro ε hε θ hθ
  obtain ⟨B,hB,K,hK,hball⟩ := h ε hε θ hθ
  refine ⟨B,hB,K,hK,?_⟩
  filter_upwards [hball] with n hn
  rw [← reflect_sample_law μ n]
  obtain ⟨bad,hbad,hgood,hmeasure⟩ := hn
  have hm : Measurable (@reflectSample n) :=
    measurable_pi_lambda _ fun i => measurable_reflect_obs.comp (measurable_pi_apply i)
  have hobs (o : Observation) : reflectObservation (reflectObservation o) = o := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change 1-(1-o.1.val i.rev.rev) = o.1.val i
      rw [Fin.rev_rev,sub_sub_cancel]
    · exact Fin.rev_rev _
  have hsample (s : Sample n) : reflectSample (reflectSample s) = s := by
    funext i
    exact hobs (s i)
  let E := reflectSample ⁻¹' bad
  refine ⟨E,hm hbad,?_ ,?_⟩
  · intro row hrow F hF
    have hF' := reflect_mem_fits hF
    obtain ⟨hballs,htilt⟩ := hgood (reflectSample row) hrow (reflectFit F) hF'
    have hR := weightedError_reflect μ hF'.1.1.measurable
    rw [reflect_involutive] at hR
    refine ⟨⟨hR.le.trans hballs.1,?_⟩,?_⟩
    · intro v hv
      have hv' : 1-v ∈ Icc (y-D) (y+D) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
      have hh := hballs.2 _ hv'
      unfold reflectFit at hh
      rw [sub_sub_cancel, show 1-F v-(1-v) = -(F v-v) by ring, abs_neg] at hh
      exact hh
    · let J' := fun p : ℝ × ℝ => J (1-p.2,1-p.1)
      have hsymmetric (k : ℝ × ℝ → ℝ) (hk : ∀ x u, k (x,u) = k (u,x)) :
          symmetricRow k = fun x u => k (x,u) := by
        funext x u
        unfold symmetricRow
        rcases le_total x u with hxu | hux
        · rw [min_eq_left hxu,max_eq_right hxu]
        · rw [min_eq_right hux,max_eq_left hux,hk u x]
      have hR' := radialTilt_reflect J (reflectFit F) y D (LEANI1.cutoff (5/12) n)
      change radialTilt (foldedRow (symmetricRow J') (reflectFit (reflectFit F)) (1-y)) D _ = _ at hR'
      rw [reflect_involutive,hsymmetric J hsym,hsymmetric J' (fun x u => hsym (1-u) (1-x))] at hR'
      change |radialTilt (foldedRow (fun x u => J' (x,u)) F (1-y)) D (LEANI1.cutoff (5/12) n) /
        (LEANI1.scale n*Real.log n)| ≤ θ
      rw [hR',neg_div,abs_neg]
      exact htilt
  · rw [Measure.map_apply hm (hm hbad)]
    have hEE : reflectSample ⁻¹' E = bad := by ext s; simp [E,hsample]
    rwa [hEE]

set_option maxHeartbeats 900000 in
/-- Reflect the strip and (R2) together with the fitted event, then pass
the two crossings and the slab comparison to the finite-row switch. -/
theorem rough_cut_budgets_of_probability_design
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y width v K C M : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hj : 0 < J (y,y))
    (hwidth : 0 < width) (hv : 0 < v)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-v) (y+v) → RowIntegralBound J x C) :
    FiniteRowCutBudgets μ y := by
  have hK : 0 < K := hj.trans_le (hcap (y,y) ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩).2
  obtain ⟨D,hD,hDw,hlo,hhi,hDv,hfit⟩ := rough_window_fitting_of_probability_design
    μ obs hJ hμ hsym hy hj hwidth hv hcap hreg hγ₀ hγ₁ hshift hR2
  have hR2₀ := hR2.mono fun x hx (h : x ∈ Icc (y-D) (y+D)) =>
    hx ⟨by linarith [h.1],by linarith [h.2]⟩
  have hright := rough_rightCrossings_of_fitting_and_tilt μ hJ hμ hsym
    hK hD hDw hγ₀ hj hcap hreg hR2₀ hlo hhi hfit
  have hslab := rough_slab_of_fitting_and_tilt μ hJ hμ hsym hK hD hDw hγ₀
    (continuousAt_holder_diagonal hy hwidth hγ₀ hreg) hcap hreg hR2₀ hlo hhi hfit
  let R (p : ℝ × ℝ) := (1-p.2,1-p.1)
  let J' := J ∘ R
  let μ' := μ.map reverseVisits
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  letI : IsProbabilityMeasure μ' := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hμ' : μ'.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hsym' (x u : ℝ) : J' (x,u) = J' (u,x) := hsym (1-u) (1-x)
  have hmem (x) (hx : x ∈ I) : 1-x ∈ I := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hcap' (p) (hp : p ∈ I ×ˢ I) : J' p ∈ Icc 0 K :=
    hcap (R p) ⟨hmem _ hp.2,hmem _ hp.1⟩
  have hstrip (p) (hp : p ∈ diagonalStrip width) : R p ∈ diagonalStrip width := by
    refine ⟨⟨hmem _ hp.1.2,hmem _ hp.1.1⟩,?_⟩
    change |(1-p.1)-(1-p.2)| ≤ width
    rw [show (1-p.1)-(1-p.2) = p.2-p.1 by ring]
    exact hp.2
  have hRdist (p q : ℝ × ℝ) : dist (R p) (R q) = dist p q := by
    simp only [R, Prod.dist_eq, Real.dist_eq]
    rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring, show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,
      abs_neg,abs_neg,max_comm]
  have hreg' : HolderOnWith A γ J' (diagonalStrip width) := by
    intro p hp q hq
    change edist (J (R p)) (J (R q)) ≤ _
    simpa only [edist_dist, hRdist] using hreg _ (hstrip _ hp) _ (hstrip _ hq)
  have hj' : 0 < J' (1-y,1-y) := by
    change 0 < J (1-(1-y),1-(1-y))
    rwa [sub_sub_cancel]
  have hR2' := ae_rowIntegralBound_reflect hJ hsym hR2₀
  rw [show 1-(y+D) = (1-y)-D by ring,show 1-(y-D) = (1-y)+D by ring] at hR2'
  have hleft := rough_rightCrossings_of_fitting_and_tilt μ' hJ' hμ' hsym'
    hK hD hDw hγ₀ hj' hcap' hreg' hR2' (by linarith) (by linarith)
    (rough_window_fitting_reflect μ hsym hfit)
  exact cut_budgets_of_crossings_and_slabs (weak_crossings_of_reflection μ hright hleft) hslab

#print axioms rough_window_fitting_reflect
#print axioms rough_cut_budgets_of_probability_design

end
end GW.LEANFULLC
