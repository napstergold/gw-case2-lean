import GW.LEANFULLC.CombPopulationInternal
import GW.LEANFULLC.CombPopulationTest

/-! The complete visit-law integral for the unsmoothed test in (S10.5). -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)

noncomputable section

set_option maxHeartbeats 600000 in
private theorem comb_outside_score_zero (D : CombDesign) (i : Fin 3) (removed : Set ℝ)
    (e v : ℝ → ℝ) :
    combVisitScore e (combPopulationTest D i removed v) =ᵐ[originalDesign 0 1 combOutsideComponent]
      fun _ => 0 := by
  let R : Set (ℝ × ℝ) :=
    (((Icc (0 : ℝ) (68/100) \ ⋃ j : Fin 3, core j) ∪ Icc (74/100) (75/100)) ×ˢ
        Icc (87/100) 1)
  have hR : MeasurableSet R :=
    (((measurableSet_Icc.diff (MeasurableSet.iUnion
      (fun j : Fin 3 => (show MeasurableSet (core j) from measurableSet_Icc)))).union
        measurableSet_Icc).prod measurableSet_Icc)
  have hweight : ENNReal.ofReal ∘ combOutsideComponent = R.indicator (fun _ => 1) := by
    funext z
    change ENNReal.ofReal (R.indicator (fun _ => (1:ℝ)) z) = _
    by_cases hz : z ∈ R <;> simp [hz]
  rw [originalDesign,hweight,withDensity_indicator hR]
  change _ =ᵐ[(((volume : Measure (ℝ × ℝ)).restrict (orderedTriangle 0 1)).restrict R).withDensity 1] _
  rw [withDensity_one]
  filter_upwards [ae_restrict_mem hR] with z hz
  obtain ⟨hf,hs⟩ := comb_population_test_outside D i removed v z hz
  simp [combVisitScore,combLinearLinkScore,hf,hs]

set_option maxHeartbeats 500000 in
/-- With the fixed rectangle eliminated and the profile restricted to
the specified eliminated set, only the chosen core contributes to the
population score. The component integrals expose each term in (S10.5). -/
theorem comb_population_components (D : CombDesign) (h : D.allowed) (i : Fin 3)
    {removed : Set ℝ} (hs : MeasurableSet removed)
    {e v : ℝ → ℝ} {E V L : ℝ} (he : Measurable e) (hv : Measurable v)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (heB : ∀ x ∈ Icc (0 : ℝ) 1, |e x| ≤ E)
    (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hLip : ∀ x ∈ core i, ∀ y ∈ core i, |v x-v y| ≤ L*|x-y|) :
    let f := combVisitScore e (combPopulationTest D i removed v)
    let ν := combCoreLaw i
    let rectangle := combRectangleLink i
    let profile := D.profileLink i
    let p := D.peakAt i
    let k := fun (x y : ℝ) => combInternalComponent D i (x,y)
    Integrable f D.visitLaw ∧
      (∫ z, f z ∂D.visitLaw) =
        (∫ x, e x * (combInternalDiagonal D i x * v x +
          ∫ y, k x y * ((v x-v y)/|x-y|) ∂ν) ∂ν) +
        ((∫ x, e x * combLinkRow (fun _ => 10) rectangle x * v x ∂ν) -
        (∫ x, e x * (∫ y, combSchurKernel i (fun _ => 10) rectangle x y * v y ∂ν) ∂ν)) +
        ((∫ x, e x * combLinkRow p profile x * v x ∂ν) -
        (∫ x, e x * (∫ y, combSchurKernel i p (profile.restrict removed) x y * v y ∂ν) ∂ν) -
        (∫ u, e u * combLinkTest ν p v u ∂profile.restrict removedᶜ)) := by
  classical
  intro f ν rectangle profile p k
  let φ := combPopulationTest D i removed v
  obtain ⟨hφ,hC,hR,hP⟩ := comb_population_test_values h i hs hv
  change Measurable φ at hφ
  let I := fun j => originalDesign 0 1 (combInternalComponent D j)
  let R := fun j => (((combCoreLaw j).withDensity (fun _ => (10:ℝ≥0∞))).prod (combRectangleLink j))
  let P := fun j => (((combCoreLaw j).withDensity (ENNReal.ofReal ∘ D.peakAt j)).prod (D.profileLink j))
  let O := originalDesign 0 1 combOutsideComponent
  have heC (j : Fin 3) (x : ℝ) (hx : x ∈ core j) : |e x| ≤ E :=
    heB x (Icc_subset_Icc (by norm_num) (by norm_num) (comb_core_range hx))
  have heU (u : ℝ) (hu : u ∈ Icc (68/100:ℝ) (87/100)) : |e u| ≤ E :=
    heB u (Icc_subset_Icc (by norm_num) (by norm_num) hu)
  have hp (j : Fin 3) : Measurable (D.peakAt j) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,_⟩ := h
    exact hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hpB (j : Fin 3) (x : ℝ) : D.peakAt j x ∈ Icc 0 (2/D.peakWidth) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := h
    exact hp _
  have hpeakWidth : 0 < D.peakWidth := h.2.2.2.2.2.1
  have h₁ : 0 ≤ 2/D.peakWidth := by positivity
  have hcore : ∀ x ∈ core i, φ x = v x := fun x hx => by simpa using hC i x hx
  have hrect : ∀ᵐ u ∂rectangle, φ u = (Set.univ : Set ℝ).indicator
      (fun u => combLinkTest ν (fun _ => 10) v u / combLinkDiagonal i (fun _ => 10) u) u := by
    simpa [φ,rectangle,ν] using hR i
  have hprofile : ∀ᵐ u ∂profile, φ u = removed.indicator
      (fun u => combLinkTest ν p v u / combLinkDiagonal i p u) u := by
    simpa [φ,profile,p,ν] using hP i
  haveI := comb_profile_finite h i
  have hI := comb_population_internal D h i he hv hE hV hL (heC i) hvB hLip hcore
  have hR' := comb_population_link i (comb_rectangle_ae i) MeasurableSet.univ
    (p := fun _ => 10) (P := 10) measurable_const he hv hφ (by norm_num) hE hV
    (by norm_num) (comb_link_profiles_normalized h i).2 (heC i) hvB heU hcore hrect
  have hP' := comb_population_link i (comb_profile_ae h i) hs (hp i) he hv hφ h₁ hE hV
    (fun x _ => hpB i x) (comb_link_profiles_normalized h i).1 (heC i) hvB heU hcore hprofile
  simp only [Function.comp_def, show ENNReal.ofReal (10:ℝ) = (10:ℝ≥0∞) by norm_num,
    Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure, sub_zero] at hR' 
  have hzeroV : Measurable (fun _ : ℝ => (0:ℝ)) := measurable_const
  have hothers (j : Fin 3) (hj : j ≠ i) :
      (Integrable f (I j) ∧ (∫ z, f z ∂(I j)) = 0) ∧
      (Integrable f (R j) ∧ (∫ z, f z ∂(R j)) = 0) ∧
      (Integrable f (P j) ∧ (∫ z, f z ∂(P j)) = 0) := by
    haveI := comb_profile_finite h j
    have hzC : ∀ x ∈ core j, φ x = (0:ℝ) := fun x hx => by simpa [hj] using hC j x hx
    have hzR : ∀ᵐ u ∂combRectangleLink j, φ u =
        (Set.univ : Set ℝ).indicator (fun u => combLinkTest (combCoreLaw j) (fun _ => 10)
          (fun _ => 0) u / combLinkDiagonal j (fun _ => 10) u) u := by
      simpa [combLinkTest,hj] using hR j
    have hzP : ∀ᵐ u ∂D.profileLink j, φ u =
        (Set.univ : Set ℝ).indicator (fun u => combLinkTest (combCoreLaw j) (D.peakAt j)
          (fun _ => 0) u / combLinkDiagonal j (D.peakAt j) u) u := by
      simpa [combLinkTest,hj] using hP j
    have hi := comb_population_internal D h j (V := 0) (L := 0) he hzeroV hE le_rfl le_rfl
      (heC j) (by simp) (by simp) hzC
    have hr := comb_population_link j (comb_rectangle_ae j) MeasurableSet.univ
      (p := fun _ => 10) (P := 10) (V := 0) measurable_const he hzeroV hφ (by norm_num) hE le_rfl
      (by norm_num) (comb_link_profiles_normalized h j).2 (heC j) (by simp) heU hzC hzR
    have hpr := comb_population_link j (comb_profile_ae h j) MeasurableSet.univ (V := 0)
      (hp j) he hzeroV hφ h₁ hE le_rfl (fun x _ => hpB j x)
      (comb_link_profiles_normalized h j).1 (heC j) (by simp) heU hzC hzP
    exact ⟨by simpa [I,f,φ] using And.intro hi.1 hi.2.1,
      by simpa [R,f,φ,Function.comp_def,combLinkTest] using hr,
      by simpa [P,f,φ,combLinkTest] using hpr⟩
  have hOae : f =ᵐ[O] fun _ => 0 := comb_outside_score_zero D i removed e v
  have hO : Integrable f O := (integrable_zero _ _ _).congr hOae.symm
  have hOeq : (∫ z, f z ∂O) = 0 := (integral_congr_ae hOae).trans (integral_zero _ _)
  have hsum (j : Fin 3) : Integrable f (I j) ∧ Integrable f (R j) ∧ Integrable f (P j) := by
    by_cases hj : j = i
    · subst j
      exact ⟨hI.1,hR'.1,hP'.1⟩
    · obtain ⟨ha,hb,hc⟩ := hothers j hj
      exact ⟨ha.1,hb.1,hc.1⟩
  have hsum' (j : Fin 3) : Integrable f (I j+R j+P j) :=
    (((hsum j).1).add_measure (hsum j).2.1).add_measure (hsum j).2.2
  have hall : Integrable f (∑ j : Fin 3, (I j+R j+P j)) :=
    integrable_finset_sum_measure.2 (fun j _ => hsum' j)
  have hlaw : D.visitLaw = (∑ j : Fin 3, (I j+R j+P j)) + O := comb_visit_law_components h
  refine ⟨hlaw ▸ hall.add_measure hO,?_⟩
  rw [hlaw,integral_add_measure hall hO,hOeq,add_zero,integral_finset_sum_measure (fun j _ => hsum' j),
    Finset.sum_eq_single i]
  · rw [integral_add_measure ((hsum i).1.add_measure (hsum i).2.1) (hsum i).2.2,
      integral_add_measure (hsum i).1 (hsum i).2.1]
    have heI : (∫ z, f z ∂(I i)) = _ := hI.2.1
    have heR : (∫ z, f z ∂(R i)) = _ := hR'.2
    have heP : (∫ z, f z ∂(P i)) = _ := hP'.2
    rw [heI,heR,heP]
  · intro j _ hj
    rw [integral_add_measure ((hsum j).1.add_measure (hsum j).2.1) (hsum j).2.2,
      integral_add_measure (hsum j).1 (hsum j).2.1, (hothers j hj).1.2, (hothers j hj).2.1.2,
      (hothers j hj).2.2.2]
    norm_num
  · simp

end

end GW.LEANFULLC
