import GW.LEANFULLC.CombCommonTest
import GW.LEANFULLC.CombPopulationRow
import GW.LEANFULLC.CombPopulationR3
import GW.LEANFULLC.CombCollarFitting

/-! Compare the exact pairing with the weak score of the smooth test. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9
open private openRectangleBand openProfileRegion rectangle_open_range
  from GW.LEANFULLC.CombPopulationTest
open private comb_link_extension_bound from GW.LEANFULLC.CombPopulationLink

private theorem population_height {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {u : ℝ → ℝ} {V : ℝ}
    (hu : Measurable u) (hV : 0 ≤ V) (huB : ∀ x ∈ core i, |u x| ≤ V) (x : ℝ) :
    |combPopulationTest D i removed u x| ≤ 3*V := by
  have hcopy := h
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hpM : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hcore : |(core i).indicator u x| ≤ V := by
    by_cases hx : x ∈ core i <;> simp [hx,huB,hV]
  have hrect : |(openRectangleBand i).indicator
      (fun y => combLinkTest (combCoreLaw i) (fun _ => 10) u y /
        combLinkDiagonal i (fun _ => 10) y) x| ≤ V := by
    by_cases hx : x ∈ openRectangleBand i
    · rw [indicator_of_mem hx]
      apply comb_link_extension_bound i (P := 10) measurable_const hu (by norm_num) hV
        (fun _ _ => by norm_num) (fun _ _ => by norm_num) huB
      exact ⟨(rectangle_open_range hx).1.le, by linarith only [(rectangle_open_range hx).2]⟩
    · simp [hx,hV]
  have hprof : |(openProfileRegion D i ∩ removed).indicator
      (fun y => combLinkTest (combCoreLaw i) (D.peakAt i) u y /
        combLinkDiagonal i (D.peakAt i) y) x| ≤ V := by
    by_cases hx : x ∈ openProfileRegion D i ∩ removed
    · rw [indicator_of_mem hx]
      exact comb_link_extension_bound i hpM hu (by positivity : 0 ≤ 2/D.peakWidth) hV
        (fun y _ => (hpB (y-coreStart i)).1)
        (fun y _ => by
          change |D.peak (y-coreStart i)| ≤ _
          rw [abs_of_nonneg (hpB (y-coreStart i)).1]
          exact (hpB _).2)
        huB ⟨by linarith only [hx.1.2.1],hx.1.2.2.le⟩
    · simp [hx,hV]
  unfold combPopulationTest
  calc
    _ ≤ (V+V)+V := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hcore hrect)) hprof)
    _ = _ := by ring

private theorem comb_score_test_add (e a b : ℝ → ℝ) (z : ℝ × ℝ) :
    combVisitScore e (a+b) z = combVisitScore e a z + combVisitScore e b z := by
  simp only [combVisitScore,combLinearLinkScore,Pi.add_apply,div_eq_mul_inv]
  ring

/-- On the ordinary weighted fitting event, the pairing for the
smoothed restriction has just the collar cost and the R3 cost. -/
theorem comb_smoothed_pairing {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ K > (0:ℝ), ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
      μ.map visitPair = D.visitLaw →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {row : Sample n}, RectangleCounts μ row →
      ∀ {F u φ : ℝ → ℝ} {removed B : Set ℝ} {ε E V T : ℝ} {L : NNReal},
        F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ E →
        0 ≤ V → 0 ≤ T → ε ≤ 1/100 → B ⊆ combCollarRegion i ε →
        MeasurableSet B → MeasurableSet removed →
        Measurable u → LipschitzOnWith L u (core i) → (∀ x ∈ core i, |u x| ≤ V) →
        ContDiff ℝ 3 φ → φ 0 = 0 → φ 1 = 0 →
        (∀ j ≤ 3, ∀ x ∈ Icc (0:ℝ) 1, |iteratedDeriv j φ x| ≤ T) →
        (∀ x, |φ x| ≤ V) →
        (∀ x ∉ B, φ x = combPopulationTest D i removed u x) →
        let e := fun x => F x-x
        |(∫ x, e x * combUnregularizedApply D i removed u x ∂combCoreLaw i) -
          (∫ z, e z * combLinkTest (combCoreLaw i) (D.peakAt i) u z
            ∂(D.profileLink i).restrict removedᶜ)| ≤
          K*(V*Real.sqrt (volume.real B)*E) +
            2571*T*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  obtain ⟨K,hK,hKscore⟩ := comb_collar_score_of_fitting h i
  obtain ⟨_,_,hdensity⟩ := comb_density_bounds h
  refine ⟨4*K,by positivity,?_⟩
  intro μ hμprob hμ n hn row hrect F u φ removed B ε E V T L
    hF hE hV hT hε hB hBm hrem hu hLip huB hφ h₀ h₁ hφD hφB hagree e
  let e₀ := fun x : ℝ => max 0 (min 1 (F x))-x
  have he₀ : Measurable e₀ :=
    (measurable_const.max (measurable_const.min hF.1.1.measurable)).sub measurable_id
  have heB (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |e₀ x| ≤ 1 := by
    have hm : min 1 (F x) ≤ 1 := min_le_left _ _
    have hm₁ : max 0 (min 1 (F x)) ≤ 1 := max_le (by norm_num) hm
    have hm₀ : 0 ≤ max 0 (min 1 (F x)) := le_max_left _ _
    exact abs_le.mpr ⟨by dsimp [e₀]; linarith only [hx.2,hm₀],
      by dsimp [e₀]; linarith only [hx.1,hm₁]⟩
  have heEq (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : e₀ x = e x := by
    have hb := hF.1.2 x hx
    simp only [e₀,e,min_eq_right hb.2,max_eq_right hb.1]
  have hlip (x : ℝ) (hx : x ∈ core i) (y : ℝ) (hy : y ∈ core i) :
      |u x-u y| ≤ (L:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hLip.dist_le_mul x hx y hy
  obtain ⟨hpopI,hpop⟩ := comb_population_pairing D h i hrem he₀ hu
    (by norm_num) hV L.coe_nonneg heB huB hlip
  let ψ := combPopulationTest D i removed u
  let δ := φ - ψ
  have hψM : Measurable ψ := (comb_population_test_values h i hrem hu).1
  have hδB (x : ℝ) : |δ x| ≤ 4*V := by
    calc
      _ ≤ |φ x|+|ψ x| := abs_sub _ _
      _ ≤ V+3*V := add_le_add (hφB x) (population_height h i removed hu hV huB x)
      _ = _ := by ring
  have hδz (x : ℝ) (hx : x ∉ B) : δ x = 0 := by simp only [δ,Pi.sub_apply,hagree x hx,ψ,sub_self]
  obtain ⟨hδI,hδ⟩ := hKscore μ hμ hε hB hBm hF.1
    (hφ.continuous.measurable.sub hψM) hδB hδz hE
  have htri := comb_collar_pair_gap h i hε
  have hsEq : combVisitScore e₀ ψ =ᵐ[D.visitLaw] combVisitScore e ψ := by
    filter_upwards [htri] with z hz
    simp only [combVisitScore,heEq _ hz.1.1,heEq _ hz.1.2.1]
  have hcoreEq :
      (∫ x, e₀ x * combUnregularizedApply D i removed u x ∂combCoreLaw i) =
      (∫ x, e x * combUnregularizedApply D i removed u x ∂combCoreLaw i) := by
    apply integral_congr_ae
    filter_upwards [comb_core_ae i] with x hx
    have hr := comb_core_range hx
    rw [heEq x ⟨by linarith only [hr.1],by linarith only [hr.2]⟩]
  have hprofEq :
      (∫ z, e₀ z * combLinkTest (combCoreLaw i) (D.peakAt i) u z
        ∂(D.profileLink i).restrict removedᶜ) =
      (∫ z, e z * combLinkTest (combCoreLaw i) (D.peakAt i) u z
        ∂(D.profileLink i).restrict removedᶜ) := by
    apply integral_congr_ae
    filter_upwards [(comb_profile_ae h i).filter_mono (ae_mono Measure.restrict_le_self)] with z hz
    rw [heEq z ⟨by linarith only [hz.1],by linarith only [hz.2]⟩]
  change (∫ z, combVisitScore e₀ ψ z ∂D.visitLaw) = _ at hpop
  rw [integral_congr_ae hsEq, hcoreEq, hprofEq] at hpop
  have hadd : combVisitScore e φ = fun z => combVisitScore e ψ z + combVisitScore e δ z := by
    funext z
    rw [← comb_score_test_add]
    congr 1
    ext x
    simp [δ]
  have hscore := comb_visit_score_r3 μ (comb_density_measurable h)
    (fun z => (hdensity z).1) hμ hn hrect hF hE hφ h₀ h₁ hT hφD
  change |∫ z, combVisitScore e φ z ∂D.visitLaw| ≤ _ at hscore
  have hsplit : (∫ z, combVisitScore e φ z ∂D.visitLaw) =
      (∫ z, combVisitScore e ψ z ∂D.visitLaw) + (∫ z, combVisitScore e δ z ∂D.visitLaw) := by
    rw [hadd]
    exact integral_add (hpopI.congr hsEq) hδI
  rw [hsplit] at hscore
  rw [← hpop]
  have hd := abs_sub
    ((∫ z, combVisitScore e ψ z ∂D.visitLaw) + (∫ z, combVisitScore e δ z ∂D.visitLaw))
    (∫ z, combVisitScore e δ z ∂D.visitLaw)
  rw [add_sub_cancel_right] at hd
  calc
    _ ≤ _ := hd
    _ ≤ _ := add_le_add hscore hδ
    _ = _ := by ring

#print axioms comb_smoothed_pairing

end GW.LEANFULLC
