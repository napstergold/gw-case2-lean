import GW.LEANFULLC.CombResolvedPairing
import GW.LEANFULLC.CombFittingIntegrals
import GW.LEANFULLC.CombOperatorError

/-! The finite-sample estimate behind (S10.7). -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9
open private actual_schur_measurable from GW.LEANFULLC.CombRegularized
open private core_value_bound from GW.LEANFULLC.CombRegularizedBounds
open private bumpAt_measurable from GW.LEANFULLC.CombNormalization
open private comb_link_test_bound from GW.LEANFULLC.CombPopulationLink

private theorem operator_aestronglyMeasurable {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (R : Set ℝ) {u : ℝ → ℝ} (hu : Measurable u) :
    AEStronglyMeasurable (combUnregularizedApply D i R u) (combCoreLaw i) := by
  have hSchur : Measurable (fun z : ℝ × ℝ => combEliminatedKernel D i R z.1 z.2 * u z.2) :=
    (actual_schur_measurable h i R).mul (hu.comp measurable_snd)
  have hb := bumpAt_measurable h i
  have hInternal : Measurable (fun z : ℝ × ℝ =>
      combInternalComponent D i z * ((u z.1-u z.2)/|z.1-z.2|)) := by
    refine (measurable_const.mul ((hb.comp measurable_fst).mul (hb.comp measurable_snd))).mul ?_
    exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).div
      (measurable_fst.sub measurable_snd).abs
  exact (((comb_core_diagonal_continuous h i).aestronglyMeasurable
    (show MeasurableSet (core i) from measurableSet_Icc)).mul hu.aestronglyMeasurable).sub
      hSchur.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable |>.add
      hInternal.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

private theorem integral_pair_difference {μ : Measure ℝ} {e f g : ℝ → ℝ} {C K : ℝ}
    (he : Measurable e) (heI : Integrable (fun x => |e x|) μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hgB : ∀ᵐ x ∂μ, |g x| ≤ K) (hD : ∀ᵐ x ∂μ, |f x-g x| ≤ C) :
    |(∫ x, e x*f x ∂μ) - ∫ x, e x*g x ∂μ| ≤ C*∫ x, |e x| ∂μ := by
  have hD' : ∀ᵐ x ∂μ, ‖e x*f x-e x*g x‖ ≤ C*|e x| := hD.mono fun x hx => by
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hiD : Integrable (fun x => e x*f x-e x*g x) μ := (heI.const_mul C).mono'
    ((he.aestronglyMeasurable.mul hf).sub (he.aestronglyMeasurable.mul hg)) hD'
  have hiG : Integrable (fun x => e x*g x) μ := (heI.const_mul K).mono' (he.aestronglyMeasurable.mul hg)
    (hgB.mono fun x hx => by
      change ‖e x*g x‖ ≤ K*|e x|
      rw [Real.norm_eq_abs,abs_mul,mul_comm K]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  have hiF : Integrable (fun x => e x*f x) μ := (hiD.add hiG).congr
    (Eventually.of_forall fun x => sub_add_cancel _ _)
  rw [← integral_sub hiF hiG, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (heI.const_mul C) hD'

/-- At a fixed sample size, the approximation in (S10.7) holds
uniformly for any given height and slope bounds on the regularized
solution. The paper's scales can be substituted into these costs. -/
theorem comb_pairing_approximation {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ C ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
      ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
      μ.map visitPair = D.visitLaw →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {row : Sample n}, RectangleCounts μ row →
      ∀ {F v g : ℝ → ℝ} {E V ε : ℝ} {L : NNReal} (j : ℕ),
        F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ E →
        0 < ε → ε ≤ 1/100 → 0 ≤ V → Continuous v → ContinuousOn g (core i) →
        LipschitzOnWith L v (core i) → (∀ x ∈ core i, |v x| ≤ V) →
        let removed := (Icc (D.start j) (combReturnEnd D))ᶜ
        (∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) →
        let e := fun x => F x-x
        |(∫ x, e x*g x ∂combCoreLaw i) -
          (∫ z, e z * combLinkTest (combCoreLaw i) (D.peakAt i) v z
            ∂(D.profileLink i).restrict removedᶜ)| ≤
            C*E*(L:ℝ)*ε*(1+Real.log (1/ε)) +
            K*V*Real.sqrt (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)))*E +
              P*V*(ε⁻¹)^3*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  obtain ⟨K,hK,P,hP,hpair⟩ := comb_resolved_pairing h i
  obtain ⟨A,hA,hop⟩ := comb_core_operator_error h i
  obtain ⟨M,hM,hMbound⟩ := comb_fitting_integrals h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,hw,_,_,_,_,_,_,_,_,_,_,hp,_,hpB,_⟩ := hcopy
  have hpM : Measurable (D.peakAt i) :=
    hp.continuous.measurable.comp (measurable_id.sub measurable_const)
  let W := 2 / D.peakWidth
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpb (x : ℝ) (_ : x ∈ core i) : |D.peakAt i x| ≤ W := by
    change |D.peak (x-coreStart i)| ≤ _
    exact (abs_of_nonneg (hpB _).1).trans_le (hpB _).2
  let Q := W/(2/25)*(combCoreLaw i).real univ
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨(A+Q)*M,by positivity,K,hK,P,hP,?_⟩
  intro μ hμprob hμ n hn row hrect F v g E V ε L j hF hE hε hε₁ hV hv hg hL hvB removed hsolve e
  obtain ⟨u,huc,huL,huB,huclose,huPair⟩ :=
    hpair μ hμ hn hrect j hF hE hε hε₁ hV hL hvB
  obtain ⟨heIc,heIp,heBc,heBp⟩ := hMbound μ hμ hF.1 hE removedᶜ
  have he : Measurable e := hF.1.1.measurable.sub measurable_id
  let op := combUnregularizedApply D i removed u
  let T := (D.profileLink i).restrict removedᶜ
  let s := combLinkTest (combCoreLaw i) (D.peakAt i)
  let dc := A*L*ε*(1+Real.log (1/ε))
  let dp := Q*L*ε
  have hl : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hdc : 0 ≤ dc := by dsimp [dc]; positivity
  have hdp : 0 ≤ dp := by dsimp [dp]; positivity
  obtain ⟨G,_,hG⟩ := core_value_bound i hg
  have hCore :
      |(∫ x, e x*op x ∂combCoreLaw i) - ∫ x, e x*g x ∂combCoreLaw i| ≤ dc*(M*E) := by
    refine (integral_pair_difference (f := op) (g := g) (C := dc) he heIc (operator_aestronglyMeasurable h i removed
      huc.continuous.measurable) (hg.aestronglyMeasurable measurableSet_Icc)
      ((comb_core_ae i).mono hG) ((comb_core_ae i).mono ?_)).trans ?_
    · intro x hx
      rw [hsolve x hx]
      exact hop removed hε (by linarith) huc.continuous.measurable hv huL.lipschitzOnWith hL huclose x hx
    · exact mul_le_mul_of_nonneg_left heBc hdc
  have hT : ∀ᵐ z ∂T, z ∈ Icc (68/100:ℝ) (87/100) :=
    (comb_profile_ae h i).filter_mono (ae_mono Measure.restrict_le_self)
  have hLink : |(∫ z, e z*s u z ∂T) - ∫ z, e z*s v z ∂T| ≤ dp*(M*E) := by
    refine (integral_pair_difference (f := s u) (g := s v) (C := dp) he heIp
      (comb_link_test_measurable i hpM huc.continuous.measurable).aestronglyMeasurable
      (comb_link_test_measurable i hpM hv.measurable).aestronglyMeasurable
      (hT.mono (fun z hz => comb_link_test_bound i hW hpb hvB hz)) (hT.mono ?_)).trans ?_
    · intro z hz
      exact (comb_core_link_test_error i hpM huc.continuous.measurable hv.measurable
        hW hpb (fun x _ => huB x) hvB huclose hz).trans_eq (by dsimp [dp,Q]; ring)
    · exact mul_le_mul_of_nonneg_left heBp hdp
  let X := ∫ x, e x*g x ∂combCoreLaw i
  let Y := ∫ x, e x*op x ∂combCoreLaw i
  let Z := ∫ z, e z*s u z ∂T
  let W' := ∫ z, e z*s v z ∂T
  have hx : |X - Y| ≤ dc*(M*E) := by simpa only [X,Y,abs_sub_comm] using hCore
  have hz : |Z - W'| ≤ dp*(M*E) := hLink
  change |Y-Z| ≤ _ at huPair
  change |X-W'| ≤ _
  calc
    _ = |(X-Y)+(Y-Z)+(Z-W')| := by ring_nf
    _ ≤ |X-Y|+|Y-Z|+|Z-W'| := (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add hx huPair) hz
    _ ≤ _ := by
      dsimp [dc,dp]
      have hE₀ : 0 ≤ E := (by unfold weightedError; positivity : 0 ≤ weightedError (twoVisitDesign μ) F).trans hE
      have hh : 0 ≤ Q*M*E*(L:ℝ)*ε*Real.log (1/ε) := by positivity
      linarith only [show
        Q*M*E*(L:ℝ)*ε*Real.log (1/ε) =
          (A+Q)*M*E*(L:ℝ)*ε*(1+Real.log (1/ε)) -
            (A*L*ε*(1+Real.log (1/ε))*(M*E) + Q*L*ε*(M*E)) by ring,hh]

#print axioms comb_pairing_approximation

end GW.LEANFULLC
