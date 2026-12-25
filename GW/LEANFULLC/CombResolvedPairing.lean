import GW.LEANFULLC.CombSmoothedPairing
import GW.LEANFULLC.CombTestCollars

/-! The collar and weak-score costs for the retained interval of S10.2. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9
open private coreOuter from GW.LEANFULLC.CombTestCollars

theorem comb_resolved_pairing {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ C ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
      μ.map visitPair = D.visitLaw →
      ∀ {n : ℕ}, 2 ≤ n → ∀ {row : Sample n}, RectangleCounts μ row →
      ∀ {F v : ℝ → ℝ} {E V ε : ℝ} {L : NNReal} (j : ℕ),
        F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ E →
        0 < ε → ε ≤ 1/100 → 0 ≤ V → LipschitzOnWith L v (core i) →
        (∀ x ∈ core i, |v x| ≤ V) →
        let removed := (Icc (D.start j) (combReturnEnd D))ᶜ
        let e := fun x => F x-x
        ∃ u : ℝ → ℝ, ContDiff ℝ 3 u ∧ LipschitzWith L u ∧
          (∀ x, |u x| ≤ V) ∧ (∀ x ∈ core i, |u x-v x| ≤ (L:ℝ)*ε) ∧
          |(∫ x, e x * combUnregularizedApply D i removed u x ∂combCoreLaw i) -
            (∫ z, e z * combLinkTest (combCoreLaw i) (D.peakAt i) u z
              ∂(D.profileLink i).restrict removedᶜ)| ≤
            C*V*Real.sqrt (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)))*E +
              K*V*(ε⁻¹)^3*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
  obtain ⟨A,hA,htest⟩ := comb_common_test h i
  obtain ⟨H,hH,hscore⟩ := comb_smoothed_pairing h i
  let M := max 1 A
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  refine ⟨H*M,by positivity,2571*M,by positivity,?_⟩
  intro μ hμprob hμ n hn row hrect F v E V ε L j hF hE hε hε₁ hV hLip hvB removed e
  obtain ⟨B,hBm,hB,hBmass,hBcore,hBr,hBp⟩ := comb_test_collars h i j hε hε₁
  have hrem : MeasurableSet removed := measurableSet_Icc.compl
  obtain ⟨u,φ,huc,huL,huB,huclose,hφ,h₀,h₁,hagree,hder⟩ :=
    htest hε hε₁ hV hrem hLip hvB hBcore hBr hBp
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have hφD (k : ℕ) (hk : k ≤ 3) (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      |iteratedDeriv k φ x| ≤ (M*V)*(ε⁻¹)^3 :=
    (hder k hk x).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hV)
      (pow_le_pow_right₀ hεinv hk) (by positivity) (by positivity))
  have hφB (x : ℝ) : |φ x| ≤ M*V := by
    have hh := hder 0 (by omega) x
    rw [iteratedDeriv_zero, pow_zero, mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hV)
  have hbound := hscore μ hμ hn hrect hF hE (mul_nonneg hM hV) (by positivity)
    hε₁ hB hBm hrem huc.continuous.measurable huL.lipschitzOnWith
    (fun x _ => (huB x).trans (le_mul_of_one_le_left hV (le_max_left _ _)))
    hφ h₀ h₁ hφD hφB hagree
  refine ⟨u,huc,huL,huB,huclose,hbound.trans ?_⟩
  have hE₀ : 0 ≤ E := (by unfold weightedError; positivity : 0 ≤ weightedError (twoVisitDesign μ) F).trans hE
  have hnon : 0 ≤ ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)) := by positivity
  have hmass : volume.real B ≤ ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)) := by
    simpa only [measureReal_def,ENNReal.toReal_ofReal hnon] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBmass
  calc
    _ ≤ H*(M*V*Real.sqrt (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)))*E) +
        2571*(M*V*(ε⁻¹)^3)*(E^2 + (n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) := by
      gcongr
    _ = _ := by ring

#print axioms comb_resolved_pairing

end GW.LEANFULLC
