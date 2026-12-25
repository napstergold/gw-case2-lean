import GW.LEANFULLC.CombPairingApproximation
import GW.LEANFULLC.CombApproximationRate
import GW.LEANFULLC.CombResolution
import GW.LEANFULLC.CombInverseSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Equation (S10.7) at the sample-size cutoffs in the supplement. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9

set_option maxHeartbeats 800000 in
/-- The retained pairing approximates the forcing integral uniformly
over the stated height and derivative bounds and the ordinary
maximizers on the common fitting event. -/
theorem comb_pairing_rate {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {B M N : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ A ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let R := (n:ℝ)^(-1/3:ℝ)
      let S := (n:ℝ)^(-1/1000:ℝ)
      let ε := (n:ℝ)^(-3/100:ℝ)
      let b := B*R*(Real.log n)^(1/6:ℝ)
      ∀ j : ℕ, (∀ k < j, (D.n k : ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
        let removed := (Icc (D.start j) (combReturnEnd D))ᶜ
        ∀ {g dg : ℝ → ℝ}, ContinuousOn g (core i) → ContinuousOn dg (core i) →
          (∀ x ∈ core i, HasDerivWithinAt g (dg x) (core i) x) →
          (∀ x ∈ core i, |g x| ≤ M*S⁻¹) → (∀ x ∈ core i, |dg x| ≤ N*S⁻¹^2) →
          ∃ v : ℝ → ℝ, Continuous v ∧
            (∀ x ∈ core i, g x = combRegularizedApply D i removed ε v x) ∧
            ∀ (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ],
              μ.map visitPair = D.visitLaw → ∀ {row : Sample n}, RectangleCounts μ row →
              ∀ {F : ℝ → ℝ}, F ∈ fits row → weightedError (twoVisitDesign μ) F ≤ b →
              let e := fun x => F x-x
              |(∫ x, e x*g x ∂combCoreLaw i) -
                (∫ z, e z * combLinkTest (combCoreLaw i) (D.peakAt i) v z
                  ∂(D.profileLink i).restrict removedᶜ)| ≤ A*(R*(n:ℝ)^(-6/1000:ℝ)) := by
  obtain ⟨C,hC,K,hK,P,hP,hp⟩ := comb_pairing_approximation h i
  obtain ⟨J,hJ,hJcount⟩ := comb_resolution_collar_count h
  obtain ⟨T,hT,hTbound⟩ := comb_regularized_inverse_lipschitz h i
  obtain ⟨hsm,hcl,hw⟩ := comb_approximation_costs B
  let H := T*(N+50*M)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let A := C*H + K*(50*M)*Real.sqrt J + P*(50*M)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hepsSmall := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/100)).comp hcast)
    |>.eventually_le_const (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop (2:ℕ), hepsSmall,
    (hsm.comp hcast).eventually_le_const one_pos,(hcl.comp hcast).eventually_le_const one_pos,
    (hw.comp hcast).eventually_le_const one_pos] with n hn heps hsmn hcln hwn
  intro R S ε b j hj removed g dg hg hd hdg hgB hdB
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hε : 0 < ε := Real.rpow_pos_of_pos hn₀ _
  have hε₁ : ε ≤ 1/100 := by simpa only [ε, neg_div] using heps
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hlogε : Real.log (1/ε) = (3/100)*Real.log n := by
    rw [one_div]
    dsimp [ε]
    rw [← Real.rpow_neg hn₀.le,Real.log_rpow hn₀]
    ring
  have hlogLe : Real.log (1/ε) ≤ Real.log n := by rw [hlogε]; linarith
  have hεlog : 0 ≤ Real.log (1/ε) := by rw [hlogε]; positivity
  have hS : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hS₁ : 1 ≤ S⁻¹ := (one_le_inv₀ hS).2 (Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num))
  have hS₂ : S⁻¹ ≤ S⁻¹^2 := by simpa only [pow_one] using pow_le_pow_right₀ hS₁ (by decide : 1 ≤ 2)
  let V := (50*M)*S⁻¹
  let G := N*S⁻¹^2
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨v,hv,hEq⟩ := comb_regularized_resolvent h i removed hε hg
  have hvB (x : ℝ) (hx : x ∈ core i) : |v x| ≤ V :=
    (comb_regularized_inverse_maximum h i removed hε (by positivity) hgB hv.continuousOn hEq x hx).trans_eq
      (by dsimp [V]; ring)
  let L : NNReal := ⟨T*(G+V*(1+Real.log (1/ε))),by positivity⟩
  have hLip : LipschitzOnWith L v (core i) := by
    have hs := (hTbound removed hε (by linarith) hG hV hd hdg hdB hv hvB hEq).2
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq] using hs y hy x hx
  have hL : (L:ℝ) ≤ H*(S⁻¹^2+S⁻¹*Real.log n) := by
    dsimp [L,G,V,H]
    calc
      _ ≤ T*(N*S⁻¹^2+(50*M)*S⁻¹*(1+Real.log n)) := by gcongr
      _ = T*(N*S⁻¹^2+(50*M)*S⁻¹+(50*M)*S⁻¹*Real.log n) := by ring
      _ ≤ T*(N*S⁻¹^2+(50*M)*S⁻¹^2+(50*M)*S⁻¹*Real.log n) := by gcongr
      _ ≤ _ := by
        have hnnon : 0 ≤ T*N*S⁻¹*Real.log n := by positivity
        linarith only [show T*N*S⁻¹*Real.log n =
          T*(N+50*M)*(S⁻¹^2+S⁻¹*Real.log n) -
            T*(N*S⁻¹^2+(50*M)*S⁻¹^2+(50*M)*S⁻¹*Real.log n) by ring,hnnon]
  refine ⟨v,hv,hEq,?_⟩
  intro μ hprob hμ row hrect F hF hfit e
  have hbound := hp μ hμ hn hrect j hF hfit hε hε₁ hV hv hg hLip hvB hEq
  let d := R*(n:ℝ)^(-6/1000:ℝ)
  have hd₀ : 0 < d := mul_pos (Real.rpow_pos_of_pos hn₀ _) (Real.rpow_pos_of_pos hn₀ _)
  have hb : 0 ≤ b := by dsimp [b,R]; positivity
  have hsm' : b*(S⁻¹^2+S⁻¹*Real.log n)*ε*(1+Real.log n) ≤ d :=
    (div_le_iff₀ hd₀).1 hsmn |>.trans_eq (one_mul d)
  have hcl' : b*S⁻¹*((n:ℝ)^(2/1000:ℝ)*ε)^(1/2:ℝ) ≤ d :=
    (div_le_iff₀ hd₀).1 hcln |>.trans_eq (one_mul d)
  have hw' : (b^2+(n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ))*S⁻¹*(ε⁻¹)^3 ≤ d :=
    (div_le_iff₀ hd₀).1 hwn |>.trans_eq (one_mul d)
  have hcount := hJcount (by omega : 1 ≤ n) hj
  have hcol : Real.sqrt (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ))) ≤
      Real.sqrt J * ((n:ℝ)^(2/1000:ℝ)*ε)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hJ.le]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ε*(J*(n:ℝ)^(2/1000:ℝ)) := mul_le_mul_of_nonneg_left hcount hε.le
      _ = _ := by ring
  refine hbound.trans ?_
  have hSterm : C*b*(L:ℝ)*ε*(1+Real.log (1/ε)) ≤ (C*H)*d := by
    calc
      _ ≤ C*b*(H*(S⁻¹^2+S⁻¹*Real.log n))*ε*(1+Real.log n) := by gcongr
      _ = (C*H)*(b*(S⁻¹^2+S⁻¹*Real.log n)*ε*(1+Real.log n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm' (by positivity)
  have hCterm : K*V*Real.sqrt (ε*(14+8*∑ k ∈ Finset.range j, (D.cells k : ℝ)))*b ≤
      (K*(50*M)*Real.sqrt J)*d := by
    calc
      _ ≤ K*V*(Real.sqrt J*((n:ℝ)^(2/1000:ℝ)*ε)^(1/2:ℝ))*b := by gcongr
      _ = (K*(50*M)*Real.sqrt J)*(b*S⁻¹*((n:ℝ)^(2/1000:ℝ)*ε)^(1/2:ℝ)) := by dsimp [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcl' (by positivity)
  have hWterm : P*V*(ε⁻¹)^3*(b^2+(n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ)) ≤ (P*(50*M))*d := by
    calc
      _ = (P*(50*M))*((b^2+(n:ℝ)^(-1/2:ℝ)*(Real.log n)^(1/2:ℝ))*S⁻¹*(ε⁻¹)^3) := by dsimp [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw' (by positivity)
  exact (add_le_add (add_le_add hSterm hCterm) hWterm).trans_eq (by dsimp [A,d]; ring)

#print axioms comb_pairing_rate

end GW.LEANFULLC
