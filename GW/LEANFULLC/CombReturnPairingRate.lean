import GW.LEANFULLC.CombReturnSlabRate
import GW.LEANFULLC.CombReturnPairingL1

/-! The pairing rate is uniform over smooth forcings with logarithmic
absolute integral, the class used for the near-target cutoff in (S10.12). -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANJ4A LEANMIX LEANFBALL

set_option maxHeartbeats 550000 in
theorem eventual_comb_return_pairing_rate {D : CombDesign} (hD : D.allowed) (i : Fin 3)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) {ε M N G : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hN : 0 ≤ N) (hG : 0 ≤ G) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, (n:ℝ)^(6/1000:ℝ) < D.n j → (∀ k < j, (D.n k:ℝ) ≤ (n:ℝ)^(6/1000:ℝ)) →
      let h := (n:ℝ)^(-1/3:ℝ)
      let S := (n:ℝ)^(-1/1000:ℝ)
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun w =>
        ∀ F ∈ fits w, ∀ {g dg : ℝ → ℝ}, ContinuousOn g (core i) → ContinuousOn dg (core i) →
          (∀ x ∈ core i, HasDerivWithinAt g (dg x) (core i) x) →
          (∀ x ∈ core i, |g x| ≤ M*S⁻¹) → (∀ x ∈ core i, |dg x| ≤ N*S⁻¹^2) →
          (∫ x, |g x| ∂combCoreLaw i) ≤ G*Real.log n →
          |∫ x, (F x-x)*g x ∂combCoreLaw i| ≤ C*(Real.log n*D.a j*h+h*(n:ℝ)^(-6/1000:ℝ))) := by
  obtain ⟨B,hB,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d (half_pos hε)
  obtain ⟨K,hK,hpair⟩ := comb_return_pairing_l1 hD i hB.le hM hN
  obtain ⟨L,hL,hslab⟩ := eventual_comb_return_slab_rate hD μ hμ d (half_pos hε)
  let C := K*(G*L+1)+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbudget : ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  refine ⟨C,hC,?_⟩
  filter_upwards [hball,hpair,hslab,eventually_ge_atTop (1:ℕ)] with n hball hpair hslab hn
  intro j hj hj' h S
  let γ := fun k => (D.profileLink k).restrict (Icc (D.start j) (combReturnEnd D))
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have ha := (comb_stage_positive hD j).1.le
  refine (hball.union (hslab j hj hj')).mono hbudget.le fun w hw F hF
    g dg hg hd hdg hgB hdB hgL => ?_
  have hweight := (hw.1.2 F hF).1
  have he := hpair j hj' μ hμ hw.1.1 hF
    (by simpa only [preliminaryRadius,neg_div] using hweight) hg hd hdg hgB hdB
  have hs : (∑ k : Fin 3, ∫ z, |F z-z| ∂γ k) ≤ L*D.a j*h := (hw.2 F hF).1
  have hlocal : (∫ z, |F z-z| ∂γ i) ≤ L*D.a j*h :=
    (Finset.single_le_sum (f := fun k => ∫ z, |F z-z| ∂γ k)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i)).trans hs
  have hprod := mul_le_mul hgL hlocal (integral_nonneg fun _ => abs_nonneg _)
    (mul_nonneg hG hlog)
  have hδ : 0 ≤ h*(n:ℝ)^(-6/1000:ℝ) := by positivity
  have hlead := mul_nonneg (mul_nonneg hlog ha) hh
  calc
    _ ≤ K*(G*Real.log n*(L*D.a j*h)+h*(n:ℝ)^(-6/1000:ℝ)) := he.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hprod _) hK)
    _ ≤ _ := by
      dsimp [C]
      nlinarith only [hlead,hδ,mul_nonneg hK hlead,
        mul_nonneg (mul_nonneg (mul_nonneg hK hG) hL.le) hδ]

#print axioms eventual_comb_return_pairing_rate

end GW.LEANFULLC
