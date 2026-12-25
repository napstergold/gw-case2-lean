import GW.LEANFULLC.StartingBound
import GW.LEANFULLC.AnnularScale

/-! The signed starting moment is small uniformly on one measurable
fitting event, for all centres and all maximizing interpolations. -/

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9
private abbrev I := LEANANC.unitInterval

set_option maxHeartbeats 500000 in
theorem eventual_rough_starting_moment
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M A C γ d t D c : ℝ}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (ht : t ∈ Ioo 0 1) (hcont : ContinuousAt J (t,t)) (hdiag : 0 < J (t,t))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hd : 0 < d)
    (hD : 0 < D) (hDd : D ≤ d) (hc : 0 < c)
    (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ A*s^γ)
    (hreg : ∀ x ∈ I, ∀ z ∈ I, ∀ v ∈ I, |x-v| ≤ 2*d → |z-v| ≤ 2*d →
      |J (x,v)-J (z,v)| ≤ C*|x-z|^γ)
    {χ η : ℝ → ℝ} {Lχ Lη : ℝ≥0} (hlχ : LipschitzWith Lχ χ) (hlη : LipschitzWith Lη η)
    (hχ : ∀ s, χ s ∈ I) (hη : ∀ s, η s ∈ I)
    (hχ₀ : ∀ s ∈ I, χ s = 0) (hη₀ : ∀ s, 2*D < s → η s = 0) :
    let α := γ/(1+γ)
    let P := 1+768/(α*γ)
    let ξ := 1/(12*P)
    ∀ p > (0 : ℝ), ∀ a > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal p) (fun row =>
        ∀ F ∈ fits row, ∀ y ∈ Icc (t-D) (t+D),
          |cutoffMoment J χ η F y (Real.exp (-(ξ*Real.log n)))| ≤
            a*LEANANCH.fitScale n) := by
  intro α P ξ p hp a ha
  have hcapT (v) (hv : v ∈ orderedTriangle 0 1) : J v ≤ M :=
    (hcap v ⟨Ioo_subset_Icc_self hv.1,Ioo_subset_Icc_self hv.2.1⟩).2
  obtain ⟨_,_,hsample⟩ := eventual_rough_sampling_bounds μ obs hJ hμ hsym hM hcapT
    (fun v hv => (hcap v hv).1) ht hcont hdiag
  obtain ⟨B,hB,hball⟩ := hsample p hp
  obtain ⟨m,hm,hstart⟩ := rough_starting_moment_uniform μ hJ hμ hsym hM hcap hA hC hγ hγ₁ hd
    hD hDd hc hB.le hlo hhi hfloor hshift hreg hlχ hlη hχ hη hχ₀ hη₀
  have hm' := (hm.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const ha
  filter_upwards [hball,hstart,hm',eventually_ge_atTop (1 : ℕ)] with n hball hstart hm' hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine hball.mono le_rfl fun row hrow F hfit y hy => ?_
  obtain ⟨_,hweight,_,hmid⟩ := hrow.2 F hfit
  have hb := hstart row hrow.1 F hfit hweight hmid y hy
  have hscale : 0 < (n : ℝ)^(-1/3 : ℝ) := Real.rpow_pos_of_pos hn₀ _
  have hpow := power_cutoff_eq_log_radius (θ := ξ) hn₀
  rw [← hpow]
  change |cutoffMoment J χ η F y ((n : ℝ)^(-ξ))| ≤ a*((n : ℝ)^(-1/3 : ℝ))
  exact ((div_le_iff₀ hscale).mp (hb.trans hm'.le))

#print axioms eventual_rough_starting_moment

end GW.LEANFULLC
