import GW.LEANFULLC.CombCollarGap
import GW.LEANFULLC.CombCollarMass
import GW.LEANFULLC.CombPopulationLink

/-! The change in the weak score from extending the test through
the collars in S10.2. Both errors are kept under the pair integral. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle)
open private comb_visit_score_measurable from GW.LEANFULLC.CombPopulationLink

private theorem collar_end_term {a ϕ d V : ℝ}
    (hd : 0 < d) (hϕ : |ϕ| ≤ V) (hh : ϕ ≠ 0 → (2/25 : ℝ) ≤ d) :
    |a*ϕ/d| ≤ (25/2)*V*|a| := by
  by_cases hzero : ϕ = 0
  · have hV : 0 ≤ V := (abs_nonneg _).trans hϕ
    simp [hzero]
    positivity
  · rw [abs_div,abs_mul,abs_of_pos hd]
    calc
      _ ≤ (|a| * V)/d := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hϕ (abs_nonneg _)) hd.le
      _ ≤ (|a| * V)/(2/25) := div_le_div_of_nonneg_left
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hϕ)) (by norm_num) (hh hzero)
      _ = _ := by ring

/-- On an incident pair the absolute score is bounded by a fixed
multiple of the cutoff height times the sum of both fitted errors.
It vanishes on pairs missing the collar. -/
theorem comb_collar_score_pointwise {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {ε V : ℝ} (hε : ε ≤ 1/100) {A : Set ℝ} (hA : A ⊆ combCollarRegion i ε)
    {e φ : ℝ → ℝ} (hφ : ∀ x, |φ x| ≤ V) (hs : ∀ x ∉ A, φ x = 0) :
    ∀ᵐ z ∂D.visitLaw, |combVisitScore e φ z| ≤
      ({z : ℝ × ℝ | z.1 ∈ A ∨ z.2 ∈ A}.indicator
        (fun z => 38*V*(|e z.1|+|e z.2|))) z := by
  classical
  have hV : 0 ≤ V := (abs_nonneg _).trans (hφ 0)
  filter_upwards [comb_collar_pair_gap h i hε] with z hz
  by_cases hzA : z.1 ∈ A ∨ z.2 ∈ A
  · rw [indicator_of_mem (show z ∈ {w : ℝ × ℝ | w.1 ∈ A ∨ w.2 ∈ A} from hzA)]
    obtain ⟨htri,hgap⟩ := hz
    have hx (hh : φ z.1 ≠ 0) : (2/25 : ℝ) ≤ z.1 := by
      have hc := comb_collar_region_interior i hε (hA (by by_contra hn; exact hh (hs _ hn)))
      exact (by norm_num : (2/25:ℝ) ≤ 9/100).trans hc.1
    have hy (hh : φ z.2 ≠ 0) : (2/25 : ℝ) ≤ 1-z.2 := by
      have hc := comb_collar_region_interior i hε (hA (by by_contra hn; exact hh (hs _ hn)))
      linarith only [hc.2]
    have hd := hgap (hzA.elim (fun hx => Or.inl (hA hx)) (fun hy => Or.inr (hA hy)))
    have h₁ := collar_end_term htri.1.1 (hφ z.1) hx (a := e z.1)
    have h₂ := collar_end_term (sub_pos.mpr htri.2.2)
      ((abs_sub _ _).trans (add_le_add (hφ z.2) (hφ z.1))) (fun _ => hd)
      (a := e z.2-e z.1)
    have h₃ := collar_end_term (sub_pos.mpr htri.2.1.2) (hφ z.2) hy (a := e z.2)
    unfold combVisitScore combLinearLinkScore
    calc
      _ ≤ (25/2)*V*|e z.1| + (25/2)*(V+V)*|e z.2-e z.1| + (25/2)*V*|e z.2| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
      _ ≤ (25/2)*V*|e z.1| + (25/2)*(V+V)*(|e z.2|+|e z.1|) + (25/2)*V*|e z.2| :=
        add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)) _) _
      _ ≤ _ := by nlinarith only [mul_nonneg hV (abs_nonneg (e z.1)),mul_nonneg hV (abs_nonneg (e z.2))]
  · have h₁ : φ z.1 = 0 := hs _ (fun hx => hzA (Or.inl hx))
    have h₂ : φ z.2 = 0 := hs _ (fun hy => hzA (Or.inr hy))
    rw [indicator_of_not_mem (show z ∉ {w : ℝ × ℝ | w.1 ∈ A ∨ w.2 ∈ A} from hzA)]
    simp [combVisitScore,combLinearLinkScore,h₁,h₂]

set_option maxHeartbeats 600000 in
/-- Cauchy–Schwarz on the incident pairs. The norm of the error here
is its two-endpoint norm under the visit law. -/
theorem comb_collar_score_le {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∃ K > (0:ℝ), ∀ {ε V : ℝ}, ε ≤ 1/100 → ∀ {A : Set ℝ}, A ⊆ combCollarRegion i ε →
      MeasurableSet A → ∀ {e φ : ℝ → ℝ}, Measurable e → Measurable φ →
      (∀ x, |φ x| ≤ V) → (∀ x ∉ A, φ x = 0) →
      MemLp (fun z : ℝ × ℝ => e z.1) 2 D.visitLaw →
      MemLp (fun z : ℝ × ℝ => e z.2) 2 D.visitLaw →
      Integrable (combVisitScore e φ) D.visitLaw ∧
        |∫ z, combVisitScore e φ z ∂D.visitLaw| ≤
          K*V*Real.sqrt (volume.real A)*
            Real.sqrt (∫ z, (e z.1)^2+(e z.2)^2 ∂D.visitLaw) := by
  obtain ⟨K,hK,hmass⟩ := comb_incident_pair_mass h
  refine ⟨76 * Real.sqrt (2*K), by positivity, ?_⟩
  intro ε V hε A hA hm e φ he hφM hφ hs he₁ he₂
  let μ := D.visitLaw
  let T := {z : ℝ × ℝ | z.1 ∈ A ∨ z.2 ∈ A}
  let a := T.indicator (fun _ => (1:ℝ))
  let b := fun z : ℝ × ℝ => |e z.1|+|e z.2|
  haveI : IsProbabilityMeasure μ := comb_probability_design h
  have hT : MeasurableSet T := (measurable_fst hm).union (measurable_snd hm)
  have ha₀ (z : ℝ × ℝ) : 0 ≤ a z := indicator_nonneg (fun _ _ => zero_le_one) z
  have ha : MemLp a 2 μ :=
    MemLp.of_bound (measurable_const.indicator hT).aestronglyMeasurable 1
      (ae_of_all _ fun z => by by_cases hz : z ∈ T <;> simp [a,hz])
  have hb : MemLp b 2 μ := by simpa only [Real.norm_eq_abs] using he₁.norm.add he₂.norm
  have hp : MemLp (fun z => a z*b z) 1 μ := hb.mul' ha
  have hV : 0 ≤ V := (abs_nonneg _).trans (hφ 0)
  have heq : ∀ z, T.indicator (fun z => 38*V*b z) z = (38*V)*(a z*b z) := by
    intro z
    by_cases hz : z ∈ T <;> simp [a,hz]
  have hdom : ∀ᵐ z ∂μ, |combVisitScore e φ z| ≤ (38*V)*(a z*b z) := by
    filter_upwards [comb_collar_score_pointwise h i hε hA hφ hs (e := e)] with z hz
    exact hz.trans_eq (heq z)
  have hInt := (memLp_one_iff_integrable.mp hp).const_mul (38*V)
  refine ⟨hInt.mono' (comb_visit_score_measurable he hφM).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hdom), ?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (f := a) (g := b)
    Real.HolderConjugate.two_two (ae_of_all _ ha₀) (ae_of_all _ fun _ => by dsimp [b]; positivity)
    (by simpa only [ENNReal.ofReal_ofNat] using ha)
    (by simpa only [ENNReal.ofReal_ofNat] using hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have ha₂ : (∫ z, (a z)^2 ∂μ) = μ.real T := by
    have hsame : (fun z => (a z)^2) = a := by
      funext z
      by_cases hz : z ∈ T <;> simp [a,hz]
    rw [hsame, show a = T.indicator (fun _ => (1:ℝ)) from rfl,
      integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one]
  have hmass' : μ.real T ≤ (2*K)*volume.real A := by
    have hfin : volume A ≠ ⊤ := (measure_mono (hA.trans (comb_collar_region_interior i hε))).trans_lt
      measure_Icc_lt_top |>.ne
    simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*K)]
      using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hmass A)
  have hb₂ : (∫ z, (b z)^2 ∂μ) ≤ 2*(∫ z, (e z.1)^2+(e z.2)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono ((memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hb)
      ((((memLp_two_iff_integrable_sq he₁.aestronglyMeasurable).mp he₁).add
        ((memLp_two_iff_integrable_sq he₂.aestronglyMeasurable).mp he₂)).const_mul 2)
    intro z
    dsimp [b]
    nlinarith only [sq_nonneg (|e z.1|-|e z.2|),sq_abs (e z.1),sq_abs (e z.2)]
  have hE : 0 ≤ ∫ z : ℝ × ℝ, (e z.1)^2+(e z.2)^2 ∂μ :=
    integral_nonneg fun _ => by positivity
  calc
    _ ≤ ∫ z, (38*V)*(a z*b z) ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (f := combVisitScore e φ)
        (g := fun z => (38*V)*(a z*b z)) hInt
        (by simpa only [Real.norm_eq_abs] using hdom)
    _ ≤ (38*V)*(Real.sqrt ((2*K)*volume.real A)*
          Real.sqrt (2*(∫ z, (e z.1)^2+(e z.2)^2 ∂μ))) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul
        (Real.sqrt_le_sqrt (ha₂.trans_le hmass')) (Real.sqrt_le_sqrt hb₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2*K) (volume.real A),
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) (∫ z, (e z.1)^2+(e z.2)^2 ∂μ)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs₂ : Real.sqrt 2 ≤ (2:ℝ) :=
        (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 4)).trans_eq h4
      calc
        _ = Real.sqrt 2 * (38*V*Real.sqrt (2*K)*Real.sqrt (volume.real A)*
            Real.sqrt (∫ z, (e z.1)^2+(e z.2)^2 ∂μ)) := by ring
        _ ≤ 2 * (38*V*Real.sqrt (2*K)*Real.sqrt (volume.real A)*
            Real.sqrt (∫ z, (e z.1)^2+(e z.2)^2 ∂μ)) :=
          mul_le_mul_of_nonneg_right hs₂ (by positivity)
        _ = _ := by ring

#print axioms comb_collar_score_pointwise
#print axioms comb_collar_score_le

end GW.LEANFULLC
