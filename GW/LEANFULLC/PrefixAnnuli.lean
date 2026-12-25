import GW.LEANFULLC.DirectionalEnergy
import GW.LEANFULLC.PrefixPopulation

/-! Sum the two dyadic zones before bounding their Hölder density cost. -/

open MeasureTheory Set
open scoped BigOperators Interval NNReal

namespace GW.LEANFULLC

open FG_GWC4 LEANFBALL LEANFBALL2 LEANG1 LEANJ4A LEANMIX LEANPEEL LEANPEEL2 LEANQR LEANTILT LEANUNIF

open private tilt_integrable from GW.LEANHALV2.Population

private theorem prefix_second_moment_le_first {e : ℝ → ℝ} {a b m : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hm : 0 ≤ m) (he : Measurable e) (hfit : ∀ d ∈ Icc a b, |e d| ≤ m) :
    (∫ d in Icc a b, |e d|/d^2) ≤ (∫ d in Icc a b, |e d|/d)/a := by
  have hi := LEANANN3.radial_integrability ha hab he (show (0:ℝ) ≤ 0 by rfl) hm hfit
  have h₁ : IntegrableOn (fun d => |e d|/d^2) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1
      (by simpa only [zero_add, div_eq_mul_inv] using hi.2.2.1)
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hi.2.2.2
  rw [← integral_div]
  apply setIntegral_mono_on h₁ (h₂.div_const a) measurableSet_Icc
  intro d hd
  have hd₀ := ha.trans_le hd.1
  rw [div_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hd₀ ha) (mul_le_mul_of_nonneg_left hd.1 hd₀.le |>.trans_eq (by rw [pow_two]))

set_option maxHeartbeats 900000 in
/-- The rough population correction on the full dyadic prefix uses one
signed tilt and one first-moment budget across the two fit envelopes. -/
theorem rough_preliminary_two_annuli_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {M y Δ c a b D w m E f : ℝ} {A γ : ℝ≥0}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, J p ∈ Icc 0 M)
    (hreg : HolderOnWith A γ J (diagonalStrip w))
    (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ)) (ha : 32*Δ ≤ a)
    (hab : a ≤ b) (hbD : b ≤ D) (hm : 0 ≤ m) (hbuf : 8*(3*Δ+m) ≤ b)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1) (hw : D+3*Δ ≤ w)
    (K H : ℕ) (hK : b ≤ FG_GWC2.dyad a K) (hH : D ≤ FG_GWC2.dyad b H)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hlocal : ∀ v, |v-y| ≤ b → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hE : weightedError (twoVisitDesign μ) F ≤ E) (hf : 0 < f)
    (hfloor : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (y-D) (y+D)),
      f ≤ visitWeight J x) :
    let P := observationLaw μ id
    let S := preliminaryPrefix y Δ c
    let z := comparisonLevel y Δ
    let mean (upper : Bool) :=
      (∑ j : Fin K, ∫ o, cellScore upper S (partnerBand upper y a b j) F z o ∂P) +
        (∑ j : Fin H, ∫ o, cellScore upper S (partnerBand upper y b D j) F z o ∂P)
    let len := c-(y-Δ/8)
    let remainder (s err : ℝ) := 2*(12*err*(3*Δ+err)*(3*M*len)/s)
    let moment := Δ*Real.log (b/a)+(E/Real.sqrt f)/Real.sqrt b
    |mean false + mean true -
      len*radialTilt (foldedRow (fun x u => J (x,u)) F y) D a| ≤
      remainder a Δ + remainder b m +
        len*((2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a)*(2*moment)) := by
  intro P S z mean len remainder moment
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hlen : 0 ≤ len := by dsimp [len]; linarith [hc.1]
  have hcap' (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1) : |J p| ≤ M := by
    rw [abs_of_nonneg (hcap p hp).1]
    exact (hcap p hp).2
  have hsub : orderedTriangle 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩
  have hJ₀ (p) (hp : p ∈ orderedTriangle 0 1) : 0 ≤ J p := (hcap p (hsub hp)).1
  have h₁ := rough_preliminary_band_population_tilt μ hJ hμ hsym hΔ hc ha₀ hab hM
    hΔ.le (by linarith) (by linarith) (by linarith) (by linarith) hJ₀ hcap' hreg K hK
    hF.1.measurable (fun v hv => hlocal v hv.2)
  have h₂ := rough_preliminary_band_population_tilt μ hJ hμ hsym hΔ hc hb₀ hbD hM
    hm hbuf hy₀ hy₁ hw hJ₀ hcap' hreg H hH hF.1.measurable (fun v hv => hcoarse v hv.2)
  have hsym' : symmetricRow J = fun x u => J (x,u) := by
    funext x u
    unfold symmetricRow
    rcases le_total x u with hu | hu
    · rw [min_eq_left hu,max_eq_right hu]
    · rw [min_eq_right hu,max_eq_left hu,hsym u x]
  have hTilt :
      radialTilt (foldedRow (fun x u => J (x,u)) F y) b a +
        radialTilt (foldedRow (fun x u => J (x,u)) F y) D b =
        radialTilt (foldedRow (fun x u => J (x,u)) F y) D a := by
    rw [← hsym']
    exact intervalIntegral.integral_add_adjacent_intervals
      (tilt_integrable hJ (fun p hp => hcap' p (hsub hp)) hF ha₀ hab (by linarith) (by linarith))
      (tilt_integrable hJ (fun p hp => hcap' p (hsub hp)) hF hb₀ hbD hy₀ hy₁)
  obtain ⟨hplus,hminus⟩ := directional_energy_of_local_floor μ hJ hμ hM
    (fun p hp => (hcap p ⟨hp.1,hp.2.1⟩).2) hF hE hf hb₀.le hbD hy₀ hy₁ hfloor
  let v (upper : Bool) (d : ℝ) := if upper then y-d else y+d
  let e (upper : Bool) (d : ℝ) := F (v upper d)-v upper d
  let first (upper : Bool) (l u : ℝ) := ∫ d in Icc l u, |e upper d|/d
  let cost (upper : Bool) (l u : ℝ) := 2*(A : ℝ)*(3*Δ)^(γ : ℝ)*first upper l u+
    M*(3*Δ)*(∫ d in Icc l u, |e upper d|/d^2)
  let factor := 2*(A : ℝ)*(3*Δ)^(γ : ℝ)+M*(3*Δ)/a
  have hcost (upper : Bool) : cost upper a b + cost upper b D ≤ factor*moment := by
    have hv : Measurable (v upper) := by
      cases upper
      · exact measurable_const.add measurable_id
      · exact measurable_const.sub measurable_id
    have he : Measurable (e upper) := (hF.1.measurable.comp hv).sub hv
    have hdist (d : ℝ) (hd : 0 ≤ d) : |v upper d-y| = d := by
      cases upper
      · change |y+d-y| = d
        rw [show y+d-y = d by ring, abs_of_nonneg hd]
      · change |y-d-y| = d
        rw [show y-d-y = -d by ring, abs_neg, abs_of_nonneg hd]
    have hi (d : ℝ) (hd : d ∈ Icc a b) : |e upper d| ≤ Δ :=
      hlocal _ (by simpa only [hdist d (ha₀.le.trans hd.1)] using hd.2)
    have ho (d : ℝ) (hd : d ∈ Icc b D) : |e upper d| ≤ m :=
      hcoarse _ (by simpa only [hdist d (hb₀.le.trans hd.1)] using hd.2)
    have hEn : Real.sqrt (∫ d in b..D, (e upper d)^2) ≤ E/Real.sqrt f := by
      cases upper
      · exact hplus
      · exact hminus
    have hi₁ := (LEANANN3.radial_integrability ha₀ hab he hΔ.le hΔ.le hi).2.2.2
    have ho₁ := (LEANANN3.radial_integrability hb₀ hbD he hΔ.le hm ho).2.2.2
    have hjoin : first upper a b + first upper b D = first upper a D := by
      simp only [first, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_of_le hbD, ← intervalIntegral.integral_of_le (hab.trans hbD)]
      exact intervalIntegral.integral_add_adjacent_intervals hi₁ ho₁
    have hmoment : first upper a D ≤ moment :=
      prefix_buffered_first_moment ha₀ hab hbD hΔ.le hm he hi ho hEn
    have hi₂ := prefix_second_moment_le_first ha₀ hab hΔ.le he hi
    have ho₂ := prefix_second_moment_le_first hb₀ hbD hm he ho
    have houter₀ : 0 ≤ first upper b D :=
      setIntegral_nonneg measurableSet_Icc fun d hd => div_nonneg (abs_nonneg _) (hb₀.le.trans hd.1)
    have ho₂' := ho₂.trans (div_le_div_of_nonneg_left houter₀ ha₀ hab)
    have hlinear := mul_le_mul_of_nonneg_left (add_le_add hi₂ ho₂')
      (show 0 ≤ M*(3*Δ) by positivity)
    change _ ≤ M*(3*Δ)*(first upper a b/a+first upper b D/a) at hlinear
    calc
      _ ≤ factor*(first upper a b+first upper b D) := by
        dsimp only [cost, factor]
        convert add_le_add_left hlinear (2*(A : ℝ)*(3*Δ)^(γ : ℝ)*(first upper a b+first upper b D)) using 1 <;> ring
      _ ≤ factor*moment := by
        rw [hjoin]
        exact mul_le_mul_of_nonneg_left hmoment (by dsimp [factor]; positivity)
  have hCosts := mul_le_mul_of_nonneg_left (add_le_add (hcost false) (hcost true)) hlen
  change len*((cost false a b+cost false b D)+(cost true a b+cost true b D)) ≤
    len*(factor*moment+factor*moment) at hCosts
  change |(∑ j : Fin K, ∫ o, cellScore false S (partnerBand false y a b j) F z o ∂P) +
    (∑ j : Fin K, ∫ o, cellScore true S (partnerBand true y a b j) F z o ∂P) -
    len*radialTilt (foldedRow (fun x u => J (x,u)) F y) b a| ≤
    remainder a Δ + len*(cost false a b+cost true a b) at h₁
  change |(∑ j : Fin H, ∫ o, cellScore false S (partnerBand false y b D j) F z o ∂P) +
    (∑ j : Fin H, ∫ o, cellScore true S (partnerBand true y b D j) F z o ∂P) -
    len*radialTilt (foldedRow (fun x u => J (x,u)) F y) D b| ≤
    remainder b m + len*(cost false b D+cost true b D) at h₂
  rw [← hTilt]
  change |mean false + mean true - _| ≤ remainder a Δ + remainder b m + len*(factor*(2*moment))
  rw [show factor*(2*moment) = factor*moment+factor*moment by ring]
  dsimp only [mean]
  simp only [mul_add] at h₁ h₂ hCosts ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,hCosts],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,hCosts]⟩

#print axioms rough_preliminary_two_annuli_tilt

end GW.LEANFULLC
