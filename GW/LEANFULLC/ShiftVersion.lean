import GW.LEANFULLC.SectionVariation
import GW.LEANFULLC.VisitMarginals
import Mathlib.MeasureTheory.Group.Integral

/-! Compare the original sections, which supply the variation, with the
measurable representative used in the integrals. -/

open Function MeasureTheory Set

namespace GW.LEANFULLC

private abbrev unitInterval := Icc (0 : ℝ) 1

/-- Pull the exceptional sets of both physical section directions back
through the probability clock. -/
theorem ae_ordered_sections_clock {a b : ℝ} {Q : ℝ ≃o ℝ}
    (ha : Q 0 = a) (hb : Q 1 = b) {w : ℝ → ℝ} (hw : Continuous w)
    (hQ' : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (w u) u) (hwpos : ∀ u, 0 < w u)
    {k k' : ℝ × ℝ → ℝ}
    (hver : k' =ᵐ[volume.restrict (LEANG1.orderedTriangle a b)] k) :
    ∀ᵐ v ∂volume.restrict unitInterval,
      (∀ᵐ x ∂volume.restrict unitInterval, Q x < Q v → k' (Q x,Q v) = k (Q x,Q v)) ∧
      (∀ᵐ x ∂volume.restrict unitInterval, Q v < Q x → k' (Q v,Q x) = k (Q v,Q x)) := by
  let P (p : ℝ × ℝ) := p ∈ LEANG1.orderedTriangle a b → k' p = k p
  have hs : MeasurableSet (LEANG1.orderedTriangle a b) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hP : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, P p := by
    rw [← Measure.volume_eq_prod]
    exact (ae_restrict_iff' hs).mp hver
  have hswap : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hPm : ∀ᵐ p ∂Measure.map Prod.swap ((volume : Measure ℝ).prod volume), P p := by
    rw [Measure.prod_swap]
    exact hP
  have hPs : ∀ᵐ p ∂(volume : Measure ℝ).prod volume, P p.swap := hswap.ae_map_iff.mp hPm
  have hP₁ := (Measure.ae_ae_of_ae_prod hPs).filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict (Ioo a b) ≤ volume))
  have hP₂ := (Measure.ae_ae_of_ae_prod hP).filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict (Ioo a b) ≤ volume))
  have hpull {R : ℝ → Prop} (hR : ∀ᵐ x ∂volume.restrict (Ioo a b), R x) :
      ∀ᵐ x ∂volume.restrict unitInterval, R (Q x) := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := 1))]
    exact ae_comp_clock ha hb hw hQ' hwpos hR
  have hv₁ := hpull hP₁
  have hv₂ := hpull hP₂
  have hmem : ∀ᵐ x ∂volume.restrict unitInterval, Q x ∈ Ioo a b :=
    hpull (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hv₁, hv₂, hmem] with v hv₁ hv₂ hv
  have h₁ := hpull (hv₁.filter_mono (ae_mono (Measure.restrict_le_self :
    volume.restrict (Ioo a b) ≤ volume)))
  have h₂ := hpull (hv₂.filter_mono (ae_mono (Measure.restrict_le_self :
    volume.restrict (Ioo a b) ≤ volume)))
  constructor
  · filter_upwards [h₁, hmem] with x hx hxI
    exact fun hlt => hx ⟨hxI, hv, hlt⟩
  · filter_upwards [h₂, hmem] with x hx hxI
    exact fun hlt => hx ⟨hv, hxI, hlt⟩

/-- Shifting the starting argument through a Lebesgue-null set preserves
almost-everywhere equality on any admissible set of starts. -/
theorem ae_shift_on_section {P : ℝ → Prop} {s U : Set ℝ}
    (hs : MeasurableSet s) (hU : MeasurableSet U) {t : ℝ}
    (hmap : MapsTo (fun x => x+t) U s) (hP : ∀ᵐ x ∂volume.restrict s, P x) :
    ∀ᵐ x ∂volume.restrict U, P (x+t) := by
  have hfull := (ae_restrict_iff' hs).mp hP
  have hshift : MeasurePreserving (fun x : ℝ => x+t) volume volume :=
    measurePreserving_add_right volume t
  apply (ae_restrict_iff' hU).mpr
  exact (hshift.quasiMeasurePreserving.ae hfull).mono fun _ hx hxu => hx (hmap hxu)

/-- Apply the section variation estimate to the original section and
integrate the bounded Borel version. -/
theorem section_shift_of_measurable_version {s : Set ℝ} {f f' : ℝ → ℝ} {Q : ℝ ≃o ℝ}
    (hf' : Measurable f') (hV : BoundedVariationOn f s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {U : Set ℝ} (hU : MeasurableSet U) (hsub : U ⊆ Icc 0 (1 - t))
    (hleft : MapsTo Q U s) (hright : MapsTo (fun x => Q (x+t)) U s)
    (hver : ∀ᵐ x ∂volume.restrict unitInterval, Q x ∈ s → f' (Q x) = f (Q x)) :
    (∫ x in U, |f' (Q (x+t)) - f' (Q x)|) ≤ t * (eVariationOn f s).toReal := by
  have hsub' (x : ℝ) (hx : x ∈ U) : x ∈ unitInterval :=
    ⟨(hsub hx).1, by linarith [(hsub hx).2]⟩
  have hmap (x : ℝ) (hx : x ∈ U) : x+t ∈ unitInterval :=
    ⟨by linarith [(hsub hx).1], by linarith [(hsub hx).2]⟩
  have hshift := ae_shift_on_section measurableSet_Icc hU hmap hver
  have hsame : (fun x => |f' (Q (x+t)) - f' (Q x)|) =ᵐ[volume.restrict U]
      (fun x => |f (Q (x+t)) - f (Q x)|) := by
    filter_upwards [hver.filter_mono (ae_mono (Measure.restrict_mono hsub' le_rfl)), hshift,
      ae_restrict_mem hU] with x hx hxt hxU
    rw [hx (hleft hxU), hxt (hright hxU)]
  have hm : Measurable fun x => |f' (Q (x+t)) - f' (Q x)| :=
    continuous_abs.measurable.comp
      (((hf'.comp Q.continuous.measurable).comp (measurable_id.add_const t)).sub
        (hf'.comp Q.continuous.measurable))
  rw [integral_congr_ae hsame]
  exact section_shift_le_variation Q.monotone hV ht ht' hU hsub hleft hright
    (hm.aestronglyMeasurable.congr hsame)

/-- An integrable nonnegative function of the physical partner stays
integrable on the probability scale when the inverse clock derivative
has a positive lower bound. -/
theorem nonnegative_integral_comp_clock {a b : ℝ} {Q : ℝ ≃o ℝ}
    (ha : Q 0 = a) (hb : Q 1 = b) {w g : ℝ → ℝ} (hw : Continuous w)
    (hQ' : ∀ x ∈ unitInterval, HasDerivAt Q (w x) x)
    {d : ℝ} (hd : 0 < d) (hwFloor : ∀ x, d ≤ w x)
    (hg : IntegrableOn g (Icc a b)) (hgpos : ∀ x, 0 ≤ g x) :
    IntegrableOn (g ∘ Q) unitInterval ∧
      (∫ x in unitInterval, g (Q x)) ≤ d⁻¹ * ∫ y in Icc a b, g y := by
  have hcalc := integral_image_eq_integral_abs_deriv_smul (s := unitInterval)
    measurableSet_Icc (fun x hx => (hQ' x hx).hasDerivWithinAt) Q.injective.injOn g
  have hweighted := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := unitInterval)
    measurableSet_Icc (fun x hx => (hQ' x hx).hasDerivWithinAt) Q.injective.injOn g
  rw [Q.image_Icc, ha, hb] at hcalc hweighted
  have hi := hweighted.mp hg
  have hwInv : Continuous (fun x => |w x|⁻¹) :=
    (continuous_abs.comp hw).inv₀ fun x => abs_ne_zero.mpr (hd.trans_le (hwFloor x)).ne'
  have hmeas : AEStronglyMeasurable (g ∘ Q) (volume.restrict unitInterval) := by
    refine (hwInv.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr ?_
    exact Filter.Eventually.of_forall fun x => by
      change |w x|⁻¹ * (|w x| • g (Q x)) = g (Q x)
      rw [smul_eq_mul, inv_mul_cancel_left₀ (abs_ne_zero.mpr (hd.trans_le (hwFloor x)).ne')]
  have hwpos (x : ℝ) : 0 < w x := hd.trans_le (hwFloor x)
  have hbnd (x : ℝ) : g (Q x) ≤ d⁻¹ * (|w x| • g (Q x)) := by
    rw [smul_eq_mul, abs_of_pos (hwpos x), ← mul_assoc]
    exact le_mul_of_one_le_left (hgpos _) (by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hd).mpr (by simpa using hwFloor x))
  have hdom := hi.const_mul d⁻¹
  have hInt : IntegrableOn (g ∘ Q) unitInterval := hdom.mono' hmeas
    (Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hgpos (Q x))] using hbnd x)
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ x in unitInterval, d⁻¹ * (|w x| • g (Q x)) :=
      setIntegral_mono_on hInt hdom measurableSet_Icc fun x _ => hbnd x
    _ = _ := by rw [integral_const_mul, ← hcalc]

#print axioms nonnegative_integral_comp_clock
#print axioms ae_ordered_sections_clock
#print axioms ae_shift_on_section
#print axioms section_shift_of_measurable_version

end GW.LEANFULLC
