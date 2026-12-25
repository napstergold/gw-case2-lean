import GW.LEANFULLC.CombPopulationLink
import GW.LEANFULLC.CombLawDecomposition

/-! Symmetrize the middle-mark term for pairs with two visits in one core. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 (orderedTriangle originalDesign)

noncomputable section

private def ascendingPairs : Set (ℝ × ℝ) := {z | z.1 < z.2}

private theorem ascendingPairs_measurable : MeasurableSet ascendingPairs :=
  measurableSet_lt measurable_fst measurable_snd

private theorem core_prod_ae (i : Fin 3) :
    ∀ᵐ z ∂(combCoreLaw i).prod (combCoreLaw i), z ∈ core i ×ˢ core i :=
  (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    ((comb_core_ae i).mono fun _ hx => (comb_core_ae i).mono fun _ hy => ⟨hx,hy⟩)

private theorem internal_law (D : CombDesign) (h : D.allowed) (i : Fin 3) :
    originalDesign 0 1 (combInternalComponent D i) =
      (((combCoreLaw i).prod (combCoreLaw i)).restrict ascendingPairs).withDensity
        (ENNReal.ofReal ∘ combInternalComponent D i) := by
  have hC : MeasurableSet (core i ×ˢ core i) := measurableSet_Icc.prod measurableSet_Icc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,_,_,_,_,_,_⟩ := h
  have hzero (x : ℝ) (hx : x ∉ core i) : D.bumpAt i x = 0 := by
    by_contra hn
    have ht := hb (subset_closure (Function.mem_support.mpr
      (show D.bump (x-coreStart i) ≠ 0 from hn)))
    apply hx
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hf : ENNReal.ofReal ∘ combInternalComponent D i =
      (core i ×ˢ core i).indicator (ENNReal.ofReal ∘ combInternalComponent D i) := by
    funext z
    by_cases hz : z ∈ core i ×ˢ core i
    · exact (indicator_of_mem hz _).symm
    · rw [indicator_of_not_mem hz]
      by_cases hx : z.1 ∈ core i
      · simp [Function.comp_def, combInternalComponent, hzero z.2 (fun hy => hz ⟨hx,hy⟩)]
      · simp [Function.comp_def, combInternalComponent, hzero z.1 hx]
  have hset : orderedTriangle (0:ℝ) 1 ∩ (core i ×ˢ core i) =
      (core i ×ˢ core i) ∩ ascendingPairs := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2,hz.1.2.2⟩
    · rintro ⟨⟨hx,hy⟩,hlt⟩
      have hxr := comb_core_range hx
      have hyr := comb_core_range hy
      exact ⟨⟨⟨by linarith only [hxr.1],by linarith only [hxr.2]⟩,
        ⟨by linarith only [hyr.1],by linarith only [hyr.2]⟩,hlt⟩,⟨hx,hy⟩⟩
  unfold originalDesign combCoreLaw
  rw [Measure.prod_restrict, Measure.volume_eq_prod]
  conv_lhs => rw [hf,withDensity_indicator hC]
  rw [Measure.restrict_restrict hC, Measure.restrict_restrict ascendingPairs_measurable]
  congr 2
  exact (inter_comm _ _).trans (hset.trans (inter_comm _ _))

def combInternalDiagonal (D : CombDesign) (i : Fin 3) (x : ℝ) : ℝ :=
  D.kappa * D.bumpAt i x * ((∫ y in core i ∩ Ioi x, D.bumpAt i y) / x +
    (∫ y in core i ∩ Iio x, D.bumpAt i y) / (1-x))

/-- The internal pairs contribute their two tail marginals and a symmetric
difference kernel with the unregularized denominator. -/
theorem comb_population_internal (D : CombDesign) (h : D.allowed) (i : Fin 3)
    {e v φ : ℝ → ℝ} {E V L : ℝ} (he : Measurable e) (hv : Measurable v)
    (hE : 0 ≤ E) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (heB : ∀ x ∈ core i, |e x| ≤ E) (hvB : ∀ x ∈ core i, |v x| ≤ V)
    (hLip : ∀ x ∈ core i, ∀ y ∈ core i, |v x-v y| ≤ L*|x-y|)
    (hφ : ∀ x ∈ core i, φ x = v x) :
    let law := originalDesign 0 1 (combInternalComponent D i)
    let f := fun x => e x * (combInternalDiagonal D i x * v x +
      ∫ y, combInternalComponent D i (x,y) * ((v x-v y)/|x-y|) ∂combCoreLaw i)
    Integrable (combVisitScore e φ) law ∧ (∫ z, combVisitScore e φ z ∂law) =
      (∫ x, f x ∂combCoreLaw i) ∧ Integrable f (combCoreLaw i) := by
  intro law f
  let ν := combCoreLaw i
  let b := D.bumpAt i
  let w := combInternalComponent D i
  let q := fun z : ℝ × ℝ => (v z.1-v z.2)/|z.1-z.2|
  let A := ascendingPairs.indicator (fun z => w z * e z.1 * (v z.1/z.1 + q z))
  let B := ascendingPairs.indicator (fun z => w z * e z.2 * (v z.2/(1-z.2) - q z))
  have hk := (comb_kappa_pos h).le
  have hc := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_,hbb,_,_,_,_,_⟩ := hc
  have hbM : Measurable b := hb.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hwM : Measurable w := measurable_const.mul ((hbM.comp measurable_fst).mul (hbM.comp measurable_snd))
  have hqM : Measurable q := ((hv.comp measurable_fst).sub (hv.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd).abs
  have hw₀ (z : ℝ × ℝ) : 0 ≤ w z := mul_nonneg hk (mul_nonneg (hbb _).1 (hbb _).1)
  have hwB (z : ℝ × ℝ) : |w z| ≤ D.kappa := by
    rw [abs_of_nonneg (hw₀ z)]
    exact mul_le_of_le_one_right hk (mul_le_one₀ (hbb _).2 (hbb _).1 (hbb _).2)
  have hqB {x y} (hx : x ∈ core i) (hy : y ∈ core i) : |q (x,y)| ≤ L := by
    by_cases hxy : x = y
    · subst y
      simpa [q] using hL
    · have hpos := abs_pos.mpr (sub_ne_zero.mpr hxy)
      simpa only [q,abs_div,abs_abs] using (div_le_iff₀ hpos).2 (hLip x hx y hy)
  have hfirst {x} (hx : x ∈ core i) : |v x/x| ≤ 10*V := by
    have hx₀ := (comb_core_range hx).1
    rw [abs_div,abs_of_pos (by linarith only [hx₀] : 0 < x)]
    apply (div_le_iff₀ (by linarith only [hx₀] : 0 < x)).2
    calc
      _ ≤ V := hvB x hx
      _ = (10*V)*(1/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx₀ (by positivity)
  have hlast {x} (hx : x ∈ core i) : |v x/(1-x)| ≤ (5/2)*V := by
    have hx₁ := (comb_core_range hx).2
    rw [abs_div,abs_of_pos (by linarith only [hx₁] : 0 < 1-x)]
    apply (div_le_iff₀ (by linarith only [hx₁] : 0 < 1-x)).2
    calc
      _ ≤ V := hvB x hx
      _ = ((5/2)*V)*(2/5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx₁]) (by positivity)
  have hA : Integrable A (ν.prod ν) := by
    have hm : Measurable A := ((hwM.mul (he.comp measurable_fst)).mul
      (((hv.comp measurable_fst).div measurable_fst).add hqM)).indicator ascendingPairs_measurable
    refine (integrable_const (D.kappa*E*(10*V+L))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [core_prod_ae i] with z hz
    change ‖A z‖ ≤ _
    by_cases hz' : z ∈ ascendingPairs
    · rw [Real.norm_eq_abs, show A z = _ from indicator_of_mem hz' _,abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hwB z) (heB _ hz.1) (abs_nonneg _) hk)
        ((abs_add_le _ _).trans (add_le_add (hfirst hz.1) (hqB hz.1 hz.2))) (abs_nonneg _) (by positivity)
    · rw [show A z = 0 from indicator_of_not_mem hz' _,norm_zero]
      positivity
  have hB : Integrable B (ν.prod ν) := by
    have hm : Measurable B := ((hwM.mul (he.comp measurable_snd)).mul
      (((hv.comp measurable_snd).div (measurable_const.sub measurable_snd)).sub hqM)).indicator
        ascendingPairs_measurable
    refine (integrable_const (D.kappa*E*((5/2)*V+L))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [core_prod_ae i] with z hz
    change ‖B z‖ ≤ _
    by_cases hz' : z ∈ ascendingPairs
    · rw [Real.norm_eq_abs, show B z = _ from indicator_of_mem hz' _,abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul (hwB z) (heB _ hz.2) (abs_nonneg _) hk)
        ((abs_sub _ _).trans (add_le_add (hlast hz.2) (hqB hz.1 hz.2))) (abs_nonneg _) (by positivity)
    · rw [show B z = 0 from indicator_of_not_mem hz' _,norm_zero]
      positivity
  have hscore : ascendingPairs.indicator (fun z => w z * combVisitScore e φ z) =ᵐ[ν.prod ν] A+B := by
    filter_upwards [core_prod_ae i] with z hz
    by_cases hlt : z ∈ ascendingPairs
    · have h : z.1 < z.2 := hlt
      simp only [A,B,indicator_of_mem hlt,Pi.add_apply,combVisitScore,combLinearLinkScore,
        hφ _ hz.1,hφ _ hz.2,q,abs_of_neg (sub_neg.mpr h)]
      rw [neg_sub]
      simp only [div_eq_mul_inv]
      ring
    · simp [A,B,indicator_of_not_mem hlt]
  have hwi : ∀ᵐ z ∂(ν.prod ν).restrict ascendingPairs, ENNReal.ofReal (w z) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hw' : Measurable (ENNReal.ofReal ∘ w) := ENNReal.measurable_ofReal.comp hwM
  have hmeas : (fun z => ((ENNReal.ofReal ∘ w) z).toReal • combVisitScore e φ z) =
      fun z => w z * combVisitScore e φ z := by
    funext z
    rw [Function.comp_apply,ENNReal.toReal_ofReal (hw₀ z),smul_eq_mul]
  have hslice : (fun x => ∫ y, (A (x,y) + B (y,x)) ∂ν) =ᵐ[ν] f := by
    filter_upwards [comb_core_ae i] with x hx
    let hi := (Ioi x).indicator b
    let lo := (Iio x).indicator b
    let mid := fun y => w (x,y) * q (x,y)
    have hib : Integrable hi ν := (integrable_const (1:ℝ)).mono'
      (hbM.indicator measurableSet_Ioi).aestronglyMeasurable (ae_of_all _ fun y => by
        by_cases hy : y ∈ Ioi x
        · simpa [hi,hy,Real.norm_eq_abs,b,CombDesign.bumpAt,abs_of_nonneg (hbb (y-coreStart i)).1] using (hbb (y-coreStart i)).2
        · simp [hi,indicator_of_not_mem hy])
    have lob : Integrable lo ν := (integrable_const (1:ℝ)).mono'
      (hbM.indicator measurableSet_Iio).aestronglyMeasurable (ae_of_all _ fun y => by
        by_cases hy : y ∈ Iio x
        · simpa [lo,hy,Real.norm_eq_abs,b,CombDesign.bumpAt,abs_of_nonneg (hbb (y-coreStart i)).1] using (hbb (y-coreStart i)).2
        · simp [lo,indicator_of_not_mem hy])
    have hm : Integrable mid ν := by
      let sectionMap := fun y : ℝ => (x,y)
      have hmap : Measurable sectionMap := measurable_const.prodMk measurable_id
      refine (integrable_const (D.kappa*L)).mono'
        (((hwM.mul hqM).comp hmap).aestronglyMeasurable) ?_
      filter_upwards [comb_core_ae i] with y hy
      change ‖mid y‖ ≤ _
      rw [Real.norm_eq_abs, show mid y = _ from rfl, abs_mul]
      exact mul_le_mul (hwB _) (hqB hx hy) (abs_nonneg _) hk
    have hflip (y : ℝ) : q (y,x) = -q (x,y) := by
      dsimp [q]
      rw [abs_sub_comm y x, ← neg_div, neg_sub]
    calc
      _ = ∫ y, e x * (hi y * (D.kappa*b x*(v x/x)) +
          lo y * (D.kappa*b x*(v x/(1-x))) + mid y) ∂ν := by
        apply integral_congr_ae
        filter_upwards with y
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · simp only [Pi.add_apply, A, B, Prod.swap_prod_mk, indicator_of_mem (show (x,y) ∈ ascendingPairs from hxy),
            indicator_of_not_mem (show (y,x) ∉ ascendingPairs from hxy.asymm),add_zero,
            hi,lo,indicator_of_mem (show y ∈ Ioi x from hxy),indicator_of_not_mem (show y ∉ Iio x from hxy.asymm),
            zero_mul,mid, w, combInternalComponent,b]
          ring
        · simp [A,B,ascendingPairs,hi,lo,mid,q]
        · simp only [Pi.add_apply, A, B, Prod.swap_prod_mk, indicator_of_mem (show (y,x) ∈ ascendingPairs from hyx),
            indicator_of_not_mem (show (x,y) ∉ ascendingPairs from hyx.asymm),zero_add,
            hi,lo,indicator_of_mem (show y ∈ Iio x from hyx),indicator_of_not_mem (show y ∉ Ioi x from hyx.asymm),
            zero_mul,mid, w, combInternalComponent,b,hflip,sub_neg_eq_add]
          ring
      _ = _ := by
        have ht1 := hib.mul_const (D.kappa*b x*(v x/x))
        have ht2 := lob.mul_const (D.kappa*b x*(v x/(1-x)))
        have he1 := integral_add (ht1.add ht2) hm
        have he2 := integral_add ht1 ht2
        simp only [Pi.add_apply] at he1 he2
        rw [integral_const_mul,he1,he2,integral_mul_const,integral_mul_const]
        have hhi : (∫ y, hi y ∂ν) = ∫ y in core i ∩ Ioi x, b y := by
          change (∫ y in core i, (Ioi x).indicator b y) = _
          rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,inter_comm]
        have hlo : (∫ y, lo y ∂ν) = ∫ y in core i ∩ Iio x, b y := by
          change (∫ y in core i, (Iio x).indicator b y) = _
          rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,inter_comm]
        rw [hhi,hlo]
        dsimp [f,combInternalDiagonal,b, mid,w,q,ν]
        ring
  have hBswap : Integrable (fun z => B z.swap) (ν.prod ν) := hB.swap
  have hsliceI : Integrable f ν := (hA.add hBswap).integral_prod_left.congr hslice
  dsimp only [law]
  rw [internal_law D h i]
  refine ⟨?_,?_,hsliceI⟩
  · apply (integrable_withDensity_iff_integrable_smul' hw' hwi).2
    rw [hmeas]
    exact (integrable_indicator_iff ascendingPairs_measurable).1 ((hA.add hB).congr hscore.symm)
  rw [integral_withDensity_eq_integral_toReal_smul hw' hwi,hmeas,← integral_indicator ascendingPairs_measurable,
    integral_congr_ae hscore, show (∫ z, (A+B) z ∂ν.prod ν) = _ from integral_add hA hB,
    show (∫ z, B z ∂ν.prod ν) = ∫ z, B z.swap ∂ν.prod ν from (integral_prod_swap B).symm,
    ← integral_add hA hBswap]
  exact (integral_prod _ (hA.add hBswap)).trans (integral_congr_ae hslice)

end

end GW.LEANFULLC
