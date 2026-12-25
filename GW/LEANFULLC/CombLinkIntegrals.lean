import GW.LEANFULLC.CombElimination
import GW.LEANFULLC.CombLinks

/-! The two separated link laws of S10.2 and the integrability needed for
the eliminated contribution to the score. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

noncomputable section

def combCoreLaw (i : Fin 3) : Measure ℝ := volume.restrict (core i)

instance (i : Fin 3) : IsFiniteMeasure (combCoreLaw i) := by
  unfold combCoreLaw core
  infer_instance

def combRectangleLink (i : Fin 3) : Measure ℝ :=
  (1 / 10 : ℝ≥0∞) • volume.restrict (returnBand i)

instance (i : Fin 3) : IsFiniteMeasure (combRectangleLink i) := by
  unfold combRectangleLink returnBand
  constructor
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)) measure_Icc_lt_top

def CombDesign.profileRegion (D : CombDesign) (i : Fin 3) : Set ℝ :=
  if i = 0 then Icc (3/4 : ℝ) (87/100) \ (D.earlyReturns ∪ D.lateReturns)
  else if i = 1 then D.earlyReturns else D.lateReturns

def CombDesign.profileHeight (D : CombDesign) (i : Fin 3) : ℝ :=
  if i = 0 then D.filler else 8/D.theta

def CombDesign.profileLink (D : CombDesign) (i : Fin 3) : Measure ℝ :=
  ENNReal.ofReal (D.profileHeight i) • volume.restrict (D.profileRegion i)

theorem comb_profile_region {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    MeasurableSet (D.profileRegion i) ∧ D.profileRegion i ⊆ Icc (3/4 : ℝ) (87/100) := by
  obtain ⟨hE,hL,hsub⟩ := comb_return_sets h
  have hr := hsub.trans (Icc_subset_Icc (by norm_num : (3/4:ℝ) ≤ 4/5)
    (by norm_num : (69/80:ℝ) ≤ 87/100))
  unfold CombDesign.profileRegion
  split_ifs
  · exact ⟨measurableSet_Icc.diff (hE.union hL),diff_subset⟩
  · exact ⟨hE,subset_union_left.trans hr⟩
  · exact ⟨hL,subset_union_right.trans hr⟩

theorem comb_profile_finite {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    IsFiniteMeasure (D.profileLink i) := by
  haveI : IsFiniteMeasure (volume.restrict (D.profileRegion i)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (comb_profile_region h i).2).trans_lt measure_Icc_lt_top⟩
  unfold CombDesign.profileLink
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem comb_core_range {i : Fin 3} {x : ℝ} (hx : x ∈ core i) :
    x ∈ Icc (1/10 : ℝ) (3/5) := by
  change coreStart i ≤ x ∧ x ≤ coreStart i+1/10 at hx
  have h₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have h₂ : ((i:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (i:ℕ) ≤ 2 by omega)
  unfold coreStart at hx
  exact ⟨by linarith only [hx.1,h₀],by linarith only [hx.2,h₂]⟩

theorem comb_rectangle_range {i : Fin 3} {u : ℝ} (hu : u ∈ returnBand i) :
    u ∈ Icc (68/100 : ℝ) (87/100) := by
  change 68/100+(i:ℕ)/50 ≤ u ∧ u ≤ 70/100+(i:ℕ)/50 at hu
  have h₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  have h₂ : ((i:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show (i:ℕ) ≤ 2 by omega)
  exact ⟨by linarith only [hu.1,h₀],by linarith only [hu.2,h₂]⟩

theorem comb_core_ae (i : Fin 3) : ∀ᵐ x ∂combCoreLaw i, x ∈ core i :=
  ae_restrict_mem measurableSet_Icc

theorem comb_rectangle_ae (i : Fin 3) :
    ∀ᵐ u ∂combRectangleLink i, u ∈ Icc (68/100 : ℝ) (87/100) :=
  Measure.ae_smul_measure ((ae_restrict_mem (μ := volume) (s := returnBand i)
    measurableSet_Icc).mono fun _ hu => comb_rectangle_range hu) _

theorem comb_profile_ae {D : CombDesign} (h : D.allowed) (i : Fin 3) :
    ∀ᵐ u ∂D.profileLink i, u ∈ Icc (68/100 : ℝ) (87/100) := by
  obtain ⟨hm,hr⟩ := comb_profile_region h i
  exact Measure.ae_smul_measure ((ae_restrict_mem (μ := volume) hm).mono fun _ hu =>
    Icc_subset_Icc_left (by norm_num : (68/100:ℝ) ≤ 3/4) (hr hu)) _

def combLinkDiagonal (i : Fin 3) (p : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1-u)⁻¹ + combLinkTest (combCoreLaw i) p 1 u

theorem comb_link_test_measurable (i : Fin 3) {p v : ℝ → ℝ}
    (hp : Measurable p) (hv : Measurable v) :
    Measurable (combLinkTest (combCoreLaw i) p v) := by
  have hf : Measurable (fun z : ℝ × ℝ => p z.2 * v z.2 / (z.1-z.2)) :=
    ((hp.comp measurable_snd).mul (hv.comp measurable_snd)).div
      (measurable_fst.sub measurable_snd)
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

theorem comb_link_diagonal_measurable (i : Fin 3) {p : ℝ → ℝ} (hp : Measurable p) :
    Measurable (combLinkDiagonal i p) :=
  (measurable_const.sub measurable_id).inv.add (comb_link_test_measurable i hp measurable_const)

theorem comb_link_diagonal_pos (i : Fin 3) {p : ℝ → ℝ}
    (hp : ∀ x ∈ core i, 0 ≤ p x) {u : ℝ} (hu : u ∈ Icc (68/100 : ℝ) (87/100)) :
    0 < combLinkDiagonal i p u := by
  have htest : 0 ≤ combLinkTest (combCoreLaw i) p 1 u :=
    integral_nonneg_of_ae ((comb_core_ae i).mono fun x hx =>
      div_nonneg (by simpa using hp x hx)
        (by linarith only [(comb_core_range hx).2,hu.1]))
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by linarith only [hu.2])) htest

theorem comb_link_slice_integrable (i : Fin 3) {p v : ℝ → ℝ} {P V : ℝ}
    (hp : Measurable p) (hv : Measurable v) (hP : 0 ≤ P)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (hvB : ∀ x ∈ core i, |v x| ≤ V)
    {u : ℝ} (hu : u ∈ Icc (68/100 : ℝ) (87/100)) :
    Integrable (fun x => p x * v x / (u-x)) (combCoreLaw i) := by
  refine (integrable_const (P*V/(2/25))).mono'
    (((hp.mul hv).div (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [comb_core_ae i] with x hx
  have hgap : (2/25 : ℝ) ≤ u-x := by linarith only [(comb_core_range hx).2,hu.1]
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hgap)]
  exact (div_le_div_of_nonneg_right (mul_le_mul (hpB x hx) (hvB x hx) (abs_nonneg _) hP)
    (by linarith)).trans
    (div_le_div_of_nonneg_left (mul_nonneg hP ((abs_nonneg _).trans (hvB x hx)))
      (by norm_num) hgap)

theorem comb_link_eliminated_integrable (i : Fin 3) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (68/100 : ℝ) (87/100))
    {p e v : ℝ → ℝ} {P E V : ℝ} (hp : Measurable p) (he : Measurable e) (hv : Measurable v)
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (hp₀ : ∀ x ∈ core i, 0 ≤ p x) (hpB : ∀ x ∈ core i, |p x| ≤ P)
    (heB : ∀ x ∈ core i, |e x| ≤ E) (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    Integrable (fun z : ℝ × ℝ =>
      (p z.1 * e z.1 / (z.2-z.1)) *
        (combLinkTest (combCoreLaw i) p v z.2 / combLinkDiagonal i p z.2))
      ((combCoreLaw i).prod μ) := by
  have hψ := comb_link_test_measurable i hp hv
  have hH := comb_link_diagonal_measurable i hp
  have hm : Measurable (fun z : ℝ × ℝ =>
      (p z.1 * e z.1 / (z.2-z.1)) *
        (combLinkTest (combCoreLaw i) p v z.2 / combLinkDiagonal i p z.2)) :=
    (((hp.comp measurable_fst).mul (he.comp measurable_fst)).div
      (measurable_snd.sub measurable_fst)).mul ((hψ.comp measurable_snd).div (hH.comp measurable_snd))
  refine (integrable_const (P*E/(2/25)*V)).mono' hm.aestronglyMeasurable ?_
  have hpair : ∀ᵐ z ∂(combCoreLaw i).prod μ, z ∈ core i ×ˢ Icc (68/100 : ℝ) (87/100) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
      ((comb_core_ae i).mono fun _ hx => hμ.mono fun _ hu => ⟨hx,hu⟩)
  filter_upwards [hpair] with z hz
  obtain ⟨hx,hu⟩ := hz
  have hgap : (2/25:ℝ) ≤ z.2-z.1 := by linarith only [(comb_core_range hx).2,hu.1]
  have hpos := comb_link_diagonal_pos i hp₀ hu
  have hvInt := comb_link_slice_integrable i hp hv hP hpB hvB hu
  have h1Int := comb_link_slice_integrable i hp (v := 1) (V := 1)
    measurable_const hP hpB (by simp) hu
  have hv' : |combLinkTest (combCoreLaw i) p v z.2| ≤
      combLinkTest (combCoreLaw i) p 1 z.2 * V := by
    rw [← Real.norm_eq_abs, combLinkTest, combLinkTest, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hvInt.norm (h1Int.mul_const V) ?_
    filter_upwards [comb_core_ae i] with x hxc
    have hxcgap : 0 < z.2-x := by linarith only [(comb_core_range hxc).2,hu.1]
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (hp₀ x hxc),abs_of_pos hxcgap,Pi.one_apply,
      mul_one,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hvB x hxc) (hp₀ x hxc)) hxcgap.le
  have htest : |combLinkTest (combCoreLaw i) p v z.2| / combLinkDiagonal i p z.2 ≤ V := by
    apply (div_le_iff₀ hpos).2
    refine hv'.trans ?_
    unfold combLinkDiagonal
    have hlast : 0 ≤ (1-z.2)⁻¹ := inv_nonneg.mpr (by linarith only [hu.2])
    rw [mul_comm V]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hlast) hV
  have he' : |p z.1| * |e z.1| / (z.2-z.1) ≤ P*E/(2/25) :=
    (div_le_div_of_nonneg_right (mul_le_mul (hpB _ hx) (heB _ hx) (abs_nonneg _) hP)
      (by linarith)).trans (div_le_div_of_nonneg_left (mul_nonneg hP hE) (by norm_num) hgap)
  rw [Real.norm_eq_abs, abs_mul,abs_div,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hgap),
    abs_div,abs_of_pos hpos]
  exact mul_le_mul he' htest (by positivity) (by positivity)

/-- Both actual link types satisfy the Fubini premise, also after
restricting the profile link to any eliminated set. -/
theorem comb_actual_eliminated_integrable {D : CombDesign} (h : D.allowed) (i : Fin 3)
    (removed : Set ℝ) {e v : ℝ → ℝ} {E V : ℝ}
    (he : Measurable e) (hv : Measurable v) (hE : 0 ≤ E) (hV : 0 ≤ V)
    (heB : ∀ x ∈ core i, |e x| ≤ E) (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    Integrable (fun z : ℝ × ℝ =>
      (D.peakAt i z.1 * e z.1 / (z.2-z.1)) *
        (combLinkTest (combCoreLaw i) (D.peakAt i) v z.2 /
          combLinkDiagonal i (D.peakAt i) z.2))
      ((combCoreLaw i).prod ((D.profileLink i).restrict removed)) ∧
    Integrable (fun z : ℝ × ℝ =>
      (10 * e z.1 / (z.2-z.1)) *
        (combLinkTest (combCoreLaw i) (fun _ => 10) v z.2 /
          combLinkDiagonal i (fun _ => 10) z.2))
      ((combCoreLaw i).prod (combRectangleLink i)) := by
  haveI := comb_profile_finite h i
  have hcopy := h
  obtain ⟨_,_,_,_,_,hwidth,_,_,_,_,_,_,_,_,_,_,hsmooth,_,hpeak,_⟩ := hcopy
  have hp : Measurable (D.peakAt i) :=
    hsmooth.continuous.measurable.comp (measurable_id.sub measurable_const)
  refine ⟨comb_link_eliminated_integrable i
    ((ae_mono Measure.restrict_le_self) (comb_profile_ae h i)) hp he hv
    (show 0 ≤ 2/D.peakWidth by positivity) hE hV
    (fun x _ => (hpeak (x-coreStart i)).1) (fun x _ => ?_) heB hvB,
    comb_link_eliminated_integrable i (comb_rectangle_ae i) measurable_const he hv
      (P := 10) (by norm_num) hE hV (by norm_num) (by norm_num) heB hvB⟩
  rw [CombDesign.peakAt,abs_of_nonneg (hpeak _).1]
  exact (hpeak _).2

#print axioms comb_actual_eliminated_integrable

end

end GW.LEANFULLC
