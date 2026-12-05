import GW.LEANK1B.WeakScore
import GW.LEANH1.Geometry
import GW.LEANL6.Multipliers
import GW.LEANL6.WeightedEvent
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set MeasureTheory Function
open scoped Interval

namespace GW.LEANC3

open LEANK1B

private theorem affine_mem {t x y : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    (1-t)*x+t*y ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.1) (mul_nonneg ht.1 hy.1)
  · linarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hy.2 ht.1]

/-- Transfer the weak-score discrepancy from four families of threshold
rectangles. The outer segment parameter is integrated only after the
threshold estimate, so the diagonal needs no separate differentiability argument. -/
theorem divided_difference_of_threshold_rectangles
    {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hxr : ∀ x, X x ∈ Icc (0 : ℝ) 1) (hyr : ∀ x, Y x ∈ Icc (0 : ℝ) 1)
    {g g' g'' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g') (hg'' : Continuous g'')
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' x) x)
    (hd' : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' x) x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgA : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ A)
    (hg'A : ∀ x ∈ Icc (0 : ℝ) 1, |g' x| ≤ A)
    (hg''A : ∀ x ∈ Icc (0 : ℝ) 1, |g'' x| ≤ A)
    (h0 : |μ.real univ - ν.real univ| ≤ B)
    (hx : ∀ t, |μ.real {z | t ≤ X z} - ν.real {z | t ≤ X z}| ≤ B)
    (hy : ∀ t, |μ.real {z | t ≤ Y z} - ν.real {z | t ≤ Y z}| ≤ B)
    (hxy : ∀ t : ℝ × ℝ, |μ.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z} -
        ν.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z}| ≤ B) :
    |(∫ z, dividedDifference g (X z) (Y z) ∂μ) -
      ∫ z, dividedDifference g (X z) (Y z) ∂ν| ≤ 4 * B * A := by
  let W (t x y : ℝ) := g ((1-t)*x+t*y)
  let Wx (t x y : ℝ) := (1-t)*g' ((1-t)*x+t*y)
  let Wy (t x y : ℝ) := t*g' ((1-t)*x+t*y)
  let Wxy (t x y : ℝ) := (1-t)*t*g'' ((1-t)*x+t*y)
  have hdx (t x y : ℝ) (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      HasDerivAt (fun z => W t z y) (Wx t x y) x := by
    simpa only [W, Wx, one_mul, mul_one, mul_comm, Function.comp_def, id_eq] using
      (hd _ (affine_mem ht hx hy)).comp x
        (((hasDerivAt_id x).const_mul (1-t)).add_const (t*y))
  have hdy (t x y : ℝ) (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      HasDerivAt (W t x) (Wy t x y) y := by
    simpa only [W, Wy, one_mul, mul_one, mul_comm, Function.comp_def, id_eq] using
      (hd _ (affine_mem ht hx hy)).comp y
        (((hasDerivAt_id y).const_mul t).const_add ((1-t)*x))
  have hdxy (t x y : ℝ) (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
      HasDerivAt (Wx t x) (Wxy t x y) y := by
    simpa only [Wx, Wxy, one_mul, mul_assoc, mul_left_comm, mul_comm, Function.comp_def, id_eq] using
      ((hd' _ (affine_mem ht hx hy)).comp y
        (((hasDerivAt_id y).const_mul t).const_add ((1-t)*x))).const_mul (1-t)
  have hcx (t y : ℝ) : Continuous (fun x => Wx t x y) :=
    continuous_const.mul (hg'.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hcy (t x : ℝ) : Continuous (Wy t x) :=
    continuous_const.mul (hg'.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hcxy (t : ℝ) : Continuous (fun p : ℝ × ℝ => Wxy t p.1 p.2) :=
    continuous_const.mul (hg''.comp ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)))
  let I := volume.restrict (Ioc (0 : ℝ) 1)
  have hI : I.real univ = 1 := by simp [I, Measure.real, Real.volume_Ioc]
  have hIprod : (I.prod I).real univ = 1 := by
    rw [Measure.real, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, hI,
      one_mul]
  have hprod : I.prod I = (volume.prod volume).restrict
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := Measure.prod_restrict ..
  have hiXY (t : ℝ) : Integrable (fun p : ℝ × ℝ => Wxy t p.1 p.2) (I.prod I) := by
    rw [hprod, ← Measure.volume_eq_prod]
    exact ((hcxy t).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h0r : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hslice (t : ℝ) (ht : t ∈ Icc 0 1) :
      |(∫ z, W t (X z) (Y z) ∂μ) - ∫ z, W t (X z) (Y z) ∂ν| ≤ 4 * B * A := by
    have hcorner (z : Ω) :=
      LEANL6.fitted_corner_expansion (hxr z).1 (hyr z).1
        (fun x hx => hdx t x 0 ht ⟨hx.1, hx.2.trans (hxr z).2⟩ h0r)
        (fun y hy => hdy t 0 y ht h0r ⟨hy.1, hy.2.trans (hyr z).2⟩)
        (fun x hx => hdx t x (Y z) ht ⟨hx.1, hx.2.trans (hxr z).2⟩ (hyr z))
        (fun x hx y hy => hdxy t x y ht ⟨hx.1, hx.2.trans (hxr z).2⟩
          ⟨hy.1, hy.2.trans (hyr z).2⟩)
        ((hcx t 0).intervalIntegrable _ _) ((hcy t 0).intervalIntegrable _ _)
        ((hcx t (Y z)).intervalIntegrable _ _)
        (fun x _ => ((hcxy t).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    have he := LEANL6.fitted_weight_event μ ν hX hY hxr hyr (hcx t 0).measurable
      (hcy t 0).measurable (hcxy t).measurable
      ((hcx t 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hcy t 0).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hiXY t) hcorner h0 hx hy hxy
    have hsingle (f : ℝ → ℝ) (hf : Continuous f)
        (hb : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ A) :
        (∫ x, |f x| ∂I) ≤ A := by
      have hz := integral_mono_ae
        (show Integrable (fun x => |f x|) I from
          (hf.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)) (integrable_const A)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun x hx =>
          hb x (Ioc_subset_Icc_self hx))
      simpa only [integral_const, smul_eq_mul, hI, one_mul] using hz
    have hXb : (∫ x, |Wx t x 0| ∂I) ≤ A := hsingle _ (hcx t 0) fun x hx => by
      dsimp only [Wx]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (mul_le_mul_of_nonneg_left (hg'A _ (affine_mem ht hx h0r))
        (sub_nonneg.mpr ht.2)).trans (mul_le_of_le_one_left hA (by linarith [ht.1]))
    have hYb : (∫ y, |Wy t 0 y| ∂I) ≤ A := hsingle _ (hcy t 0) fun y hy => by
      dsimp only [Wy]
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (hg'A _ (affine_mem ht h0r hy)) ht.1).trans
        (mul_le_of_le_one_left hA ht.2)
    have hXYb : (∫ p, |Wxy t p.1 p.2| ∂I.prod I) ≤ A := by
      have hm : ∀ᵐ p ∂I.prod I, p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
        rw [hprod]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have hz := integral_mono_ae (hiXY t).abs (integrable_const A) (hm.mono fun p hp => by
        dsimp only [Wxy]
        rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1)]
        exact (mul_le_mul_of_nonneg_left
          (hg''A _ (affine_mem ht (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2)))
          (mul_nonneg (sub_nonneg.mpr ht.2) ht.1)).trans
          (mul_le_of_le_one_left hA (mul_le_one₀ (by linarith [ht.1]) ht.1 ht.2)))
      simpa only [integral_const, smul_eq_mul, hIprod, one_mul] using hz
    exact he.trans ((mul_le_mul_of_nonneg_left
      (show |W t 0 0| + (∫ x, |Wx t x 0| ∂I) + (∫ y, |Wy t 0 y| ∂I) +
          (∫ p, |Wxy t p.1 p.2| ∂I.prod I) ≤ 4*A by
        linarith [hgA _ (affine_mem ht h0r h0r)]) hB).trans_eq (by ring))
  let V (p : Ω × ℝ) := W p.2 (X p.1) (Y p.1)
  have hV : Measurable V :=
    hg.measurable.comp (((measurable_const.sub measurable_snd).mul (hX.comp measurable_fst)).add
      (measurable_snd.mul (hY.comp measurable_fst)))
  have hi (κ : Measure Ω) [IsFiniteMeasure κ] : Integrable V (κ.prod I) := by
    apply (integrable_const A).mono' hV.aestronglyMeasurable
    have hm : ∀ᵐ p ∂κ.prod I, p.2 ∈ Ioc (0 : ℝ) 1 := by
      rw [show κ.prod I = (κ.prod volume).restrict (univ ×ˢ Ioc (0 : ℝ) 1) by
        conv_lhs => rw [← Measure.restrict_univ (μ := κ)]
        exact Measure.prod_restrict ..]
      exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)).mono fun _ h => h.2
    exact hm.mono fun p hp => by
      rw [Real.norm_eq_abs]
      exact hgA _ (affine_mem (Ioc_subset_Icc_self hp) (hxr p.1) (hyr p.1))
  have hs (κ : Measure Ω) [IsFiniteMeasure κ] :
      (∫ z, dividedDifference g (X z) (Y z) ∂κ) = ∫ t, ∫ z, V (z,t) ∂κ ∂I := by
    simp_rw [dividedDifference, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_integral_swap (hi κ)
  rw [hs μ, hs ν, ← integral_sub (hi μ).integral_prod_right (hi ν).integral_prod_right,
    ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le (integrable_const (4*B*A) : Integrable _ I)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht => by
      rw [Real.norm_eq_abs]
      exact hslice t (Ioc_subset_Icc_self ht))
  simpa only [integral_const, smul_eq_mul, hI, one_mul] using hb

open LEANG1 LEANMIX
open scoped ENNReal

/-- Coordinates used by the common marked rectangle event. -/
def taggedObservation (o : Observation) : Fin 3 × (ℝ × ℝ) :=
  (o.2, o.1.val 0, o.1.val 1)

theorem measurable_taggedObservation : Measurable taggedObservation :=
  measurable_snd.prodMk (((measurable_visit 0).comp measurable_fst).prodMk
    ((measurable_visit 1).comp measurable_fst))

private def lowerLevel (F : ℝ → ℝ) (o : Observation) : ℝ :=
  if o.2 = 0 then 0 else if o.2 = 1 then F (o.1.val 0) else F (o.1.val 1)

private def upperLevel (F : ℝ → ℝ) (o : Observation) : ℝ :=
  if o.2 = 0 then F (o.1.val 0) else if o.2 = 1 then F (o.1.val 1) else 1

private theorem measurable_lowerLevel {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (lowerLevel F) :=
  measurable_const.ite (measurable_snd (measurableSet_singleton _))
    ((hF.comp ((measurable_visit 0).comp measurable_fst)).ite
      (measurable_snd (measurableSet_singleton _))
      (hF.comp ((measurable_visit 1).comp measurable_fst)))

private theorem measurable_upperLevel {F : ℝ → ℝ} (hF : Measurable F) :
    Measurable (upperLevel F) :=
  (hF.comp ((measurable_visit 0).comp measurable_fst)).ite
    (measurable_snd (measurableSet_singleton _))
    ((hF.comp ((measurable_visit 1).comp measurable_fst)).ite
      (measurable_snd (measurableSet_singleton _)) measurable_const)

private theorem score_eq_levels (g F : ℝ → ℝ) (o : Observation) :
    weakScore (dividedDifference g) F (reduce o) =
      dividedDifference g (lowerLevel F o) (upperLevel F o) := by
  rcases o with ⟨v,i⟩
  fin_cases i
  · rfl
  · have h := occupied_middle v (0 : Fin 1)
    change occupied v (1 : Fin 3) = .inr (.inl (v.val 0,v.val 1)) at h
    simp [reduce, h, weakScore, lowerLevel, upperLevel]
  · have h := occupied_last v
    change occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) at h
    simp [reduce, h, weakScore, lowerLevel, upperLevel]

private theorem bounded_levels {F : ℝ → ℝ} (hF : ValidCDF F) (o : Observation) :
    lowerLevel F o ∈ Icc 0 1 ∧ upperLevel F o ∈ Icc 0 1 := by
  have h0 := hF.2 _ (o.1.property.2 0)
  have h1 := hF.2 _ (o.1.property.2 1)
  by_cases ha : o.2 = 0
  · exact ⟨by simp [lowerLevel, ha, zero_le_one], by simpa [upperLevel, ha] using h0⟩
  · by_cases hb : o.2 = 1
    · simpa [lowerLevel, upperLevel, ha, hb] using And.intro h0 h1
    · exact ⟨by simpa [lowerLevel, ha, hb] using h1,
        by simp [upperLevel, ha, hb, zero_le_one]⟩

/-- A fitted upper threshold on the compact design is a mesh-compatible
interval. The infimum handles jumps and either endpoint convention. -/
private theorem fitted_threshold_interval {F : ℝ → ℝ} (hF : Monotone F) (t : ℝ) :
    ∃ a ∈ Icc (0 : ℝ) 1, Ioo a 1 ⊆ {x ∈ Icc a 1 | t ≤ F x} ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, (t ≤ F x ↔ x ∈ {x ∈ Icc a 1 | t ≤ F x}) := by
  let S := {x ∈ Icc (0 : ℝ) 1 | t ≤ F x}
  have hb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  by_cases he : S.Nonempty
  · let a := sInf S
    have ha0 : 0 ≤ a := le_csInf he fun x hx => hx.1.1
    have ha1 : a ≤ 1 := by
      obtain ⟨x,hx⟩ := he
      exact (csInf_le hb hx).trans hx.1.2
    refine ⟨a, ⟨ha0,ha1⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt he hy.1
      exact ⟨Ioo_subset_Icc_self hy, hz.2.trans (hF hzy.le)⟩
    · intro y hy
      exact ⟨fun h => ⟨⟨csInf_le hb ⟨⟨hy.1.le,hy.2.le⟩,h⟩,hy.2.le⟩,h⟩, fun h => h.2⟩
  · refine ⟨1, ⟨zero_le_one,le_rfl⟩, by simp, ?_⟩
    intro x hx
    exact ⟨fun h => (he ⟨x,⟨hx.1.le,hx.2.le⟩,h⟩).elim, fun h => h.2⟩

private theorem marked_fitted_event {F : ℝ → ℝ} (hF : Monotone F)
    (tag : Fin 3) (t u : ℝ) :
    ∃ R : LEANEMP2.TaggedRectangle 3, ∀ o : Observation,
      taggedObservation o ∈ R.event ↔ o.2 = tag ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o := by
  obtain ⟨a,ha,hai,hab⟩ := fitted_threshold_interval hF t
  obtain ⟨b,hb,hbi,hbb⟩ := fitted_threshold_interval hF u
  let A := {x ∈ Icc a 1 | t ≤ F x}
  let B := {x ∈ Icc b 1 | u ≤ F x}
  have hA : MeasurableSet A := measurableSet_Icc.inter (measurableSet_le measurable_const hF.measurable)
  have hB : MeasurableSet B := measurableSet_Icc.inter (measurableSet_le measurable_const hF.measurable)
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have emptyCase (h : ∀ o : Observation,
      ¬ (o.2 = tag ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o)) :
      ∃ R : LEANEMP2.TaggedRectangle 3, ∀ o : Observation,
        taggedObservation o ∈ R.event ↔ o.2 = tag ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o := by
    refine ⟨⟨tag,0,0,0,0,hzero,hzero,hzero,hzero,∅,MeasurableSet.empty,by simp,empty_subset _⟩, ?_⟩
    intro o
    simp [LEANEMP2.TaggedRectangle.event, h o]
  fin_cases tag
  · by_cases ht : t ≤ 0
    · refine ⟨⟨0,b,1,0,1,hb,hone,hzero,hone,B ×ˢ Icc 0 1,hB.prod measurableSet_Icc,
        Set.prod_mono hbi Ioo_subset_Icc_self, Set.prod_mono (fun _ h => h.1) le_rfl⟩, ?_⟩
      intro o
      change (o.2 = 0 ∧ o.1.val 0 ∈ B ∧ o.1.val 1 ∈ Icc 0 1) ↔
        (o.2 = 0 ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o)
      rw [and_congr_right_iff]
      intro h
      rw [lowerLevel, upperLevel, if_pos h, if_pos h]
      exact ⟨fun hb => ⟨ht, (hbb _ (o.1.property.2 0)).mpr hb.1⟩,
        fun hb => ⟨(hbb _ (o.1.property.2 0)).mp hb.2, Ioo_subset_Icc_self (o.1.property.2 1)⟩⟩
    · apply emptyCase
      rintro o ⟨ho,hlo,_⟩
      exact ht (by simpa [lowerLevel,ho] using hlo)
  · refine ⟨⟨1,a,1,b,1,ha,hone,hb,hone,A ×ˢ B,hA.prod hB,
      Set.prod_mono hai hbi, Set.prod_mono (fun _ h => h.1) (fun _ h => h.1)⟩, ?_⟩
    intro o
    change (o.2 = 1 ∧ o.1.val 0 ∈ A ∧ o.1.val 1 ∈ B) ↔
      (o.2 = 1 ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o)
    rw [and_congr_right_iff]
    intro h
    have hne : o.2 ≠ 0 := by rw [h]; decide
    simpa [lowerLevel,upperLevel,h,hne] using
      and_congr (hab _ (o.1.property.2 0)).symm (hbb _ (o.1.property.2 1)).symm
  · by_cases hu : u ≤ 1
    · refine ⟨⟨2,0,1,a,1,hzero,hone,ha,hone,Icc 0 1 ×ˢ A,measurableSet_Icc.prod hA,
        Set.prod_mono Ioo_subset_Icc_self hai, Set.prod_mono le_rfl (fun _ h => h.1)⟩, ?_⟩
      intro o
      change (o.2 = 2 ∧ o.1.val 0 ∈ Icc 0 1 ∧ o.1.val 1 ∈ A) ↔
        (o.2 = 2 ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o)
      rw [and_congr_right_iff]
      intro h
      have hne : o.2 ≠ 0 := by rw [h]; decide
      have hne' : o.2 ≠ 1 := by rw [h]; decide
      simp only [lowerLevel, upperLevel, if_neg hne, if_neg hne']
      exact ⟨fun ha => ⟨(hab _ (o.1.property.2 1)).mpr ha.2, hu⟩,
        fun ha => ⟨Ioo_subset_Icc_self (o.1.property.2 0), (hab _ (o.1.property.2 1)).mp ha.1⟩⟩
    · apply emptyCase
      rintro o ⟨ho,_,hhi⟩
      have hne : o.2 ≠ 0 := by rw [ho]; decide
      have hne' : o.2 ≠ 1 := by rw [ho]; decide
      exact hu (by simpa [upperLevel,hne,hne'] using hhi)

private noncomputable def empirical {n : ℕ} (w : Sample n) : Measure Observation :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (w i)

private instance {n : ℕ} (w : Sample n) : IsFiniteMeasure (empirical w) := by
  unfold empirical
  constructor
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply, Measure.dirac_apply_of_mem
    (mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  by_cases h : n = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel (by exact_mod_cast h) (by simp)]
    exact ENNReal.one_lt_top

private theorem empirical_integral {n : ℕ} (w : Sample n) (f : Observation → ℝ) :
    (∫ o, f o ∂empirical w) = (∑ i, f (w i)) / n := by
  rw [empirical, integral_smul_measure, integral_finset_sum_measure]
  · simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  · intro i _
    exact integrable_dirac

private theorem observed_rectangle_discrepancy
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {w : Sample n} (hn : 0 < n) {B : ℝ}
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedObservation (w i))) -
        n * ((observationLaw μ id).map taggedObservation).real R.event| ≤ n * B) :
    ∀ R : LEANEMP2.TaggedRectangle 3,
      |(empirical w).real (taggedObservation ⁻¹' R.event) -
        (observationLaw μ id).real (taggedObservation ⁻¹' R.event)| ≤ B := by
  classical
  intro R
  have hR : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
  have hpre := measurable_taggedObservation hR
  let S := taggedObservation ⁻¹' R.event
  have hreal : (empirical w).real S = (∑ i, S.indicator (fun _ => (1 : ℝ)) (w i)) / n := by
    rw [← empirical_integral, integral_indicator (show MeasurableSet S from hpre),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [← show S = taggedObservation ⁻¹' R.event from rfl, hreal]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : ((observationLaw μ id).map taggedObservation).real R.event =
      (observationLaw μ id).real S := by
    simp only [Measure.real, Measure.map_apply measurable_taggedObservation hR, S]
  have hsum : (∑ i, S.indicator (fun _ => (1 : ℝ)) (w i)) =
      ∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedObservation (w i)) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : taggedObservation (w i) ∈ R.event <;> simp [S,hi]
  rw [hsum, ← hm, div_sub' hn'.ne', abs_div, abs_of_pos hn']
  exact (div_le_iff₀ hn').mpr (by simpa [mul_comm B] using hcount R)

private theorem fitted_joint_discrepancy {F : ℝ → ℝ} (hF : Monotone F)
    (μ ν : Measure Observation) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : ℝ}
    (hrect : ∀ R : LEANEMP2.TaggedRectangle 3,
      |μ.real (taggedObservation ⁻¹' R.event) - ν.real (taggedObservation ⁻¹' R.event)| ≤ B)
    (t u : ℝ) :
    |μ.real {o | t ≤ lowerLevel F o ∧ u ≤ upperLevel F o} -
      ν.real {o | t ≤ lowerLevel F o ∧ u ≤ upperLevel F o}| ≤ 3 * B := by
  let E (i : Fin 3) := {o : Observation | o.2 = i ∧ t ≤ lowerLevel F o ∧ u ≤ upperLevel F o}
  have hE (i : Fin 3) : MeasurableSet (E i) :=
    (measurable_snd (measurableSet_singleton i)).inter
      ((measurableSet_le measurable_const (measurable_lowerLevel hF.measurable)).inter
        (measurableSet_le measurable_const (measurable_upperLevel hF.measurable)))
  have hdis : Pairwise (Disjoint on E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun o hi hj => hij (hi.1.symm.trans hj.1)
  have hsum : (⋃ i, E i) = {o | t ≤ lowerLevel F o ∧ u ≤ upperLevel F o} := by
    ext o
    simp only [mem_iUnion, E, mem_setOf_eq]
    exact ⟨fun ⟨_,h⟩ => h.2, fun h => ⟨o.2,rfl,h⟩⟩
  rw [← hsum, measureReal_iUnion_fintype hdis hE, measureReal_iUnion_fintype hdis hE,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 3, |μ.real (E i) - ν.real (E i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, B := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨R,hR⟩ := marked_fitted_event hF i t u
      have heq : taggedObservation ⁻¹' R.event = E i := Set.ext hR
      simpa only [heq] using hrect R
    _ = 3 * B := by simp

/-- Equation (7) on the common marked-rectangle event, for the actual compact
sample and uniformly over the maximizing fibre. The energy is the integrated
squared visit error from LEANK1B. -/
theorem weak_score_of_marked_rectangles
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {w : Sample n} {F φ : ℝ → ℝ} {A B : ℝ}
    (hn : 0 < n) (hF : F ∈ fits w) (hφ : ContDiff ℝ 3 φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A)
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedObservation (w i))) -
        n * ((observationLaw μ id).map taggedObservation).real R.event| ≤ n * B) :
    |∫ o, (LEANH1.density F o - LEANH1.density id o) *
        weakScore (dividedDifference (deriv φ)) id (reduce o) ∂observationBase μ| ≤
      12*B*A + 2*A*(∫ o, visitEnergy F o.1 ∂observationBase μ) := by
  let ν := observationLaw μ id
  letI : IsProbabilityMeasure ν := observationLaw_probability μ validCDF_id
  let g := iteratedDeriv 1 φ
  let g' := iteratedDeriv 2 φ
  let g'' := iteratedDeriv 3 φ
  have hg : Continuous g := hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hg' : Continuous g' := hφ.continuous_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  have hg'' : Continuous g'' := hφ.continuous_iteratedDeriv 3 le_rfl
  have hφd (x : ℝ) : HasDerivAt φ (g x) x := by
    simpa [g, iteratedDeriv_succ, iteratedDeriv_zero] using
      (hφ.differentiable (by norm_num) x).hasDerivAt
  have hd (x : ℝ) : HasDerivAt g (g' x) x := by
    simpa only [g, g', iteratedDeriv_succ (n := 1)] using
      (hφ.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
  have hd' (x : ℝ) : HasDerivAt g' (g'' x) x := by
    simpa only [g', g'', iteratedDeriv_succ (n := 2)] using
      (hφ.differentiable_iteratedDeriv 2 (by exact_mod_cast (show (2 : ℕ) < 3 by decide)) x).hasDerivAt
  have hLip (u : ℝ) (hu : u ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 1) :
      |g u - g v| ≤ A * |u - v| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hd x).hasDerivWithinAt)
        (fun x hx => by simpa only [Real.norm_eq_abs] using hbound 2 (by decide) x hx)
        (convex_Icc (0 : ℝ) 1) hv hu
  let X := lowerLevel F
  let Y := upperLevel F
  have hr := fitted_joint_discrepancy hF.1.1 (empirical w) ν
    (observed_rectangle_discrepancy μ hn hcount)
  have hbxy (t u : ℝ) :
      |(empirical w).real {o | t ≤ X o ∧ u ≤ Y o} -
        ν.real {o | t ≤ X o ∧ u ≤ Y o}| ≤ 3*B := hr t u
  have hmono (o : Observation) : 0 ≤ X o ∧ 0 ≤ Y o :=
    ⟨(bounded_levels hF.1 o).1.1,(bounded_levels hF.1 o).2.1⟩
  have hb0 : |(empirical w).real univ - ν.real univ| ≤ 3*B := by
    simpa only [show {o | 0 ≤ X o ∧ 0 ≤ Y o} = univ by ext o; simp [hmono o] ] using hbxy 0 0
  have hbx (t : ℝ) : |(empirical w).real {o | t ≤ X o} - ν.real {o | t ≤ X o}| ≤ 3*B := by
    simpa only [show {o | t ≤ X o ∧ 0 ≤ Y o} = {o | t ≤ X o} by ext o; simp [(hmono o).2] ]
      using hbxy t 0
  have hby (u : ℝ) : |(empirical w).real {o | u ≤ Y o} - ν.real {o | u ≤ Y o}| ≤ 3*B := by
    simpa only [show {o | 0 ≤ X o ∧ u ≤ Y o} = {o | u ≤ Y o} by ext o; simp [(hmono o).1] ]
      using hbxy 0 u
  have hb := divided_difference_of_threshold_rectangles (empirical w) ν
    (measurable_lowerLevel hF.1.1.measurable) (measurable_upperLevel hF.1.1.measurable)
    (fun o => (bounded_levels hF.1 o).1) (fun o => (bounded_levels hF.1 o).2)
    hg hg' hg'' (fun x _ => hd x) (fun x _ => hd' x) hA (by positivity : 0 ≤ 3*B)
    (hbound 1 (by decide)) (hbound 2 (by decide)) (hbound 3 le_rfl) hb0 hbx hby
    (fun p => hbxy p.1 p.2)
  simp_rw [← score_eq_levels, empirical_integral, show 4 * (3 * B) * A = 12 * B * A by ring] at hb
  simpa only [g, iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using
    smooth_weak_score_of_centered_discrepancy μ hF h0 h1 hg (fun x _ => hφd x)
      (hbound 1 (by decide)) hA hLip hb

/-- The same measurable data exception supplies (7) for every maximizing fit
and every endpoint-vanishing test. The marked strip bounds are the only design
inputs to the mesh Bernstein argument. -/
theorem compact_weak_score_exception
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (C : ℝ) (hC : 0 ≤ C) (hlarge : 8*C ≤ (n : ℝ)^3)
    (hx : ∀ (i : Fin 3) (a b : ℝ), a ≤ b →
      ((observationLaw μ id).map taggedObservation).real
        ({i} ×ˢ (Icc a b ×ˢ (univ : Set ℝ))) ≤ C*(b-a))
    (hy : ∀ (i : Fin 3) (a b : ℝ), a ≤ b →
      ((observationLaw μ id).map taggedObservation).real
        ({i} ×ˢ ((univ : Set ℝ) ×ˢ Icc a b)) ≤ C*(b-a)) :
    let L := 20*Real.log ((n : ℝ)+1)
    let B := (2*Real.sqrt ((n : ℝ)*L) + 5*L)/n
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal (12/((n : ℝ)+1)^4))
      (fun w => ∀ F ∈ fits w, ∀ (φ : ℝ → ℝ) (A : ℝ), ContDiff ℝ 3 φ →
        φ 0 = 0 → φ 1 = 0 → 0 ≤ A →
        (∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j φ x| ≤ A) →
        |∫ o, (LEANH1.density F o - LEANH1.density id o) *
          weakScore (dividedDifference (deriv φ)) id (reduce o) ∂observationBase μ| ≤
          12*B*A + 2*A*(∫ o, visitEnergy F o.1 ∂observationBase μ)) := by
  intro L B
  let P := (observationLaw μ id).map taggedObservation
  letI := sampleLaw_probability μ validCDF_id n
  letI := observationLaw_probability μ validCDF_id
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map
    measurable_taggedObservation.aemeasurable
  obtain ⟨hind,hlaw⟩ := LEANH1.sample_iid μ n
  have hmap (i : Fin n) :
      (sampleLaw μ id n).map (fun w => taggedObservation (w i)) = P := by
    change (sampleLaw μ id n).map (taggedObservation ∘ fun w : Sample n => w i) = P
    rw [← Measure.map_map measurable_taggedObservation
      (measurable_pi_apply i : Measurable (fun w : Sample n => w i)), hlaw i]
  have hrect := LEANG3.rectangle_exception
    (fun i => measurable_taggedObservation.comp (measurable_pi_apply i))
    (hind.comp (fun _ => taggedObservation) (fun _ => measurable_taggedObservation))
    hmap hn C hC hlarge hx hy
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n] : 1 ≤ (n : ℝ)+1))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ B := div_nonneg (by positivity) hn'.le
  refine hrect.mono (by norm_num) ?_
  intro w hw F hF φ A hc h0 h1 hA hb
  apply weak_score_of_marked_rectangles μ hn hF hc h0 h1 hA hB hb
  intro R
  have hP : P.real R.event ≤ 1 := measureReal_le_one
  have hs : Real.sqrt ((n : ℝ) * P.real R.event * L) ≤ Real.sqrt ((n : ℝ) * L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hP hn'.le).trans_eq (mul_one _)) hL)
  have he : (n : ℝ)*B = 2*Real.sqrt ((n : ℝ)*L) + 5*L := by
    dsimp only [B]
    field_simp
  rw [he]
  exact (hw R).trans (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _)

/-- A bounded pair density on the compact triangle supplies the marked strip
bounds used by the score exception. The likelihood factor of each mark is
at most one on the triangle. -/
theorem compact_marked_strip_bounds (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j)
    (hμ : μ.map visitPair = originalDesign 0 1 j)
    {C : ℝ} (hC : 0 ≤ C) (hcap : ∀ p ∈ orderedTriangle 0 1, j p ≤ C) :
    (∀ (i : Fin 3) (a b : ℝ), a ≤ b →
      ((observationLaw μ id).map taggedObservation).real
        ({i} ×ˢ (Icc a b ×ˢ (univ : Set ℝ))) ≤ C*(b-a)) ∧
    (∀ (i : Fin 3) (a b : ℝ), a ≤ b →
      ((observationLaw μ id).map taggedObservation).real
        ({i} ×ˢ ((univ : Set ℝ) ×ˢ Icc a b)) ≤ C*(b-a)) := by
  letI := observationLaw_probability μ validCDF_id
  let P := (observationLaw μ id).map taggedObservation
  letI : IsProbabilityMeasure P := isProbabilityMeasure_map measurable_taggedObservation.aemeasurable
  have hT : MeasurableSet (orderedTriangle 0 1) :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hprob (i : Fin 3) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
      P ({i} ×ˢ A) ≤ ENNReal.ofReal C * volume (A ∩ orderedTriangle 0 1) := by
    change (Measure.map taggedObservation (observationLaw μ id)) ({i} ×ˢ A) ≤ _
    rw [Measure.map_apply measurable_taggedObservation ((measurableSet_singleton _).prod hA)]
    change observationLaw μ id (LEANH1.marked i A) ≤ _
    rw [LEANH1.compact_marked_probability μ hj hμ i hA]
    calc
      _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal C * 1 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hA.inter hT)] with p hp
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hcap p hp.2))
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rcases hp.2 with ⟨h₁,h₂,_⟩
        split_ifs <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      _ = _ := by simp [lintegral_const]
  have hstrip (i : Fin 3) {A R : Set (ℝ × ℝ)} (hA : MeasurableSet A)
      {a b : ℝ} (hab : a ≤ b) (hsub : A ∩ orderedTriangle 0 1 ⊆ R)
      (hv : volume R = ENNReal.ofReal (b-a)) : P.real ({i} ×ˢ A) ≤ C*(b-a) := by
    have he := (hprob i hA).trans (mul_le_mul_left' (measure_mono hsub) (ENNReal.ofReal C))
    rw [hv, ← ENNReal.ofReal_mul hC] at he
    simpa only [← measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hC (sub_nonneg.mpr hab))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  constructor
  · intro i a b hab
    apply hstrip i (measurableSet_Icc.prod MeasurableSet.univ) hab
      (R := Icc a b ×ˢ Icc 0 1)
    · exact fun p hp => ⟨hp.1.1,Ioo_subset_Icc_self hp.2.2.1⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
  · intro i a b hab
    apply hstrip i (MeasurableSet.univ.prod measurableSet_Icc) hab
      (R := Icc 0 1 ×ˢ Icc a b)
    · exact fun p hp => ⟨Ioo_subset_Icc_self hp.2.1,hp.1.2⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, one_mul]

#print axioms compact_marked_strip_bounds
#print axioms compact_weak_score_exception
#print axioms weak_score_of_marked_rectangles
#print axioms divided_difference_of_threshold_rectangles
#print axioms measurable_taggedObservation

end GW.LEANC3
