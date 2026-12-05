import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open Set MeasureTheory

namespace GW.LEANL6

variable {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

private theorem integrable_indicator_kernel
    (μ : Measure Ω) [IsFiniteMeasure μ] (param : Measure Θ)
    {rel : Set (Ω × Θ)} (hrel : MeasurableSet rel)
    {w : Θ → ℝ} (hw : Measurable w) (hi : Integrable w param) :
    Integrable (rel.indicator (fun p => w p.2)) (μ.prod param) := by
  have hdom := (integrable_const (μ := μ) (1 : ℝ)).mul_prod hi.abs
  refine hdom.mono' ((hw.comp measurable_snd).indicator hrel).aestronglyMeasurable ?_
  filter_upwards with p
  by_cases h : p ∈ rel <;> simp [h, Real.norm_eq_abs]

/-- A signed discrepancy bound on a measurable family of rectangles transfers
to any integrable superposition of their indicators. The parameter measure
can be Lebesgue measure on a fitted interval or a product of two such measures. -/
theorem weighted_event_transfer
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (param : Measure Θ) [SFinite param]
    {rel : Set (Ω × Θ)} (hrel : MeasurableSet rel)
    {w : Θ → ℝ} (hw : Measurable w) (hi : Integrable w param)
    {B : ℝ}
    (hevent : ∀ t, |μ.real {x | (x, t) ∈ rel} - ν.real {x | (x, t) ∈ rel}| ≤ B) :
    let W := fun x => ∫ t, rel.indicator (fun p => w p.2) (x, t) ∂param
    |(∫ x, W x ∂μ) - ∫ x, W x ∂ν| ≤ B * ∫ t, |w t| ∂param := by
  let f : Ω × Θ → ℝ := rel.indicator (fun p => w p.2)
  let W := fun x => ∫ t, f (x, t) ∂param
  change |(∫ x, W x ∂μ) - ∫ x, W x ∂ν| ≤ _
  have hp (κ : Measure Ω) [IsFiniteMeasure κ] : Integrable f (κ.prod param) :=
    integrable_indicator_kernel κ param hrel hw hi
  have hs (κ : Measure Ω) (t : Θ) :
      (∫ x, f (x, t) ∂κ) = κ.real {x | (x, t) ∈ rel} * w t := by
    have hset : MeasurableSet {x | (x, t) ∈ rel} := measurable_prodMk_right hrel
    calc
      _ = ∫ x, ({x | (x, t) ∈ rel} : Set Ω).indicator (fun _ => w t) x ∂κ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases h : (x, t) ∈ rel <;> simp [f, h]
      _ = _ := by rw [integral_indicator hset, setIntegral_const, smul_eq_mul]
  have hswap (κ : Measure Ω) [IsFiniteMeasure κ] :
      (∫ x, W x ∂κ) = ∫ t, ∫ x, f (x, t) ∂κ ∂param :=
    integral_integral_swap (hp κ)
  rw [hswap μ, hswap ν,
    ← integral_sub (hp μ).integral_prod_right (hp ν).integral_prod_right,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul B) ?_
  filter_upwards with t
  rw [hs μ, hs ν, ← sub_mul, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hevent t) (abs_nonneg _)

/-- Summing threshold expansions adds their variation costs. A constant
corner term is also a layer, using a point mass and a constant coefficient. -/
theorem weighted_event_sum
    {ι : Type*} (terms : Finset ι)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (param : ι → Measure Θ) [∀ i, SFinite (param i)]
    {rel : ι → Set (Ω × Θ)} {w : ι → Θ → ℝ} {W : Ω → ℝ} {B : ℝ}
    (hrel : ∀ i ∈ terms, MeasurableSet (rel i))
    (hw : ∀ i ∈ terms, Measurable (w i))
    (hi : ∀ i ∈ terms, Integrable (w i) (param i))
    (hW : ∀ x, W x = ∑ i ∈ terms,
      ∫ t, (rel i).indicator (fun p => w i p.2) (x, t) ∂param i)
    (hevent : ∀ i ∈ terms, ∀ t,
      |μ.real {x | (x, t) ∈ rel i} - ν.real {x | (x, t) ∈ rel i}| ≤ B) :
    |(∫ x, W x ∂μ) - ∫ x, W x ∂ν| ≤
      B * ∑ i ∈ terms, ∫ t, |w i t| ∂param i := by
  let layer := fun i x => ∫ t, (rel i).indicator (fun p => w i p.2) (x, t) ∂param i
  have hsplit (κ : Measure Ω) [IsFiniteMeasure κ] :
      (∫ x, W x ∂κ) = ∑ i ∈ terms, ∫ x, layer i x ∂κ := by
    simp_rw [hW]
    apply integral_finset_sum
    intro i hit
    exact (integrable_indicator_kernel κ (param i) (hrel i hit)
      (hw i hit) (hi i hit)).integral_prod_left
  rw [hsplit μ, hsplit ν, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hit =>
      weighted_event_transfer μ ν (param i) (hrel i hit) (hw i hit) (hi i hit) (hevent i hit))

/-- The mixed layer for measurable fitted coordinates, which may jump.
The discrepancy input is on intersections of the parent with fitted upper
thresholds. For monotone coordinates these are subrectangles. -/
theorem mixed_threshold_event
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (param : Measure (ℝ × ℝ)) [SFinite param]
    {P : Set Ω} (hP : MeasurableSet P)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hi : Integrable w param)
    {B : ℝ}
    (hevent : ∀ t : ℝ × ℝ,
      |μ.real (P ∩ {x | t.1 ≤ X x} ∩ {x | t.2 ≤ Y x}) -
       ν.real (P ∩ {x | t.1 ≤ X x} ∩ {x | t.2 ≤ Y x})| ≤ B) :
    let W := fun x => ∫ t,
      ({p : Ω × (ℝ × ℝ) | p.1 ∈ P ∧ p.2.1 ≤ X p.1 ∧ p.2.2 ≤ Y p.1} :
        Set (Ω × (ℝ × ℝ))).indicator (fun p => w p.2) (x, t) ∂param
    |(∫ x, W x ∂μ) - ∫ x, W x ∂ν| ≤ B * ∫ t, |w t| ∂param := by
  have hrel : MeasurableSet
      {p : Ω × (ℝ × ℝ) | p.1 ∈ P ∧ p.2.1 ≤ X p.1 ∧ p.2.2 ≤ Y p.1} :=
    (measurable_fst hP).inter
      ((measurableSet_le (measurable_fst.comp measurable_snd) (hX.comp measurable_fst)).inter
       (measurableSet_le (measurable_snd.comp measurable_snd) (hY.comp measurable_fst)))
  apply weighted_event_transfer μ ν param hrel hw hi
  intro t
  rw [show {x | (x, t) ∈ {p : Ω × (ℝ × ℝ) |
          p.1 ∈ P ∧ p.2.1 ≤ X p.1 ∧ p.2.2 ≤ Y p.1}} =
      P ∩ {x | t.1 ≤ X x} ∩ {x | t.2 ≤ Y x} by
        ext x
        change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
        exact and_assoc.symm]
  exact hevent t

/-- An integral up to the fitted value is an integral on its full range
with a threshold indicator. The upper endpoint can be an atom of an
observation measure, so the threshold is inclusive. -/
theorem fitted_threshold_integral {f : ℝ → ℝ} {a x b : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    (∫ t in Ioc a b, (Iic x).indicator f t) = ∫ t in a..x, f t := by
  rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hax]
  have hint : Ioc a b ∩ Iic x = Ioc a x := by
    ext t
    change ((a < t ∧ t ≤ b) ∧ t ≤ x) ↔ (a < t ∧ t ≤ x)
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hxb⟩, h.2⟩⟩
  rw [hint]

/-- The mixed term of the corner expansion becomes a joint threshold
indicator over the product of the two fitted ranges. -/
theorem fitted_mixed_threshold_integral {f : ℝ → ℝ → ℝ}
    {a x b c y e : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hye : y ≤ e)
    (hi : Integrable ((Iic x ×ˢ Iic y).indicator (fun p => f p.1 p.2))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))) :
    (∫ p, (Iic x ×ˢ Iic y).indicator (fun p => f p.1 p.2) p
      ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))) =
      ∫ u in a..x, ∫ v in c..y, f u v := by
  rw [integral_prod _ hi, ← fitted_threshold_integral hax hxb]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ Iic x
  · rw [indicator_of_mem hu]
    convert fitted_threshold_integral (f := f u) hcy hye using 1
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ Iic y
    · rw [indicator_of_mem (mk_mem_prod hu hv), indicator_of_mem hv]
    · rw [indicator_of_not_mem (fun h => hv h.2), indicator_of_not_mem hv]
  · rw [indicator_of_not_mem hu]
    apply integral_eq_zero_of_ae
    filter_upwards with v
    exact indicator_of_not_mem (fun h => hu h.1) _

/-- The four-term rectangle multiplier in (5). The measures are already
restricted to the parent. The corner expansion may come from smooth
weights even when the fitted coordinate maps have jumps. -/
theorem fitted_weight_event
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b c e k B : ℝ} {X Y W : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hrX : ∀ z, X z ∈ Icc a b) (hrY : ∀ z, Y z ∈ Icc c e)
    {wx wy : ℝ → ℝ} {wxy : ℝ × ℝ → ℝ}
    (hwx : Measurable wx) (hwy : Measurable wy) (hwxy : Measurable wxy)
    (hix : IntegrableOn wx (Ioc a b)) (hiy : IntegrableOn wy (Ioc c e))
    (hixy : Integrable wxy ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e))))
    (hW : ∀ z, W z = k + (∫ u in a..X z, wx u) + (∫ v in c..Y z, wy v) +
      (∫ u in a..X z, ∫ v in c..Y z, wxy (u,v)))
    (h0 : |μ.real univ - ν.real univ| ≤ B)
    (hx : ∀ t, |μ.real {z | t ≤ X z} - ν.real {z | t ≤ X z}| ≤ B)
    (hy : ∀ t, |μ.real {z | t ≤ Y z} - ν.real {z | t ≤ Y z}| ≤ B)
    (hxy : ∀ t : ℝ × ℝ,
      |μ.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z} -
        ν.real {z | t.1 ≤ X z ∧ t.2 ≤ Y z}| ≤ B) :
    |(∫ z, W z ∂μ) - ∫ z, W z ∂ν| ≤
      B * (|k| + (∫ u in Ioc a b, |wx u|) + (∫ v in Ioc c e, |wy v|) +
        ∫ t, |wxy t| ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c e)))) := by
  let sx : Set (Ω × ℝ) := {p | p.2 ≤ X p.1}
  let sy : Set (Ω × ℝ) := {p | p.2 ≤ Y p.1}
  let sxy : Set (Ω × (ℝ × ℝ)) := {p | p.2.1 ≤ X p.1 ∧ p.2.2 ≤ Y p.1}
  have hsx : MeasurableSet sx := measurableSet_le measurable_snd (hX.comp measurable_fst)
  have hsy : MeasurableSet sy := measurableSet_le measurable_snd (hY.comp measurable_fst)
  have hsxy : MeasurableSet sxy :=
    (measurableSet_le (measurable_fst.comp measurable_snd) (hX.comp measurable_fst)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) (hY.comp measurable_fst))
  let px : Measure ℝ := volume.restrict (Ioc a b)
  let py : Measure ℝ := volume.restrict (Ioc c e)
  let Wx := fun z => ∫ t, sx.indicator (fun p => wx p.2) (z,t) ∂px
  let Wy := fun z => ∫ t, sy.indicator (fun p => wy p.2) (z,t) ∂py
  let Wxy := fun z => ∫ t, sxy.indicator (fun p => wxy p.2) (z,t) ∂px.prod py
  have hx' := weighted_event_transfer μ ν px hsx hwx hix hx
  have hy' := weighted_event_transfer μ ν py hsy hwy hiy hy
  have hxy' := weighted_event_transfer μ ν (px.prod py) hsxy hwxy hixy hxy
  have hWx (z : Ω) : Wx z = ∫ t in a..X z, wx t :=
    fitted_threshold_integral (hrX z).1 (hrX z).2
  have hWy (z : Ω) : Wy z = ∫ t in c..Y z, wy t :=
    fitted_threshold_integral (hrY z).1 (hrY z).2
  have hWxy (z : Ω) : Wxy z = ∫ u in a..X z, ∫ v in c..Y z, wxy (u,v) :=
    fitted_mixed_threshold_integral (f := fun u v => wxy (u,v))
      (hrX z).1 (hrX z).2 (hrY z).1 (hrY z).2
      (hixy.indicator (measurableSet_Iic.prod measurableSet_Iic))
  have hsplit (κ : Measure Ω) [IsFiniteMeasure κ] :
      (∫ z, W z ∂κ) = κ.real univ*k + (∫ z, Wx z ∂κ) + (∫ z, Wy z ∂κ) + ∫ z, Wxy z ∂κ := by
    have ix : Integrable Wx κ := (integrable_indicator_kernel κ px hsx hwx hix).integral_prod_left
    have iy : Integrable Wy κ := (integrable_indicator_kernel κ py hsy hwy hiy).integral_prod_left
    have ixy : Integrable Wxy κ :=
      (integrable_indicator_kernel κ (px.prod py) hsxy hwxy hixy).integral_prod_left
    simp_rw [hW, ← hWx, ← hWy, ← hWxy]
    change (∫ z, (((fun _ : Ω => k) + Wx + Wy) + Wxy) z ∂κ) = _
    rw [integral_add' (((integrable_const k).add ix).add iy) ixy,
      integral_add' ((integrable_const k).add ix) iy, integral_add' (integrable_const k) ix,
      integral_const, smul_eq_mul]
  rw [hsplit μ, hsplit ν]
  have hh₀ : |μ.real univ*k - ν.real univ*k| ≤ B*|k| := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  let q₀ := μ.real univ*k - ν.real univ*k
  let qx := (∫ z, Wx z ∂μ) - ∫ z, Wx z ∂ν
  let qy := (∫ z, Wy z ∂μ) - ∫ z, Wy z ∂ν
  let qxy := (∫ z, Wxy z ∂μ) - ∫ z, Wxy z ∂ν
  calc
    _ = |q₀+qx+qy+qxy| := by congr 1; dsimp [q₀,qx,qy,qxy]; ring
    _ ≤ |q₀| + |qx| + |qy| + |qxy| :=
      (abs_add_le _ _).trans
        (add_le_add_right ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
    _ ≤ B*|k| + B*(∫ t, |wx t| ∂px) + B*(∫ t, |wy t| ∂py) +
        B*(∫ t, |wxy t| ∂px.prod py) :=
      add_le_add (add_le_add (add_le_add hh₀ hx') hy') hxy'
    _ = _ := by ring

#print axioms fitted_weight_event
#print axioms fitted_threshold_integral
#print axioms fitted_mixed_threshold_integral
#print axioms weighted_event_transfer
#print axioms weighted_event_sum
#print axioms mixed_threshold_event

end GW.LEANL6
