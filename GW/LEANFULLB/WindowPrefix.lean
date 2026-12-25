import GW.LEANFULLB.TentLevel
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Topology.Order.IsLUB

/-! A pathwise prefix bound for the fitted tent, including atoms. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLB

private theorem open_prefix_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A : ℝ} (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A)
    {x : ℝ} (hx : x ∈ Icc l r) :
    |μ.real (Ioo l x) - ν.real (Ioo l x)| ≤ A := by
  rcases hx.1.eq_or_lt with rfl | hlx
  · simpa using hp l hx
  obtain ⟨u, hu, hum, hul⟩ := exists_seq_strictMono_tendsto' hlx
  have hUnion : (⋃ n, Ioc l (u n)) = Ioo l x := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, ht, htu⟩
      exact ⟨ht, htu.trans_lt (hum n).2⟩
    · intro ht
      obtain ⟨n, hn⟩ := (hul.eventually_const_lt ht.2).exists
      exact ⟨n, ht.1, hn.le⟩
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ρ.real (Ioc l (u n))) atTop (𝓝 (ρ.real (Ioo l x))) := by
    have h := tendsto_measure_iUnion_atTop (μ := ρ)
      (show Monotone (fun n => Ioc l (u n)) from fun i j hij =>
        Ioc_subset_Ioc_right (hu.monotone hij))
    rw [hUnion] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp h
  exact le_of_tendsto' (((hlim μ).sub (hlim ν)).abs)
    (fun n => hp (u n) ⟨(hum n).1.le, (hum n).2.le.trans hx.2⟩)

private theorem initial_segment_prefix_bound (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A : ℝ} (hlr : l ≤ r)
    (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A)
    {S : Set ℝ} (hS : S ⊆ Ioc l r)
    (hinit : ∀ {x y}, y ∈ S → l < x → x ≤ y → x ∈ S) :
    MeasurableSet S ∧ |μ.real S - ν.real S| ≤ A := by
  by_cases hne : S.Nonempty
  · let c := sSup S
    have hB : BddAbove S := ⟨r, fun t ht => (hS ht).2⟩
    have hc : c ∈ Icc l r :=
      ⟨hne.elim fun t ht => (hS ht).1.le.trans (le_csSup hB ht),
        csSup_le hne fun t ht => (hS ht).2⟩
    by_cases hin : c ∈ S
    · have he : S = Ioc l c := by
        ext t
        exact ⟨fun ht => ⟨(hS ht).1, le_csSup hB ht⟩,
          fun ht => hinit hin ht.1 ht.2⟩
      rw [he]
      exact ⟨measurableSet_Ioc, hp c hc⟩
    · have he : S = Ioo l c := by
        ext t
        constructor
        · intro ht
          refine ⟨(hS ht).1, (le_csSup hB ht).lt_of_ne ?_⟩
          rintro rfl
          exact hin ht
        · intro ht
          obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht.2
          exact hinit hy ht.1 hty.le
      rw [he]
      exact ⟨measurableSet_Ioo, open_prefix_bound μ ν hp hc⟩
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact ⟨MeasurableSet.empty, by simpa using hp l ⟨le_rfl, hlr⟩⟩

/-- A subinterval's signed mass is the difference of two prefix masses,
with the endpoints chosen to preserve any atoms. -/
theorem interval_prefix_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A : ℝ} (hlr : l ≤ r)
    (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A)
    {S : Set ℝ} (hS : S ⊆ Ioc l r) (hconn : S.OrdConnected) :
    |μ.real S - ν.real S| ≤ 2 * A := by
  let T : Set ℝ := {x | l < x ∧ ∃ y ∈ S, x ≤ y}
  have hST : S ⊆ T := fun x hx => ⟨(hS hx).1, x, hx, le_rfl⟩
  have hT : T ⊆ Ioc l r := by
    rintro x ⟨hlx, y, hy, hxy⟩
    exact ⟨hlx, hxy.trans (hS hy).2⟩
  have hinitT {x y : ℝ} (hy : y ∈ T) (hx : l < x) (hxy : x ≤ y) : x ∈ T := by
    obtain ⟨_, z, hz, hyz⟩ := hy
    exact ⟨hx, z, hz, hxy.trans hyz⟩
  have hinitDiff {x y : ℝ} (hy : y ∈ T \ S) (hx : l < x) (hxy : x ≤ y) :
      x ∈ T \ S := by
    refine ⟨hinitT hy.1 hx hxy, fun hxS => hy.2 ?_⟩
    obtain ⟨_, z, hz, hyz⟩ := hy.1
    exact hconn.out hxS hz ⟨hxy, hyz⟩
  obtain ⟨_, hTb⟩ := initial_segment_prefix_bound μ ν hlr hp hT hinitT
  obtain ⟨hDm, hDb⟩ := initial_segment_prefix_bound μ ν hlr hp
    (diff_subset.trans hT : T \ S ⊆ Ioc l r) hinitDiff
  have he : T \ (T \ S) = S := by
    ext t
    by_cases ht : t ∈ S
    · simp [ht, hST ht]
    · simp [ht]
  conv_lhs => rw [← he]
  rw [measureReal_diff diff_subset hDm, measureReal_diff diff_subset hDm]
  calc
    _ = |(μ.real T - ν.real T) - (μ.real (T \ S) - ν.real (T \ S))| := by
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- Layer cake bounds the score uniformly over all nondecreasing fits.
Here the two measures can be the positive and negative parts of any
difference of empirical and compensating measures. -/
theorem fitted_tent_prefix_bound (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l r A a h : ℝ} (hlr : l ≤ r) (hh : 0 ≤ h)
    {F : ℝ → ℝ} (hF : Monotone F)
    (hp : ∀ t ∈ Icc l r, |μ.real (Ioc l t) - ν.real (Ioc l t)| ≤ A) :
    |(∫ x in Ioc l r, windowBump a h (F x) ∂μ) -
      ∫ x in Ioc l r, windowBump a h (F x) ∂ν| ≤ h * A := by
  let g := fun x => windowBump a h (F x)
  have hgm : Measurable g :=
    (windowBump_lipschitz a h).continuous.measurable.comp hF.measurable
  have hg₀ (x : ℝ) : 0 ≤ g x := le_max_left _ _
  have hg₁ (x : ℝ) : g x ≤ h/2 :=
    max_le (by positivity) (sub_le_self _ (abs_nonneg _))
  have hlevel (s : ℝ) (hs : 0 < s) : OrdConnected {x | s ≤ g x} := by
    have he : {x | s ≤ g x} = F ⁻¹' Icc (a-h/2+s) (a+h/2-s) := by
      ext x
      simp only [mem_setOf_eq, g, windowBump, le_max_iff, not_le.mpr hs, false_or,
        mem_preimage, mem_Icc]
      rw [show s ≤ h/2 - |F x - a| ↔ |F x - a| ≤ h/2 - s by
        constructor <;> intro hle <;> linarith, abs_le]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [he]
    exact ordConnected_Icc.preimage_mono hF
  let Q (ρ : Measure ℝ) (s : ℝ) := (ρ.restrict (Ioc l r)).real {x | s ≤ g x}
  have hQ (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      IntegrableOn (Q ρ) (Ioc 0 (h/2)) volume := by
    have ham : Antitone (Q ρ) := fun _ _ hst =>
      measureReal_mono (fun _ hx => hst.trans hx)
    apply Integrable.mono' (integrable_const (ρ.real univ)) ham.measurable.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
        measureReal_restrict_apply (measurableSet_le measurable_const hgm)]
      exact measureReal_mono (subset_univ _)
  have hlayer (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (∫ x in Ioc l r, g x ∂ρ) = ∫ s in Ioc 0 (h/2), Q ρ s := by
    have hi : Integrable g (ρ.restrict (Ioc l r)) :=
      (integrable_const (h/2)).mono' hgm.aestronglyMeasurable <|
        ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀ x)] using hg₁ x
    exact hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ hg₀) (ae_of_all _ hg₁)
  change |(∫ x in Ioc l r, g x ∂μ) - ∫ x in Ioc l r, g x ∂ν| ≤ _
  rw [hlayer μ, hlayer ν, ← integral_sub (hQ μ) (hQ ν)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _s in Ioc 0 (h/2), 2 * A := by
      apply setIntegral_mono_on ((hQ μ).sub (hQ ν)).abs (integrable_const _) measurableSet_Ioc
      intro s hs
      simp only [Q, measureReal_restrict_apply (measurableSet_le measurable_const hgm)]
      exact interval_prefix_bound μ ν hlr hp inter_subset_right
        ((hlevel s hs.1).inter ordConnected_Ioc)
    _ = h * A := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ h/2)]
      ring

#print axioms interval_prefix_bound
#print axioms fitted_tent_prefix_bound

end GW.LEANFULLB
