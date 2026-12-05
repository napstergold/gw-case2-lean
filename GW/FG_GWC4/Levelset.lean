import Mathlib

/-!
# Level-set form of the fitted-exterior jump (track FG_GWC4)

For a monotone fit `F` and a level `x` outside the value hull `[lo, hi]`, the jump
`(x - F v)⁻¹ - (x - v)⁻¹` is the integral over value levels `u` of the kernel
`((x - u)^2)⁻¹` against `1{v < u} - 1{F v < u}`.  Integrating in `v` against a finite
measure turns the jump integral into an integral over `u` of masses of the two
crossing sets `{v < u ≤ F v}` and `{F v < u ≤ v}`.  Both are order-connected and at
most one is nonempty.  A rectangle-type deviation bound on order-connected sets
therefore controls the centered jump integral, for every monotone fit at once, by
the weighted `L¹` error of the fit.

`ν₁` plays the role of the counting measure of the partners of a slab and `ν₂` of
`n` times their population law; `U` is the Bernstein unit of the rectangle event.

Main statements.
* `levelset_inequality`: constant level, two finite measures on the partner line.
* `levelset_inequality_sample`: the first measure is a finite sample of partners.
* `kernel_levelset_inequality`: any bounded kernel with a primitive on the hull.
* `levelset_inequality_moving`, `levelset_inequality_moving_sample`: the level
  `w t` depends monotonically on the cut `t`; the measures live on pairs
  `(cut, partner)` and the deviation hypothesis is on rectangles.  The bound is the
  same as for a constant level: the kernel weight is a layer cake in its own value
  (`weighted_dev`) and its superlevel sets in the cut are order-connected
  (`ordConnected_ker_superlevel`).
-/

open Set MeasureTheory

namespace GW.FG_GWC4

noncomputable section

/-- Partners whose value segment crosses the level `u` upwards. -/
def upCross (F : ℝ → ℝ) (u : ℝ) : Set ℝ := {v | v < u ∧ u ≤ F v}

/-- Partners whose value segment crosses the level `u` downwards. -/
def downCross (F : ℝ → ℝ) (u : ℝ) : Set ℝ := {v | F v < u ∧ u ≤ v}

/-- Partners whose value segment contains the level `u`. -/
def cross (F : ℝ → ℝ) (u : ℝ) : Set ℝ := {v | min v (F v) < u ∧ u ≤ max v (F v)}

/-- The graph of `cross` in the (partner, level) plane. -/
def crossSet (F : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | min p.1 (F p.1) < p.2 ∧ p.2 ≤ max p.1 (F p.1)}

/-- The score kernel, clamped at the reciprocal squared gap. -/
def ker (x g u : ℝ) : ℝ := min (((x - u) ^ 2)⁻¹) ((g ^ 2)⁻¹)

/-! ### Crossing sets of a monotone fit -/

theorem upCross_ordConnected {F : ℝ → ℝ} (hF : Monotone F) (u : ℝ) :
    (upCross F u).OrdConnected :=
  ⟨fun _ ha _ hb _ hc => ⟨lt_of_le_of_lt hc.2 hb.1, ha.2.trans (hF hc.1)⟩⟩

theorem downCross_ordConnected {F : ℝ → ℝ} (hF : Monotone F) (u : ℝ) :
    (downCross F u).OrdConnected :=
  ⟨fun _ ha _ hb _ hc => ⟨lt_of_le_of_lt (hF hc.2) hb.1, ha.2.trans hc.1⟩⟩

/-- A monotone fit cannot cross one level in both directions. -/
theorem cross_exclusive {F : ℝ → ℝ} (hF : Monotone F) (u : ℝ) :
    upCross F u = ∅ ∨ downCross F u = ∅ := by
  by_contra h
  rw [not_or] at h
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h.1
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr h.2
  have hab : a ≤ b := (lt_of_lt_of_le ha.1 hb.2).le
  exact absurd (hF hab) (not_le.mpr (lt_of_lt_of_le hb.1 ha.2))

theorem upCross_subset_cross (F : ℝ → ℝ) (u : ℝ) : upCross F u ⊆ cross F u :=
  fun _ hv => ⟨lt_of_le_of_lt (min_le_left _ _) hv.1, hv.2.trans (le_max_right _ _)⟩

theorem downCross_subset_cross (F : ℝ → ℝ) (u : ℝ) : downCross F u ⊆ cross F u :=
  fun _ hv => ⟨lt_of_le_of_lt (min_le_right _ _) hv.1, hv.2.trans (le_max_left _ _)⟩

theorem Iio_diff_sublevel (F : ℝ → ℝ) (u : ℝ) : Iio u \ {v | F v < u} = upCross F u := by
  ext v
  simp only [mem_diff, mem_Iio, mem_setOf_eq, not_lt, upCross]

theorem sublevel_diff_Iio (F : ℝ → ℝ) (u : ℝ) : {v | F v < u} \ Iio u = downCross F u := by
  ext v
  simp only [mem_diff, mem_Iio, mem_setOf_eq, not_lt, downCross]

theorem measurableSet_crossSet {F : ℝ → ℝ} (hF : Monotone F) : MeasurableSet (crossSet F) :=
  (measurableSet_lt (measurable_fst.min (hF.measurable.comp measurable_fst)) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.max (hF.measurable.comp measurable_fst)))

/-- The signed half-line difference is the signed crossing difference. -/
theorem real_Iio_sub_real_sublevel {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : Monotone F) (u : ℝ) :
    ν.real (Iio u) - ν.real {v | F v < u} =
      ν.real (upCross F u) - ν.real (downCross F u) := by
  have hm : MeasurableSet {v | F v < u} := measurableSet_lt hF.measurable measurable_const
  have h1 := measureReal_inter_add_diff (μ := ν) (s := Iio u) hm
  have h2 := measureReal_inter_add_diff (μ := ν) (s := {v | F v < u}) (measurableSet_Iio (a := u))
  rw [Iio_diff_sublevel] at h1
  rw [sublevel_diff_Iio, inter_comm] at h2
  linarith

/-! ### The kernel -/

theorem measurable_ker (x g : ℝ) : Measurable (ker x g) := by
  unfold ker
  exact (((measurable_const.sub measurable_id).pow_const 2).inv).min measurable_const

theorem ker_nonneg (x g u : ℝ) : 0 ≤ ker x g u :=
  le_min (inv_nonneg.mpr (sq_nonneg _)) (inv_nonneg.mpr (sq_nonneg _))

theorem abs_ker_le (x g u : ℝ) : |ker x g u| ≤ (g ^ 2)⁻¹ := by
  rw [abs_of_nonneg (ker_nonneg x g u)]
  exact min_le_right _ _

theorem ker_eq {x g u : ℝ} (hg : 0 < g) (hu : g ≤ |x - u|) :
    ker x g u = ((x - u) ^ 2)⁻¹ := by
  unfold ker
  apply min_eq_left
  have h1 : g ^ 2 ≤ (x - u) ^ 2 := by
    rw [← sq_abs (x - u)]
    exact pow_le_pow_left₀ hg.le hu 2
  exact inv_anti₀ (by positivity) h1

/-- The layer-cake identity for one partner: the primitive of the kernel. -/
theorem integral_inv_sq {x a b : ℝ} (h : x ∉ uIcc a b) :
    ∫ u in a..b, ((x - u) ^ 2)⁻¹ = (x - b)⁻¹ - (x - a)⁻¹ := by
  have hne : ∀ u ∈ uIcc a b, x - u ≠ 0 := by
    intro u hu h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact hu
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun u : ℝ => (x - u)⁻¹) (((x - u) ^ 2)⁻¹) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => x - u) (-1) u := (hasDerivAt_id u).const_sub x
    have h2 := h1.inv (hne u hu)
    exact h2.congr_deriv (by
      show -(-1 : ℝ) / (x - u) ^ 2 = ((x - u) ^ 2)⁻¹
      rw [neg_neg, one_div])
  have hcont : ContinuousOn (fun u : ℝ => ((x - u) ^ 2)⁻¹) (uIcc a b) := by
    intro u hu
    have h0 : (x - u) ^ 2 ≠ 0 := pow_ne_zero 2 (hne u hu)
    have hc : ContinuousAt (fun u : ℝ => (x - u) ^ 2) u := by fun_prop
    exact (hc.inv₀ h0).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-! ### Inner integrals in the level variable -/

theorem setIntegral_threshold (c : ℝ → ℝ) (θ : ℝ → ℝ) {lo hi v : ℝ}
    (hv : θ v ∈ Icc lo hi) :
    ∫ u in Ioc lo hi, c u * {p : ℝ × ℝ | θ p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u) =
      ∫ u in θ v..hi, c u := by
  have h1 : (fun u => c u * {p : ℝ × ℝ | θ p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u)) =
      (Ioi (θ v)).indicator c := by
    funext u
    show c u * {p : ℝ × ℝ | θ p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u) =
      (Ioi (θ v)).indicator c u
    by_cases hu : θ v < u
    · have ha : (v, u) ∈ {p : ℝ × ℝ | θ p.1 < p.2} := hu
      have hb : u ∈ Ioi (θ v) := hu
      rw [Set.indicator_apply, if_pos ha, Set.indicator_apply, if_pos hb, mul_one]
    · have ha : (v, u) ∉ {p : ℝ × ℝ | θ p.1 < p.2} := hu
      have hb : u ∉ Ioi (θ v) := hu
      rw [Set.indicator_apply, if_neg ha, Set.indicator_apply, if_neg hb, mul_zero]
  have h2 : Ioc lo hi ∩ Ioi (θ v) = Ioc (θ v) hi := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨lt_of_le_of_lt hv.1 h, h'⟩, h⟩
  rw [h1, setIntegral_indicator measurableSet_Ioi, h2, intervalIntegral.integral_of_le hv.2]

theorem setIntegral_threshold_id (c : ℝ → ℝ) {lo hi v : ℝ} (hv : v ∈ Icc lo hi) :
    ∫ u in Ioc lo hi, c u * {p : ℝ × ℝ | p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u) =
      ∫ u in v..hi, c u :=
  setIntegral_threshold c id hv

theorem setIntegral_cross (F : ℝ → ℝ) {lo hi v : ℝ} (hv : v ∈ Icc lo hi)
    (hFv : F v ∈ Icc lo hi) :
    ∫ u in Ioc lo hi, (1 : ℝ) * (crossSet F).indicator (fun _ => (1 : ℝ)) (v, u) =
      |F v - v| := by
  classical
  have h1 : (fun u => (1 : ℝ) * (crossSet F).indicator (fun _ => (1 : ℝ)) (v, u)) =
      (Ioc (min v (F v)) (max v (F v))).indicator (fun _ => (1 : ℝ)) := by
    funext u
    show (1 : ℝ) * (crossSet F).indicator (fun _ => (1 : ℝ)) (v, u) =
      (Ioc (min v (F v)) (max v (F v))).indicator (fun _ => (1 : ℝ)) u
    by_cases hu : min v (F v) < u ∧ u ≤ max v (F v)
    · have ha : (v, u) ∈ crossSet F := hu
      have hb : u ∈ Ioc (min v (F v)) (max v (F v)) := hu
      rw [Set.indicator_apply, if_pos ha, Set.indicator_apply, if_pos hb, mul_one]
    · have ha : (v, u) ∉ crossSet F := hu
      have hb : u ∉ Ioc (min v (F v)) (max v (F v)) := hu
      rw [Set.indicator_apply, if_neg ha, Set.indicator_apply, if_neg hb, mul_zero]
  have h2 : Ioc lo hi ∩ Ioc (min v (F v)) (max v (F v)) = Ioc (min v (F v)) (max v (F v)) :=
    inter_eq_right.mpr (Ioc_subset_Ioc (le_min hv.1 hFv.1) (max_le hv.2 hFv.2))
  rw [h1, setIntegral_indicator measurableSet_Ioc, h2, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioc_of_le min_le_max, max_sub_min_eq_abs]

/-! ### Fubini for an indicator weight -/

theorem swap_indicator {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ℝ → ℝ} (hc : Measurable c)
    {C : ℝ} (hC : ∀ u, |c u| ≤ C) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (lo hi : ℝ) :
    Integrable (fun v => ∫ u in Ioc lo hi, c u * P.indicator (fun _ => (1 : ℝ)) (v, u)) ν ∧
    ∫ v, (∫ u in Ioc lo hi, c u * P.indicator (fun _ => (1 : ℝ)) (v, u)) ∂ν =
      ∫ u in Ioc lo hi, c u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' P) := by
  classical
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let f : ℝ → ℝ → ℝ := fun v u => c u * P.indicator (fun _ => (1 : ℝ)) (v, u)
  have hmeas : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ => c p.2 := hc.comp measurable_snd
    have h2 : Measurable (P.indicator fun _ : ℝ × ℝ => (1 : ℝ)) :=
      measurable_const.indicator hP
    exact h1.mul h2
  have hint : Integrable (Function.uncurry f) (ν.prod (volume.restrict (Ioc lo hi))) := by
    refine ⟨hmeas.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := C)
      (Filter.Eventually.of_forall fun p => ?_)⟩
    show ‖c p.2 * P.indicator (fun _ => (1 : ℝ)) (p.1, p.2)‖ ≤ C
    rw [Real.norm_eq_abs]
    by_cases hp : (p.1, p.2) ∈ P
    · rw [Set.indicator_apply, if_pos hp, mul_one]
      exact hC _
    · rw [Set.indicator_apply, if_neg hp, mul_zero, abs_zero]
      exact hC0
  refine ⟨hint.integral_prod_left, (integral_integral_swap hint).trans ?_⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show ∫ v, c u * P.indicator (fun _ => (1 : ℝ)) (v, u) ∂ν =
    c u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' P)
  have hslice : MeasurableSet ((fun v : ℝ => (v, u)) ⁻¹' P) :=
    hP.preimage (measurable_id.prodMk measurable_const)
  have h3 : ∫ v, P.indicator (fun _ => (1 : ℝ)) (v, u) ∂ν =
      ∫ v, ((fun v : ℝ => (v, u)) ⁻¹' P).indicator (fun _ => (1 : ℝ)) v ∂ν := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    show P.indicator (fun _ => (1 : ℝ)) (v, u) =
      ((fun v : ℝ => (v, u)) ⁻¹' P).indicator (fun _ => (1 : ℝ)) v
    by_cases hv : (v, u) ∈ P
    · have hv' : v ∈ (fun v : ℝ => (v, u)) ⁻¹' P := hv
      rw [Set.indicator_apply, if_pos hv, Set.indicator_apply, if_pos hv']
    · have hv' : v ∉ (fun v : ℝ => (v, u)) ⁻¹' P := hv
      rw [Set.indicator_apply, if_neg hv, Set.indicator_apply, if_neg hv']
  rw [integral_const_mul, h3, integral_indicator_const _ hslice, smul_eq_mul, mul_one]

theorem integrable_slice {ν : Measure ℝ} [IsFiniteMeasure ν] {c : ℝ → ℝ} (hc : Measurable c)
    {C : ℝ} (hC : ∀ u, |c u| ≤ C) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (lo hi : ℝ) :
    Integrable (fun u => c u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' P))
      (volume.restrict (Ioc lo hi)) := by
  have hm : Measurable fun u => ν.real ((fun v : ℝ => (v, u)) ⁻¹' P) :=
    (measurable_measure_prodMk_right hP).ennreal_toReal
  refine ⟨(hc.mul hm).aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := C * ν.real univ)
    (Filter.Eventually.of_forall fun u => ?_)⟩
  show ‖c u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' P)‖ ≤ C * ν.real univ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul (hC u) (measureReal_mono (subset_univ _)) measureReal_nonneg
    ((abs_nonneg _).trans (hC u))

theorem integrable_kernel_phi {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : Monotone F) {κ : ℝ → ℝ} {C : ℝ} (hκ : Measurable κ) (hκC : ∀ u, |κ u| ≤ C)
    (lo hi : ℝ) :
    Integrable (fun u => κ u * (ν.real (Iio u) - ν.real {v | F v < u}))
      (volume.restrict (Ioc lo hi)) := by
  have hPid : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hPF : MeasurableSet {p : ℝ × ℝ | F p.1 < p.2} :=
    measurableSet_lt (hF.measurable.comp measurable_fst) measurable_snd
  have i1 := integrable_slice (ν := ν) hκ hκC hPid lo hi
  have i2 := integrable_slice (ν := ν) hκ hκC hPF lo hi
  refine (i1.sub' i2).congr (Filter.Eventually.of_forall fun u => ?_)
  show κ u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) -
      κ u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' {p : ℝ × ℝ | F p.1 < p.2}) =
    κ u * (ν.real (Iio u) - ν.real {v | F v < u})
  rw [mul_sub]
  rfl

theorem integrable_cross {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hF : Monotone F)
    (lo hi : ℝ) :
    Integrable (fun u => ν.real (cross F u)) (volume.restrict (Ioc lo hi)) := by
  have i := integrable_slice (ν := ν) (c := fun _ => (1 : ℝ)) measurable_const (C := 1)
    (fun _ => by simp) (measurableSet_crossSet hF) lo hi
  refine i.congr (Filter.Eventually.of_forall fun u => ?_)
  show (1 : ℝ) * ν.real ((fun v : ℝ => (v, u)) ⁻¹' crossSet F) = ν.real (cross F u)
  rw [one_mul]
  rfl

/-! ### The two level-set identities -/

/-- Level-set representation for a general bounded kernel `κ` with primitive `K`
on the value hull: the integral of `K (F v) - K v` against a finite measure is the
integral over levels of `κ` against the signed half-line difference. -/
theorem integral_kernel_jump_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ}
    (hF : Monotone F) {κ K : ℝ → ℝ} {C lo hi : ℝ} (hκ : Measurable κ)
    (hκC : ∀ u, |κ u| ≤ C)
    (hprim : ∀ a ∈ Icc lo hi, ∫ u in a..hi, κ u = K hi - K a)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    ∫ v, (K (F v) - K v) ∂ν =
      ∫ u in Ioc lo hi, κ u * (ν.real (Iio u) - ν.real {v | F v < u}) := by
  have hPid : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hPF : MeasurableSet {p : ℝ × ℝ | F p.1 < p.2} :=
    measurableSet_lt (hF.measurable.comp measurable_fst) measurable_snd
  obtain ⟨a1, s1⟩ := swap_indicator (ν := ν) hκ hκC hPid lo hi
  obtain ⟨a2, s2⟩ := swap_indicator (ν := ν) hκ hκC hPF lo hi
  have i1 := integrable_slice (ν := ν) hκ hκC hPid lo hi
  have i2 := integrable_slice (ν := ν) hκ hκC hPF lo hi
  have hpt : ∀ᵐ v ∂ν, K (F v) - K v =
      (∫ u in Ioc lo hi, κ u *
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u)) -
      ∫ u in Ioc lo hi, κ u *
        {p : ℝ × ℝ | F p.1 < p.2}.indicator (fun _ => (1 : ℝ)) (v, u) := by
    filter_upwards [hν] with v hv
    rw [setIntegral_threshold_id κ hv.1, setIntegral_threshold κ F hv.2,
      hprim _ hv.1, hprim _ hv.2]
    ring
  rw [integral_congr_ae hpt, integral_sub a1 a2, s1, s2, ← integral_sub i1 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show κ u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' {p : ℝ × ℝ | p.1 < p.2}) -
      κ u * ν.real ((fun v : ℝ => (v, u)) ⁻¹' {p : ℝ × ℝ | F p.1 < p.2}) =
    κ u * (ν.real (Iio u) - ν.real {v | F v < u})
  rw [mul_sub]
  rfl

/-- On a hull at distance `g` from the level, the clamped kernel has the reciprocal
as primitive. -/
theorem ker_primitive {x g lo hi : ℝ} (hg : 0 < g) (hgap : ∀ u ∈ Icc lo hi, g ≤ |x - u|) :
    ∀ a ∈ Icc lo hi, ∫ u in a..hi, ker x g u = (x - hi)⁻¹ - (x - a)⁻¹ := by
  have hx : x ∉ Icc lo hi := by
    intro hx
    have h0 := hgap x hx
    rw [sub_self, abs_zero] at h0
    exact absurd h0 (not_le.mpr hg)
  intro a ha
  have hsub : uIcc a hi ⊆ Icc lo hi := by
    rw [uIcc_of_le ha.2]
    exact Icc_subset_Icc_left ha.1
  have hcongr : ∫ u in a..hi, ker x g u = ∫ u in a..hi, ((x - u) ^ 2)⁻¹ :=
    intervalIntegral.integral_congr (fun u hu => ker_eq hg (hgap u (hsub hu)))
  rw [hcongr]
  exact integral_inv_sq (fun h => hx (hsub h))

/-- Level-set representation of the jump integral against a finite measure. -/
theorem integral_jump_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hF : Monotone F)
    {x g lo hi : ℝ} (hg : 0 < g) (hgap : ∀ u ∈ Icc lo hi, g ≤ |x - u|)
    (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    ∫ v, ((x - F v)⁻¹ - (x - v)⁻¹) ∂ν =
      ∫ u in Ioc lo hi, ker x g u * (ν.real (Iio u) - ν.real {v | F v < u}) :=
  integral_kernel_jump_eq (K := fun a => (x - a)⁻¹) hF (measurable_ker x g)
    (abs_ker_le x g) (ker_primitive hg hgap) hν

/-- Tonelli for the crossing masses: their integral over levels is the `L¹` error. -/
theorem integral_abs_err_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hF : Monotone F)
    {lo hi : ℝ} (hν : ∀ᵐ v ∂ν, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi) :
    ∫ v, |F v - v| ∂ν = ∫ u in Ioc lo hi, ν.real (cross F u) := by
  obtain ⟨_, s⟩ := swap_indicator (ν := ν) (c := fun _ => (1 : ℝ)) measurable_const (C := 1)
    (fun _ => by simp) (measurableSet_crossSet hF) lo hi
  have hpt : ∀ᵐ v ∂ν, |F v - v| =
      ∫ u in Ioc lo hi, (1 : ℝ) * (crossSet F).indicator (fun _ => (1 : ℝ)) (v, u) := by
    filter_upwards [hν] with v hv
    exact (setIntegral_cross F hv.1 hv.2).symm
  rw [integral_congr_ae hpt, s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show (1 : ℝ) * ν.real ((fun v : ℝ => (v, u)) ⁻¹' crossSet F) = ν.real (cross F u)
  rw [one_mul]
  rfl

/-! ### Real-number lemmas -/

theorem two_sqrt_le {U p c : ℝ} (hU : 0 ≤ U) (hp : 0 ≤ p) (hc : 0 < c) :
    2 * Real.sqrt (U * p) ≤ c * U + p / c := by
  have hcU : 0 ≤ c * U := mul_nonneg hc.le hU
  have hpc : 0 ≤ p / c := div_nonneg hp hc.le
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have h1 : U * p = (c * U) * (p / c) := by
    rw [div_eq_mul_inv]
    calc U * p = U * p * (c * c⁻¹) := by rw [hcc, mul_one]
      _ = c * U * (p * c⁻¹) := by ring
  rw [h1, Real.sqrt_mul hcU]
  have h2 := two_mul_le_add_sq (Real.sqrt (c * U)) (Real.sqrt (p / c))
  rw [Real.sq_sqrt hcU, Real.sq_sqrt hpc] at h2
  linarith

theorem le_two_sqrt_of_forall {X A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h : ∀ c : ℝ, 0 < c → X ≤ c * A + M / c) : X ≤ 2 * Real.sqrt (A * M) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hX : X ≤ 0 := by
      by_contra hX
      rw [not_le] at hX
      have hX0 : X ≠ 0 := hX.ne'
      have hc : 0 < 2 * M / X + 1 := by positivity
      have h1 := h (2 * M / X + 1) hc
      rw [← hA0, mul_zero, zero_add, le_div_iff₀ hc] at h1
      have h2 : X * (2 * M / X + 1) = 2 * M + X := by
        field_simp
      linarith
    rw [← hA0, zero_mul, Real.sqrt_zero, mul_zero]
    exact hX
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hX : X ≤ 0 := by
      by_contra hX
      rw [not_le] at hX
      have hA0 : A ≠ 0 := hApos.ne'
      have hc : 0 < X / (2 * A) := by positivity
      have h1 := h (X / (2 * A)) hc
      rw [← hM0, zero_div, add_zero] at h1
      have h2 : X / (2 * A) * A = X / 2 := by
        field_simp
        ring
      linarith
    rw [← hM0, mul_zero, Real.sqrt_zero, mul_zero]
    exact hX
  have hAM : 0 < A * M := mul_pos hApos hMpos
  have hs : 0 < Real.sqrt (A * M) := Real.sqrt_pos.mpr hAM
  have hA0 : A ≠ 0 := hApos.ne'
  have hc : 0 < Real.sqrt (A * M) / A := div_pos hs hApos
  have h1 := h (Real.sqrt (A * M) / A) hc
  have e1 : Real.sqrt (A * M) / A * A = Real.sqrt (A * M) := by
    field_simp
  have e2 : M / (Real.sqrt (A * M) / A) = Real.sqrt (A * M) := by
    rw [div_div_eq_mul_div, div_eq_iff hs.ne', mul_comm M A]
    exact (Real.mul_self_sqrt hAM.le).symm
  rw [e1, e2] at h1
  linarith

/-! ### The centered bound -/

/-- Pointwise in the level: the centered crossing difference is controlled by the
deviation hypothesis on a single order-connected set of small population mass. -/
theorem phi_diff_le {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {F : ℝ → ℝ} (hF : Monotone F) {U : ℝ} (hU : 0 ≤ U)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |ν₁.real A - ν₂.real A| ≤ 2 * Real.sqrt (U * ν₂.real A) + 5 * U) (u : ℝ) :
    |(ν₁.real (Iio u) - ν₁.real {v | F v < u}) -
        (ν₂.real (Iio u) - ν₂.real {v | F v < u})| ≤
      2 * Real.sqrt (U * ν₂.real (cross F u)) + 5 * U := by
  rw [real_Iio_sub_real_sublevel (ν := ν₁) hF u, real_Iio_sub_real_sublevel (ν := ν₂) hF u]
  have hmono : ∀ A : Set ℝ, A ⊆ cross F u →
      2 * Real.sqrt (U * ν₂.real A) + 5 * U ≤
        2 * Real.sqrt (U * ν₂.real (cross F u)) + 5 * U := by
    intro A hA
    have h := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν₂) hA) hU)
    linarith
  rcases cross_exclusive hF u with h | h
  · have hd := (hrect _ (downCross_ordConnected hF u)).trans
      (hmono _ (downCross_subset_cross F u))
    rw [h, measureReal_empty, measureReal_empty]
    have e : (0 - ν₁.real (downCross F u)) - (0 - ν₂.real (downCross F u)) =
        -(ν₁.real (downCross F u) - ν₂.real (downCross F u)) := by ring
    rw [e, abs_neg]
    exact hd
  · have hu' := (hrect _ (upCross_ordConnected hF u)).trans
      (hmono _ (upCross_subset_cross F u))
    rw [h, measureReal_empty, measureReal_empty, sub_zero, sub_zero]
    exact hu'

/-- The level-set inequality for a general kernel, with a free balancing
constant `c`. -/
theorem kernel_levelset_bound {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {F : ℝ → ℝ} (hF : Monotone F) {κ K : ℝ → ℝ} {C lo hi U : ℝ} (hκ : Measurable κ)
    (hκC : ∀ u, |κ u| ≤ C) (hC : 0 ≤ C)
    (hprim : ∀ a ∈ Icc lo hi, ∫ u in a..hi, κ u = K hi - K a)
    (hlohi : lo ≤ hi) (hU : 0 ≤ U)
    (h₁ : ∀ᵐ v ∂ν₁, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (h₂ : ∀ᵐ v ∂ν₂, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |ν₁.real A - ν₂.real A| ≤ 2 * Real.sqrt (U * ν₂.real A) + 5 * U)
    {c : ℝ} (hc : 0 < c) :
    |(∫ v, (K (F v) - K v) ∂ν₁) - ∫ v, (K (F v) - K v) ∂ν₂| ≤
      C * (c * (U * (hi - lo)) + (∫ v, |F v - v| ∂ν₂) / c + 5 * U * (hi - lo)) := by
  have e1 := integral_kernel_jump_eq (ν := ν₁) hF hκ hκC hprim h₁
  have e2 := integral_kernel_jump_eq (ν := ν₂) hF hκ hκC hprim h₂
  have hM := integral_abs_err_eq (ν := ν₂) hF h₂
  have j1 := integrable_kernel_phi (ν := ν₁) hF hκ hκC lo hi
  have j2 := integrable_kernel_phi (ν := ν₂) hF hκ hκC lo hi
  have hp := integrable_cross (ν := ν₂) hF lo hi
  have hbound : ∀ u, |κ u * (ν₁.real (Iio u) - ν₁.real {v | F v < u}) -
        κ u * (ν₂.real (Iio u) - ν₂.real {v | F v < u})| ≤
      C * (c * U + 5 * U) + C / c * ν₂.real (cross F u) := by
    intro u
    rw [← mul_sub, abs_mul]
    have hp0 : 0 ≤ ν₂.real (cross F u) := measureReal_nonneg
    have h1 := phi_diff_le hF hU hrect u
    have h2 := two_sqrt_le hU hp0 hc
    have h3 : |(ν₁.real (Iio u) - ν₁.real {v | F v < u}) -
        (ν₂.real (Iio u) - ν₂.real {v | F v < u})| ≤
        c * U + ν₂.real (cross F u) / c + 5 * U := by linarith
    have h4 := mul_le_mul (hκC u) h3 (abs_nonneg _) hC
    have e : C * (c * U + ν₂.real (cross F u) / c + 5 * U) =
        C * (c * U + 5 * U) + C / c * ν₂.real (cross F u) := by ring
    rw [e] at h4
    exact h4
  have hG : Integrable (fun u => C * (c * U + 5 * U) +
      C / c * ν₂.real (cross F u)) (volume.restrict (Ioc lo hi)) :=
    (integrable_const _).add (hp.const_mul _)
  have hI : ∫ u in Ioc lo hi, (C * (c * U + 5 * U) +
      C / c * ν₂.real (cross F u)) =
      (hi - lo) * (C * (c * U + 5 * U)) + C / c * ∫ v, |F v - v| ∂ν₂ := by
    rw [integral_add (integrable_const _) (hp.const_mul _), integral_const, integral_const_mul,
      ← hM, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hlohi, smul_eq_mul]
  have step : |∫ u in Ioc lo hi, (κ u * (ν₁.real (Iio u) - ν₁.real {v | F v < u}) -
      κ u * (ν₂.real (Iio u) - ν₂.real {v | F v < u}))| ≤
      ∫ u in Ioc lo hi, (C * (c * U + 5 * U) +
        C / c * ν₂.real (cross F u)) := by
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono_ae (j1.sub' j2).abs hG (Filter.Eventually.of_forall hbound)
  rw [e1, e2, ← integral_sub j1 j2]
  refine step.trans (le_of_eq ?_)
  rw [hI]
  ring

/-- **Level-set inequality, general kernel.**  If `κ` is bounded by `C` and has
primitive `K` on the value hull `[lo, hi]`, the centered integral of `K (F v) - K v`
is bounded through the deviation unit `U`, the hull length and the `L¹` error of the
fit, for every monotone fit. -/
theorem kernel_levelset_inequality {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] {F : ℝ → ℝ} (hF : Monotone F) {κ K : ℝ → ℝ} {C lo hi U : ℝ}
    (hκ : Measurable κ) (hκC : ∀ u, |κ u| ≤ C) (hC : 0 < C)
    (hprim : ∀ a ∈ Icc lo hi, ∫ u in a..hi, κ u = K hi - K a)
    (hlohi : lo ≤ hi) (hU : 0 ≤ U)
    (h₁ : ∀ᵐ v ∂ν₁, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (h₂ : ∀ᵐ v ∂ν₂, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |ν₁.real A - ν₂.real A| ≤ 2 * Real.sqrt (U * ν₂.real A) + 5 * U) :
    |(∫ v, (K (F v) - K v) ∂ν₁) - ∫ v, (K (F v) - K v) ∂ν₂| ≤
      C * (2 * Real.sqrt (U * (hi - lo) * ∫ v, |F v - v| ∂ν₂) + 5 * U * (hi - lo)) := by
  have hA : 0 ≤ U * (hi - lo) := mul_nonneg hU (sub_nonneg.mpr hlohi)
  have hM : 0 ≤ ∫ v, |F v - v| ∂ν₂ := integral_nonneg fun v => abs_nonneg _
  have key : ∀ c : ℝ, 0 < c →
      |(∫ v, (K (F v) - K v) ∂ν₁) - ∫ v, (K (F v) - K v) ∂ν₂| / C -
        5 * U * (hi - lo) ≤ c * (U * (hi - lo)) + (∫ v, |F v - v| ∂ν₂) / c := by
    intro c hc
    have h := kernel_levelset_bound hF hκ hκC hC.le hprim hlohi hU h₁ h₂ hrect hc
    have h' := (div_le_iff₀' hC).mpr h
    linarith
  have h3 := le_two_sqrt_of_forall hA hM key
  rw [← div_le_iff₀' hC]
  linarith

/-- The level-set inequality with a free balancing constant `c`. -/
theorem levelset_bound {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {F : ℝ → ℝ} (hF : Monotone F) {x g lo hi U : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi)
    (hU : 0 ≤ U) (hgap : ∀ u ∈ Icc lo hi, g ≤ |x - u|)
    (h₁ : ∀ᵐ v ∂ν₁, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (h₂ : ∀ᵐ v ∂ν₂, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |ν₁.real A - ν₂.real A| ≤ 2 * Real.sqrt (U * ν₂.real A) + 5 * U)
    {c : ℝ} (hc : 0 < c) :
    |(∫ v, ((x - F v)⁻¹ - (x - v)⁻¹) ∂ν₁) - ∫ v, ((x - F v)⁻¹ - (x - v)⁻¹) ∂ν₂| ≤
      (g ^ 2)⁻¹ * (c * (U * (hi - lo)) + (∫ v, |F v - v| ∂ν₂) / c + 5 * U * (hi - lo)) :=
  kernel_levelset_bound (K := fun a => (x - a)⁻¹) hF (measurable_ker x g) (abs_ker_le x g)
    (inv_nonneg.mpr (sq_nonneg g)) (ker_primitive hg hgap) hlohi hU h₁ h₂ hrect hc

/-- **Level-set inequality.**  For every monotone fit whose value hull `[lo, hi]`
stays at distance `g` from the level `x`, the centered jump integral is bounded
through the deviation unit `U`, the hull length and the `L¹` error of the fit. -/
theorem levelset_inequality {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {F : ℝ → ℝ} (hF : Monotone F) {x g lo hi U : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi)
    (hU : 0 ≤ U) (hgap : ∀ u ∈ Icc lo hi, g ≤ |x - u|)
    (h₁ : ∀ᵐ v ∂ν₁, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (h₂ : ∀ᵐ v ∂ν₂, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |ν₁.real A - ν₂.real A| ≤ 2 * Real.sqrt (U * ν₂.real A) + 5 * U) :
    |(∫ v, ((x - F v)⁻¹ - (x - v)⁻¹) ∂ν₁) - ∫ v, ((x - F v)⁻¹ - (x - v)⁻¹) ∂ν₂| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (hi - lo) * ∫ v, |F v - v| ∂ν₂) +
        5 * U * (hi - lo)) :=
  kernel_levelset_inequality (K := fun a => (x - a)⁻¹) hF (measurable_ker x g)
    (abs_ker_le x g) (inv_pos.mpr (pow_pos hg 2)) (ker_primitive hg hgap) hlohi hU h₁ h₂
    hrect

/-! ### Sample form -/

/-- Mass of a finite sum of Dirac measures: the number of points in the set. -/
theorem real_sum_dirac {ι : Type*} (s : Finset ι) (v : ι → ℝ) (A : Set ℝ) :
    (∑ i ∈ s, Measure.dirac (v i)).real A =
      ∑ i ∈ s, A.indicator (fun _ => (1 : ℝ)) (v i) := by
  classical
  have hne : ∀ i ∈ s, (Measure.dirac (v i)) A ≠ ⊤ := fun i _ => measure_ne_top _ _
  rw [Measure.real, Measure.finset_sum_apply, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply]
  by_cases h : v i ∈ A <;> simp [Set.indicator_apply, h]

/-- **Level-set inequality, sample form.**  The first measure is the counting
measure of finitely many partners `v i`, so the left side is the centered partner
sum itself.  The deviation hypothesis is stated for counts of order-connected
sets, which is the form delivered by a simultaneous rectangle event. -/
theorem levelset_inequality_sample {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ℝ → ℝ} (hF : Monotone F)
    {x g lo hi U : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) (hU : 0 ≤ U)
    (hgap : ∀ u ∈ Icc lo hi, g ≤ |x - u|)
    (h₁ : ∀ i ∈ s, v i ∈ Icc lo hi ∧ F (v i) ∈ Icc lo hi)
    (h₂ : ∀ᵐ w ∂ν, w ∈ Icc lo hi ∧ F w ∈ Icc lo hi)
    (hrect : ∀ A : Set ℝ, A.OrdConnected →
      |(∑ i ∈ s, A.indicator (fun _ => (1 : ℝ)) (v i)) - ν.real A| ≤
        2 * Real.sqrt (U * ν.real A) + 5 * U) :
    |(∑ i ∈ s, ((x - F (v i))⁻¹ - (x - v i)⁻¹)) - ∫ w, ((x - F w)⁻¹ - (x - w)⁻¹) ∂ν| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (hi - lo) * ∫ w, |F w - w| ∂ν) +
        5 * U * (hi - lo)) := by
  classical
  have hint : ∀ i ∈ s,
      Integrable (fun w : ℝ => (x - F w)⁻¹ - (x - w)⁻¹) (Measure.dirac (v i)) :=
    fun i _ => integrable_dirac
  have hsum : ∫ w, ((x - F w)⁻¹ - (x - w)⁻¹) ∂(∑ i ∈ s, Measure.dirac (v i)) =
      ∑ i ∈ s, ((x - F (v i))⁻¹ - (x - v i)⁻¹) := by
    rw [integral_finset_sum_measure hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_dirac (fun w : ℝ => (x - F w)⁻¹ - (x - w)⁻¹) (v i)
  have hae : ∀ᵐ w ∂(∑ i ∈ s, Measure.dirac (v i)), w ∈ Icc lo hi ∧ F w ∈ Icc lo hi := by
    rw [ae_iff, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun i hi' => ?_
    have hmem : v i ∉ {w : ℝ | ¬(w ∈ Icc lo hi ∧ F w ∈ Icc lo hi)} :=
      fun h => h (h₁ i hi')
    rw [Measure.dirac_apply, Set.indicator_apply, if_neg hmem]
  have hrect' : ∀ A : Set ℝ, A.OrdConnected →
      |(∑ i ∈ s, Measure.dirac (v i)).real A - ν.real A| ≤
        2 * Real.sqrt (U * ν.real A) + 5 * U := by
    intro A hA
    rw [real_sum_dirac]
    exact hrect A hA
  rw [← hsum]
  exact levelset_inequality hF hg hlohi hU hgap hae h₂ hrect'

/-! ### Two ingredients for moving levels -/

/-- **Weighted deviation.**  A bounded nonnegative weight costs nothing: if two
finite measures differ by at most `R` on every superlevel set of `f`, and
`0 ≤ f ≤ C`, then the two integrals of `f` differ by at most `C * R`
(layer cake in the value of the weight). -/
theorem weighted_dev {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {f : α → ℝ} (hf : Measurable f) {C R : ℝ}
    (hC : 0 ≤ C) (hf0 : ∀ a, 0 ≤ f a) (hfC : ∀ a, f a ≤ C)
    (hR : ∀ τ, 0 < τ → |μ₁.real {a | τ < f a} - μ₂.real {a | τ < f a}| ≤ R) :
    |(∫ a, f a ∂μ₁) - ∫ a, f a ∂μ₂| ≤ C * R := by
  have hint : ∀ μ : Measure α, IsFiniteMeasure μ → Integrable f μ := by
    intro μ _
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := C)
      (Filter.Eventually.of_forall fun a => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 a)]
    exact hfC a
  have key : ∀ μ : Measure α, IsFiniteMeasure μ →
      ∫ a, f a ∂μ = ∫ τ in Ioc 0 C, μ.real {a | τ < f a} := by
    intro μ hμ
    rw [(hint μ hμ).integral_eq_integral_meas_lt (Filter.Eventually.of_forall hf0)]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self ?_
    intro τ hτ
    have hτC : C < τ := by
      by_contra h
      exact hτ.2 ⟨hτ.1, not_lt.mp h⟩
    have hempty : {a | τ < f a} = ∅ := by
      ext a
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hfC a).trans hτC.le
    rw [hempty, measureReal_empty]
  have hgi : ∀ μ : Measure α, IsFiniteMeasure μ →
      Integrable (fun τ => μ.real {a | τ < f a}) (volume.restrict (Ioc 0 C)) := by
    intro μ _
    have hanti : Antitone fun τ => μ.real {a | τ < f a} := by
      intro τ₁ τ₂ h
      exact measureReal_mono (fun a ha => lt_of_le_of_lt h ha)
    refine ⟨hanti.measurable.aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := μ.real univ) (Filter.Eventually.of_forall fun τ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)
  have g1 := hgi μ₁ inferInstance
  have g2 := hgi μ₂ inferInstance
  have hb : ∀ᵐ τ ∂(volume.restrict (Ioc 0 C)),
      |μ₁.real {a | τ < f a} - μ₂.real {a | τ < f a}| ≤ R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hR τ hτ.1
  rw [key μ₁ inferInstance, key μ₂ inferInstance, ← integral_sub g1 g2]
  calc |∫ τ in Ioc 0 C, (μ₁.real {a | τ < f a} - μ₂.real {a | τ < f a})|
      ≤ ∫ τ in Ioc 0 C, |μ₁.real {a | τ < f a} - μ₂.real {a | τ < f a}| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc 0 C, R := integral_mono_ae (g1.sub' g2).abs (integrable_const _) hb
    _ = C * R := by
        rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hC,
          sub_zero, smul_eq_mul]

/-- For a monotone level function staying at distance `g` from the value level `u`,
the superlevel sets of the kernel weight `t ↦ ker (w t) g u` are order-connected. -/
theorem ordConnected_ker_superlevel {w : ℝ → ℝ} (hw : Monotone w) {g u τ : ℝ} (hg : 0 < g)
    (hτ : 0 < τ) (hgap : ∀ t, g ≤ |w t - u|) : {t | τ < ker (w t) g u}.OrdConnected := by
  have hpos : ∀ t, 0 < (w t - u) ^ 2 := by
    intro t
    have h : 0 < |w t - u| ^ 2 := pow_pos (lt_of_lt_of_le hg (hgap t)) 2
    rwa [sq_abs] at h
  have hiff : ∀ t, τ < ker (w t) g u ↔ (w t - u) ^ 2 < τ⁻¹ := by
    intro t
    rw [ker_eq hg (hgap t)]
    exact lt_inv_comm₀ hτ (hpos t)
  refine ⟨fun t₁ h₁ t₂ h₂ t ht => ?_⟩
  have h₁' : (w t₁ - u) ^ 2 < τ⁻¹ := (hiff t₁).mp h₁
  have h₂' : (w t₂ - u) ^ 2 < τ⁻¹ := (hiff t₂).mp h₂
  refine (hiff t).mpr ?_
  have ha : w t₁ - u ≤ w t - u := sub_le_sub_right (hw ht.1) u
  have hb : w t - u ≤ w t₂ - u := sub_le_sub_right (hw ht.2) u
  rcases le_or_lt 0 (w t - u) with h0 | h0
  · exact lt_of_le_of_lt (pow_le_pow_left₀ h0 hb 2) h₂'
  · have h := pow_le_pow_left₀ (neg_nonneg.mpr h0.le) (neg_le_neg ha) 2
    rw [neg_sq, neg_sq] at h
    exact lt_of_le_of_lt h h₁'

/-! ### Moving levels -/

theorem abs_ite_le_one (c : Prop) [Decidable c] : |if c then (1 : ℝ) else 0| ≤ 1 := by
  split_ifs <;> simp

theorem abs_indicator_one_le (B : Set ℝ) (v : ℝ) :
    |B.indicator (fun _ => (1 : ℝ)) v| ≤ 1 := by
  classical
  rw [Set.indicator_apply]
  exact abs_ite_le_one _

/-- The two threshold indicators differ by the two crossing indicators. -/
theorem ite_sub_ite_eq (F : ℝ → ℝ) (u v : ℝ) :
    (if v < u then (1 : ℝ) else 0) - (if F v < u then (1 : ℝ) else 0) =
      (upCross F u).indicator (fun _ => (1 : ℝ)) v -
        (downCross F u).indicator (fun _ => (1 : ℝ)) v := by
  classical
  have hup : v ∈ upCross F u ↔ v < u ∧ u ≤ F v := Iff.rfl
  have hdown : v ∈ downCross F u ↔ F v < u ∧ u ≤ v := Iff.rfl
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases h1 : v < u <;> by_cases h2 : F v < u
  · simp [hup, hdown, h1, h2, not_le.mpr h1, not_le.mpr h2]
  · simp [hup, hdown, h1, h2, not_lt.mp h2]
  · simp [hup, hdown, h1, h2, not_lt.mp h1]
  · simp [hup, hdown, h1, h2]

theorem setIntegral_ite (c : ℝ → ℝ) {lo hi θ : ℝ} (hθ : θ ∈ Icc lo hi) :
    ∫ u in Ioc lo hi, c u * (if θ < u then (1 : ℝ) else 0) = ∫ u in θ..hi, c u := by
  have h1 : (fun u => c u * (if θ < u then (1 : ℝ) else 0)) = (Ioi θ).indicator c := by
    funext u
    show c u * (if θ < u then (1 : ℝ) else 0) = (Ioi θ).indicator c u
    by_cases hu : θ < u
    · have hb : u ∈ Ioi θ := hu
      rw [if_pos hu, mul_one, Set.indicator_apply, if_pos hb]
    · have hb : u ∉ Ioi θ := hu
      rw [if_neg hu, mul_zero, Set.indicator_apply, if_neg hb]
  have h2 : Ioc lo hi ∩ Ioi θ = Ioc θ hi := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨lt_of_le_of_lt hθ.1 h, h'⟩, h⟩
  rw [h1, setIntegral_indicator measurableSet_Ioi, h2, intervalIntegral.integral_of_le hθ.2]

/-- Fubini for a bounded measurable integrand on a finite measure times a bounded
interval of levels. -/
theorem swap_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {C : ℝ}
    (hC : ∀ a u, |f a u| ≤ C) (lo hi : ℝ) :
    Integrable (fun a => ∫ u in Ioc lo hi, f a u) μ ∧
    Integrable (fun u => ∫ a, f a u ∂μ) (volume.restrict (Ioc lo hi)) ∧
    ∫ a, (∫ u in Ioc lo hi, f a u) ∂μ = ∫ u in Ioc lo hi, (∫ a, f a u ∂μ) := by
  have hint : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc lo hi))) := by
    refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := C)
      (Filter.Eventually.of_forall fun p => ?_)⟩
    rw [Real.norm_eq_abs]
    exact hC p.1 p.2
  exact ⟨hint.integral_prod_left, hint.integral_prod_right, integral_integral_swap hint⟩

/-- Integrating a pointwise deviation bound over the levels (Cauchy–Schwarz through
the balancing constant). -/
theorem integral_dev_bound {G₁ G₂ m : ℝ → ℝ} {lo hi C U : ℝ} (hlohi : lo ≤ hi) (hC : 0 < C)
    (hU : 0 ≤ U) (hG₁ : Integrable G₁ (volume.restrict (Ioc lo hi)))
    (hG₂ : Integrable G₂ (volume.restrict (Ioc lo hi)))
    (hm : Integrable m (volume.restrict (Ioc lo hi))) (hm0 : ∀ u, 0 ≤ m u)
    (hb : ∀ u ∈ Ioc lo hi, |G₁ u - G₂ u| ≤ C * (2 * Real.sqrt (U * m u) + 5 * U)) :
    |(∫ u in Ioc lo hi, G₁ u) - ∫ u in Ioc lo hi, G₂ u| ≤
      C * (2 * Real.sqrt (U * (hi - lo) * ∫ u in Ioc lo hi, m u) + 5 * U * (hi - lo)) := by
  have hA : 0 ≤ U * (hi - lo) := mul_nonneg hU (sub_nonneg.mpr hlohi)
  have hM : 0 ≤ ∫ u in Ioc lo hi, m u := integral_nonneg hm0
  have key : ∀ c : ℝ, 0 < c →
      |(∫ u in Ioc lo hi, G₁ u) - ∫ u in Ioc lo hi, G₂ u| / C - 5 * U * (hi - lo) ≤
        c * (U * (hi - lo)) + (∫ u in Ioc lo hi, m u) / c := by
    intro c hc
    have hbound : ∀ u ∈ Ioc lo hi,
        |G₁ u - G₂ u| ≤ C * (c * U + 5 * U) + C / c * m u := by
      intro u hu
      have h2 := two_sqrt_le hU (hm0 u) hc
      have h3 : C * (2 * Real.sqrt (U * m u) + 5 * U) ≤ C * (c * U + m u / c + 5 * U) :=
        mul_le_mul_of_nonneg_left (by linarith) hC.le
      have e : C * (c * U + m u / c + 5 * U) = C * (c * U + 5 * U) + C / c * m u := by ring
      rw [e] at h3
      exact (hb u hu).trans h3
    have hGi : Integrable (fun u => C * (c * U + 5 * U) + C / c * m u)
        (volume.restrict (Ioc lo hi)) := (integrable_const _).add (hm.const_mul _)
    have hI : ∫ u in Ioc lo hi, (C * (c * U + 5 * U) + C / c * m u) =
        (hi - lo) * (C * (c * U + 5 * U)) + C / c * ∫ u in Ioc lo hi, m u := by
      rw [integral_add (integrable_const _) (hm.const_mul _), integral_const, integral_const_mul,
        measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hlohi, smul_eq_mul]
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc lo hi)),
        |G₁ u - G₂ u| ≤ C * (c * U + 5 * U) + C / c * m u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hbound u hu
    have step : |∫ u in Ioc lo hi, (G₁ u - G₂ u)| ≤
        ∫ u in Ioc lo hi, (C * (c * U + 5 * U) + C / c * m u) :=
      abs_integral_le_integral_abs.trans (integral_mono_ae (hG₁.sub' hG₂).abs hGi hae)
    rw [integral_sub hG₁ hG₂, hI] at step
    have h' : |(∫ u in Ioc lo hi, G₁ u) - ∫ u in Ioc lo hi, G₂ u| ≤
        C * (c * (U * (hi - lo)) + (∫ u in Ioc lo hi, m u) / c + 5 * U * (hi - lo)) := by
      refine step.trans (le_of_eq ?_)
      ring
    have h'' := (div_le_iff₀' hC).mpr h'
    linarith
  have h3 := le_two_sqrt_of_forall hA hM key
  rw [← div_le_iff₀' hC]
  linarith

theorem measurable_ker_fst {w : ℝ → ℝ} (hw : Monotone w) (g u : ℝ) :
    Measurable fun p : ℝ × ℝ => ker (w p.1) g u := by
  unfold ker
  exact ((((hw.measurable.comp measurable_fst).sub measurable_const).pow_const 2).inv).min
    measurable_const

theorem integrable_ker_mul {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {w : ℝ → ℝ}
    (hw : Monotone w) (g u : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ1 : ∀ v, |φ v| ≤ 1) :
    Integrable (fun p : ℝ × ℝ => ker (w p.1) g u * φ p.2) μ := by
  refine ⟨((measurable_ker_fst hw g u).mul (hφ.comp measurable_snd)).aestronglyMeasurable,
    hasFiniteIntegral_of_bounded (C := (g ^ 2)⁻¹) (Filter.Eventually.of_forall fun p => ?_)⟩
  show ‖ker (w p.1) g u * φ p.2‖ ≤ (g ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_mul]
  calc |ker (w p.1) g u| * |φ p.2| ≤ (g ^ 2)⁻¹ * 1 :=
        mul_le_mul (abs_ker_le _ _ _) (hφ1 _) (abs_nonneg _) (by positivity)
    _ = (g ^ 2)⁻¹ := mul_one _

/-- **Weighted crossing deviation.**  With the kernel of a monotone moving level as a
weight in the cut variable, a crossing set still costs one rectangle deviation. -/
theorem weighted_cross_dev {μ₁ μ₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {F w : ℝ → ℝ} (hw : Monotone w) {g u U : ℝ} (hg : 0 < g)
    (hU : 0 ≤ U) (hgap : ∀ t, g ≤ |w t - u|)
    (hrect : ∀ S A : Set ℝ, S.OrdConnected → A.OrdConnected →
      |μ₁.real (S ×ˢ A) - μ₂.real (S ×ˢ A)| ≤
        2 * Real.sqrt (U * μ₂.real (S ×ˢ A)) + 5 * U)
    {B : Set ℝ} (hB : B.OrdConnected) (hBc : B ⊆ cross F u) :
    |(∫ p, ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 ∂μ₁) -
        ∫ p, ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 ∂μ₂| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * μ₂.real (univ ×ˢ cross F u)) + 5 * U) := by
  classical
  have hBm : MeasurableSet B := hB.measurableSet
  have h2a : Measurable (B.indicator fun _ : ℝ => (1 : ℝ)) := measurable_const.indicator hBm
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 :=
    (measurable_ker_fst hw g u).mul (h2a.comp measurable_snd)
  have hval : ∀ p : ℝ × ℝ, p.2 ∈ B →
      ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 = ker (w p.1) g u := by
    intro p hp
    rw [Set.indicator_apply, if_pos hp, mul_one]
  have hval0 : ∀ p : ℝ × ℝ, p.2 ∉ B →
      ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 = 0 := by
    intro p hp
    rw [Set.indicator_apply, if_neg hp, mul_zero]
  have h0 : ∀ p : ℝ × ℝ, 0 ≤ ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 := by
    intro p
    by_cases hp : p.2 ∈ B
    · rw [hval p hp]
      exact ker_nonneg _ _ _
    · exact (hval0 p hp).ge
  have hC : ∀ p : ℝ × ℝ,
      ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 ≤ (g ^ 2)⁻¹ := by
    intro p
    by_cases hp : p.2 ∈ B
    · rw [hval p hp]
      exact (le_abs_self _).trans (abs_ker_le _ _ _)
    · exact (hval0 p hp).le.trans (by positivity)
  refine weighted_dev hmeas (by positivity) h0 hC ?_
  intro τ hτ
  show |μ₁.real {p : ℝ × ℝ | τ < ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2} -
      μ₂.real {p : ℝ × ℝ | τ < ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2}| ≤ _
  have hset : {p : ℝ × ℝ | τ < ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2} =
      {t | τ < ker (w t) g u} ×ˢ B := by
    ext p
    constructor
    · intro h
      have h' : τ < ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2 := h
      by_cases hp : p.2 ∈ B
      · rw [hval p hp] at h'
        exact ⟨h', hp⟩
      · rw [hval0 p hp] at h'
        exact absurd h' (not_lt.mpr hτ.le)
    · intro h
      have h1 : τ < ker (w p.1) g u := h.1
      show τ < ker (w p.1) g u * B.indicator (fun _ => (1 : ℝ)) p.2
      rw [hval p h.2]
      exact h1
  rw [hset]
  have hS := ordConnected_ker_superlevel hw hg hτ hgap
  have h := hrect _ _ hS hB
  have hmono : μ₂.real ({t | τ < ker (w t) g u} ×ˢ B) ≤ μ₂.real (univ ×ˢ cross F u) :=
    measureReal_mono (Set.prod_mono (subset_univ _) hBc)
  have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmono hU)
  linarith

/-- Level-set representation with a moving level: one Fubini swap in the level. -/
theorem integral_moving_eq {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {F w : ℝ → ℝ}
    (hF : Monotone F) (hw : Monotone w) {g lo hi : ℝ} (hg : 0 < g)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (hμ : ∀ᵐ p ∂μ, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi) :
    Integrable (fun u => (∫ p, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) ∂μ) -
        ∫ p, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) ∂μ)
      (volume.restrict (Ioc lo hi)) ∧
    ∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂μ =
      ∫ u in Ioc lo hi, ((∫ p, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) ∂μ) -
        ∫ p, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) ∂μ) := by
  have hk : Measurable fun q : (ℝ × ℝ) × ℝ => ker (w q.1.1) g q.2 := by
    unfold ker
    exact ((((hw.measurable.comp (measurable_fst.comp measurable_fst)).sub
      measurable_snd).pow_const 2).inv).min measurable_const
  have hm₁ : Measurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) =>
      ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0)) := by
    have hi : Measurable fun q : (ℝ × ℝ) × ℝ => if q.1.2 < q.2 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)
        measurable_const measurable_const
    exact hk.mul hi
  have hm₂ : Measurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) =>
      ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0)) := by
    have hi : Measurable fun q : (ℝ × ℝ) × ℝ => if F q.1.2 < q.2 then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt
        (hF.measurable.comp (measurable_snd.comp measurable_fst)) measurable_snd)
        measurable_const measurable_const
    exact hk.mul hi
  have hb₁ : ∀ (p : ℝ × ℝ) (u : ℝ),
      |ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0)| ≤ (g ^ 2)⁻¹ := by
    intro p u
    by_cases h : p.2 < u
    · rw [if_pos h, mul_one]
      exact abs_ker_le _ _ _
    · rw [if_neg h, mul_zero, abs_zero]
      positivity
  have hb₂ : ∀ (p : ℝ × ℝ) (u : ℝ),
      |ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0)| ≤ (g ^ 2)⁻¹ := by
    intro p u
    by_cases h : F p.2 < u
    · rw [if_pos h, mul_one]
      exact abs_ker_le _ _ _
    · rw [if_neg h, mul_zero, abs_zero]
      positivity
  obtain ⟨A1, B1, E1⟩ := swap_bounded (μ := μ) hm₁ hb₁ lo hi
  obtain ⟨A2, B2, E2⟩ := swap_bounded (μ := μ) hm₂ hb₂ lo hi
  have hpt : ∀ᵐ p ∂μ, (w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹ =
      (∫ u in Ioc lo hi, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0)) -
      ∫ u in Ioc lo hi, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) := by
    filter_upwards [hμ] with p hp
    rw [setIntegral_ite (ker (w p.1) g) hp.1, setIntegral_ite (ker (w p.1) g) hp.2,
      ker_primitive hg (hgap p.1) _ hp.1, ker_primitive hg (hgap p.1) _ hp.2]
    ring
  refine ⟨B1.sub' B2, ?_⟩
  rw [integral_congr_ae hpt, integral_sub A1 A2, E1, E2, ← integral_sub B1 B2]

/-- Tonelli for the crossing masses of the partner marginal. -/
theorem integral_abs_err_eq_snd {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {F : ℝ → ℝ}
    (hF : Monotone F) {lo hi : ℝ} (hμ : ∀ᵐ p ∂μ, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi) :
    Integrable (fun u => μ.real (univ ×ˢ cross F u)) (volume.restrict (Ioc lo hi)) ∧
    ∫ p, |F p.2 - p.2| ∂μ = ∫ u in Ioc lo hi, μ.real (univ ×ˢ cross F u) := by
  have hcm : ∀ u, MeasurableSet (cross F u) := fun u =>
    (measurableSet_crossSet hF).preimage (measurable_id.prodMk measurable_const)
  have hreal : ∀ u, (μ.map Prod.snd).real (cross F u) = μ.real (univ ×ˢ cross F u) := by
    intro u
    rw [map_measureReal_apply measurable_snd (hcm u), Set.univ_prod]
  have hset : MeasurableSet {v : ℝ | v ∈ Icc lo hi ∧ F v ∈ Icc lo hi} :=
    measurableSet_Icc.inter (hF.measurable measurableSet_Icc)
  have hν : ∀ᵐ v ∂(μ.map Prod.snd), v ∈ Icc lo hi ∧ F v ∈ Icc lo hi :=
    (ae_map_iff measurable_snd.aemeasurable hset).mpr hμ
  have hmeas : Measurable fun v : ℝ => |F v - v| :=
    continuous_abs.measurable.comp (hF.measurable.sub measurable_id)
  have e1 := integral_abs_err_eq (ν := μ.map Prod.snd) hF hν
  have e2 : ∫ v, |F v - v| ∂(μ.map Prod.snd) = ∫ p, |F p.2 - p.2| ∂μ :=
    integral_map measurable_snd.aemeasurable hmeas.aestronglyMeasurable
  have i := integrable_cross (ν := μ.map Prod.snd) hF lo hi
  constructor
  · exact i.congr (Filter.Eventually.of_forall hreal)
  · rw [← e2, e1]
    exact integral_congr_ae (Filter.Eventually.of_forall hreal)

/-- **Level-set inequality with a moving monotone level.**  The pairs `(t, v)` carry a
cut `t` and a partner `v`; the level `w t` depends monotonically on the cut.  The
bound is the same as for a constant level. -/
theorem levelset_inequality_moving {μ₁ μ₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {F w : ℝ → ℝ} (hF : Monotone F) (hw : Monotone w)
    {g lo hi U : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) (hU : 0 ≤ U)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (h₁ : ∀ᵐ p ∂μ₁, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi)
    (h₂ : ∀ᵐ p ∂μ₂, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi)
    (hrect : ∀ S A : Set ℝ, S.OrdConnected → A.OrdConnected →
      |μ₁.real (S ×ˢ A) - μ₂.real (S ×ˢ A)| ≤
        2 * Real.sqrt (U * μ₂.real (S ×ˢ A)) + 5 * U) :
    |(∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂μ₁) -
        ∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂μ₂| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (hi - lo) * ∫ p, |F p.2 - p.2| ∂μ₂) +
        5 * U * (hi - lo)) := by
  obtain ⟨I1, E1⟩ := integral_moving_eq (μ := μ₁) hF hw hg hgap h₁
  obtain ⟨I2, E2⟩ := integral_moving_eq (μ := μ₂) hF hw hg hgap h₂
  obtain ⟨Im, Em⟩ := integral_abs_err_eq_snd (μ := μ₂) hF h₂
  rw [E1, E2, Em]
  refine integral_dev_bound hlohi (inv_pos.mpr (pow_pos hg 2)) hU I1 I2 Im
    (fun u => measureReal_nonneg) ?_
  intro u hu
  have hgu : ∀ t, g ≤ |w t - u| := fun t => hgap t u ⟨hu.1.le, hu.2⟩
  have m1 : Measurable fun v : ℝ => if v < u then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have m2 : Measurable fun v : ℝ => if F v < u then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_lt hF.measurable measurable_const) measurable_const
      measurable_const
  have m3 : Measurable ((upCross F u).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator (upCross_ordConnected hF u).measurableSet
  have m4 : Measurable ((downCross F u).indicator fun _ : ℝ => (1 : ℝ)) :=
    measurable_const.indicator (downCross_ordConnected hF u).measurableSet
  have hdec : ∀ (μ : Measure (ℝ × ℝ)), IsFiniteMeasure μ →
      (∫ p, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) ∂μ) -
        ∫ p, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) ∂μ =
      (∫ p, ker (w p.1) g u * (upCross F u).indicator (fun _ => (1 : ℝ)) p.2 ∂μ) -
        ∫ p, ker (w p.1) g u * (downCross F u).indicator (fun _ => (1 : ℝ)) p.2 ∂μ := by
    intro μ _
    have a1 := integrable_ker_mul (μ := μ) hw g u m1 (fun v => abs_ite_le_one _)
    have a2 := integrable_ker_mul (μ := μ) hw g u m2 (fun v => abs_ite_le_one _)
    have a3 := integrable_ker_mul (μ := μ) hw g u m3 (abs_indicator_one_le _)
    have a4 := integrable_ker_mul (μ := μ) hw g u m4 (abs_indicator_one_le _)
    rw [← integral_sub a1 a2, ← integral_sub a3 a4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) -
        ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) =
      ker (w p.1) g u * (upCross F u).indicator (fun _ => (1 : ℝ)) p.2 -
        ker (w p.1) g u * (downCross F u).indicator (fun _ => (1 : ℝ)) p.2
    rw [← mul_sub, ← mul_sub, ite_sub_ite_eq]
  have hup := weighted_cross_dev (μ₁ := μ₁) (μ₂ := μ₂) hw hg hU hgu hrect
    (upCross_ordConnected hF u) (upCross_subset_cross F u)
  have hdown := weighted_cross_dev (μ₁ := μ₁) (μ₂ := μ₂) hw hg hU hgu hrect
    (downCross_ordConnected hF u) (downCross_subset_cross F u)
  show |((∫ p, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) ∂μ₁) -
        ∫ p, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) ∂μ₁) -
      ((∫ p, ker (w p.1) g u * (if p.2 < u then (1 : ℝ) else 0) ∂μ₂) -
        ∫ p, ker (w p.1) g u * (if F p.2 < u then (1 : ℝ) else 0) ∂μ₂)| ≤ _
  rw [hdec μ₁ inferInstance, hdec μ₂ inferInstance]
  rcases cross_exclusive hF u with h | h
  · have z : ∀ μ : Measure (ℝ × ℝ),
        ∫ p, ker (w p.1) g u * (upCross F u).indicator (fun _ => (1 : ℝ)) p.2 ∂μ = 0 := by
      intro μ
      rw [h]
      simp
    have key : ∀ a b : ℝ, |(0 - a) - (0 - b)| = |a - b| := fun a b => by
      rw [show (0 - a) - (0 - b) = -(a - b) by ring, abs_neg]
    rw [z μ₁, z μ₂, key]
    exact hdown
  · have z : ∀ μ : Measure (ℝ × ℝ),
        ∫ p, ker (w p.1) g u * (downCross F u).indicator (fun _ => (1 : ℝ)) p.2 ∂μ = 0 := by
      intro μ
      rw [h]
      simp
    rw [z μ₁, z μ₂, sub_zero, sub_zero]
    exact hup

/-- Mass of a finite sum of Dirac measures on pairs. -/
theorem real_sum_dirac_prod {ι : Type*} (s : Finset ι) (q : ι → ℝ × ℝ) (A : Set (ℝ × ℝ)) :
    (∑ i ∈ s, Measure.dirac (q i)).real A =
      ∑ i ∈ s, A.indicator (fun _ => (1 : ℝ)) (q i) := by
  classical
  have hne : ∀ i ∈ s, (Measure.dirac (q i)) A ≠ ⊤ := fun i _ => measure_ne_top _ _
  rw [Measure.real, Measure.finset_sum_apply, ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply]
  by_cases h : q i ∈ A <;> simp [Set.indicator_apply, h]

/-- **Level-set inequality with a moving monotone level, sample form.**  The pairs
`q i = (cut, partner)` of a finite sample replace the first measure; the deviation
hypothesis is the rectangle event for counts. -/
theorem levelset_inequality_moving_sample {ι : Type*} (s : Finset ι) (q : ι → ℝ × ℝ)
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {F w : ℝ → ℝ} (hF : Monotone F)
    (hw : Monotone w) {g lo hi U : ℝ} (hg : 0 < g) (hlohi : lo ≤ hi) (hU : 0 ≤ U)
    (hgap : ∀ t, ∀ u ∈ Icc lo hi, g ≤ |w t - u|)
    (h₁ : ∀ i ∈ s, (q i).2 ∈ Icc lo hi ∧ F (q i).2 ∈ Icc lo hi)
    (h₂ : ∀ᵐ p ∂μ, p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi)
    (hrect : ∀ S A : Set ℝ, S.OrdConnected → A.OrdConnected →
      |(∑ i ∈ s, (S ×ˢ A).indicator (fun _ => (1 : ℝ)) (q i)) - μ.real (S ×ˢ A)| ≤
        2 * Real.sqrt (U * μ.real (S ×ˢ A)) + 5 * U) :
    |(∑ i ∈ s, ((w (q i).1 - F (q i).2)⁻¹ - (w (q i).1 - (q i).2)⁻¹)) -
        ∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂μ| ≤
      (g ^ 2)⁻¹ * (2 * Real.sqrt (U * (hi - lo) * ∫ p, |F p.2 - p.2| ∂μ) +
        5 * U * (hi - lo)) := by
  classical
  have hint : ∀ i ∈ s,
      Integrable (fun p : ℝ × ℝ => (w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹)
        (Measure.dirac (q i)) :=
    fun i _ => integrable_dirac
  have hsum : ∫ p, ((w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) ∂(∑ i ∈ s, Measure.dirac (q i)) =
      ∑ i ∈ s, ((w (q i).1 - F (q i).2)⁻¹ - (w (q i).1 - (q i).2)⁻¹) := by
    rw [integral_finset_sum_measure hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_dirac (fun p : ℝ × ℝ => (w p.1 - F p.2)⁻¹ - (w p.1 - p.2)⁻¹) (q i)
  have hae : ∀ᵐ p ∂(∑ i ∈ s, Measure.dirac (q i)),
      p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi := by
    rw [ae_iff, Measure.finset_sum_apply]
    refine Finset.sum_eq_zero fun i hi' => ?_
    have hmem : q i ∉ {p : ℝ × ℝ | ¬(p.2 ∈ Icc lo hi ∧ F p.2 ∈ Icc lo hi)} :=
      fun h => h (h₁ i hi')
    rw [Measure.dirac_apply, Set.indicator_apply, if_neg hmem]
  have hrect' : ∀ S A : Set ℝ, S.OrdConnected → A.OrdConnected →
      |(∑ i ∈ s, Measure.dirac (q i)).real (S ×ˢ A) - μ.real (S ×ˢ A)| ≤
        2 * Real.sqrt (U * μ.real (S ×ˢ A)) + 5 * U := by
    intro S A hS hA
    rw [real_sum_dirac_prod]
    exact hrect S A hS hA
  rw [← hsum]
  exact levelset_inequality_moving hF hw hg hlohi hU hgap hae h₂ hrect'

#print axioms upCross_ordConnected
#print axioms downCross_ordConnected
#print axioms cross_exclusive
#print axioms integral_jump_eq
#print axioms integral_abs_err_eq
#print axioms kernel_levelset_inequality
#print axioms levelset_bound
#print axioms levelset_inequality
#print axioms levelset_inequality_sample
#print axioms weighted_dev
#print axioms ordConnected_ker_superlevel
#print axioms levelset_inequality_moving
#print axioms levelset_inequality_moving_sample

end

end GW.FG_GWC4
