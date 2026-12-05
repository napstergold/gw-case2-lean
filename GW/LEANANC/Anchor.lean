import GW.Information

open Set MeasureTheory Filter
open scoped Topology NNReal Interval

namespace GW.LEANANC

abbrev unitInterval := Icc (0 : ℝ) 1
noncomputable abbrev rowMeasure : Measure ℝ := volume.restrict unitInterval

theorem ae_mem_interval : ∀ᵐ v ∂rowMeasure, v ∈ unitInterval :=
  ae_restrict_mem measurableSet_Icc

theorem ae_off_diagonal (x : ℝ) : ∀ᵐ v ∂rowMeasure, v ≠ x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have h : ∀ᵐ v : ℝ ∂volume, v ≠ x := by
    rw [ae_iff]
    simp
  exact h.mono fun _ hv _ => hv

/-- Dominated differentiation on the closed interval, using within-set slopes.
A uniform Lipschitz bound includes difference quotients crossing the diagonal. -/
theorem hasDerivWithinAt_row_integral
    {K : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {x : ℝ} {L : ℝ≥0}
    (hx : x ∈ unitInterval)
    (hi : ∀ y ∈ unitInterval, Integrable (K y) rowMeasure)
    (hl : ∀ᵐ v ∂rowMeasure, LipschitzOnWith L (fun y => K y v) unitInterval)
    (hd : ∀ᵐ v ∂rowMeasure, HasDerivWithinAt (fun y => K y v) (D v) unitInterval x) :
    HasDerivWithinAt (fun y => ∫ v, K y v ∂rowMeasure)
      (∫ v, D v ∂rowMeasure) unitInterval x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hy : ∀ᶠ y in 𝓝[unitInterval \ {x}] x, y ∈ unitInterval \ {x} := self_mem_nhdsWithin
  have hlimit := tendsto_integral_filter_of_dominated_convergence
    (μ := rowMeasure) (l := 𝓝[unitInterval \ {x}] x)
    (F := fun y v => slope (fun z => K z v) x y)
    (f := D) (fun _ => (L : ℝ))
    (hy.mono fun y hy => by
      simp only [slope_def_field]
      exact (((hi y hy.1).sub (hi x hx)).div_const _).aestronglyMeasurable)
    (hy.mono fun y hy => by
      filter_upwards [hl] with v hv
      have hb := hv.dist_le_mul y hy.1 x hx
      rw [Real.dist_eq, Real.dist_eq] at hb
      rw [slope_def_field, Real.norm_eq_abs, abs_div]
      have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (by simpa using hy.2))
      exact (div_le_iff₀ hpos).mpr hb)
    (integrable_const _) (hd.mono fun v hv => hasDerivWithinAt_iff_tendsto_slope.mp hv)
  refine hlimit.congr' (hy.mono fun y hy => ?_)
  simp only [slope_def_field, integral_div, integral_sub (hi y hy.1) (hi x hx)]

/-- Dominated continuity of a parameter integral. Each diagonal point can
be excluded separately, so the derivative need only be continuous off it. -/
theorem continuousOn_row_integral
    {D : ℝ → ℝ → ℝ} {M : ℝ}
    (hm : ∀ y ∈ unitInterval, AEStronglyMeasurable (D y) rowMeasure)
    (hb : ∀ y ∈ unitInterval, ∀ᵐ v ∂rowMeasure, ‖D y v‖ ≤ M)
    (hc : ∀ x ∈ unitInterval, ∀ᵐ v ∂rowMeasure,
      ContinuousWithinAt (fun y => D y v) unitInterval x) :
    ContinuousOn (fun y => ∫ v, D y v ∂rowMeasure) unitInterval := by
  intro x hx
  have he : ∀ᶠ y in 𝓝[unitInterval] x, y ∈ unitInterval := self_mem_nhdsWithin
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (he.mono hm) (he.mono hb)
    (integrable_const _) (hc x hx)

noncomputable def mass (K : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v, K x v ∂rowMeasure

noncomputable def applyKernel (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v, K x v * f v ∂rowMeasure

@[simp] private theorem applyKernel_one (K : ℝ → ℝ → ℝ) :
    applyKernel K (fun _ => 1) = mass K := by
  funext x
  simp [applyKernel, mass]

noncomputable def denominator (K : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (ridge x : ℝ) : ℝ :=
  β x + ridge + mass K x

private theorem mass_nonneg {K : ℝ → ℝ → ℝ} {x : ℝ}
    (hK : ∀ v ∈ unitInterval, 0 ≤ K x v) : 0 ≤ mass K x :=
  integral_nonneg_of_ae (ae_mem_interval.mono hK)

private theorem mass_le {K : ℝ → ℝ → ℝ} {x M : ℝ}
    (hi : Integrable (K x) rowMeasure) (hK : ∀ v ∈ unitInterval, K x v ≤ M) :
    mass K x ≤ M := by
  have hc : (∫ _ : ℝ, M ∂rowMeasure) = M := by
    simp [rowMeasure, unitInterval, Real.volume_Icc]
  rw [← hc]
  exact integral_mono_ae hi (integrable_const _) (ae_mem_interval.mono hK)

private theorem abs_applyKernel_le {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {x M : ℝ}
    (hi : Integrable (K x) rowMeasure)
    (hK : ∀ v ∈ unitInterval, 0 ≤ K x v) (hf : ∀ v ∈ unitInterval, |f v| ≤ M) :
    |applyKernel K f x| ≤ mass K x * M := by
  rw [applyKernel, mass, ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.mul_const M)
  filter_upwards [ae_mem_interval] with v hv
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK v hv)] using
    mul_le_mul_of_nonneg_left (hf v hv) (hK v hv)

/-- Continuity of the integral against a continuous input, from separate
continuity of a bounded kernel on the closed square. -/
theorem continuousOn_applyKernel {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hKx : ∀ v ∈ unitInterval, ContinuousOn (fun x => K x v) unitInterval)
    (hKv : ∀ x ∈ unitInterval, ContinuousOn (K x) unitInterval)
    (hK : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, |K x v| ≤ M)
    (hf : ContinuousOn f unitInterval) :
    ContinuousOn (applyKernel K f) unitInterval := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hf.abs
  refine continuousOn_row_integral (M := M * |f p|) ?_ ?_ ?_
  · exact fun x hx => ((hKv x hx).mul hf).integrableOn_Icc.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_mem_interval] with v hv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hK x hx v hv) (hmax hv) (abs_nonneg _) ((abs_nonneg _).trans (hK x hx v hv))
  · intro x hx
    exact ae_mem_interval.mono fun v hv => ((hKx v hv).continuousWithinAt hx).mul_const _

noncomputable def extend (f : C(↑unitInterval, ℝ)) (x : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one x)

private theorem extend_coe (f : C(↑unitInterval, ℝ)) (x : ↑unitInterval) :
    extend f x = f x := by
  rw [extend, projIcc_of_mem zero_le_one x.property]

/-- The paper's division by the diagonal gives a strict contraction, with
constant M/(M+ridge) whenever the nonnegative kernel is bounded by M. -/
theorem resolvent_contraction
    {K : ℝ → ℝ → ℝ} {β g : ℝ → ℝ} {ridge : ℝ} {M : ℝ≥0}
    (hridge : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hcβ : ContinuousOn β unitInterval) (hcg : ContinuousOn g unitInterval)
    (hKx : ∀ v ∈ unitInterval, ContinuousOn (fun x => K x v) unitInterval)
    (hKv : ∀ x ∈ unitInterval, ContinuousOn (K x) unitInterval)
    (hK : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, K x v ∈ Icc (0 : ℝ) M) :
    ∃ (T : C(↑unitInterval, ℝ) → C(↑unitInterval, ℝ)) (c : ℝ≥0),
      (c : ℝ) = M / (M + ridge) ∧ ContractingWith c T ∧
      ∀ f x, T f x = (g x + applyKernel K (extend f) x) / denominator K β ridge x := by
  have hi : ∀ x ∈ unitInterval, Integrable (K x) rowMeasure :=
    fun x hx => (hKv x hx).integrableOn_Icc
  have hpos : ∀ x ∈ unitInterval, 0 < denominator K β ridge x := by
    intro x hx
    have hk := mass_nonneg (fun v hv => (hK x hx v hv).1)
    unfold denominator
    linarith [hβ x hx]
  have habs : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, |K x v| ≤ (M : ℝ) :=
    fun x hx v hv => by rw [abs_of_nonneg (hK x hx v hv).1]; exact (hK x hx v hv).2
  have hmass : ContinuousOn (mass K) unitInterval := by
    simpa only [applyKernel_one] using
      continuousOn_applyKernel hKx hKv habs (continuousOn_const (c := (1 : ℝ)))
  let T : C(↑unitInterval, ℝ) → C(↑unitInterval, ℝ) := fun f =>
    ⟨fun x => (g x + applyKernel K (extend f) x) / denominator K β ridge x,
      continuousOn_iff_continuous_restrict.mp
        ((hcg.add (continuousOn_applyKernel hKx hKv habs
          (f.continuous.comp continuous_projIcc).continuousOn)).div
          ((hcβ.add continuousOn_const).add hmass) (fun x hx => (hpos x hx).ne'))⟩
  let c : ℝ≥0 := ⟨M / (M + ridge), div_nonneg M.coe_nonneg (by positivity)⟩
  refine ⟨T, c, rfl, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · have hc : (c : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact_mod_cast hc
  apply LipschitzWith.of_dist_le_mul
  intro f₁ f₂
  apply (ContinuousMap.dist_le (mul_nonneg c.coe_nonneg dist_nonneg)).mpr
  intro x
  have hden := hpos x x.property
  have hm := mass_le (hi x x.property) (fun v hv => (hK x x.property v hv).2)
  have hn := mass_nonneg (fun v hv => (hK x x.property v hv).1)
  have hs : mass K x / denominator K β ridge x ≤ (c : ℝ) := by
    change mass K x / denominator K β ridge x ≤ (M : ℝ) / (M + ridge)
    apply (div_le_div_iff₀ hden (by positivity)).mpr
    unfold denominator
    nlinarith [mul_nonneg M.coe_nonneg (hβ x x.property),
      mul_nonneg hridge.le (sub_nonneg.mpr hm)]
  have hdiff : applyKernel K (extend f₁) x - applyKernel K (extend f₂) x =
      applyKernel K (fun v => extend f₁ v - extend f₂ v) x := by
    unfold applyKernel
    simp only [mul_sub]
    symm
    exact integral_sub
      (((hKv x x.property).mul (f₁.continuous.comp continuous_projIcc).continuousOn).integrableOn_Icc)
      (((hKv x x.property).mul (f₂.continuous.comp continuous_projIcc).continuousOn).integrableOn_Icc)
  have ha := abs_applyKernel_le (f := fun v => extend f₁ v - extend f₂ v)
    (hi x x.property) (fun v hv => (hK x x.property v hv).1)
    (fun v hv => by
      rw [← Real.dist_eq, extend_coe f₁ ⟨v, hv⟩, extend_coe f₂ ⟨v, hv⟩]
      exact ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂) (⟨v, hv⟩ : ↑unitInterval))
  change |(g x + applyKernel K (extend f₁) x) / denominator K β ridge x -
      (g x + applyKernel K (extend f₂) x) / denominator K β ridge x| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, hdiff, abs_div, abs_of_pos hden]
  calc
    _ ≤ (mass K x * dist f₁ f₂) / denominator K β ridge x :=
      div_le_div_of_nonneg_right ha hden.le
    _ = (mass K x / denominator K β ridge x) * dist f₁ f₂ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs dist_nonneg

/-- Supremum maximum principle for the resolvent equation. The numerator's
forcing can be bounded by the multiplication term alone, including zero rows. -/
theorem resolvent_maximum
    {K : ℝ → ℝ → ℝ} {f β g : ℝ → ℝ} {ridge C : ℝ}
    (hridge : 0 < ridge) (hC : 0 ≤ C) (hf : ContinuousOn f unitInterval)
    (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hi : ∀ x ∈ unitInterval, Integrable (K x) rowMeasure)
    (hK : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, 0 ≤ K x v)
    (hg : ∀ x ∈ unitInterval, |g x| ≤ C * β x)
    (heq : ∀ x ∈ unitInterval,
      denominator K β ridge x * f x = g x + applyKernel K f x) :
    ∀ x ∈ unitInterval, |f x| ≤ C := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hf.abs
  have hn := mass_nonneg (hK p hp)
  have hpos : 0 ≤ denominator K β ridge p := by
    unfold denominator
    linarith [hβ p hp]
  have hb := abs_applyKernel_le (hi p hp) (hK p hp) (fun v hv => hmax hv)
  have hineq : denominator K β ridge p * |f p| ≤ C * β p + mass K p * |f p| := by
    rw [← abs_of_nonneg hpos, ← abs_mul, heq p hp]
    exact (abs_add_le _ _).trans (add_le_add (hg p hp) hb)
  have hpC : |f p| ≤ C := by
    by_contra! hnC
    have hlt := mul_pos hridge (hC.trans_lt hnC)
    have hnon := mul_nonneg (hβ p hp) (sub_nonneg.mpr hnC.le)
    unfold denominator at hineq
    nlinarith only [hineq, hlt, hnon]
  exact fun x hx => (hmax hx).trans hpC

/-- A continuous solution exists by Banach's theorem. It is unique as a
continuous function on the interval subtype. -/
theorem existsUnique_resolvent
    {K : ℝ → ℝ → ℝ} {β g : ℝ → ℝ} {ridge : ℝ} {M : ℝ≥0}
    (hridge : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hcβ : ContinuousOn β unitInterval) (hcg : ContinuousOn g unitInterval)
    (hKx : ∀ v ∈ unitInterval, ContinuousOn (fun x => K x v) unitInterval)
    (hKv : ∀ x ∈ unitInterval, ContinuousOn (K x) unitInterval)
    (hK : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, K x v ∈ Icc (0 : ℝ) M) :
    ∃! f : C(↑unitInterval, ℝ), ∀ x : ↑unitInterval,
      denominator K β ridge x * f x = g x + applyKernel K (extend f) x := by
  obtain ⟨T, c, _, hc, hT⟩ := resolvent_contraction hridge hβ hcβ hcg hKx hKv hK
  have heq (f : C(↑unitInterval, ℝ)) :
      Function.IsFixedPt T f ↔ ∀ x : ↑unitInterval,
        denominator K β ridge x * f x = g x + applyKernel K (extend f) x := by
    constructor
    · intro h x
      have hx := congrArg (fun F : C(↑unitInterval, ℝ) => F x) h.eq
      change T f x = f x at hx
      rw [hT] at hx
      have hd : 0 < denominator K β ridge x := by
        unfold denominator
        linarith [hβ x x.property, mass_nonneg (fun v hv => (hK x x.property v hv).1)]
      simpa only [mul_comm (f x)] using ((div_eq_iff hd.ne').mp hx).symm
    · intro h
      ext x
      rw [hT]
      have hd : 0 < denominator K β ridge x := by
        unfold denominator
        linarith [hβ x x.property, mass_nonneg (fun v hv => (hK x x.property v hv).1)]
      exact (div_eq_iff hd.ne').mpr (by rw [mul_comm, h x])
  exact ⟨hc.fixedPoint T, (heq _).mp hc.fixedPoint_isFixedPt,
    fun f hf => hc.fixedPoint_unique ((heq f).mpr hf)⟩

/-- Regularity of the divided fixed-point equation. The derivative of a
row integral is taken inside [0,1], including at 0 and 1. -/
theorem resolvent_C1
    {K D : ℝ → ℝ → ℝ} {β β' g g' f : ℝ → ℝ} {ridge M : ℝ} {L : ℝ≥0}
    (hridge : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hf : ContinuousOn f unitInterval)
    (hβ' : ∀ x ∈ unitInterval, HasDerivWithinAt β (β' x) unitInterval x)
    (hg' : ∀ x ∈ unitInterval, HasDerivWithinAt g (g' x) unitInterval x)
    (hcβ' : ContinuousOn β' unitInterval) (hcg' : ContinuousOn g' unitInterval)
    (hKv : ∀ x ∈ unitInterval, ContinuousOn (K x) unitInterval)
    (hK : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, 0 ≤ K x v)
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun x => K x v) unitInterval)
    (hd : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      HasDerivWithinAt (fun y => K y v) (D x v) unitInterval x)
    (hdm : ∀ x ∈ unitInterval, AEStronglyMeasurable (D x) rowMeasure)
    (hdb : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x → |D x v| ≤ M)
    (hdc : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      ContinuousWithinAt (fun y => D y v) unitInterval x)
    (heq : ∀ x ∈ unitInterval,
      denominator K β ridge x * f x = g x + applyKernel K f x) :
    ∃ b : ℝ → ℝ, ContinuousOn b unitInterval ∧
      ∀ x ∈ unitInterval, HasDerivWithinAt f (b x) unitInterval x := by
  have hrow (u : ℝ → ℝ) (hu : ContinuousOn u unitInterval) :
      ContinuousOn (applyKernel D u) unitInterval ∧
        ∀ x ∈ unitInterval, HasDerivWithinAt (applyKernel K u) (applyKernel D u x)
          unitInterval x := by
    obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hu.abs
    constructor
    · refine continuousOn_row_integral (M := M * |u p|) ?_ ?_ ?_
      · exact fun x hx => (hdm x hx).mul hu.integrableOn_Icc.aestronglyMeasurable
      · intro x hx
        filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdb x hx v hv hne) (hmax hv) (abs_nonneg _)
          ((abs_nonneg _).trans (hdb x hx v hv hne))
      · intro x hx
        filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
        exact (hdc x hx v hv hne).mul_const _
    · intro x hx
      apply hasDerivWithinAt_row_integral (L := L * Real.nnabs (u p)) hx
      · exact fun y hy => ((hKv y hy).mul hu).integrableOn_Icc
      · filter_upwards [ae_mem_interval] with v hv
        apply LipschitzOnWith.of_dist_le_mul
        intro y hy z hz
        rw [Real.dist_eq, ← sub_mul, abs_mul, NNReal.coe_mul, Real.coe_nnabs]
        have hb := (hl v hv).dist_le_mul y hy z hz
        rw [Real.dist_eq, Real.dist_eq] at hb
        calc
          _ ≤ (↑L * |y - z|) * |u p| :=
            mul_le_mul hb (hmax hv) (abs_nonneg _) (by positivity)
          _ = _ := by rw [Real.dist_eq]; ring
      · filter_upwards [ae_mem_interval, ae_off_diagonal x] with v hv hne
        exact (hd x hx v hv hne).mul_const _
  have ⟨hTc', hTd⟩ := hrow f hf
  have ⟨hIc', hId⟩ := hrow (fun _ => 1) continuousOn_const
  simp only [applyKernel_one] at hIc' hId
  have hden x (hx : x ∈ unitInterval) : 0 < denominator K β ridge x := by
    unfold denominator
    linarith [hβ x hx, mass_nonneg (hK x hx)]
  have hden' x (hx : x ∈ unitInterval) :
      HasDerivWithinAt (denominator K β ridge) (β' x + mass D x) unitInterval x :=
    ((hβ' x hx).add_const ridge).add (hId x hx)
  have hnum' x (hx : x ∈ unitInterval) :
      HasDerivWithinAt (fun y => g y + applyKernel K f y)
        (g' x + applyKernel D f x) unitInterval x := (hg' x hx).add (hTd x hx)
  have hcden : ContinuousOn (denominator K β ridge) unitInterval :=
    fun x hx => (hden' x hx).continuousWithinAt
  have hcnum : ContinuousOn (fun y => g y + applyKernel K f y) unitInterval :=
    fun x hx => (hnum' x hx).continuousWithinAt
  refine ⟨fun x => ((g' x + applyKernel D f x) * denominator K β ridge x -
    (g x + applyKernel K f x) * (β' x + mass D x)) / denominator K β ridge x ^ 2, ?_, ?_⟩
  · exact (((hcg'.add hTc').mul hcden).sub (hcnum.mul (hcβ'.add hIc'))).div
      (hcden.pow 2) (fun x hx => pow_ne_zero _ (hden x hx).ne')
  · intro x hx
    exact ((hnum' x hx).div (hden' x hx) (hden x hx).ne').congr_of_mem
      (fun y hy => (eq_div_iff (hden y hy).ne').mpr (by rw [mul_comm, heq y hy])) hx

/-- The manuscript's kernel, with w(x,v) = J(x,v) q(v). -/
noncomputable def ridgeKernel (ε : ℝ) (w : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  w x v / (|x - v| + ε)

noncomputable def ridgeKernelSlope (ε : ℝ) (w dw : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ :=
  (dw x v * (|x - v| + ε) - w x v * (SignType.sign (x - v) : ℝ)) /
    (|x - v| + ε) ^ 2

private theorem denominator_dist_pos {ε : ℝ} (hε : 0 < ε) (x v : ℝ) :
    0 < |x - v| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε

theorem hasDerivAt_distance {x v : ℝ} (hne : x ≠ v) :
    HasDerivAt (fun y : ℝ => |y - v|) (SignType.sign (x - v) : ℝ) x := by
  simpa only [Function.comp_def, mul_one] using
    (hasDerivAt_abs (sub_ne_zero.mpr hne)).comp x ((hasDerivAt_id x).sub_const v)

theorem hasDerivWithinAt_ridgeKernel
    {w dw : ℝ → ℝ → ℝ} {ε x v : ℝ} (hε : 0 < ε) (hne : x ≠ v)
    (hd : HasDerivWithinAt (fun y => w y v) (dw x v) unitInterval x) :
    HasDerivWithinAt (fun y => ridgeKernel ε w y v)
      (ridgeKernelSlope ε w dw x v) unitInterval x :=
  hd.div ((hasDerivAt_distance hne).add_const ε).hasDerivWithinAt
    (denominator_dist_pos hε x v).ne'

/-- Documents a single bound on difference quotients even across x=v. -/
theorem lipschitzOnWith_ridgeKernel
    {w : ℝ → ℝ → ℝ} {ε v : ℝ} {A L : ℝ≥0} (hε : 0 < ε)
    (hw : ∀ x ∈ unitInterval, |w x v| ≤ (A : ℝ))
    (hl : LipschitzOnWith L (fun x => w x v) unitInterval) :
    LipschitzOnWith (Real.nnabs ((L : ℝ) / ε + A / ε ^ 2))
      (fun x => ridgeKernel ε w x v) unitInterval := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  set a := |x - v| + ε
  set b := |y - v| + ε
  have ha : ε ≤ a := by dsimp [a]; linarith [abs_nonneg (x - v)]
  have hb : ε ≤ b := by dsimp [b]; linarith [abs_nonneg (y - v)]
  have hpa := hε.trans_le ha
  have hpb := hε.trans_le hb
  have huv : |b - a| ≤ |x - y| := by
    have h := abs_abs_sub_abs_le_abs_sub (y - v) (x - v)
    simpa only [b, a, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right, abs_sub_comm y x] using h
  have hwxy := hl.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq] at hwxy
  have heq : w x v / a - w y v / b =
      (w x v - w y v) / a + w y v * (b - a) / (a * b) := by
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq]
  change |w x v / a - w y v / b| ≤ _
  rw [heq, Real.coe_nnabs, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) / ε + A / ε ^ 2)]
  apply (abs_add_le _ _).trans
  simp only [abs_div, abs_of_pos hpa, abs_of_pos (mul_pos hpa hpb), abs_mul]
  have h₁ : |w x v - w y v| / a ≤ ((L : ℝ) / ε) * |x - y| := by
    calc
      _ ≤ ((L : ℝ) * |x - y|) / a := div_le_div_of_nonneg_right hwxy hpa.le
      _ ≤ ((L : ℝ) * |x - y|) / ε := div_le_div_of_nonneg_left (by positivity) hε ha
      _ = _ := by ring
  have hab : ε ^ 2 ≤ a * b := by
    simpa [pow_two] using mul_le_mul ha hb hε.le hpa.le
  have h₂ : |w y v| * |b - a| / (a * b) ≤ ((A : ℝ) / ε ^ 2) * |x - y| := by
    calc
      _ ≤ ((A : ℝ) * |x - y|) / (a * b) :=
        div_le_div_of_nonneg_right (mul_le_mul (hw y hy) huv (abs_nonneg _) A.coe_nonneg)
          (mul_nonneg hpa.le hpb.le)
      _ ≤ ((A : ℝ) * |x - y|) / ε ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hab
      _ = _ := by ring
  linarith only [h₁, h₂]

theorem abs_sign_le_one (r : ℝ) : |(SignType.sign r : ℝ)| ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

theorem measurable_distance_sign (x : ℝ) :
    Measurable (fun v : ℝ => (SignType.sign (x - v) : ℝ)) := by
  simp only [sign_apply, apply_ite (fun a : SignType => (a : ℝ))]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    measurable_const (Measurable.ite
      (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
      measurable_const measurable_const)

theorem continuousAt_distance_sign {x v : ℝ} (hne : x ≠ v) :
    ContinuousAt (fun y : ℝ => (SignType.sign (y - v) : ℝ)) x := by
  have hd : ContinuousAt (fun y : ℝ => y - v) x := (continuous_id.sub continuous_const).continuousAt
  have hs : ContinuousAt (fun y : ℝ => SignType.sign (y - v)) x :=
    ContinuousAt.comp (f := fun y : ℝ => y - v) (x := x)
      (continuousAt_sign_of_ne_zero (sub_ne_zero.mpr hne)) hd
  exact (continuous_of_discreteTopology (f := fun a : SignType => (a : ℝ))).continuousAt.comp hs

/-- The quotient form in the paper has a continuous within-interval derivative
under the stated row regularity of w and its off-diagonal derivative. -/
theorem ridge_resolvent_C1
    {w dw : ℝ → ℝ → ℝ} {β β' g g' f : ℝ → ℝ} {ε ridge : ℝ} {A L B : ℝ≥0}
    (hε : 0 < ε) (hridge : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hf : ContinuousOn f unitInterval)
    (hβ' : ∀ x ∈ unitInterval, HasDerivWithinAt β (β' x) unitInterval x)
    (hg' : ∀ x ∈ unitInterval, HasDerivWithinAt g (g' x) unitInterval x)
    (hcβ' : ContinuousOn β' unitInterval) (hcg' : ContinuousOn g' unitInterval)
    (hwv : ∀ x ∈ unitInterval, ContinuousOn (w x) unitInterval)
    (hw : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, w x v ∈ Icc (0 : ℝ) A)
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun x => w x v) unitInterval)
    (hd : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      HasDerivWithinAt (fun y => w y v) (dw x v) unitInterval x)
    (hdm : ∀ x ∈ unitInterval, AEStronglyMeasurable (dw x) rowMeasure)
    (hdb : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x → |dw x v| ≤ (B : ℝ))
    (hdc : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      ContinuousWithinAt (fun y => dw y v) unitInterval x)
    (heq : ∀ x ∈ unitInterval, denominator (ridgeKernel ε w) β ridge x * f x =
      g x + applyKernel (ridgeKernel ε w) f x) :
    ∃ b : ℝ → ℝ, ContinuousOn b unitInterval ∧
      ∀ x ∈ unitInterval, HasDerivWithinAt f (b x) unitInterval x := by
  have hvcont x : Continuous (fun v : ℝ => |x - v| + ε) :=
    ((continuous_const.sub continuous_id).abs).add continuous_const
  refine resolvent_C1 (D := ridgeKernelSlope ε w dw) (M := (B : ℝ) / ε + A / ε ^ 2)
    (L := Real.nnabs ((L : ℝ) / ε + A / ε ^ 2))
    hridge hβ hf hβ' hg' hcβ' hcg' ?_ ?_ ?_ ?_ ?_ ?_ ?_ heq
  · exact fun x hx => (hwv x hx).div (hvcont x).continuousOn
      (fun v _ => (denominator_dist_pos hε x v).ne')
  · exact fun x hx v hv => div_nonneg (hw x hx v hv).1 (denominator_dist_pos hε x v).le
  · exact fun v hv => lipschitzOnWith_ridgeKernel hε
      (fun x hx => by rw [abs_of_nonneg (hw x hx v hv).1]; exact (hw x hx v hv).2) (hl v hv)
  · exact fun x hx v hv hne => hasDerivWithinAt_ridgeKernel hε hne.symm (hd x hx v hv hne)
  · intro x hx
    have hu : AEMeasurable (fun v => dw x v * (|x - v| + ε) -
        w x v * (SignType.sign (x - v) : ℝ)) rowMeasure :=
      ((hdm x hx).aemeasurable.mul (hvcont x).measurable.aemeasurable).sub
        ((hwv x hx).integrableOn_Icc.aemeasurable.mul
          (measurable_distance_sign x).aemeasurable)
    exact (hu.div ((hvcont x).pow 2).measurable.aemeasurable).aestronglyMeasurable
  · intro x hx v hv hne
    set d := |x - v| + ε
    have hp : 0 < d := denominator_dist_pos hε x v
    have hle : ε ≤ d := by dsimp [d]; linarith [abs_nonneg (x - v)]
    calc
      |ridgeKernelSlope ε w dw x v|
          = |dw x v / d - w x v * (SignType.sign (x - v) : ℝ) / d ^ 2| := by
              unfold ridgeKernelSlope
              change |(dw x v * d - w x v * (SignType.sign (x - v) : ℝ)) / d ^ 2| = _
              congr 1
              field_simp [hp.ne']
              ring
      _ ≤ |dw x v / d| + |w x v * (SignType.sign (x - v) : ℝ) / d ^ 2| := by
            simpa only [← sub_eq_add_neg, abs_neg] using
              abs_add_le (dw x v / d) (-(w x v * (SignType.sign (x - v) : ℝ) / d ^ 2))
      _ ≤ _ := by
        simp only [abs_div, abs_of_pos hp, abs_of_pos (pow_pos hp 2), abs_mul,
          abs_of_nonneg (hw x hx v hv).1]
        apply add_le_add
        · exact (div_le_div_of_nonneg_right (hdb x hx v hv hne) hp.le).trans
            (div_le_div_of_nonneg_left B.coe_nonneg hε hle)
        · have hnum : w x v * |(SignType.sign (x - v) : ℝ)| ≤ (A : ℝ) := by
            simpa only [mul_one] using
              mul_le_mul (hw x hx v hv).2 (abs_sign_le_one (x - v)) (abs_nonneg _) A.coe_nonneg
          exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
            (div_le_div_of_nonneg_left A.coe_nonneg (sq_pos_of_pos hε)
              (pow_le_pow_left₀ hε.le hle _))
  · intro x hx v hv hne
    have hdist : Continuous (fun y : ℝ => |y - v| + ε) :=
      ((continuous_id.sub continuous_const).abs).add continuous_const
    have hs := continuousAt_distance_sign hne.symm
    exact (((hdc x hx v hv hne).mul hdist.continuousWithinAt).sub
      (((hl v hv).continuousOn x hx).mul hs.continuousWithinAt)).div
        (hdist.pow 2).continuousWithinAt (pow_ne_zero _ (denominator_dist_pos hε x v).ne')

/-- The normalized equation is the paper's ridge equation in increment form. -/
theorem ridge_equation_iff {ε ridge x : ℝ} {w : ℝ → ℝ → ℝ} {β f g : ℝ → ℝ}
    (hε : 0 < ε)
    (hw : ContinuousOn (w x) unitInterval) (hf : ContinuousOn f unitInterval) :
    denominator (ridgeKernel ε w) β ridge x * f x = g x + applyKernel (ridgeKernel ε w) f x ↔
      g x = (β x + ridge) * f x +
        ∫ v in unitInterval, w x v * ((f x - f v) / (|x - v| + ε)) := by
  have hc : ContinuousOn (ridgeKernel ε w x) unitInterval :=
    hw.div (((continuous_const.sub continuous_id).abs).add continuous_const).continuousOn
      (fun v _ => (denominator_dist_pos hε x v).ne')
  have hj : (∫ v in unitInterval, w x v * ((f x - f v) / (|x - v| + ε))) =
      mass (ridgeKernel ε w) x * f x - applyKernel (ridgeKernel ε w) f x := by
    unfold mass applyKernel
    rw [← integral_mul_const,
      ← integral_sub (hc.integrableOn_Icc.mul_const _) (hc.mul hf).integrableOn_Icc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    unfold ridgeKernel
    simp only [div_eq_mul_inv]
    ring
  rw [hj, denominator]
  constructor <;> intro h <;> linarith only [h]

/-- Banach existence and uniqueness for the specific regularized kernel.
The multiplication term is held fixed when ε varies. -/
theorem existsUnique_ridge_resolvent
    {w : ℝ → ℝ → ℝ} {β g : ℝ → ℝ} {ε ridge : ℝ} {A L : ℝ≥0}
    (hε : 0 < ε) (hridge : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hcβ : ContinuousOn β unitInterval) (hcg : ContinuousOn g unitInterval)
    (hwv : ∀ x ∈ unitInterval, ContinuousOn (w x) unitInterval)
    (hw : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, w x v ∈ Icc (0 : ℝ) A)
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun x => w x v) unitInterval) :
    ∃! f : C(↑unitInterval, ℝ), ∀ x : ↑unitInterval,
      g x = (β x + ridge) * f x +
        ∫ v in unitInterval, w x v * ((f x - extend f v) / (|x - v| + ε)) := by
  let M : ℝ≥0 := ⟨(A : ℝ) / ε, by positivity⟩
  obtain ⟨f, hf, hu⟩ := existsUnique_resolvent (M := M) (K := ridgeKernel ε w)
    hridge hβ hcβ hcg
    (fun v hv => (lipschitzOnWith_ridgeKernel hε
      (fun x hx => by rw [abs_of_nonneg (hw x hx v hv).1]; exact (hw x hx v hv).2)
      (hl v hv)).continuousOn)
    (fun x hx => (hwv x hx).div
      (((continuous_const.sub continuous_id).abs).add continuous_const).continuousOn
      (fun v _ => (denominator_dist_pos hε x v).ne'))
    (fun x hx v hv => ⟨div_nonneg (hw x hx v hv).1 (denominator_dist_pos hε x v).le,
      (div_le_div_of_nonneg_right (hw x hx v hv).2 (denominator_dist_pos hε x v).le).trans
        (div_le_div_of_nonneg_left A.coe_nonneg hε (le_add_of_nonneg_left (abs_nonneg _)))⟩)
  have hiff (u : C(↑unitInterval, ℝ)) (x : ↑unitInterval) :=
    ridge_equation_iff (ridge := ridge) (β := β) (g := g) hε (hwv x x.property)
      (f := extend u) (u.continuous.comp continuous_projIcc).continuousOn
  refine ⟨f, fun x => ?_, fun u hu' => hu u fun x => ?_⟩
  · simpa only [extend_coe] using (hiff f x).mp (by simpa only [extend_coe] using hf x)
  · simpa only [extend_coe] using (hiff u x).mpr (by simpa only [extend_coe] using hu' x)

#print axioms hasDerivWithinAt_row_integral
#print axioms continuousOn_row_integral
#print axioms continuousOn_applyKernel
#print axioms resolvent_contraction
#print axioms resolvent_maximum
#print axioms existsUnique_resolvent
#print axioms resolvent_C1
#print axioms hasDerivWithinAt_ridgeKernel
#print axioms lipschitzOnWith_ridgeKernel
#print axioms ridge_resolvent_C1
#print axioms ridge_equation_iff
#print axioms existsUnique_ridge_resolvent

/-- The Banach fixed point has a continuous derivative on the closed
interval. The derivative is taken from within the interval at both ends. -/
theorem exists_ridge_resolvent_C1
    {w dw : ℝ → ℝ → ℝ} {β β' g g' : ℝ → ℝ} {ε ridge : ℝ} {A L B : ℝ≥0}
    (hε : 0 < ε) (hr : 0 < ridge) (hβ : ∀ x ∈ unitInterval, 0 ≤ β x)
    (hβ' : ∀ x ∈ unitInterval, HasDerivWithinAt β (β' x) unitInterval x)
    (hg' : ∀ x ∈ unitInterval, HasDerivWithinAt g (g' x) unitInterval x)
    (hcβ' : ContinuousOn β' unitInterval) (hcg' : ContinuousOn g' unitInterval)
    (hwv : ∀ x ∈ unitInterval, ContinuousOn (w x) unitInterval)
    (hw : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, w x v ∈ Icc (0 : ℝ) A)
    (hl : ∀ v ∈ unitInterval, LipschitzOnWith L (fun x => w x v) unitInterval)
    (hd : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      HasDerivWithinAt (fun y => w y v) (dw x v) unitInterval x)
    (hdm : ∀ x ∈ unitInterval, AEStronglyMeasurable (dw x) rowMeasure)
    (hdb : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x → |dw x v| ≤ (B : ℝ))
    (hdc : ∀ x ∈ unitInterval, ∀ v ∈ unitInterval, v ≠ x →
      ContinuousWithinAt (fun y => dw y v) unitInterval x) :
    ∃ f : C(↑unitInterval, ℝ), ∃ b : ℝ → ℝ, ContinuousOn b unitInterval ∧
      (∀ x ∈ unitInterval, HasDerivWithinAt (extend f) (b x) unitInterval x) ∧
      ∀ x ∈ unitInterval, g x = (β x + ridge) * extend f x +
        ∫ v in unitInterval, w x v * ((extend f x - extend f v) / (|x - v| + ε)) := by
  obtain ⟨f, hfeq, _⟩ := existsUnique_ridge_resolvent hε hr hβ
    (fun x hx => (hβ' x hx).continuousWithinAt)
    (fun x hx => (hg' x hx).continuousWithinAt) hwv hw hl
  have hf : ContinuousOn (extend f) unitInterval :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have heq x (hx : x ∈ unitInterval) : g x = (β x + ridge) * extend f x +
      ∫ v in unitInterval, w x v * ((extend f x - extend f v) / (|x - v| + ε)) := by
    simpa only [extend_coe f ⟨x, hx⟩] using hfeq ⟨x, hx⟩
  obtain ⟨b, hb, hbf⟩ := ridge_resolvent_C1 hε hr hβ hf hβ' hg' hcβ' hcg' hwv hw hl hd hdm hdb hdc
    (fun x hx => (ridge_equation_iff hε (hwv x hx) hf).mpr (heq x hx))
  exact ⟨f, b, hb, hbf, heq⟩

#print axioms exists_ridge_resolvent_C1

end GW.LEANANC
