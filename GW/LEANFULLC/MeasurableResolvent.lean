import GW.LEANANC.Anchor

/-! Existence and bounds for the positive ridge equation when the second
coordinate of the coefficient is only measurable. -/

open MeasureTheory Set
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (ae_mem_interval applyKernel continuousOn_row_integral denominator extend mass
  ridgeKernel rowMeasure)

private abbrev I := LEANANC.unitInterval
open private extend_coe mass_le mass_nonneg abs_applyKernel_le from GW.LEANANC.Anchor

set_option maxHeartbeats 550000 in
/-- The positive contraction in (R6) smooths the local coordinate only.
The partner coordinate needs measurability and a uniform bound. -/
theorem measurable_resolvent
    {K : ℝ → ℝ → ℝ} {β g : ℝ → ℝ} {τ M A : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hβ : ∀ x ∈ I, 0 ≤ β x) (hcβ : ContinuousOn β I) (hcg : ContinuousOn g I)
    (hg : ∀ x ∈ I, g x ∈ Icc 0 (A*β x))
    (hKx : ∀ v ∈ I, ContinuousOn (fun x => K x v) I)
    (hKv : ∀ x ∈ I, AEMeasurable (K x) rowMeasure)
    (hK : ∀ x ∈ I, ∀ v ∈ I, K x v ∈ Icc 0 M) :
    ∃ f : C(↑I, ℝ), (∀ x : ↑I, f x ∈ Icc 0 A) ∧
      ∀ x ∈ I, g x = (β x+τ)*extend f x + ∫ v, K x v*(extend f x-extend f v) ∂rowMeasure := by
  have hi (x) (hx : x ∈ I) : Integrable (K x) rowMeasure := by
    refine (integrable_const M).mono' (hKv x hx).aestronglyMeasurable ?_
    exact ae_mem_interval.mono fun v hv => by
      rw [Real.norm_of_nonneg (hK x hx v hv).1]
      exact (hK x hx v hv).2
  have hm (x) (hx : x ∈ I) : mass K x ∈ Icc 0 M := ⟨
    mass_nonneg (fun v hv => (hK x hx v hv).1),
    mass_le (hi x hx) (fun v hv => (hK x hx v hv).2)⟩
  have hd (x) (hx : x ∈ I) : 0 < denominator K β τ x := by
    unfold denominator
    linarith [hβ x hx,(hm x hx).1]
  have hcont {f : ℝ → ℝ} (hf : ContinuousOn f I) : ContinuousOn (applyKernel K f) I := by
    obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hf.abs
    refine continuousOn_row_integral (M := M*|f p|) ?_ ?_ ?_
    · exact fun x hx => ((hKv x hx).mul hf.integrableOn_Icc.aemeasurable).aestronglyMeasurable
    · intro x hx
      exact ae_mem_interval.mono fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK x hx v hv).1]
        exact mul_le_mul (hK x hx v hv).2 (hmax hv) (abs_nonneg _) hM
    · exact fun x hx => ae_mem_interval.mono fun v hv =>
        ((hKx v hv).continuousWithinAt hx).mul_const _
  have hmass : ContinuousOn (mass K) I := by simpa [applyKernel, mass] using hcont (continuousOn_const (c := (1 : ℝ)))
  have hext (f : C(↑I, ℝ)) : ContinuousOn (extend f) I :=
    (f.continuous.comp continuous_projIcc).continuousOn
  let T (f : C(↑I, ℝ)) : C(↑I, ℝ) :=
    ⟨fun x => (g x+applyKernel K (extend f) x)/denominator K β τ x,
      continuousOn_iff_continuous_restrict.mp
        ((hcg.add (hcont (hext f))).div ((hcβ.add continuousOn_const).add hmass)
          (fun x hx => (hd x hx).ne'))⟩
  let c : ℝ≥0 := ⟨M/(M+τ), by positivity⟩
  have hcT : ContractingWith c T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast (div_lt_one (show 0 < M+τ by positivity)).mpr (by linarith)
    intro f₁ f₂
    apply (ContinuousMap.dist_le (mul_nonneg c.coe_nonneg dist_nonneg)).mpr
    intro x
    have hs : mass K x / denominator K β τ x ≤ (c : ℝ) := by
      apply (div_le_div_iff₀ (hd x x.property) (by positivity : 0 < M+τ)).mpr
      unfold denominator
      nlinarith only [mul_nonneg hM (hβ x x.property),
        mul_nonneg hτ.le (sub_nonneg.mpr (hm x x.property).2)]
    have hint (f : C(↑I, ℝ)) :
        Integrable (fun v => K x v * extend f v) rowMeasure := by
      obtain ⟨p,hp,hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (hext f).abs
      refine ((hi x x.property).mul_const |extend f p|).mono'
        (((hKv x x.property).mul (hext f).integrableOn_Icc.aemeasurable).aestronglyMeasurable) ?_
      filter_upwards [ae_mem_interval] with v hv
      rw [norm_mul, Real.norm_eq_abs (extend f v), Real.norm_of_nonneg (hK x x.property v hv).1]
      exact mul_le_mul_of_nonneg_left (hmax hv) (hK x x.property v hv).1
    have hdiff : applyKernel K (extend f₁) x - applyKernel K (extend f₂) x =
        applyKernel K (fun v => extend f₁ v - extend f₂ v) x := by
      unfold applyKernel
      simp only [mul_sub, integral_sub (hint f₁) (hint f₂)]
    have ha := abs_applyKernel_le (f := fun v => extend f₁ v - extend f₂ v) (hi x x.property)
      (fun v hv => (hK x x.property v hv).1) (fun v hv => by
        let z : ↑I := ⟨v,hv⟩
        change |extend f₁ z-extend f₂ z| ≤ dist f₁ f₂
        rw [extend_coe,extend_coe,← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂) z)
    rw [Real.dist_eq]
    change |(g x+applyKernel K (extend f₁) x)/denominator K β τ x -
      (g x+applyKernel K (extend f₂) x)/denominator K β τ x| ≤ _
    rw [← sub_div, add_sub_add_left_eq_sub, hdiff, abs_div, abs_of_pos (hd x x.property)]
    calc
      _ ≤ (mass K x * dist f₁ f₂) / denominator K β τ x :=
        div_le_div_of_nonneg_right ha (hd x x.property).le
      _ = (mass K x / denominator K β τ x) * dist f₁ f₂ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs dist_nonneg
  let f := hcT.fixedPoint T
  have hf (x : ↑I) : denominator K β τ x * f x = g x + applyKernel K (extend f) x := by
    have hh := congrArg (fun v : C(↑I, ℝ) => v x) hcT.fixedPoint_isFixedPt.eq
    change (g x+applyKernel K (extend f) x)/denominator K β τ x = f x at hh
    simpa only [mul_comm (f x)] using ((div_eq_iff (hd x x.property).ne').mp hh).symm
  have hf' (x) (hx : x ∈ I) : denominator K β τ x * extend f x = g x + applyKernel K (extend f) x := by
    let z : ↑I := ⟨x,hx⟩
    change denominator K β τ z * extend f z = _
    rw [extend_coe]
    exact hf z
  have hfBound := LEANANC.resolvent_maximum hτ hA (hext f) hβ hi
    (fun x hx v hv => (hK x hx v hv).1) (fun x hx => by
      rw [abs_of_nonneg (hg x hx).1]
      exact (hg x hx).2) hf'
  have hfInc (x) (hx : x ∈ I) :
      g x = (β x+τ)*extend f x + ∫ v, K x v*(extend f x-extend f v) ∂rowMeasure := by
    have hif : Integrable (fun v => K x v * extend f v) rowMeasure :=
      ((hi x hx).mul_const A).mono'
        (((hKv x hx).mul (hext f).integrableOn_Icc.aemeasurable).aestronglyMeasurable)
        (ae_mem_interval.mono fun v hv => by
          rw [norm_mul,Real.norm_eq_abs (extend f v),Real.norm_of_nonneg (hK x hx v hv).1]
          exact mul_le_mul_of_nonneg_left (hfBound v hv) (hK x hx v hv).1)
    simp_rw [mul_sub]
    rw [integral_sub ((hi x hx).mul_const _) hif, integral_mul_const, ← mass, ← applyKernel]
    linarith only [show (β x + τ + mass K x) * extend f x =
      g x + applyKernel K (extend f) x from hf' x hx]
  have hnon (x) (hx : x ∈ I) : 0 ≤ extend f x := by
    obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (hext f)
    by_contra! hn
    have hneg : (β z+τ)*extend f z < 0 :=
      mul_neg_of_pos_of_neg (add_pos_of_nonneg_of_pos (hβ z hz) hτ) ((hmin hx).trans_lt hn)
    have hInt : (∫ v, K z v*(extend f z-extend f v) ∂rowMeasure) ≤ 0 :=
      integral_nonpos_of_ae (ae_mem_interval.mono fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos (hK z hz v hv).1 (sub_nonpos.mpr (hmin hv)))
    linarith only [hfInc z hz,hneg,hInt,(hg z hz).1]
  refine ⟨f,fun x => ?_,hfInc⟩
  rw [← extend_coe f x]
  exact ⟨hnon _ x.property,(le_abs_self _).trans (hfBound _ x.property)⟩

/-- The regularized equation with its distance denominator and the
partner factor already included in the coefficient. -/
theorem measurable_ridge_resolvent
    {w : ℝ → ℝ → ℝ} {β g : ℝ → ℝ} {τ ε M A : ℝ}
    (hτ : 0 < τ) (hε : 0 < ε) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hβ : ∀ x ∈ I, 0 ≤ β x) (hcβ : ContinuousOn β I) (hcg : ContinuousOn g I)
    (hg : ∀ x ∈ I, g x ∈ Icc 0 (A*β x))
    (hwx : ∀ v ∈ I, ContinuousOn (fun x => w x v) I)
    (hwv : ∀ x ∈ I, AEMeasurable (w x) rowMeasure)
    (hw : ∀ x ∈ I, ∀ v ∈ I, w x v ∈ Icc 0 M) :
    ∃ f : C(↑I, ℝ), (∀ x : ↑I, f x ∈ Icc 0 A) ∧ ∀ x ∈ I,
      g x = (τ+β x)*extend f x +
        ∫ v, w x v*((extend f x-extend f v)/(|x-v|+ε)) ∂rowMeasure := by
  have hp (x v : ℝ) : 0 < |x-v|+ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hx (v) (hv : v ∈ I) : ContinuousOn (fun x => ridgeKernel ε w x v) I :=
    (hwx v hv).div (((continuous_id.sub continuous_const).abs.add continuous_const).continuousOn)
      (fun x _ => (hp x v).ne')
  have hv (x) (hx : x ∈ I) : AEMeasurable (ridgeKernel ε w x) rowMeasure :=
    (hwv x hx).div (((measurable_const.sub measurable_id).abs.add measurable_const).aemeasurable)
  have hK (x) (hx : x ∈ I) (v) (hv : v ∈ I) : ridgeKernel ε w x v ∈ Icc 0 (M/ε) := by
    exact ⟨div_nonneg (hw x hx v hv).1 (hp x v).le,
      (div_le_div_of_nonneg_right (hw x hx v hv).2 (hp x v).le).trans
        (div_le_div_of_nonneg_left hM hε (le_add_of_nonneg_left (abs_nonneg _)))⟩
  obtain ⟨f,hf,heq⟩ := measurable_resolvent hτ (div_nonneg hM hε.le) hA hβ hcβ hcg hg hx hv hK
  refine ⟨f,hf,fun x hx => ?_⟩
  rw [heq x hx, add_comm τ (β x)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun v => by unfold ridgeKernel; ring

#print axioms measurable_resolvent
#print axioms measurable_ridge_resolvent

end GW.LEANFULLC
