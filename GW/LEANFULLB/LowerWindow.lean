import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry and signed tilt for the retained middle marks in ESM S8. -/

open Set MeasureTheory

namespace GW.LEANFULLB

/-- A Lipschitz tent supported where the fitted value is within `h/2` of
the window center. -/
noncomputable def windowBump (a h v : ℝ) : ℝ := max 0 (h/2 - |v - a|)

theorem windowBump_lipschitz (a h : ℝ) : LipschitzWith 1 (windowBump a h) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  have htriangle : |(|x - a| - |y - a|)| ≤ |x - y| := by
    have hxy := abs_sub_le x y a
    have hyx := abs_sub_le y x a
    rw [abs_sub_comm y x] at hyx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmax := abs_max_sub_max_le_abs (h/2 - |x - a|) (h/2 - |y - a|) (0 : ℝ)
  have hdiff : h/2 - |x - a| - (h/2 - |y - a|) = |y - a| - |x - a| := by ring
  rw [hdiff, abs_sub_comm (|y - a|) (|x - a|)] at hmax
  unfold windowBump
  rw [max_comm 0 (h/2 - |x - a|), max_comm 0 (h/2 - |y - a|)]
  exact hmax.trans htriangle

theorem windowBump_zero {a h v : ℝ} (hv : h/2 ≤ |v - a|) : windowBump a h v = 0 :=
  max_eq_left (sub_nonpos.mpr hv)

theorem windowBump_positive_core {a h t v : ℝ}
    (ht : |t - a| ≤ h/8) (hv : |v - t| ≤ h/8) : h/4 ≤ windowBump a h v := by
  have hclose := (abs_sub_le v t a).trans (add_le_add hv ht)
  exact (show h/4 ≤ h/2 - |v - a| by linarith).trans (le_max_right _ _)

/-- A record belongs to a window when its gap is retained and one of its
endpoints lies in the window. -/
def retainedWindow (a h b D : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 - p.1 ∈ Icc b D ∧ (p.1 ∈ Ioc (a - 2*h) (a + 2*h) ∨
    p.2 ∈ Ioc (a - 2*h) (a + 2*h))}

theorem measurableSet_retainedWindow (a h b D : ℝ) :
    MeasurableSet (retainedWindow a h b D) :=
  ((measurable_snd.sub measurable_fst) measurableSet_Icc).inter
    ((measurable_fst measurableSet_Ioc).union (measurable_snd measurableSet_Ioc))

/-- The endpoint of a retained pair in the window. The value outside the
retained set is immaterial because its score weight vanishes there. -/
noncomputable def retainedEndpoint (a h : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p.1 ∈ Ioc (a - 2*h) (a + 2*h) then p.1 else p.2

theorem measurable_retainedEndpoint (a h : ℝ) : Measurable (retainedEndpoint a h) :=
  measurable_fst.ite (measurable_fst measurableSet_Ioc) measurable_snd

/-- Each retained middle mark has a signed inverse-gap weight at its
selected endpoint. A pair outside the retained set has weight zero. -/
noncomputable def retainedWeight (a h b D : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p ∈ retainedWindow a h b D then
    if p.1 ∈ Ioc (a - 2*h) (a + 2*h) then -(1 / (p.2 - p.1)) else 1 / (p.2 - p.1)
  else 0

theorem measurable_retainedWeight (a h b D : ℝ) : Measurable (retainedWeight a h b D) := by
  have hw : Measurable (fun p : ℝ × ℝ => 1 / (p.2 - p.1)) :=
    measurable_const.div (measurable_snd.sub measurable_fst)
  exact (hw.neg.ite (measurable_fst measurableSet_Ioc) hw).ite
    (measurableSet_retainedWindow a h b D) measurable_const

theorem abs_retainedWeight_le {a h b D : ℝ} (hb : 0 < b) (p : ℝ × ℝ) :
    |retainedWeight a h b D p| ≤ 1 / b := by
  classical
  by_cases hp : p ∈ retainedWindow a h b D
  · have hd : 0 < p.2 - p.1 := hb.trans_le hp.1.1
    have hw : 1 / (p.2 - p.1) ≤ 1 / b := one_div_le_one_div_of_le hb hp.1.1
    have hnon : 0 ≤ 1 / (p.2 - p.1) := (one_div_pos.mpr hd).le
    by_cases hleft : p.1 ∈ Ioc (a - 2*h) (a + 2*h)
    · simpa only [retainedWeight, if_pos hp, if_pos hleft, abs_neg, abs_of_nonneg hnon] using hw
    · simpa only [retainedWeight, if_pos hp, if_neg hleft, abs_of_nonneg hnon] using hw
  · simpa only [retainedWeight, if_neg hp, abs_zero] using (one_div_pos.mpr hb).le

/-- Once the truncation exceeds the window width, the direction receives
at most one nonzero contribution from each retained middle mark. -/
theorem retainedWindow_unique_endpoint {a h b D : ℝ} {p : ℝ × ℝ}
    (hb : 4*h < b) (hp : p ∈ retainedWindow a h b D) :
    ¬ (p.1 ∈ Ioc (a - 2*h) (a + 2*h) ∧ p.2 ∈ Ioc (a - 2*h) (a + 2*h)) := by
  rintro ⟨hx, hy⟩
  have hgap : p.2 - p.1 < 4*h := by linarith [hx.1, hy.2]
  exact (not_lt_of_ge hp.1.1) (hgap.trans hb)

private theorem endpoint_dist_le {p : ℝ × ℝ} {x y D : ℝ}
    (hgap : 0 ≤ p.2 - p.1) (hcap : p.2 - p.1 ≤ D)
    (hx : x = p.1 ∨ x = p.2) (hy : y = p.1 ∨ y = p.2) :
    |x - y| ≤ D := by
  have hD : 0 ≤ D := hgap.trans hcap
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa using hD
  · rw [abs_sub_comm, abs_of_nonneg hgap]
    exact hcap
  · rwa [abs_of_nonneg hgap]
  · simpa using hD

/-- Independence of Poisson restrictions can be applied to these regions
because a retained record cannot touch two sufficiently separated windows. -/
theorem retainedWindow_disjoint {a a' h b D : ℝ} (hb : 0 ≤ b)
    (hsep : D + 4*h < |a - a'|) :
    Disjoint (retainedWindow a h b D) (retainedWindow a' h b D) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  have select (c : ℝ) (hc : p ∈ retainedWindow c h b D) :
      ∃ t, (t = p.1 ∨ t = p.2) ∧ |c - t| ≤ 2*h := by
    have hd (t : ℝ) (ht : t ∈ Ioc (c - 2*h) (c + 2*h)) : |c - t| ≤ 2*h :=
      abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rcases hc.2 with h₁ | h₂
    · exact ⟨p.1, Or.inl rfl, hd _ h₁⟩
    · exact ⟨p.2, Or.inr rfl, hd _ h₂⟩
  obtain ⟨x, hx, hax⟩ := select a hp
  obtain ⟨y, hy, hay⟩ := select a' hp'
  have hxy := endpoint_dist_le (hb.trans hp.1.1) hp.1.2 hx hy
  have hya : |y - a'| ≤ 2*h := by simpa only [abs_sub_comm y a'] using hay
  have htri₁ := abs_sub_le a x y
  have htri₂ := abs_sub_le a y a'
  exact (not_lt_of_ge (show |a - a'| ≤ D + 4*h by linarith)) hsep

/-- Fit closeness only on the target set is enough to localize the bump.
Monotonicity propagates the needed endpoint inequalities outside that set. -/
theorem fitted_bump_zero_off_window {K : Set ℝ} {F ψ : ℝ → ℝ} {a h η : ℝ}
    (hF : Monotone F) (hψ : ∀ x, 1 ≤ |x| → ψ x = 0)
    (hh : 0 < h) (hη : η ≤ 1/2)
    (hl : a - 2*h ∈ K) (hr : a + 2*h ∈ K)
    (hclose : ∀ t ∈ K, |F t - t| ≤ η*h)
    {t : ℝ} (ht : t ∉ Ioc (a - 2*h) (a + 2*h)) :
    h * ψ ((F t - a)/h) = 0 := by
  have hηh := mul_le_mul_of_nonneg_right hη hh.le
  have hfar : h ≤ |F t - a| := by
    by_cases hleft : t ≤ a - 2*h
    · have hmono := hF hleft
      have hfit := (abs_le.mp (hclose _ hl)).2
      linarith [neg_abs_le (F t - a)]
    · have hright : a + 2*h < t :=
        lt_of_not_ge fun h => ht ⟨lt_of_not_ge hleft, h⟩
      have hmono := hF hright.le
      have hfit := (abs_le.mp (hclose _ hr)).1
      linarith [le_abs_self (F t - a)]
  have harg : 1 ≤ |(F t - a)/h| := by
    rw [abs_div, abs_of_pos hh]
    exact (le_div_iff₀ hh).2 (by simpa using hfar)
  rw [hψ _ harg, mul_zero]

/-- The exponential tilt gives positive drift in both orientations.
For the negative sign, the inverse factor is at least one half. -/
theorem oriented_exp_gain {x s : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/2)
    (hs : s = 1 ∨ s = -1) :
    x/2 ≤ s * (Real.exp (s*x) - 1) := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
    linarith [Real.add_one_le_exp x]
  · have hlarge : 1/2 ≤ Real.exp (-x) := by
      linarith [Real.add_one_le_exp (-x)]
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x)
      (Real.exp_pos (-x)).le
    have hinv : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hinv, add_mul, one_mul] at hmul
    have hscaled := mul_le_mul_of_nonneg_left hlarge hx
    simp only [neg_one_mul]
    linarith

/-- The fitted bump value and the reciprocal gap preserve the signed drift
bound before integration against the marked-cell intensity. -/
theorem fitted_middle_tilt_gain {s h w d g : ℝ}
    (hs : s = 1 ∨ s = -1) (hh : 0 ≤ h) (hw : 0 ≤ w) (hd : 0 < d)
    (hg : 0 ≤ g) (hsmall : h*w/d ≤ 1/2) :
    g*h*w/(2*d^2) ≤ g*(s/d)*(Real.exp (h*s*w/d) - 1) := by
  have horient := oriented_exp_gain (div_nonneg (mul_nonneg hh hw) hd.le) hsmall hs
  have hscaled := mul_le_mul_of_nonneg_left horient (div_nonneg hg hd.le)
  have harg : s*(h*w/d) = h*s*w/d := by ring
  rw [harg] at hscaled
  calc
    g*h*w/(2*d^2) = (g/d)*(h*w/d/2) := by field_simp; ring
    _ ≤ (g/d)*(s*(Real.exp (h*s*w/d) - 1)) := hscaled
    _ = g*(s/d)*(Real.exp (h*s*w/d) - 1) := by ring

/-- Integrating the tilted score against the marked density `J(d) d`
gives the gap logarithm, for either choice of the local endpoint. -/
theorem retained_gap_log_gain {s h w b D g c : ℝ} {J : ℝ → ℝ}
    (hs : s = 1 ∨ s = -1) (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hb : 0 < b) (hbD : b ≤ D) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hsmall : h*w/b ≤ 1/2) (hJ : ∀ d ∈ Icc b D, c ≤ J d)
    (hcont : ContinuousOn J (Icc b D)) :
    (g*h*w*c/2)*Real.log (D/b) ≤
      ∫ d in b..D, (g*(s/d)*(Real.exp (h*s*w/d) - 1))*(J d*d) := by
  let K := g*h*w*c/2
  have hnc (d : ℝ) (hd : d ∈ Icc b D) : d ≠ 0 :=
    (hb.trans_le hd.1).ne'
  have hinv : ContinuousOn (fun d : ℝ => d⁻¹) (Icc b D) := continuousOn_id.inv₀ hnc
  have hlow : ContinuousOn (fun d : ℝ => K*d⁻¹) (Icc b D) :=
    continuousOn_const.mul hinv
  have hexp : ContinuousOn (fun d : ℝ => Real.exp (h*s*w/d)) (Icc b D) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hnc)
  have htilt : ContinuousOn (fun d : ℝ =>
      (g*(s/d)*(Real.exp (h*s*w/d) - 1))*(J d*d)) (Icc b D) :=
    ((continuousOn_const.mul (continuousOn_const.div continuousOn_id hnc)).mul
      (hexp.sub continuousOn_const)).mul (hcont.mul continuousOn_id)
  have hlog : (∫ d in b..D, K*d⁻¹) = K*Real.log (D/b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hbD)]
  rw [← hlog]
  apply intervalIntegral.integral_mono_on hbD
    (hlow.intervalIntegrable_of_Icc hbD) (htilt.intervalIntegrable_of_Icc hbD)
  intro d hd
  have hdpos := hb.trans_le hd.1
  have hsmall' := (div_le_div_of_nonneg_left (mul_nonneg hh hw) hb hd.1).trans hsmall
  have hgain := fitted_middle_tilt_gain hs hh hw hdpos hg hsmall'
  have hbase : 0 ≤ g*h*w/(2*d^2) := by positivity
  have hmass := mul_le_mul_of_nonneg_right (hJ d hd) hdpos.le
  calc
    K*d⁻¹ = (g*h*w/(2*d^2))*(c*d) := by
      dsimp [K]
      field_simp [hdpos.ne']
      ring
    _ ≤ (g*h*w/(2*d^2))*(J d*d) := mul_le_mul_of_nonneg_left hmass hbase
    _ ≤ _ := mul_le_mul_of_nonneg_right hgain
      (mul_nonneg (hc.trans (hJ d hd)) hdpos.le)

/-- Under the marked density `J(d) d`, the squared inverse-gap weight
has the same logarithmic gap integral as the tilt drift. -/
theorem retained_gap_reciprocal_envelope {b D C : ℝ} {J : ℝ → ℝ}
    (hb : 0 < b) (hbD : b ≤ D) (hJ : ∀ d ∈ Icc b D, J d ≤ C)
    (hcont : ContinuousOn J (Icc b D)) :
    (∫ d in b..D, (1/d)^2 * (J d*d)) ≤ C * Real.log (D/b) := by
  have hnc (d : ℝ) (hd : d ∈ Icc b D) : d ≠ 0 := (hb.trans_le hd.1).ne'
  have hi : ContinuousOn (fun d : ℝ => d⁻¹) (Icc b D) := continuousOn_id.inv₀ hnc
  have hleft : ContinuousOn (fun d : ℝ => (1/d)^2 * (J d*d)) (Icc b D) :=
    ((continuousOn_const.div continuousOn_id hnc).pow 2).mul (hcont.mul continuousOn_id)
  have hright : ContinuousOn (fun d : ℝ => C*d⁻¹) (Icc b D) := continuousOn_const.mul hi
  have hlog : (∫ d in b..D, C*d⁻¹) = C * Real.log (D/b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hbD)]
  rw [← hlog]
  apply intervalIntegral.integral_mono_on hbD
    (hleft.intervalIntegrable_of_Icc hbD) (hright.intervalIntegrable_of_Icc hbD)
  intro d hd
  have hdpos := hb.trans_le hd.1
  calc
    _ = J d*d⁻¹ := by
      field_simp [hdpos.ne']
      ring
    _ ≤ C*d⁻¹ := mul_le_mul_of_nonneg_right (hJ d hd) (inv_nonneg.mpr hdpos.le)

/-- The reciprocal replacement error factors into the bump, the gap error
and the product of the two denominators. -/
theorem reciprocal_score_error {q d d' : ℝ} (hd : 0 < d) (hd' : 0 < d') :
    |q/d' - q/d| = |q| * |d' - d| / (d'*d) := by
  have h : q/d' - q/d = q*(d - d')/(d'*d) := by
    field_simp [hd.ne', hd'.ne']
    ring
  rw [h, abs_div, abs_mul, abs_sub_comm d d', abs_of_pos (mul_pos hd' hd)]

/-- For two close visits in the fitting interval, retained gaps pay a
reciprocal-square cost. The fitting error at each endpoint is at most `E`. -/
theorem local_reciprocal_score_error {q Q d d' E e₁ e₂ : ℝ}
    (hd : 0 < d) (hlarge : 4*E ≤ d) (hq : |q| ≤ Q)
    (h₁ : |e₁| ≤ E) (h₂ : |e₂| ≤ E) (hgap : d' = d + (e₂ - e₁)) :
    |q/d' - q/d| ≤ 4*Q*E/d^2 := by
  have hE : 0 ≤ E := (abs_nonneg e₁).trans h₁
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have he : |d' - d| ≤ 2*E := by
    rw [hgap, add_sub_cancel_left]
    have htriangle : |e₂ - e₁| ≤ |e₂| + |e₁| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le e₂ 0 e₁
    linarith
  have hhalf : d/2 ≤ d' := by linarith [(abs_le.mp he).1]
  have hd' : 0 < d' := (half_pos hd).trans_le hhalf
  rw [reciprocal_score_error hd hd']
  have hden : d^2/2 ≤ d'*d := by
    nlinarith only [mul_le_mul_of_nonneg_right hhalf hd.le]
  have hm := mul_le_mul hq he (abs_nonneg _) hQ
  calc
    _ ≤ (Q*(2*E))/(d'*d) := div_le_div_of_nonneg_right hm (mul_nonneg hd'.le hd.le)
    _ ≤ (Q*(2*E))/(d^2/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
      field_simp [hd.ne']
      ring

/-- A distant partner pays only the two endpoint errors, since both
denominators stay above the fixed separation. -/
theorem distant_reciprocal_score_error {q Q d d' δ e₁ e₂ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ d) (hd' : δ ≤ d') (hq : |q| ≤ Q)
    (hgap : d' = d + (e₂ - e₁)) :
    |q/d' - q/d| ≤ Q*(|e₁| + |e₂|)/δ^2 := by
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  have hpos := hδ.trans_le hd
  have hpos' := hδ.trans_le hd'
  have he : |d' - d| ≤ |e₁| + |e₂| := by
    rw [hgap, add_sub_cancel_left, add_comm]
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le e₂ 0 e₁
  have hden : δ^2 ≤ d'*d := by
    simpa only [pow_two] using mul_le_mul hd' hd hδ.le hpos'.le
  rw [reciprocal_score_error hpos hpos']
  calc
    _ ≤ (Q*(|e₁| + |e₂|))/(d'*d) :=
      div_le_div_of_nonneg_right (mul_le_mul hq he (abs_nonneg _) hQ) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

#print axioms windowBump_lipschitz
#print axioms windowBump_zero
#print axioms windowBump_positive_core
#print axioms measurableSet_retainedWindow
#print axioms measurable_retainedEndpoint
#print axioms measurable_retainedWeight
#print axioms abs_retainedWeight_le
#print axioms retainedWindow_unique_endpoint
#print axioms retainedWindow_disjoint
#print axioms fitted_bump_zero_off_window
#print axioms oriented_exp_gain
#print axioms fitted_middle_tilt_gain
#print axioms retained_gap_log_gain
#print axioms retained_gap_reciprocal_envelope
#print axioms reciprocal_score_error
#print axioms local_reciprocal_score_error
#print axioms distant_reciprocal_score_error

end GW.LEANFULLB
