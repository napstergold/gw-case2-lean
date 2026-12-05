import GW.Volterra

open Set MeasureTheory
open scoped Interval

namespace GW.LEANANN

/-- The fit perturbs the distance by at most the sum of the endpoint errors. -/
theorem fitted_gap {t v et ev : ℝ} :
    abs (|(v + ev) - (t + et)| - |v - t|) ≤ |ev| + |et| := by
  calc
    _ ≤ |(v + ev - (t + et)) - (v - t)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |ev - et| := by ring_nf
    _ ≤ _ := by simpa [sub_eq_add_neg] using abs_add_le ev (-et)

/-- Reciprocal replacement using a common lower bound on both gaps. -/
theorem reciprocal_replacement {a b m E : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (hgap : |a - b| ≤ E) :
    |1 / a - 1 / b| ≤ E / m ^ 2 := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  rw [show 1 / a - 1 / b = (b - a) / (a * b) by field_simp, abs_div,
    abs_of_pos (mul_pos ha' hb'), abs_sub_comm b a]
  exact div_le_div₀ ((abs_nonneg _).trans hgap) hgap (sq_pos_of_pos hm)
    (by simpa [pow_two] using mul_le_mul ha hb hm.le ha'.le)

/-- Error from replacing the fitted argument of the local bump. -/
theorem bump_replacement {δ E K s a et ev p q : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hK : 0 ≤ K) (ht : |et| ≤ δ) (hv : |ev| ≤ E)
    (hφ : |p - q| ≤ K * |et| / s) :
    |(ev - et) * p / a - (ev - et) * q / a| ≤
      (δ + E) * (K * δ / s) / a := by
  rw [show (ev - et) * p / a - (ev - et) * q / a =
    (ev - et) * (p - q) / a by ring, abs_div, abs_mul, abs_of_pos ha]
  apply div_le_div_of_nonneg_right _ ha.le
  have he : |ev - et| ≤ δ + E := by
    have habs : |ev - et| ≤ |ev| + |et| := by
      simpa [sub_eq_add_neg] using abs_add_le ev (-et)
    exact habs.trans (by linarith)
  exact mul_le_mul he (hφ.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht hK) hs.le)) (abs_nonneg _) ((abs_nonneg _).trans he)

/-- The denominator replacement error is quadratic in the fit error. -/
theorem denominator_replacement {a b m δ E et ev q P : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (ht : |et| ≤ δ) (hv : |ev| ≤ E)
    (hq : |q| ≤ P) (hgap : |a - b| ≤ |et| + |ev|) :
    |(ev - et) * q / a - (ev - et) * q / b| ≤ P * (δ + E) ^ 2 / m ^ 2 := by
  have he : |ev - et| ≤ δ + E := by
    have habs : |ev - et| ≤ |ev| + |et| := by
      simpa [sub_eq_add_neg] using abs_add_le ev (-et)
    exact habs.trans (by linarith)
  have hg : |a - b| ≤ δ + E := hgap.trans (add_le_add ht hv)
  have hsum : 0 ≤ δ + E := (abs_nonneg _).trans he
  rw [show (ev - et) * q / a - (ev - et) * q / b =
    (ev - et) * q * (1 / a - 1 / b) by ring, abs_mul, abs_mul]
  calc
    _ ≤ ((δ + E) * P) * ((δ + E) / m ^ 2) :=
      mul_le_mul (mul_le_mul he hq (abs_nonneg _) hsum)
        (reciprocal_replacement hm ha hb hg) (abs_nonneg _)
        (mul_nonneg hsum ((abs_nonneg _).trans hq))
    _ = _ := by ring

/-- Replacing the local endpoint in the true inspection kernel. -/
theorem kernel_replacement {a d m J J₀ s K B : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hd : m ≤ d)
    (hJ : |J - J₀| ≤ K * s) (hB : |J₀| ≤ B) (hgap : |a - d| ≤ s) :
    |J / a - J₀ / d| ≤ K * s / m + B * (s / m ^ 2) := by
  rw [show J / a - J₀ / d = (J - J₀) / a + J₀ * (1 / a - 1 / d) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (hm.trans_le ha)]
    exact div_le_div₀ ((abs_nonneg _).trans hJ) hJ hm ha
  · rw [abs_mul]
    exact mul_le_mul hB (reciprocal_replacement hm ha hd hgap) (abs_nonneg _)
      ((abs_nonneg _).trans hB)

/-- The inverse-radius substitution with its Jacobian and orientation. -/
theorem radial_substitution {φ : ℝ → ℝ} (hφ : Continuous φ) {d s S : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsS : s ≤ S) :
    2 * (∫ u in s..S, φ (d / u) / u ^ 2) =
      (2 / d) * ∫ z in d / S..d / s, φ z := by
  have hD : ∀ u ∈ uIcc s S, HasDerivAt (fun u : ℝ => d / u) (-d / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hsS] at hu
    convert (hasDerivAt_const u d).div (hasDerivAt_id u) (hs.trans_le hu.1).ne' using 1
    simp
  have hC : ContinuousOn (fun u : ℝ => -d / u ^ 2) (uIcc s S) := by
    rw [uIcc_of_le hsS]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero _ (hs.trans_le hu.1).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv hD hC hφ
  change (∫ u in s..S, φ (d / u) * (-d / u ^ 2)) =
    ∫ z in d / s..d / S, φ z at hsub
  rw [intervalIntegral.integral_symm (d / S) (d / s)] at hsub
  have heq : (∫ u in s..S, φ (d / u) * (-d / u ^ 2)) =
      -d * (∫ u in s..S, φ (d / u) / u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [heq] at hsub
  have hscaled := congrArg (fun x : ℝ => -(2 / d) * x) hsub
  dsimp at hscaled
  convert hscaled using 1 <;> (field_simp <;> ring)

/-- The positive half of the even, normalized annular bump. -/
structure RadialBump (φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  nonneg : ∀ x, 0 ≤ φ x
  zero_off_band : ∀ x, x ≤ 1 ∨ 2 ≤ x → φ x = 0
  mass : (∫ x in (1 : ℝ)..2, φ x) = 1 / 2

/-- The integrated radial weight is exactly 1/d in the interior of the two radii. -/
theorem radial_weight_interior {φ : ℝ → ℝ} (hφ : RadialBump φ) {d s S : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hlo : 2 * s ≤ d) (hhi : d ≤ S) :
    2 * (∫ u in s..S, φ (d / u) / u ^ 2) = 1 / d := by
  have hd : 0 < d := by linarith
  have hS := hs.trans_le hsS
  have hl : d / S ≤ 1 := (div_le_iff₀ hS).2 (by simpa using hhi)
  have hr : 2 ≤ d / s := (le_div_iff₀ hs).2 hlo
  rw [radial_substitution hφ.continuous hd hs hsS]
  have hleft : (∫ z in d / S..1, φ z) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr ?_) (intervalIntegral.integral_zero)
    exact fun z hz =>
      hφ.zero_off_band z (Or.inl ((uIcc_of_le hl ▸ hz).2))
  have hright : (∫ z in (2 : ℝ)..d / s, φ z) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr ?_) (intervalIntegral.integral_zero)
    exact fun z hz =>
      hφ.zero_off_band z (Or.inr ((uIcc_of_le hr ▸ hz).1))
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ.continuous.intervalIntegrable (d / S) 1)
    (hφ.continuous.intervalIntegrable 1 2)
  have hadd' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hφ.continuous.intervalIntegrable (d / S) 2)
    (hφ.continuous.intervalIntegrable 2 (d / s))
  rw [hleft, hφ.mass, zero_add] at hadd
  rw [← hadd', ← hadd, hright, add_zero]
  ring

/-- The positive radial weight never exceeds the reciprocal kernel. -/
theorem radial_weight_bounds {φ : ℝ → ℝ} (hφ : RadialBump φ) {d s S : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsS : s ≤ S) :
    0 ≤ 2 * (∫ u in s..S, φ (d / u) / u ^ 2) ∧
      2 * (∫ u in s..S, φ (d / u) / u ^ 2) ≤ 1 / d := by
  have hends : d / S ≤ d / s :=
    div_le_div_of_nonneg_left hd.le hs hsS
  rw [radial_substitution hφ.continuous hd hs hsS]
  constructor
  · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hends
      (fun x _ => hφ.nonneg x))
  · let l := min (d / S) 1
    let r := max (d / s) 2
    have hl : l ≤ 1 := min_le_right _ _
    have hr : 2 ≤ r := le_max_right _ _
    have hleft : (∫ z in l..1, φ z) = 0 :=
      (intervalIntegral.integral_congr (fun z hz =>
        hφ.zero_off_band z (Or.inl ((uIcc_of_le hl ▸ hz).2)))).trans
          intervalIntegral.integral_zero
    have hright : (∫ z in (2 : ℝ)..r, φ z) = 0 :=
      (intervalIntegral.integral_congr (fun z hz =>
        hφ.zero_off_band z (Or.inr ((uIcc_of_le hr ▸ hz).1)))).trans
          intervalIntegral.integral_zero
    have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hφ.continuous.intervalIntegrable l 1) (hφ.continuous.intervalIntegrable 1 2)
    have hsum' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hφ.continuous.intervalIntegrable l 2) (hφ.continuous.intervalIntegrable 2 r)
    have hfull : (∫ z in l..r, φ z) = 1 / 2 := by
      linarith [hφ.mass]
    have hsub := intervalIntegral.integral_mono_interval (μ := volume) (min_le_left (d / S) 1)
      hends (le_max_left (d / s) 2) (Filter.Eventually.of_forall hφ.nonneg)
      (hφ.continuous.intervalIntegrable l r)
    rw [hfull] at hsub
    calc
      _ ≤ (2 / d) * (1 / 2) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = _ := by ring

/-- Outside the entire range of fitted bump supports, the radial weight vanishes. -/
theorem radial_weight_zero {φ : ℝ → ℝ} (hφ : RadialBump φ) {d s S : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hd : d ≤ s ∨ 2 * S ≤ d) :
    2 * (∫ u in s..S, φ (d / u) / u ^ 2) = 0 := by
  have hz : (∫ u in s..S, φ (d / u) / u ^ 2) = 0 := by
    refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
    intro u hu
    rw [uIcc_of_le hsS] at hu
    have hpu := hs.trans_le hu.1
    have hzero : φ (d / u) = 0 := by
      apply hφ.zero_off_band
      rcases hd with h | h
      · exact Or.inl ((div_le_iff₀ hpu).2 (by simpa using h.trans hu.1))
      · exact Or.inr ((le_div_iff₀ hpu).2 (by linarith [hu.2]))
    simp [hzero]
  rw [hz, mul_zero]

/-- Only the two endpoint bands contribute to the replacement by the hard cutoff.
The bound also holds for overlapping endpoint bands. -/
theorem radial_cutoff_error {φ : ℝ → ℝ} (hφ : RadialBump φ) {d s S : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hsS : s ≤ S) :
    |2 * (∫ u in s..S, φ (d / u) / u ^ 2) -
      (if d ∈ Icc s S then 1 / d else 0)| ≤
      if d ∈ Icc s (2 * s) ∪ Icc S (2 * S) then 1 / d else 0 := by
  classical
  let w := 2 * (∫ u in s..S, φ (d / u) / u ^ 2)
  rcases radial_weight_bounds hφ hd hs hsS with ⟨hw₀, hw₁⟩
  change 0 ≤ w at hw₀
  change w ≤ 1 / d at hw₁
  change |w - (if d ∈ Icc s S then 1 / d else 0)| ≤ _
  split_ifs with hcut hedge hedge
  · rw [abs_of_nonpos (sub_nonpos.mpr hw₁)]
    linarith
  · have hmem : s ≤ d ∧ d ≤ S := hcut
    have hlow : 2 * s ≤ d := by
      by_contra! h
      exact hedge (Or.inl ⟨hmem.1, h.le⟩)
    rw [show w = 1 / d from radial_weight_interior hφ hs hsS hlow hmem.2, sub_self, abs_zero]
  · simpa [abs_of_nonneg hw₀] using hw₁
  · have hgap : d ≤ s ∨ 2 * S ≤ d := by
      by_contra! h
      have hbig : S < d := by
        by_contra! hdS
        exact hcut ⟨h.1.le, hdS⟩
      exact hedge (Or.inr ⟨hbig.le, h.2.le⟩)
    rw [show w = 0 from radial_weight_zero hφ hs hsS hgap, sub_self, abs_zero]

/-- The Lipschitz row error cancels the reciprocal singularity in the radial weight. -/
theorem radial_row_replacement {d W J J₀ e Δ K : ℝ}
    (hd : 0 < d) (hW₀ : 0 ≤ W) (hW₁ : W ≤ 1 / d)
    (hJ : |J - J₀| ≤ K * d) (he : |e| ≤ Δ) :
    |e * (J - J₀) * W| ≤ Δ * K := by
  have hΔ := (abs_nonneg _).trans he
  have hK : 0 ≤ K * d := (abs_nonneg _).trans hJ
  rw [abs_mul, abs_mul, abs_of_nonneg hW₀]
  calc
    _ ≤ Δ * (K * d) * (1 / d) :=
      mul_le_mul (mul_le_mul he hJ (abs_nonneg _) hΔ) hW₁ hW₀ (mul_nonneg hΔ hK)
    _ = _ := by field_simp; ring

/-- Fubini for the folded radial error. Integrability refers to the actual weighted
integrand on the two finite intervals. -/
theorem radial_fubini {φ e : ℝ → ℝ} {s S R : ℝ}
    (hsS : s ≤ S) (hsR : s ≤ R)
    (hi : IntegrableOn (fun z : ℝ × ℝ => e z.2 * (φ (z.2 / z.1) / z.1 ^ 2))
      (Icc s S ×ˢ Icc s R) (volume.prod volume)) :
    (∫ u in s..S, ∫ d in s..R, e d * (φ (d / u) / u ^ 2)) =
      ∫ d in s..R, e d * ∫ u in s..S, φ (d / u) / u ^ 2 := by
  have hi' : Integrable (Function.uncurry
      (fun u d : ℝ => e d * (φ (d / u) / u ^ 2)))
      ((volume.restrict (Icc s S)).prod (volume.restrict (Icc s R))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict] using hi
  simp only [intervalIntegral.integral_of_le hsS, intervalIntegral.integral_of_le hsR,
    ← integral_Icc_eq_integral_Ioc]
  rw [integral_integral_swap hi']
  simp only [integral_const_mul]

/-- Logarithmic radius reverses the integration limits and absorbs the factor 1/u. -/
theorem log_radius_substitution {E : ℝ → ℝ} (hE : ContinuousOn E (Ioi 0)) {a t : ℝ} :
    (∫ u in Real.exp (-t)..Real.exp (-a), E u / u) =
      ∫ v in a..t, E (Real.exp (-v)) := by
  let f : ℝ → ℝ := fun v => Real.exp (-v)
  have hD (v : ℝ) : HasDerivAt f (-f v) v := by
    simpa [f] using (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_id v).neg
  have hC : Continuous f := Real.continuous_exp.comp continuous_neg
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := t)
    (fun v _ => hD v) hC.neg.continuousOn
    ((hE.mono (by rintro _ ⟨v, _, rfl⟩; exact Real.exp_pos (-v))).div continuousOn_id
      (by rintro _ ⟨v, _, rfl⟩; exact (Real.exp_pos (-v)).ne'))
  change (∫ v in a..t, E (f v) / f v * -f v) =
    ∫ u in f a..f t, E u / u at hsub
  rw [intervalIntegral.integral_symm (f t) (f a)] at hsub
  have heq : (fun v => E (f v) / f v * -f v) = fun v => -E (f v) := by
    funext v
    field_simp [(Real.exp_pos (-v)).ne']
  rw [heq, intervalIntegral.integral_neg, neg_inj] at hsub
  exact hsub.symm

/-- The signed score and radial transport estimates imply the Volterra inequality.
The anchor and transport errors enter additively. -/
theorem volterra_of_score {a b J A₀ D R : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hA : ContinuousOn A (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hanchor : |A a| ≤ A₀)
    (hscore : ∀ t ∈ Icc a b, |2 * J * t * E t - A t| ≤ D)
    (htransport : ∀ t ∈ Icc a b,
      |A t - A a - ∫ v in a..t, 2 * J * E v| ≤ R) :
    ∀ t ∈ Icc a b,
      |A t| ≤ A₀ + R + D * Real.log (t / a) + ∫ v in a..t, |A v| / v := by
  intro t ht
  let f : ℝ → ℝ := fun v => 2 * J * E v
  have hf : ContinuousOn f (Icc a t) :=
    continuousOn_const.mul (hE.mono (Icc_subset_Icc_right ht.2))
  have hpos (v) (hv : v ∈ Icc a t) : 0 < v := ha.trans_le hv.1
  have hg : ContinuousOn (fun v => |A v| / v) (Icc a t) :=
    (hA.mono (Icc_subset_Icc_right ht.2)).abs.div continuousOn_id
      (fun v hv => (hpos v hv).ne')
  have hD : ContinuousOn (fun v => D * (1 / v)) (Icc a t) :=
    continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun v hv => (hpos v hv).ne'))
  have hmajor : (∫ v in a..t, |f v|) ≤
      ∫ v in a..t, D * (1 / v) + |A v| / v := by
    apply intervalIntegral.integral_mono_on ht.1
      (hf.abs.intervalIntegrable_of_Icc ht.1) ((hD.add hg).intervalIntegrable_of_Icc ht.1)
    intro v hv
    have h₁ := hscore v (Icc_subset_Icc_right ht.2 hv)
    have heq : 2 * J * v * E v = f v * v := by dsimp [f]; ring
    rw [heq] at h₁
    have h₂ : |f v * v| ≤ D + |A v| := by
      calc
        _ = |f v * v - A v + A v| := by ring_nf
        _ ≤ |f v * v - A v| + |A v| := abs_add_le _ _
        _ ≤ _ := add_le_add_right h₁ _
    rw [abs_mul, abs_of_pos (hpos v hv)] at h₂
    convert (le_div_iff₀ (hpos v hv)).2 h₂ using 1
    ring
  rw [intervalIntegral.integral_add (hD.intervalIntegrable_of_Icc ht.1)
      (hg.intervalIntegrable_of_Icc ht.1), intervalIntegral.integral_const_mul] at hmajor
  simp only [one_div, integral_inv_of_pos ha (ha.trans_le ht.1)] at hmajor
  have hnorm : |∫ v in a..t, f v| ≤ ∫ v in a..t, |f v| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm ht.1
      (f := f) (μ := volume)
  have hsum := (abs_add_le (A a) (∫ v in a..t, f v)).trans (add_le_add hanchor hnorm)
  have hrest := htransport t ht
  change |A t - A a - ∫ v in a..t, f v| ≤ R at hrest
  calc
    |A t| = |(A t - A a - ∫ v in a..t, f v) + (A a + ∫ v in a..t, f v)| := by
      congr 1
      ring
    _ ≤ _ := by
      have hsplit := abs_add_le (A t - A a - (∫ v in a..t, f v))
        (A a + (∫ v in a..t, f v))
      linarith

/-- Explicit propagation from a positive log-radius anchor. -/
theorem annular_propagation {a b J C R D : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hE : ContinuousOn E (Icc a b)) (hanchor : |A a| ≤ C - R)
    (hD : D ≤ C)
    (hscore : ∀ t ∈ Icc a b, |2 * J * t * E t - A t| ≤ D)
    (htransport : ∀ t ∈ Icc a b,
      |A t - A a - ∫ v in a..t, 2 * J * E v| ≤ R) :
    ∀ t ∈ Icc a b, |A t| ≤ C * (2 * t / a - 1) := by
  apply GW.volterra_comparison ha hab hA
  intro t ht
  have hlog : 0 ≤ Real.log (t / a) :=
    Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using ht.1))
  have h := volterra_of_score ha hA hE hanchor hscore htransport t ht
  linarith [mul_le_mul_of_nonneg_right hD hlog]

/-- Apply propagation to the manuscript's score in the original radius coordinate. -/
theorem annular_propagation_in_radius {a b J C R D : ℝ} {A E : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : ContinuousOn A (Ioi 0))
    (hE : ContinuousOn E (Ioi 0)) (hanchor : |A (Real.exp (-a))| ≤ C - R)
    (hD : D ≤ C)
    (hscore : ∀ u ∈ Icc (Real.exp (-b)) (Real.exp (-a)),
      |2 * J * Real.log (1 / u) * E u - A u| ≤ D)
    (htransport : ∀ u ∈ Icc (Real.exp (-b)) (Real.exp (-a)),
      |A u - A (Real.exp (-a)) -
        2 * J * (∫ v in u..Real.exp (-a), E v / v)| ≤ R) :
    ∀ t ∈ Icc a b, |A (Real.exp (-t))| ≤ C * (2 * t / a - 1) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have hf : Continuous f := Real.continuous_exp.comp continuous_neg
  have hfpos : MapsTo f (Icc a b) (Ioi 0) := fun t _ => Real.exp_pos (-t)
  have hmaps (t) (ht : t ∈ Icc a b) : f t ∈ Icc (f b) (f a) :=
    ⟨Real.exp_le_exp.mpr (neg_le_neg ht.2), Real.exp_le_exp.mpr (neg_le_neg ht.1)⟩
  apply annular_propagation ha hab (hA.comp hf.continuousOn hfpos)
    (hE.comp hf.continuousOn hfpos) hanchor hD
  · intro t ht
    have h := hscore (f t) (hmaps t ht)
    simpa [f, one_div, Real.log_inv] using h
  · intro t ht
    have h := htransport (f t) (hmaps t ht)
    change |A (f t) - A (f a) - 2 * J *
      (∫ v in Real.exp (-t)..Real.exp (-a), E v / v)| ≤ R at h
    rw [log_radius_substitution hE, ← intervalIntegral.integral_const_mul] at h
    exact h

/-- Absolute score over a radial band with a bounded numerator. -/
theorem radial_band_integral {q : ℝ → ℝ} {s S M : ℝ}
    (hs : 0 < s) (hsS : s ≤ S) (hM : 0 ≤ M)
    (hq : ∀ d ∈ Icc s S, |q d| ≤ M) :
    |∫ d in s..S, q d / d| ≤ M * Real.log (S / s) := by
  have hi : IntervalIntegrable (fun d : ℝ => M * (1 / d)) volume s S :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun d hd => (hs.trans_le hd.1).ne')) :
      ContinuousOn (fun d : ℝ => M * (1 / d)) (Icc s S)).intervalIntegrable_of_Icc hsS
  have hle : ∀ᵐ d ∂volume.restrict (uIoc s S), ‖q d / d‖ ≤ M * (1 / d) := by
    rw [uIoc_of_le hsS]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with d hd
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs.trans hd.1), mul_one_div]
    exact div_le_div_of_nonneg_right (hq d (Ioc_subset_Icc_self hd)) (hs.trans hd.1).le
  have h := intervalIntegral.norm_integral_le_of_norm_le hle hi
  rw [intervalIntegral.integral_const_mul] at h
  simp only [one_div, integral_inv_of_pos hs (hs.trans_le hsS), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hM (Real.log_nonneg
      ((le_div_iff₀ hs).2 (by simpa using hsS))))] at h
  exact h

/-- The short-radius extension from Δ L^6 down to b costs at most 7 M log L. -/
theorem retained_radius_extension {q : ℝ → ℝ} {Δ L b M : ℝ}
    (hΔ : 0 < Δ) (hL : 1 ≤ L) (hb : Δ / L ≤ b) (hbs : b ≤ Δ * L ^ 6)
    (hM : 0 ≤ M) (hq : ∀ d ∈ Icc b (Δ * L ^ 6), |q d| ≤ M) :
    |∫ d in b..Δ * L ^ 6, q d / d| ≤ 7 * M * Real.log L := by
  have hLp : 0 < L := by linarith
  have hbp : 0 < b := (div_pos hΔ hLp).trans_le hb
  have hr : Δ * L ^ 6 / b ≤ L ^ 7 := by
    apply (div_le_iff₀ hbp).2
    calc
      Δ * L ^ 6 = L ^ 7 * (Δ / L) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hp : 0 < Δ * L ^ 6 / b := by positivity
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show Δ * L ^ 6 / b ∈ Ioi 0 from hp)
    (show L ^ 7 ∈ Ioi 0 from pow_pos hLp _) hr
  rw [Real.log_pow] at hlog
  calc
    _ ≤ M * Real.log (Δ * L ^ 6 / b) := radial_band_integral hbp hbs hM hq
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlog hM]

/-- The manuscript's explicit uniform factor on the log-radius interval. -/
theorem uniform_clock_bound {C θ L t : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (hL : 0 < L) (ht : t ≤ L) :
    C * (2 * t / (θ * L) - 1) ≤ 2 * C / θ := by
  have hden : 0 < θ * L := mul_pos hθ hL
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2))
    hden.le
  have heq : 2 * L / (θ * L) = 2 / θ := by field_simp; ring
  rw [heq] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv hC
  linarith [show C * (2 / θ) = 2 * C / θ by ring]

/-- Integrating the cutoff error costs at most two dyadic endpoint bands, even if
the bands overlap. The radial profile may already include both orientations. -/
theorem integrated_radial_cutoff_error {φ e : ℝ → ℝ} (hφ : RadialBump φ)
    {s S M : ℝ} (hs : 0 < s) (hsS : s ≤ S) (hM : 0 ≤ M)
    (he : ∀ d ∈ Icc s (2 * S), |e d| ≤ M) :
    |∫ d, e d * (2 * (∫ u in s..S, φ (d / u) / u ^ 2) -
      (Icc s S).indicator (fun d => 1 / d) d)| ≤ 2 * M * Real.log 2 := by
  classical
  let g : ℝ → ℝ := fun d => M * (1 / d)
  have hband (r : ℝ) (hr : 0 < r) :
      Integrable ((Icc r (2 * r)).indicator g) ∧
        (∫ d, (Icc r (2 * r)).indicator g d) = M * Real.log 2 := by
    have hr₂ : r ≤ 2 * r := by linarith
    have hi : ContinuousOn g (Icc r (2 * r)) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun d hd => (hr.trans_le hd.1).ne'))
    refine ⟨(hi.integrableOn_Icc).integrable_indicator measurableSet_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr₂]
    unfold g
    rw [intervalIntegral.integral_const_mul]
    simp only [one_div, integral_inv_of_pos hr (hr.trans_le hr₂)]
    rw [show 2 * r / r = 2 by field_simp]
  obtain ⟨hi₁, hv₁⟩ := hband s hs
  obtain ⟨hi₂, hv₂⟩ := hband S (hs.trans_le hsS)
  let f : ℝ → ℝ := fun d => e d * (2 * (∫ u in s..S, φ (d / u) / u ^ 2) -
    (Icc s S).indicator (fun d => 1 / d) d)
  have hmajor := norm_integral_le_of_norm_le (f := f) (hi₁.add hi₂)
    (Filter.Eventually.of_forall ?_)
  · rw [Real.norm_eq_abs, integral_add' hi₁ hi₂, hv₁, hv₂] at hmajor
    change |∫ d, f d| ≤ _
    linarith
  · intro d
    simp only [f, Real.norm_eq_abs, abs_mul, Pi.add_apply, Set.indicator_apply]
    by_cases hband : d ∈ Icc s (2 * s) ∪ Icc S (2 * S)
    · have hd : d ∈ Icc s (2 * S) := by
        rcases hband with h | h
        · exact ⟨h.1, h.2.trans (by linarith)⟩
        · exact ⟨hsS.trans h.1, h.2⟩
      have hp := hs.trans_le hd.1
      have hcut := radial_cutoff_error hφ hp hs hsS
      rw [if_pos hband] at hcut
      have hprod := mul_le_mul (he d hd) hcut (abs_nonneg _) hM
      apply hprod.trans
      change g d ≤ _
      have hg : 0 ≤ g d := mul_nonneg hM (by positivity)
      rcases hband with h | h
      · rw [if_pos h]
        split_ifs <;> linarith
      · rw [if_pos h]
        split_ifs <;> linarith
    · have h₁ : d ∉ Icc s (2 * s) := fun h => hband (Or.inl h)
      have h₂ : d ∉ Icc S (2 * S) := fun h => hband (Or.inr h)
      rw [if_neg h₁, if_neg h₂, add_zero]
      apply mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
      by_cases hd : 0 < d
      · simpa [hband] using radial_cutoff_error hφ hd hs hsS
      · have hds : d < s := (le_of_not_gt hd).trans_lt hs
        have hmem : d ∉ Icc s S := fun h => (not_le.mpr hds) h.1
        rw [radial_weight_zero hφ hs hsS (Or.inl hds.le), if_neg hmem, sub_self, abs_zero]

#print axioms fitted_gap
#print axioms reciprocal_replacement
#print axioms bump_replacement
#print axioms denominator_replacement
#print axioms kernel_replacement
#print axioms radial_substitution
#print axioms radial_weight_interior
#print axioms radial_weight_bounds
#print axioms radial_weight_zero
#print axioms radial_cutoff_error
#print axioms radial_row_replacement
#print axioms radial_fubini
#print axioms log_radius_substitution
#print axioms volterra_of_score
#print axioms annular_propagation
#print axioms annular_propagation_in_radius
#print axioms radial_band_integral
#print axioms retained_radius_extension
#print axioms uniform_clock_bound
#print axioms integrated_radial_cutoff_error

end GW.LEANANN
