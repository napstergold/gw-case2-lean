import GW.LEANFULLA.FixedOracleInformation

/-! The fixed-window quadratic drift under the mixed occupied-cell law. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff cutoff_bias_scale_vanish eventually_cutoff_geometry)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private ordered_subset_closed from GW.LEANFULLA.Marginals

/-- The error in the quadratic mean is uniform over subintervals
of a fixed parent and is proportional to the subinterval length. -/
theorem eventually_mixed_retained_oracle_mean_error {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) {α : ℝ} (hα : 1/3 < α) (hα' : α < 1)
    (a b z : ℝ) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      |(n:ℝ)*LEANI1.scale n*(∫ o, mixedMovingOracle y (cutoff α n)
        (Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t)) (fun _ => y+LEANI1.scale n*z) o ∂cellLaw μ) -
        (2*J (y,y)/3)/2*((t-z)^2-(s-z)^2)| ≤ ε*(t-s) := by
  let C := |a|+|b|+|z|+1
  let width (n : ℕ) := C*cutoff (1/3) n
  let g (n : ℕ) (u : ℝ) := (n:ℝ)*(LEANI1.scale n)^2 *
    mixedOracleMomentDensity s₀ s₁ J y (cutoff α n) (fun _ => y+LEANI1.scale n*z) 0 (y+LEANI1.scale n*u)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hα₀ : 0 < α := by linarith
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C) hα
  have hinfo := uniform_mixed_oracle_information_on_strip hμ hy hα₀ width hwidth hratio
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgeom : ∀ᶠ n : ℕ in atTop,
      0 < LEANI1.scale n ∧ 0 < cutoff α n ∧ cutoff α n ≤ y ∧ cutoff α n ≤ 1-y ∧
      LEANI1.scale n*C ≤ width n ∧ width n ≤ cutoff α n/2 ∧ 0 < Real.log n := by
    filter_upwards [eventually_gt_atTop (1:ℕ), hlog.eventually_ge_atTop 1,
      eventually_cutoff_geometry (α := α) (z := 0) (R := 0) hy.1 hy.2 hα₀,
      hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hL ⟨hb,h₀,h₁,_,_⟩ hw
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hL' : 1 ≤ Real.log n := hL
    have hLp : 0 < Real.log n := Real.log_pos hn'
    have hr : 0 < LEANI1.scale n := inv_pos.mpr (Real.rpow_pos_of_pos
      (mul_pos (zero_lt_one.trans hn') hLp) _)
    have hp : 1 ≤ (Real.log n)^(1/3 : ℝ) :=
      Real.one_le_rpow hL' (by norm_num)
    have hw' : width n / cutoff α n ≤ 1/2 := hw
    have hle := (div_le_iff₀ hb).mp hw'
    refine ⟨hr,hb,h₀,h₁,?_,by linarith only [hle],hLp⟩
    change LEANI1.scale n*C ≤ C*(LEANI1.scale n*(Real.log n)^(1/3 : ℝ))
    rw [mul_comm (LEANI1.scale n) C, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hp
  have hz : |z| ≤ C := by dsimp [C]; linarith [abs_nonneg a,abs_nonneg b]
  have hCvisit u (hu : u ∈ Icc a b) : |u| ≤ C := by
    apply abs_le.mpr
    exact ⟨by dsimp [C]; linarith [hu.1,neg_abs_le a,abs_nonneg b,abs_nonneg z],
      by dsimp [C]; linarith [hu.2,le_abs_self b,abs_nonneg a,abs_nonneg z]⟩
  have hfit {n : ℕ} (hr : 0 ≤ LEANI1.scale n) (hle : LEANI1.scale n*C ≤ width n) (u : ℝ)
      (hu : |u| ≤ C) : |y+LEANI1.scale n*u-y| ≤ width n := by
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hu hr).trans hle
  have hintegral : ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      ((n:ℝ)*LEANI1.scale n*(∫ o, mixedMovingOracle y (cutoff α n)
        (Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t)) (fun _ => y+LEANI1.scale n*z) o ∂cellLaw μ) =
        ∫ u in s..t, g n u) ∧ IntervalIntegrable (g n) volume s t := by
    filter_upwards [hgeom] with n ⟨hr,hb,h₀,h₁,hscale,hwidth,_⟩ s t hs hst ht
    let r := LEANI1.scale n
    let d := mixedOracleMomentDensity s₀ s₁ J y (cutoff α n) (fun _ => y+r*z) 0
    have hst' : y+r*s ≤ y+r*t := add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) _
    have hgeom' (u : ℝ) (hu : u ∈ Ioc (y+r*s) (y+r*t)) : |u-y| ≤ cutoff α n/2 := by
      have hsB := abs_le.mp ((hfit hr.le hscale s (hCvisit s ⟨hs,hst.trans ht⟩)).trans hwidth)
      have htB := abs_le.mp ((hfit hr.le hscale t (hCvisit t ⟨hs.trans hst,ht⟩)).trans hwidth)
      exact abs_le.mpr ⟨by linarith [hsB.1,hu.1],by linarith [htB.2,hu.2]⟩
    have hU : Ioc (y+r*s) (y+r*t) ⊆ Ioo 0 1 := by
      intro u hu
      have hg := abs_le.mp (hgeom' u hu)
      exact ⟨by linarith [hg.1],by linarith [hg.2]⟩
    obtain ⟨hm,hi⟩ := mixed_retained_moment hμ hb h₀ h₁ measurableSet_Ioc hU
      hgeom' measurable_const (fun _ _ => (hfit hr.le hscale z hz).trans hwidth) 0
    simp only [zero_add, pow_one] at hm
    have hi' : IntervalIntegrable d volume (y+r*s) (y+r*t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mpr hi
    constructor
    · rw [hm, ← intervalIntegral.integral_of_le hst']
      change (n:ℝ)*r*(∫ u in y+r*s..y+r*t, d u) =
        ∫ u in s..t, (n:ℝ)*r^2*d (y+r*u)
      rw [intervalIntegral.integral_const_mul]
      have he := intervalIntegral.integral_comp_mul_add (a := s) (b := t) (f := d) hr.ne' y
      simp only [smul_eq_mul, add_comm y] at he ⊢
      rw [he]
      simp only [r]
      field_simp
      ring
    · have hh := (hi'.comp_add_left y).comp_mul_left r
      simpa only [g, d, r, Function.comp_def, add_comm y, add_sub_cancel_right,
        mul_div_cancel_left₀ _ hr.ne'] using hh.const_mul ((n:ℝ)*r^2)
  have hdensity : ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ Icc a b, |g n u - (2*J (y,y)/3)*(u-z)| ≤ ε := by
    intro ε hε
    obtain ⟨K,hK,_,_,hcap⟩ := mixed_density_caps hμ
    have habs p (hp : p ∈ LEANG1.orderedTriangle 0 1) : |J p| ≤ K := by
      rw [abs_of_nonneg (hμ.2.2.2.2.2.2.1 p (ordered_subset_closed hp))]
      exact hcap p hp
    let E := C+|z|+1
    have hE : 0 < E := by dsimp [E]; positivity
    have hε' : 0 < ε/(2*E) := by positivity
    have hbias := (cutoff_bias_scale_vanish hα').const_mul (4*K)
    rw [mul_zero] at hbias
    filter_upwards [hgeom,hinfo (ε/(2*E)) hε',hbias.eventually_le_const (half_pos hε),
      eventually_gt_atTop (1:ℕ)] with n ⟨hr,hb,h₀,h₁,hscale,hwidth,hL⟩ hinfo hbias hn
    intro u hu
    let r := LEANI1.scale n
    let b := cutoff α n
    let x := y+r*z
    let v := y+r*u
    have hn' : (0:ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
    have hw := hfit hr.le hscale z hz
    have ht := hfit hr.le hscale u (hCvisit u hu)
    have ht' := ht.trans hwidth
    change |v-y| ≤ b/2 at ht'
    have ha := abs_le.mp ht'
    have hb' : 0 < b := hb
    have hby₀ : b ≤ y := h₀
    have hby₁ : b ≤ 1-y := h₁
    have hlo : y-b/2 ≤ v := by linarith only [ha.1]
    have hhi : v ≤ y+b/2 := by linarith only [ha.2]
    have hv : v ∈ Ioo (0:ℝ) 1 :=
      ⟨(show 0 < y-b/2 by linarith only [hb',hby₀]).trans_le hlo,
        hhi.trans_lt (show y+b/2 < 1 by linarith only [hb',hby₁])⟩
    have hv' : v ∈ Ioo (y-b) (y+b) :=
      ⟨(show y-b < y-b/2 by linarith only [hb']).trans_le hlo,
        hhi.trans_lt (show y+b/2 < y+b by linarith only [hb'])⟩
    have hshift := mixed_retained_row_shift hμ hb h₀ h₁ ht' (hw.trans hwidth)
    have htrue := mixed_retained_true_level_bias hμ hb.le hv hv' habs
    have hnorm : (n:ℝ)*r^3*Real.log n = 1 := LEANG4.cube_root_normalization hn' hL
    have hscale' : (n:ℝ)*r^3 = 1/Real.log n := (eq_div_iff hL.ne').mpr hnorm
    have hg : g n u = (n:ℝ)*r^2*mixedOracleMomentDensity s₀ s₁ J y b id 0 v +
        (u-z)*(mixedOracleInformation s₀ s₁ J y b x v / Real.log n) := by
      change (n:ℝ)*r^2*mixedOracleMomentDensity s₀ s₁ J y b (fun _ => x) 0 v = _
      rw [hshift,show v-x = r*(u-z) by dsimp [v,x]; ring]
      rw [show ∀ A B : ℝ, (n:ℝ)*r^2*(A+r*(u-z)*B) =
        (n:ℝ)*r^2*A+((n:ℝ)*r^3)*(u-z)*B by intros; ring,hscale']
      ring
    have htrue' := mul_le_mul_of_nonneg_left htrue (show 0 ≤ (n:ℝ)*r^2 by positivity)
    have hbound : |u-z| ≤ E := (abs_sub _ _).trans (by
      have hh := hCvisit u hu
      dsimp [E]
      linarith)
    have hprod := mul_le_mul hbound (hinfo x v hw ht) (abs_nonneg _) hE.le
    have hε'' : E*(ε/(2*E)) = ε/2 := by field_simp; ring
    rw [hg, add_sub_assoc, mul_comm (2*J (y,y)/3), ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul ((n:ℝ)*r^2),abs_of_nonneg (show 0 ≤ (n:ℝ)*r^2 by positivity),
      abs_mul (u-z)]
    have hbias' : 4*K*((n:ℝ)*r^2*b) ≤ ε/2 := hbias
    change (n:ℝ)*r^2*|mixedOracleMomentDensity s₀ s₁ J y b id 0 v| ≤ (n:ℝ)*r^2*(4*K*b) at htrue'
    nlinarith only [htrue',hprod,hε'',hbias']

  intro ε hε
  filter_upwards [hintegral,hdensity ε hε] with n hi hd s t hs hst ht
  obtain ⟨he,hin⟩ := hi s t hs hst ht
  let k := 2*J (y,y)/3
  have hlin : IntervalIntegrable (fun u : ℝ => k*(u-z)) volume s t :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => g n u - k*(u-z)) (a := s) (b := t) (C := ε) fun u hu => by
      rw [uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      exact hd u ⟨hs.trans hu.1.le,hu.2.trans ht⟩
  rw [intervalIntegral.integral_sub hin hlin,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at hb
  have hquad := LEANG4.oracle_quadratic_drift (-s) t z k
  rw [neg_neg] at hquad
  rw [he,← hquad]
  exact hb

/-- The mean of the retained oracle increment on a fixed rescaled interval
converges to the quadratic drift of Proposition S12. -/
theorem tendsto_mixed_retained_oracle_mean {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {s t : ℝ} (hst : s ≤ t) (z : ℝ) :
    Tendsto (fun n : ℕ =>
      (n:ℝ)*LEANI1.scale n*(∫ o, mixedMovingOracle y (cutoff α n)
        (Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t)) (fun _ => y+LEANI1.scale n*z) o ∂cellLaw μ))
      atTop (𝓝 ((2*J (y,y)/3)/2*((t-z)^2-(s-z)^2))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlen : 0 ≤ t-s := sub_nonneg.mpr hst
  let δ := ε/(t-s+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_mixed_retained_oracle_mean_error hμ hy hα hα' s t z δ hδ]
    with n hn
  rw [Real.dist_eq]
  refine (hn s t le_rfl hst le_rfl).trans_lt ?_
  dsimp [δ]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < t-s+1)]
  nlinarith

#print axioms eventually_mixed_retained_oracle_mean_error
#print axioms tendsto_mixed_retained_oracle_mean

end GW.LEANFULLA
