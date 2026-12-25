import GW.LEANFULLA.FixedOracleInformation
import GW.LEANJ2.SecondMoment

/-! Second moments of the fixed-window mixed oracle. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open LEANG1 (orderedTriangle)
open private oracleLowerDensity oracleUpperDensity from GW.LEANFULLA.OracleMoments
open private lowerRetention upperRetention from GW.LEANFULLA.OracleInformation
open private integrable_cut_partner from GW.LEANFULLA.OracleDrift
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private measurableSet_triangle from GW.LEANFULLA.InformationPairing
open private ordered_subset_closed from GW.LEANFULLA.Marginals

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1
private abbrev V : Measure ℝ := volume.restrict U

private theorem abs_reciprocal_le {b g : ℝ} (hb : 0 < b) (hg : b/2 ≤ g) :
    |1/g| ≤ 2/b := by
  rw [abs_of_nonneg (div_nonneg zero_le_one ((half_pos hb).le.trans hg)),
    show 2/b = 1/(b/2) by ring]
  exact div_le_div_of_nonneg_left zero_le_one (half_pos hb) hg

private theorem square_sub_reciprocal {a u g b d : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hg : b/2 ≤ g) (hd : |u-g| ≤ d) :
    |a*u*(1/g)^2 - a/g| ≤ (2*d/b)*(a/g) := by
  have hg₀ : 0 < g := (half_pos hb).trans_le hg
  rw [show a*u*(1/g)^2 - a/g = (a/g)*((u-g)*(1/g)) by field_simp; ring,
    abs_mul, abs_of_nonneg (div_nonneg ha hg₀.le), abs_mul]
  calc
    _ ≤ (a/g)*(d*(2/b)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hd (abs_reciprocal_le hb hg) (abs_nonneg _) ((abs_nonneg _).trans hd))
      (div_nonneg ha hg₀.le)
    _ = _ := by ring

private theorem partner_square_error {J : ℝ × ℝ → ℝ} {C b d : ℝ}
    (hC : 0 ≤ C) (hJ : Measurable (T.indicator J))
    (hCJ : ∀ p ∈ T, |J p| ≤ C) (hJ₀ : ∀ p ∈ T, 0 ≤ J p)
    {P : ℝ → ℝ × ℝ} (hP : Measurable P)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hb : 0 < b) (hden : ∀ v, P v ∈ T ∩ E → b/2 ≤ g (P v))
    (hgap : ∀ v, P v ∈ T ∩ E → |(P v).2-(P v).1-g (P v)| ≤ d) :
    |(∫ v, (T ∩ E).indicator (fun p => J p*(p.2-p.1)*(1/g p)^2) (P v) ∂V) -
      (∫ v, (T ∩ E).indicator (fun p => J p/g p) (P v) ∂V)| ≤
      (2*d/b) * ∫ v, (T ∩ E).indicator (fun p => J p/g p) (P v) ∂V := by
  classical
  let I := fun v => (T ∩ E).indicator (fun p => J p/g p) (P v)
  let Q := fun v => (T ∩ E).indicator (fun p => J p*(p.2-p.1)*(1/g p)^2) (P v)
  have hI : Integrable I V := by
    apply (integrable_cut_partner (P := P) (E := E) (g := fun p => 1/g p)
      hC hJ hCJ hP hE (measurable_const.div hg) (show 0 ≤ 2/b by positivity)
      (fun v hv => abs_reciprocal_le hb (hden v hv))).congr
    exact ae_of_all _ fun v => by simp [I, div_eq_mul_inv]
  have hQ : Integrable Q V := by
    refine (integrable_cut_partner (P := P) (E := E)
      (g := fun p => (p.2-p.1)*(1/g p)^2) hC hJ hCJ hP hE
      ((measurable_snd.sub measurable_fst).mul ((measurable_const.div hg).pow_const 2))
      (show 0 ≤ (2/b)^2 by positivity) ?_).congr ?_
    · intro v hv
      rw [abs_mul, abs_of_nonneg (sq_nonneg (1/g (P v)))]
      have hlen : |(P v).2-(P v).1| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hv.1.2.2.le)]
        linarith [hv.1.1.1, hv.1.2.1.2]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_reciprocal_le hb (hden v hv)) 2
      rw [sq_abs] at hsq
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hlen (sq_nonneg _)).trans
        (show 1 * (1/g (P v))^2 ≤ (2/b)^2 by simpa using hsq)
    · exact ae_of_all _ fun v => by simp only [Q, mul_assoc]
  change |(∫ v, Q v ∂V) - (∫ v, I v ∂V)| ≤ _
  rw [← integral_sub hQ hI, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (hQ.sub hI).abs (hI.const_mul _) ?_)
  intro v
  by_cases hv : P v ∈ T ∩ E
  · simp only [Q, I, indicator_of_mem hv]
    exact square_sub_reciprocal (hJ₀ _ hv.1) hb (hden v hv) (hgap v hv)
  · simp [Q, I, hv]

/-- In every retained mark the true gap and the trial gap differ by the
local displacement. This controls the error uniformly relative to the
reciprocal information, including both genuine tail marks. -/
theorem mixed_retained_row_second_error {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y b t w : ℝ} (hb : 0 < b)
    (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y) (ht : |t-y| ≤ b/2) (hw : |w-y| ≤ b/2) :
    |mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w) 1 t -
      mixedOracleInformation s₀ s₁ J y b w t| ≤
      (2*|t-w|/b)*mixedOracleInformation s₀ s₁ J y b w t := by
  classical
  obtain ⟨C,hC,_,_,hCJ⟩ := mixed_density_caps hμ
  obtain ⟨_,_,_,hs₀,hs₁,hJ,hJP,_,_,_,_⟩ := hμ
  have hJm : Measurable (T.indicator J) := by
    rw [← piecewise_eq_indicator]
    exact (hJ.continuousOn.mono ordered_subset_closed).measurable_piecewise
      continuousOn_const measurableSet_triangle
  have hJ₀ (p : ℝ × ℝ) (hp : p ∈ T) := hJP p (ordered_subset_closed hp)
  have hJabs (p : ℝ × ℝ) (hp : p ∈ T) : |J p| ≤ C := by
    rw [abs_of_nonneg (hJ₀ p hp)]
    exact hCJ p hp
  have hL := partner_square_error (d := |t-w|) hC hJm hJabs hJ₀
    (P := fun v => (t,v)) (E := {p : ℝ × ℝ | y+b ≤ p.2}) (g := fun p => p.2-w)
    (measurable_const.prodMk measurable_id) (measurableSet_le measurable_const measurable_snd)
    (measurable_snd.sub measurable_const) hb
    (fun v hv => by have hv' := hv.2; change y+b ≤ v at hv'; linarith [(abs_le.mp hw).2])
    (fun v _ => by dsimp; rw [show v-t-(v-w) = w-t by ring, abs_sub_comm])
  have hR := partner_square_error (d := |t-w|) hC hJm hJabs hJ₀
    (P := fun v => (v,t)) (E := {p : ℝ × ℝ | p.1 ≤ y-b}) (g := fun p => w-p.1)
    (measurable_id.prodMk measurable_const) (measurableSet_le measurable_fst measurable_const)
    (measurable_const.sub measurable_fst) hb
    (fun v hv => by have hv' := hv.2; change v ≤ y-b at hv'; linarith [(abs_le.mp hw).1])
    (fun v _ => by dsimp; rw [show t-v-(w-v) = t-w by ring])
  have htI : t ∈ Icc 0 1 := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have h₀ := square_sub_reciprocal (hs₀ t htI) hb
    (show b/2 ≤ w by linarith [(abs_le.mp hw).1]) (le_refl |t-w|)
  have h₁ := square_sub_reciprocal (hs₁ t htI) hb
    (show b/2 ≤ 1-w by linarith [(abs_le.mp hw).2])
    (show |1-t-(1-w)| ≤ |t-w| by rw [show 1-t-(1-w) = w-t by ring, abs_sub_comm])
  have hsq (v a : ℝ) : (1/(v-a))^2 = (1/(a-v))^2 := by
    rw [show v-a = -(a-v) by ring, div_neg, neg_sq]
  unfold mixedOracleMomentDensity mixedOracleInformation
  simp only [show (1 : ℕ) + 1 = 2 by rfl, oracleLowerDensity, oracleUpperDensity,
    lowerRetention, upperRetention, hsq w 1]
  have hleft :
      (∫ v, (T ∩ {p : ℝ × ℝ | y+b ≤ p.2}).indicator
        (fun p => J p * (p.2-p.1) * (1/(w-p.2))^2) (t,v) ∂V) =
      ∫ v, (T ∩ {p : ℝ × ℝ | y+b ≤ p.2}).indicator
        (fun p => J p * (p.2-p.1) * (1/(p.2-w))^2) (t,v) ∂V := by
    simp only [hsq w]
  rw [hleft]
  exact (show ∀ a c d e A B C D k : ℝ,
      |a-A| ≤ k*A → |c-C| ≤ k*C → |d-D| ≤ k*D → |e-B| ≤ k*B →
      |a+c+d+e-(A+B+C+D)| ≤ k*(A+B+C+D) by
    intro a c d e A B C D k ha hc hd he
    rw [show a+c+d+e-(A+B+C+D) = (a-A)+(c-C)+(d-D)+(e-B) by ring]
    calc
      _ ≤ |a-A|+|c-C|+|d-D|+|e-B| :=
        (abs_add_le _ _).trans (add_le_add_right
          ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
      _ ≤ _ := by linarith only [ha,hc,hd,he,
        show k*(A+B+C+D) = k*A+k*C+k*D+k*B by ring]) _ _ _ _ _ _ _ _ _ h₀ hL hR h₁

#print axioms mixed_retained_row_second_error


/-- The mixed second-moment density divided by the log sample size has
the same uniform limit as the reciprocal information. -/
theorem uniform_mixed_oracle_second_on_strip {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y α : ℝ} (hy : y ∈ Ioo 0 1) (hα : 0 < α)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0))
    (hratio : Tendsto (fun n => width n / cutoff α n) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ w t : ℝ,
      |w-y| ≤ width n → |t-y| ≤ width n →
      |mixedOracleMomentDensity s₀ s₁ J y (cutoff α n) (fun _ => w) 1 t / Real.log n -
        2*J (y,y)/3| ≤ ε := by
  let k := 2*J (y,y)/3
  let B := |k|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hinfo := uniform_mixed_oracle_information_on_strip hμ hy hα width hwidth hratio
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  intro ε hε
  have hδ : 0 < ε/(8*B) := by positivity
  filter_upwards [hinfo 1 zero_lt_one,hinfo (ε/2) (half_pos hε),
    eventually_cutoff_geometry (z := 0) (R := 0) hy.1 hy.2 hα,
    hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hratio.eventually_le_const hδ,hlog.eventually_gt_atTop 0]
    with n hI₁ hIε ⟨hb,hy₀,hy₁,_,_⟩ hstrip hsmall hL w t hw ht
  let b := cutoff α n
  let L := Real.log n
  change 0 < L at hL
  let I := mixedOracleInformation s₀ s₁ J y b w t
  let M := mixedOracleMomentDensity s₀ s₁ J y b (fun _ => w) 1 t
  have hstrip' : width n ≤ b/2 := by
    have hh := (div_le_iff₀ hb).mp hstrip
    linarith only [hh]
  have hrow : |M-I| ≤ (2*|t-w|/b)*I :=
    mixed_retained_row_second_error hμ hb hy₀ hy₁ (ht.trans hstrip') (hw.trans hstrip')
  have hdiff : |t-w| ≤ 2*width n := by
    have h := abs_sub_le t y w
    rw [abs_sub_comm y w] at h
    linarith only [h,hw,ht]
  have hI₁' : |I/L-k| ≤ 1 := hI₁ w t hw ht
  have hIε' : |I/L-k| ≤ ε/2 := hIε w t hw ht
  have hIB : I/L ≤ B := by
    have h := (le_abs_self _).trans hI₁'
    dsimp [B]
    linarith only [h,le_abs_self k]
  have hloss : 2*|t-w|/b ≤ ε/(2*B) := by
    calc
      _ ≤ 2*(2*width n)/b := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (by norm_num)) hb.le
      _ = 4*(width n/b) := by ring
      _ ≤ 4*(ε/(8*B)) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by ring
  have hcoef : 0 ≤ 2*|t-w|/b := by positivity
  change |M/L-k| ≤ ε
  calc
    _ ≤ |M/L-I/L|+|I/L-k| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (M/L-I/L) (I/L-k)
    _ ≤ (2*|t-w|/b)*(I/L)+ε/2 := by
      rw [← sub_div,abs_div,abs_of_pos hL]
      exact add_le_add (by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrow hL.le) hIε'
    _ ≤ (2*|t-w|/b)*B+ε/2 := add_le_add_right (mul_le_mul_of_nonneg_left hIB hcoef) _
    _ ≤ (ε/(2*B))*B+ε/2 := add_le_add_right (mul_le_mul_of_nonneg_right hloss hB.le) _
    _ = _ := by field_simp; ring

open private scale_pos from GW.LEANJ2.SecondMoment

/-- All visits in a fixed rescaled cell, and its trial level, lie
inside a single strip that is small relative to the retained cutoff. -/
private theorem eventually_fixed_oracle_cell {y α s t z : ℝ} (hy : y ∈ Ioo 0 1)
    (hα : 0 < α) (C : ℝ) (hs : |s| ≤ C) (ht : |t| ≤ C) (hz : |z| ≤ C) :
    let width := fun n => C*cutoff (1/3) n
    let W := fun n => Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t)
    ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) ∧
      0 < cutoff α n ∧ cutoff α n ≤ y ∧ cutoff α n ≤ 1-y ∧
      |y+LEANI1.scale n*z-y| ≤ width n ∧ (∀ x ∈ W n, |x-y| ≤ width n) := by
  dsimp
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    eventually_cutoff_geometry (z := 0) (R := 0) hy.1 hy.2 hα,
    hlog.eventually_ge_atTop 1] with n hn ⟨hb,hy₀,hy₁,_,_⟩ hL
  have hr := (scale_pos hn).le
  have hpow : 1 ≤ (Real.log n)^(1/3 : ℝ) :=
    Real.one_le_rpow hL (by norm_num)
  have hC : 0 ≤ C := (abs_nonneg _).trans hs
  have hnC : LEANI1.scale n*C ≤ C*cutoff (1/3) n := by
    convert le_mul_of_one_le_right (mul_nonneg hr hC) hpow using 1
    unfold cutoff
    ring
  refine ⟨hn,hb,hy₀,hy₁,?_,?_⟩
  · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hz hr).trans hnC
  · intro x hx
    have hlo := mul_le_mul_of_nonneg_left ((neg_le_neg hs).trans (neg_abs_le s)) hr
    have hhi := mul_le_mul_of_nonneg_left ((le_abs_self t).trans ht) hr
    apply abs_le.mpr
    rw [mul_neg] at hlo
    exact ⟨by linarith only [hlo,hnC,hx.1],by linarith only [hhi,hnC,hx.2]⟩

/-- The raw second moment of the scaled oracle increment on a fixed
rescaled interval tends to its length times the diagonal coefficient. -/
theorem tendsto_mixed_retained_oracle_second {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    {α : ℝ} (hα : 1/3 < α) {s t : ℝ} (hst : s ≤ t) (z : ℝ) :
    Tendsto (fun n : ℕ =>
      (n:ℝ)*((LEANI1.scale n)^2*(∫ o, mixedMovingOracle y (cutoff α n)
        (Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t)) (fun _ => y+LEANI1.scale n*z) o ^ 2 ∂cellLaw μ)))
      atTop (𝓝 ((2*J (y,y)/3)*(t-s))) := by
  let C := |s|+|t|+|z|+1
  let width := fun n => C*cutoff (1/3) n
  let k := 2*J (y,y)/3
  have hα₀ : 0 < α := by linarith
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C) hα
  have hgeom := eventually_fixed_oracle_cell hy (α := α) hα₀ C
    (s := s) (t := t) (z := z)
    (by dsimp [C]; linarith [abs_nonneg t,abs_nonneg z])
    (by dsimp [C]; linarith [abs_nonneg s,abs_nonneg z])
    (by dsimp [C]; linarith [abs_nonneg s,abs_nonneg t])
  have hinfo := uniform_mixed_oracle_second_on_strip hμ hy hα₀ width hwidth hratio
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(t-s+1)
  have hlen : 0 ≤ t-s := sub_nonneg.mpr hst
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hgeom,hinfo δ hδ,
    hratio.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)]
    with n ⟨hn,hb,hy₀,hy₁,hx,hW⟩ hinfo hstrip
  let r := LEANI1.scale n
  let L := Real.log n
  let b := cutoff α n
  let x := y+r*z
  let W := Ioc (y+r*s) (y+r*t)
  let d := mixedOracleMomentDensity s₀ s₁ J y b (fun _ => x) 1
  have hr : 0 < r := scale_pos hn
  have hL : 0 < L := Real.log_pos hn
  have hstrip' : width n ≤ b/2 := by
    have hh := (div_le_iff₀ hb).mp hstrip
    change C*cutoff (1/3) n ≤ cutoff α n/2
    linarith only [hh]
  have hW' u (hu : u ∈ W) : |u-y| ≤ b/2 := (hW u hu).trans hstrip'
  have hU : W ⊆ U := by
    intro u hu
    exact ⟨by linarith [(abs_le.mp (hW' u hu)).1],by linarith [(abs_le.mp (hW' u hu)).2]⟩
  obtain ⟨hm,hi⟩ := mixed_retained_moment hμ hb hy₀ hy₁ measurableSet_Ioc hU hW'
    measurable_const (fun _ _ => hx.trans hstrip') 1
  have hI u (hu : u ∈ W) : |d u/L-k| ≤ δ := hinfo x u hx (hW u hu)
  have hvol : volume.real W = r*(t-s) := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) _))]
    ring
  have hbound : |(∫ u in W, d u/L)-r*(t-s)*k| ≤ δ*(r*(t-s)) := by
    have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun u => d u/L-k)
      (s := W) measure_Ioc_lt_top (fun u hu => by rw [Real.norm_eq_abs]; exact hI u hu)
    rw [Real.norm_eq_abs,integral_sub (hi.div_const L) (integrable_const k),
      setIntegral_const,smul_eq_mul,hvol] at hh
    exact hh
  have hnorm : (n:ℝ)*r^3*L = 1 := by
    simpa only [r,LEANI1.scale] using LEANG4.cube_root_normalization (zero_lt_one.trans hn) hL
  have hinv : (n:ℝ)*r^2*L = 1/r := by
    apply (eq_div_iff hr.ne').mpr
    convert hnorm using 1
    ring
  have hcancel : (∫ u in W, d u) = (∫ u in W, d u/L)*L := by rw [integral_div, div_mul_cancel₀ _ hL.ne']
  rw [Real.dist_eq]
  change |(n:ℝ)*(r^2*(∫ o, mixedMovingOracle y b W (fun _ => x) o ^ 2 ∂cellLaw μ)) -
    k*(t-s)| < ε
  rw [hm, hcancel, show ∀ a : ℝ, (n:ℝ)*(r^2*(a*L)) = ((n:ℝ)*r^2*L)*a by intro; ring,
    hinv, show ∀ a : ℝ, 1/r*a-k*(t-s) = (a-r*(t-s)*k)/r by
      intro; field_simp; ring, abs_div, abs_of_pos hr, div_lt_iff₀ hr]
  apply hbound.trans_lt
  rw [show δ*(r*(t-s)) = (δ*(t-s))*r by ring]
  apply mul_lt_mul_of_pos_right _ hr
  dsimp [δ]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < t-s+1)]
  nlinarith

#print axioms uniform_mixed_oracle_second_on_strip
#print axioms tendsto_mixed_retained_oracle_second

end GW.LEANFULLA
