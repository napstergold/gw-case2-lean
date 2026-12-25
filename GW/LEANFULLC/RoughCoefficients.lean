import GW.LEANFULLC.ReflectedSmoothing
import GW.LEANFULLC.MeasurableResolvent
import GW.LEANFULLC.RowCriterion
import GW.LEANANCH2.Rows
import GW.LEANANCH.Witness

/-! The cutoff, multiplier and forcing of (R6) for the rough visit law. -/

open Set MeasureTheory
open scoped NNReal ENNReal

namespace GW.LEANFULLC

open LEANANC (anchorBeta upperMass lowerMass rowMeasure ae_mem_interval)
open LEANANCH (cutoffForcing)

private abbrev I := LEANANC.unitInterval

/-- The pooled-mass cutoff removes a pair at both of its ends. -/
noncomputable def smallRowCutoff (τ m : ℝ) : ℝ := min 1 (max 0 (m/τ-1))

noncomputable def trimmedVisits (J : ℝ × ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  smallRowCutoff τ (pooledRowMass J p.1) * smallRowCutoff τ (pooledRowMass J p.2) * J p

theorem smallRowCutoff_mem (τ m : ℝ) : smallRowCutoff τ m ∈ I :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem smallRowCutoff_zero {τ m : ℝ} (hτ : 0 < τ) (hm : m ≤ τ) :
    smallRowCutoff τ m = 0 := by
  have h := (div_le_one hτ).mpr hm
  simp [smallRowCutoff, max_eq_left (sub_nonpos.mpr h)]

theorem smallRowCutoff_one {τ m : ℝ} (hτ : 0 < τ) (hm : 2*τ ≤ m) :
    smallRowCutoff τ m = 1 := by
  have h : 2 ≤ m/τ := (le_div_iff₀ hτ).mpr hm
  simp [smallRowCutoff, min_eq_left (show 1 ≤ max 0 (m/τ-1) by
    exact le_trans (by linarith : 1 ≤ m/τ-1) (le_max_right _ _))]

theorem smallRowCutoff_lipschitz {τ : ℝ} (hτ : 0 < τ) :
    LipschitzWith ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩ (smallRowCutoff τ) := by
  have hdiv : LipschitzWith ⟨τ⁻¹, inv_nonneg.mpr hτ.le⟩ (fun x : ℝ => x/τ-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hτ]
    rw [div_eq_mul_inv, mul_comm]
    exact le_rfl
  exact (hdiv.const_max 0).const_min 1

theorem trimmedVisits_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (τ : ℝ) :
    Measurable (trimmedVisits J τ) := by
  have hmass : Measurable (pooledRowMass J) :=
    measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left' (μ := rowMeasure)).measurable
  have ha : Measurable (fun m => smallRowCutoff τ (pooledRowMass J m)) :=
    measurable_const.min (measurable_const.max ((hmass.div_const _).sub_const _))
  exact ((ha.comp measurable_fst).mul (ha.comp measurable_snd)).mul hJ

theorem trimmedVisits_bounds {J : ℝ × ℝ → ℝ} (τ : ℝ)
    {p : ℝ × ℝ} (hp : 0 ≤ J p) : trimmedVisits J τ p ∈ Icc 0 (J p) := by
  have h₁ := smallRowCutoff_mem τ (pooledRowMass J p.1)
  have h₂ := smallRowCutoff_mem τ (pooledRowMass J p.2)
  exact ⟨mul_nonneg (mul_nonneg h₁.1 h₂.1) hp,
    mul_le_of_le_one_left hp (mul_le_one₀ h₁.2 h₂.1 h₂.2)⟩

noncomputable def roughBeta (J : ℝ × ℝ → ℝ) : ℝ → ℝ :=
  let S := fun x v => J (x,v)
  anchorBeta S (upperMass S) (lowerMass S)

theorem roughBeta_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) :
    Measurable (roughBeta J) := by
  let S := fun x v => J (x,v)
  have hu : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hl : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hU : Measurable (upperMass S) := by
    exact ((hJ.indicator hu).stronglyMeasurable.integral_prod_right' (ν := rowMeasure)).measurable
  have hL : Measurable (lowerMass S) := by
    exact ((hJ.indicator hl).stronglyMeasurable.integral_prod_right' (ν := rowMeasure)).measurable
  have hD : Measurable (fun x => ∫ v, J (x,v) * |x-v| ∂rowMeasure) :=
    ((hJ.mul (measurable_fst.sub measurable_snd).abs).stronglyMeasurable.integral_prod_right'
      (ν := rowMeasure)).measurable
  exact ((measurable_id.mul hU).add ((measurable_const.sub measurable_id).mul hL)).add hD

private theorem rough_density_row_integrable {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {M : ℝ} {x : ℝ} (hx : x ∈ I)
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) :
    Integrable (fun v => J (x,v)) rowMeasure := by
  refine (integrable_const M).mono'
    (hJ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact ae_mem_interval.mono fun v hv => by
    rw [Real.norm_of_nonneg (hM (x,v) ⟨hx,hv⟩).1]
    exact (hM (x,v) ⟨hx,hv⟩).2

theorem roughBeta_bounds {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) {x : ℝ} (hx : x ∈ I) :
    roughBeta J x ∈ Icc 0 M := by
  have hi := rough_density_row_integrable hJ hx hM
  obtain ⟨hl,hu⟩ := LEANANCH2.compact_beta_bounds (S := fun x v => J (x,v)) hx hi
    (fun v hv => (hM (x,v) ⟨hx,hv⟩).1)
  have hconst : (∫ _ : ℝ, M ∂rowMeasure) = M := by
    simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
  refine ⟨hl, hu.trans ?_⟩
  rw [← hconst]
  exact integral_mono_ae hi (integrable_const M)
    (ae_mem_interval.mono fun v hv => (hM (x,v) ⟨hx,hv⟩).2)

theorem roughBeta_lower {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M t D c x : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hD : 0 < D) (hc : 0 < c)
    (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hx : x ∈ I) (hxt : |x-t| ≤ 3*D) :
    c * (D/2)^2 ≤ roughBeta J x := by
  let lo := t+7*D/2
  let hi := t+4*D
  have hincl : Icc lo hi ⊆ I := by
    intro v hv
    have hl : lo ≤ v := hv.1
    exact ⟨by dsimp [lo] at hl; linarith, hv.2.trans hhi⟩
  have hab : lo ≤ hi := by dsimp [lo,hi]; linarith
  have hJ₀ v (hv : v ∈ I) : 0 ≤ J (x,v) := (hM (x,v) ⟨hx,hv⟩).1
  have hint := rough_density_row_integrable hJ hx hM
  have hdist : Continuous (fun v : ℝ => |x-v|) := (continuous_const.sub continuous_id).abs
  have hd : IntegrableOn (fun v => J (x,v)*|x-v|) I := by
    refine hint.norm.mono' (hint.aestronglyMeasurable.mul hdist.aestronglyMeasurable) ?_
    filter_upwards [ae_mem_interval] with v hv
    have hp : |x-v| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1,hv.2],by linarith [hx.2,hv.1]⟩
    rw [norm_mul, Real.norm_eq_abs |x-v|, abs_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) hp
  have hpoint (v : ℝ) (hv : v ∈ Icc lo hi) : c*(D/2) ≤ J (x,v)*|x-v| := by
    have hv₁ : lo ≤ v := hv.1
    have hv₂ : v ≤ hi := hv.2
    dsimp [lo,hi] at hv₁ hv₂
    have hdist' : D/2 ≤ |x-v| :=
      (show D/2 ≤ -(x-v) by linarith [(abs_le.mp hxt).2]).trans (neg_le_abs _)
    have hp := hfloor x v (hxt.trans (by linarith))
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact mul_le_mul hp hdist' (by positivity) (hc.le.trans hp)
  have hsmall := setIntegral_mono_on
    (integrableOn_const.mpr (Or.inr (measure_Icc_lt_top : volume (Icc lo hi) < ∞)))
    (hd.mono_set hincl) measurableSet_Icc hpoint
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab] at hsmall
  have hlen : hi-lo = D/2 := by dsimp [hi,lo]; ring
  rw [hlen, show D/2*(c*(D/2)) = c*(D/2)^2 by ring] at hsmall
  have hbig := setIntegral_mono_set hd
    (ae_mem_interval.mono fun v hv => mul_nonneg (hJ₀ v hv) (abs_nonneg _))
    (ae_of_all volume (fun v hv => hincl hv) : Icc lo hi ≤ᵐ[volume] I)
  have hplus : 0 ≤ upperMass (fun x v => J (x,v)) x :=
    integral_nonneg_of_ae (ae_mem_interval.mono fun v hv =>
      indicator_nonneg (fun _ _ => hJ₀ v hv) v)
  have hminus : 0 ≤ lowerMass (fun x v => J (x,v)) x :=
    integral_nonneg_of_ae (ae_mem_interval.mono fun v hv =>
      indicator_nonneg (fun _ _ => hJ₀ v hv) v)
  exact (hsmall.trans hbig).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg hx.1 hplus) (mul_nonneg (sub_nonneg.mpr hx.2) hminus)))

theorem rough_cutoff_data {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M y S : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hy : y ∈ I) (hS : 0 < S) {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I) (hχ₀ : ∀ d ∈ I, χ d = 0) :
    let g := cutoffForcing (fun x v => J (x,v)) χ ω y S
    Measurable g ∧ ∀ x ∈ I, g x ∈ Icc 0 (M/S) := by
  intro g
  constructor
  · have hdist : Measurable (fun x : ℝ => |x-y|) := (measurable_id.sub measurable_const).abs
    exact (((hJ.comp (measurable_const.prodMk measurable_id)).div hdist).mul
      (hmχ.comp (hdist.div_const S))).mul (hmω.comp hdist)
  · intro x hx
    have hJx := hM (y,x) ⟨hy,hx⟩
    unfold g cutoffForcing
    refine ⟨mul_nonneg (mul_nonneg (div_nonneg hJx.1 (abs_nonneg _)) (hχ _).1) (hω _).1, ?_⟩
    by_cases hdis : |x-y| ≤ S
    · rw [hχ₀ _ ⟨by positivity,(div_le_one hS).mpr hdis⟩,mul_zero,zero_mul]
      positivity
    · calc
        _ ≤ (J (y,x)/|x-y|)*χ (|x-y|/S) :=
          mul_le_of_le_one_right (mul_nonneg (div_nonneg hJx.1 (abs_nonneg _)) (hχ _).1) (hω _).2
        _ ≤ J (y,x)/|x-y| := mul_le_of_le_one_right (div_nonneg hJx.1 (abs_nonneg _)) (hχ _).2
        _ ≤ M/S := div_le_div₀ hM₀ hJx.2 hS (le_of_not_ge hdis)

/-- The coefficients in (R6) are obtained from the actual sample-independent
visit model. The multiplier and forcing use the full density. -/
noncomputable def roughSmoothedJump (δ τ : ℝ) (J : ℝ × ℝ → ℝ) (x v : ℝ) : ℝ :=
  reflectedSmooth δ (fun y => trimmedVisits J τ (y,v)) x * GW.q v

set_option maxHeartbeats 500000 in
theorem reflected_rough_ridge_height
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M t y D c S δ τ ε : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hD : 0 < D) (hc : 0 < c) (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hyt : |y-t| ≤ D) (hS : 0 < S) (hδ : 0 < δ) (hτ : 0 < τ) (hε : 0 < ε)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ₀ : ∀ d ∈ I, χ d = 0) (hω₀ : ∀ d, 2*D < d → ω d = 0) :
    let β := reflectedSmooth δ (roughBeta J)
    let g := reflectedSmooth δ (cutoffForcing (fun x v => J (x,v)) χ ω y S)
    let w := roughSmoothedJump δ τ J
    ∃ f : C(↑I, ℝ), (∀ x : ↑I, f x ∈ Icc 0 ((M/S)/(c*(D/2)^2))) ∧
      ∀ x ∈ I, g x = (τ + β x) * LEANANC.extend f x +
        ∫ v, w x v * ((LEANANC.extend f x-LEANANC.extend f v)/(|x-v|+ε)) ∂rowMeasure := by
  intro β' g' w
  let β := roughBeta J
  let g := cutoffForcing (fun x v => J (x,v)) χ ω y S
  have hy : y ∈ I := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hyt
    exact ⟨by linarith, by linarith⟩
  have hmβ : Measurable β := roughBeta_measurable hJ
  have hmβb (x) (hx : x ∈ I) : β x ∈ Icc 0 M := roughBeta_bounds hJ hM hx
  have hb (x) (hx : x ∈ I) : |β x| ≤ M := by
    rw [abs_of_nonneg (hmβb x hx).1]
    exact (hmβb x hx).2
  obtain ⟨hm_g,hg⟩ := rough_cutoff_data hJ hM₀ hM hy hS hmχ hmω hχ hω hχ₀
  have hgb (x) (hx : x ∈ I) : |g x| ≤ M/S := by
    rw [abs_of_nonneg (hg x hx).1]
    exact (hg x hx).2
  have hgf (x) (hx : x ∈ I) (hp : 0 < g x) : c*(D/2)^2 ≤ β x := by
    have hsupp : |x-y| ≤ 2*D := by
      by_contra! hh
      simp [g, cutoffForcing, hω₀ _ hh] at hp
    apply roughBeta_lower hJ hM hD hc hlo hhi hfloor hx
    calc
      |x-t| ≤ |x-y|+|y-t| := abs_sub_le _ _ _
      _ ≤ 3*D := by linarith
  have hβ₀ (x) : 0 ≤ β' x := by
    simpa only [reflectedSmooth_const hδ] using
      (reflectedSmooth_mono hδ (x := x) (b := fun _ => 0) (c := β) measurable_const hmβ
        (B := 0) (fun _ _ => abs_zero.le) hb (fun _ _ => (hmβb _ (reflectUnit_mem _)).1))
  have hmg' (x) := reflectedSmooth_forcing_domination hδ hmβ hm_g hmβb hg
    (div_nonneg hM₀ hS.le) (show 0 < c*(D/2)^2 by positivity) hgf x
  have hmK := trimmedVisits_measurable hJ τ
  have hKb (z) (hz : z ∈ I) (v) (hv : v ∈ I) :
      trimmedVisits J τ (z,v) ∈ Icc 0 M :=
    let h := trimmedVisits_bounds τ (hM (z,v) ⟨hz,hv⟩).1
    ⟨h.1,h.2.trans (hM (z,v) ⟨hz,hv⟩).2⟩
  have hKabs (v) (hv : v ∈ I) (z) (hz : z ∈ I) : |trimmedVisits J τ (z,v)| ≤ M := by
    rw [abs_of_nonneg (hKb z hz v hv).1]
    exact (hKb z hz v hv).2
  have hKm (v : ℝ) : Measurable (fun z : ℝ => trimmedVisits J τ (z,v)) :=
    hmK.comp (measurable_id.prodMk measurable_const)
  have hKx (v) (hv : v ∈ I) : ContinuousOn (fun x => w x v) I :=
    ((reflectedSmooth_contDiff (n := 0) hδ (hKm v) (hKabs v hv)).continuous.mul continuous_const).continuousOn
  have hKv (x) : AEMeasurable (w x) rowMeasure :=
    ((reflectedSmooth_measurable_partner hmK x).mul
      (continuous_id.mul (continuous_const.sub continuous_id)).measurable).aemeasurable
  have hw (x) (_ : x ∈ I) (v) (hv : v ∈ I) : w x v ∈ Icc 0 M := by
    have hK (z) (hz : z ∈ I) := hKb z hz v hv
    have hl := reflectedSmooth_mono hδ (x := x) (b := fun _ => 0)
      measurable_const (hKm v) (B := 0) (fun _ _ => abs_zero.le) (hKabs v hv)
      (fun _ _ => (hK _ (reflectUnit_mem _)).1)
    have hu := reflectedSmooth_mono hδ (x := x) (c := fun _ => M)
      (hKm v) measurable_const (C := |M|) (hKabs v hv) (fun _ _ => le_rfl)
      (fun _ _ => (hK _ (reflectUnit_mem _)).2)
    rw [reflectedSmooth_const hδ] at hl hu
    have hq₀ : 0 ≤ GW.q v := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
    have hq₁ : GW.q v ≤ 1 :=
      (mul_le_of_le_one_right hv.1 (by linarith [hv.1] : 1-v ≤ 1)).trans hv.2
    exact ⟨mul_nonneg hl hq₀, (mul_le_of_le_one_right hl hq₁).trans hu⟩
  exact measurable_ridge_resolvent hτ hε hM₀ (by positivity)
    (fun x _ => hβ₀ x)
    (reflectedSmooth_contDiff (n := 0) hδ hmβ hb).continuous.continuousOn
    (reflectedSmooth_contDiff (n := 0) hδ hm_g hgb).continuous.continuousOn
    (fun x _ => hmg' x) hKx (fun x _ => hKv x) hw

#print axioms smallRowCutoff_lipschitz
#print axioms trimmedVisits_measurable
#print axioms roughBeta_measurable
#print axioms roughBeta_bounds
#print axioms roughBeta_lower
#print axioms rough_cutoff_data
#print axioms reflected_rough_ridge_height

end GW.LEANFULLC
