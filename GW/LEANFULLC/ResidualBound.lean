import GW.LEANFULLC.JumpDisplacement
import GW.LEANFULLC.ForcingDisplacement
import GW.LEANFULLC.RetainedRowEnergy

/-! The residual in (R7) uses the original multiplier and forcing and
restores the singular denominator. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval)
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval
open private smoothedVisits smoothedVisits_bounds visit_q_bounds visit_q_measurable
  from GW.LEANFULLC.JumpDisplacement

noncomputable def roughResidual (J : ℝ × ℝ → ℝ) (τ : ℝ) (u g : ℝ → ℝ) (x : ℝ) : ℝ :=
  roughBeta J x*u x + roughJump (trimmedVisits J τ) u 0 x - g x

theorem roughResidual_measurable {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {τ : ℝ} {u g : ℝ → ℝ} (hu : Measurable u) (hg : Measurable g) :
    Measurable (roughResidual J τ u g) :=
  (((roughBeta_measurable hJ).mul hu).add
    (roughJump_measurable (trimmedVisits_measurable hJ τ) hu 0)).sub hg

theorem roughResidual_small_row {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M t y D c S τ x : ℝ}
    {u χ ω : ℝ → ℝ} (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hD : 0 < D) (hc : 0 < c) (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hx : x ∈ I) (hy : |y-t| ≤ D) (hm : pooledRowMass J x ≤ τ)
    (hτ : 0 < τ) (hsmall : τ < c*(D/2)^2) (hω : ∀ d, 2*D < d → ω d = 0) :
    roughResidual J τ u (cutoffForcing (fun x v => J (x,v)) χ ω y S) x =
      roughBeta J x*u x := by
  have hg := rough_small_row_forcing_zero (χ := χ) (S := S) hJ hsym hM hD hc hlo hhi
    hfloor hx hy hm hsmall hω
  simp [roughResidual, hg, roughJump, trimmedVisits_zero_row hτ hm]

theorem roughResidual_abs_le {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {f u g : ℝ → ℝ} {x M F δ τ ε : ℝ} {L : ℝ≥0}
    (hx : x ∈ I) (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hτ : 0 < τ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hf : LipschitzWith L f) (hu : LipschitzWith L u)
    (hfb : |f x| ≤ F) (hclose : ∀ y ∈ I, |u y-f y| ≤ (L : ℝ)*ε)
    (heq : reflectedSmooth δ g x = (τ + reflectedSmooth δ (roughBeta J) x)*f x +
      roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x) :
    |roughResidual J τ u g x| ≤
      τ*F + F* |roughBeta J x-reflectedSmooth δ (roughBeta J) x| +
      |roughJump (trimmedVisits J τ) f ε x -
        roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x| +
      |reflectedSmooth δ g x-g x| +
      (M+6*M*Real.log (2/ε))*(L : ℝ)*ε := by
  let K := trimmedVisits J τ
  let B := smoothedVisits δ K
  let w (v : ℝ) := K (x,v)*GW.q v
  let β := roughBeta J x
  let βδ := reflectedSmooth δ (roughBeta J) x
  let gδ := reflectedSmooth δ g x
  have hwm : Measurable w :=
    ((trimmedVisits_measurable hJ τ).comp (measurable_const.prodMk measurable_id)).mul
      visit_q_measurable
  have hwb (v) (hv : v ∈ I) : |w v| ≤ M := by
    have h := trimmedVisits_bounds τ (hM (x,v) ⟨hx,hv⟩).1
    have hq := visit_q_bounds hv
    rw [show |w v| = K (x,v)*GW.q v from abs_of_nonneg (mul_nonneg h.1 hq.1)]
    exact (mul_le_of_le_one_right h.1 hq.2).trans (h.2.trans (hM _ ⟨hx,hv⟩).2)
  have hj : |roughJump K u 0 x-roughJump K f ε x| ≤ 6*M*L*ε*Real.log (2/ε) := by
    simpa only [roughJump, add_zero] using
      rough_jump_smoothing_error hx hε hε₁ hM₀ hwm hwb hf hu hclose
  have hβ := roughBeta_bounds hJ hM hx
  have hm : |β*(u x-f x)| ≤ M*((L : ℝ)*ε) := by
    rw [abs_mul, abs_of_nonneg hβ.1]
    exact mul_le_mul hβ.2 (hclose x hx) (abs_nonneg _) hM₀
  have hr : roughResidual J τ u g x =
      (-(τ*f x)+(β-βδ)*f x) +
        (roughJump K f ε x-roughJump B f ε x) + (gδ-g x) +
        (β*(u x-f x)+(roughJump K u 0 x-roughJump K f ε x)) := by
    rw [show gδ = (τ+βδ)*f x+roughJump B f ε x from heq]
    dsimp only [roughResidual, K, β]
    ring
  have hfirst : |-(τ*f x)+(β-βδ)*f x| ≤ τ*F+F* |β-βδ| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg hτ.le]
      exact mul_le_mul_of_nonneg_left hfb hτ.le
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hfb (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hleft : |(-(τ*f x)+(β-βδ)*f x)+(roughJump K f ε x-roughJump B f ε x)+(gδ-g x)| ≤
      τ*F+F* |β-βδ| + |roughJump K f ε x-roughJump B f ε x| + |gδ-g x| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hfirst le_rfl)) le_rfl)
  have hright : |β*(u x-f x)+(roughJump K u 0 x-roughJump K f ε x)| ≤
      (M+6*M*Real.log (2/ε))*(L : ℝ)*ε := calc
    _ ≤ M*((L : ℝ)*ε)+6*M*L*ε*Real.log (2/ε) :=
      (abs_add_le _ _).trans (add_le_add hm hj)
    _ = _ := by ring
  rw [hr]
  exact (abs_add_le _ _).trans (add_le_add hleft hright)

set_option maxHeartbeats 600000 in
/-- Combine the (R7) terms once the jump and forcing displacement
bounds have been supplied. -/
theorem roughResidual_integral_sq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {f u g : ℝ → ℝ} {M F δ τ ε G : ℝ} {L : ℝ≥0}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hδ : 0 < δ) (hτ : 0 < τ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hF : 0 ≤ F) (hf : LipschitzWith L f) (hu : LipschitzWith L u) (hg : Measurable g)
    (hfb : ∀ x ∈ I, |f x| ≤ F) (hclose : ∀ y ∈ I, |u y-f y| ≤ (L : ℝ)*ε)
    (hgb : ∀ x ∈ I, |reflectedSmooth δ g x-g x| ≤ G)
    (heq : ∀ x ∈ I, reflectedSmooth δ g x =
      (τ + reflectedSmooth δ (roughBeta J) x)*f x +
      roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x) :
    let β := fun x => roughBeta J x - reflectedSmooth δ (roughBeta J) x
    let R := fun x => roughJump (trimmedVisits J τ) f ε x -
      roughJump (smoothedVisits δ (trimmedVisits J τ)) f ε x
    let B := τ*F+G+(M+6*M*Real.log (2/ε))*(L : ℝ)*ε
    MemLp R 2 rowMeasure →
    MemLp (roughResidual J τ u g) 2 rowMeasure ∧
      (∫ x, roughResidual J τ u g x ^ 2 ∂rowMeasure) ≤
        3*(B^2 + F^2*(∫ x, β x ^ 2 ∂rowMeasure) + ∫ x, R x ^ 2 ∂rowMeasure) := by
  intro β R B hR
  have hβm := roughBeta_measurable hJ
  have hβb (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : roughBeta J p.1 ∈ Icc 0 M :=
    roughBeta_bounds hJ hM hp.1
  have hβδm : Measurable (reflectedSmooth δ (roughBeta J)) :=
    (reflectedSmooth_contDiff (n := 0) hδ hβm (fun x hx => by
      have h := roughBeta_bounds hJ hM hx
      exact (abs_of_nonneg h.1).trans_le h.2)).continuous.measurable
  have hβm' : Measurable β := hβm.sub hβδm
  have hβL : MemLp β 2 rowMeasure := by
    apply MemLp.of_bound hβm'.aestronglyMeasurable M
    refine ae_mem_interval.mono fun x hx => ?_
    have h := roughBeta_bounds hJ hM hx
    have h' : reflectedSmooth δ (roughBeta J) x ∈ Icc 0 M :=
      smoothedVisits_bounds (hβm.comp measurable_fst) hβb hδ hx
    rw [Real.norm_eq_abs]
    change |roughBeta J x-reflectedSmooth δ (roughBeta J) x| ≤ M
    exact abs_le.mpr ⟨by linarith [h.1,h'.2],by linarith [h.2,h'.1]⟩
  have hB : 0 ≤ B := by
    have hG := (abs_nonneg _).trans (hgb 0 (by simp [LEANANC.unitInterval]))
    have hH : 0 ≤ Real.log (2/ε) := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
    dsimp [B]
    positivity
  have hm : Measurable (roughResidual J τ u g) := roughResidual_measurable hJ hu.continuous.measurable hg
  have hp (x) (hx : x ∈ I) : |roughResidual J τ u g x| ≤ B+F* |β x| + |R x| := by
    have h := roughResidual_abs_le hJ hx hM₀ hM hτ hε hε₁ hf hu (hfb x hx) hclose (heq x hx)
    dsimp only [B, β, R]
    linarith [hgb x hx]
  have hdom : MemLp (fun x => B+F* |β x| + |R x|) 2 rowMeasure := by
    have hβA : MemLp (fun x => |β x|) 2 rowMeasure :=
      hβL.norm.ae_eq (ae_of_all _ fun _ => Real.norm_eq_abs _)
    have hRA : MemLp (fun x => |R x|) 2 rowMeasure :=
      hR.norm.ae_eq (ae_of_all _ fun _ => Real.norm_eq_abs _)
    exact ((memLp_const B).add (hβA.const_mul F)).add hRA
  refine ⟨hdom.of_le hm.aestronglyMeasurable (ae_mem_interval.mono fun x hx => ?_), ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact hp x hx
  have hβi := (memLp_two_iff_integrable_sq hβm'.aestronglyMeasurable).mp hβL
  have hRi := (memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mp hR
  have hunit : (∫ _ : ℝ, B^2 ∂rowMeasure) = B^2 := by
    simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
  calc
    _ ≤ ∫ x, 3*(B^2+F^2*(β x)^2+(R x)^2) ∂rowMeasure := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((integrable_const (B^2)).add (hβi.const_mul (F^2))).add hRi |>.const_mul 3)
      refine ae_mem_interval.mono fun x hx => ?_
      change (roughResidual J τ u g x)^2 ≤ 3*(B^2+F^2*(β x)^2+(R x)^2)
      rw [← sq_abs (roughResidual J τ u g x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hp x hx) 2).trans (by
        rw [← sq_abs (β x), ← sq_abs (R x), ← mul_pow F]
        nlinarith [sq_nonneg (B-F* |β x|),sq_nonneg (B-|R x|),sq_nonneg (F* |β x| - |R x|)])
    _ = _ := by
      have hBβ : Integrable (fun x => B^2+F^2*(β x)^2) rowMeasure :=
        (integrable_const (B^2)).add (hβi.const_mul (F^2))
      rw [integral_const_mul, integral_add hBβ hRi,
        integral_add (integrable_const (B^2)) (hβi.const_mul (F^2)), integral_const_mul, hunit]

/-- Apply the cutoff pairing to the residual of the actual trimmed
operator and the cutoff forcing from S6.3. -/
theorem roughResidual_fitting_pairing {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x))
    {M t y D c S τ E F : ℝ} {u e χ ω : ℝ → ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hD : 0 < D) (hc : 0 < c) (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hy : y ∈ I) (hyt : |y-t| ≤ D) (hS : 0 < S) (hτ : 0 < τ)
    (hsmall : τ < c*(D/2)^2) (hF : 0 ≤ F) (hu : Measurable u)
    (huf : ∀ x ∈ I, |u x| ≤ F) (hem : Measurable e)
    (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ₀ : ∀ d ∈ I, χ d = 0) (hω₀ : ∀ d, 2*D < d → ω d = 0) :
    let m := pooledRowMass J
    let g := cutoffForcing (fun x v => J (x,v)) χ ω y S
    let R := roughResidual J τ u g
    MemLp (fun x => e x*Real.sqrt (m x)) 2 rowMeasure →
    MemLp R 2 rowMeasure →
    Real.sqrt (∫ x, (e x*Real.sqrt (m x))^2 ∂rowMeasure) ≤ E →
    Integrable (fun x => e x*R x) rowMeasure ∧
      |∫ x, e x*R x ∂rowMeasure| ≤
        F*E*Real.sqrt τ + E*Real.sqrt (∫ x, R x^2 ∂rowMeasure)/Real.sqrt τ := by
  intro m g R he hR hE
  have hm : Measurable m :=
    measurable_const.mul (hJ.stronglyMeasurable.integral_prod_left' (μ := rowMeasure)).measurable
  have hg : Measurable g :=
    (rough_cutoff_data hJ hM₀ hM hy hS hmχ hmω hχ hω hχ₀).1
  exact rough_residual_pairing hm (roughBeta_measurable hJ) hem hu
    (roughResidual_measurable hJ hu hg) hF hτ
    (fun x hx => ⟨(roughBeta_bounds hJ hM hx).1, roughBeta_le_pooledRowMass hJ hsym hM hx⟩)
    huf he hR hE
    (fun x hx hmx => roughResidual_small_row hJ hsym hM hD hc hlo hhi hfloor
      hx hyt hmx hτ hsmall hω₀)

#print axioms roughResidual_measurable
#print axioms roughResidual_small_row
#print axioms roughResidual_abs_le
#print axioms roughResidual_integral_sq
#print axioms roughResidual_fitting_pairing

end GW.LEANFULLC
