import GW.LEANFULLC.StartingIdentity
import GW.LEANFULLC.RemovedUniform
import GW.LEANFULLC.ResidualWitness
import GW.LEANFULLC.ScoreRate
import GW.LEANFULLC.RoughSampling
import GW.LEANFULLC.AnchorMoment

/-! Use the same fit and the same (R6) test throughout (R3) and (R7)–(R9). -/

open Filter Set MeasureTheory
open scoped NNReal Topology ContDiff

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANINT9
open LEANANCH (cutoffForcing)
private abbrev I := LEANANC.unitInterval

set_option maxHeartbeats 650000 in
theorem rough_starting_moment_uniform
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M A C γ d t D c B : ℝ}
    (hM : 0 ≤ M) (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hd : 0 < d)
    (hD : 0 < D) (hDd : D ≤ d) (hc : 0 < c) (hB : 0 ≤ B)
    (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ A*s^γ)
    (hreg : ∀ x ∈ I, ∀ z ∈ I, ∀ v ∈ I, |x-v| ≤ 2*d → |z-v| ≤ 2*d →
      |J (x,v)-J (z,v)| ≤ C*|x-z|^γ)
    {χ η : ℝ → ℝ} {Lχ Lη : ℝ≥0} (hlχ : LipschitzWith Lχ χ) (hlη : LipschitzWith Lη η)
    (hχ : ∀ s, χ s ∈ I) (hη : ∀ s, η s ∈ I)
    (hχ₀ : ∀ s ∈ I, χ s = 0) (hη₀ : ∀ s, 2*D < s → η s = 0) :
    let α := γ/(1+γ)
    let P := 1+768/(α*γ)
    let ξ := 1/(12*P)
    ∃ m : ℝ → ℝ, Tendsto m atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∀ row : Sample n, RectangleCounts μ row → ∀ F ∈ fits row,
      weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
      (∫ p in I ×ˢ I, J p * middleEnergy F p) ≤ 32 * preliminaryRadius B n ^ 2 →
      ∀ y ∈ Icc (t-D) (t+D),
        |cutoffMoment J χ η F y ((n : ℝ)^(-ξ))| / ((n : ℝ)^(-1/3 : ℝ)) ≤ m n := by
  intro α P ξ
  have hα : 0 < α := by dsimp [α]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨K,U,hK,hU,htest⟩ := rough_ridge_residual_pairing hJ hsym hM hcap hA hC hγ hγ₁ hd
    hDd hD hc hlo hhi hfloor hshift hreg hlχ hlη hχ hη hχ₀ hη₀
  let F₀ := M/(c*(D/2)^2)
  have hF₀ : 0 ≤ F₀ := by dsimp [F₀]; positivity
  obtain ⟨m,hm,hremoved⟩ := rough_removed_uniform_bound hJ hsym hcap hC hd hγ hγ₁
    hF₀ hU hB (fun x hx v hv w hw hxv hxw => by
      rw [hsym x v, hsym x w]
      exact hreg v hv w hw x hx (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]))
  have hscore := (rough_weak_score_normalized_majorant hP B).const_mul (2571*U)
  rw [mul_zero] at hscore
  have hlim := (hscore.add (rough_residual_normalized_majorant (γ := γ) hξ K (Real.sqrt 2*B))).add hm
  simp only [zero_add] at hlim
  refine ⟨_, hlim, ?_⟩
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hS_small := tendsto_rpow_neg_atTop hξ
  filter_upwards [eventually_ge_atTop (2 : ℕ), hN.eventually hremoved,
    (hS_small.comp hN).eventually_lt_const hd,
    (hS_small.comp hN).eventually_lt_const (show 0 < c*(D/2)^2 by positivity)]
    with n hn hremoved hSd hSc
  intro row hrect F hfit hball hmid y hy
  let S := (n : ℝ)^(-ξ)
  let h := (n : ℝ)^(-1/3 : ℝ)
  let b := preliminaryRadius B n
  let e (x : ℝ) := F x-x
  let τ := S^(8/α)
  let δ := τ^(8/γ)
  let ε := δ^(4 : ℕ)
  let H := Real.log (2/ε)
  let g := cutoffForcing (fun x v => J (x,v)) χ η y S
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hS₀ : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hS₁ : S ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr hξ.le)
  have hyt : |y-t| ≤ D := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨u,L,hu,huF,huL,huC,hu₀,hu₁,hder,hres⟩ :=
    htest hS₀ hS₁ hSd.le hSc hyt
  have he : Measurable e := hfit.1.1.measurable.sub measurable_id
  let E := Real.sqrt 2*b
  obtain ⟨heLp, heE⟩ := rough_pooled_energy_of_weighted_ball μ hJ hsym hμ hM hcap hfit.1 hball
  obtain ⟨hresi,hresb⟩ := hres he heLp heE
  have hder' : 0 ≤ U*S^(-P) := mul_nonneg hU (Real.rpow_nonneg hS₀.le _)
  obtain ⟨hscorei,hscoreb⟩ := rough_weak_score_r3 μ hJ hsym hμ hM hcap hn hrect hfit hball
    huC hu₀ hu₁ hder' hder
  let B₀ := |F 0|+|F 1|+1
  have heB (x : ℝ) (hx : x ∈ I) : |e x| ≤ B₀ := by
    have h₀ := hfit.1.1 hx.1
    have h₁ := hfit.1.1 hx.2
    apply abs_le.mpr
    dsimp only [e,B₀]
    constructor <;> linarith [hx.1, hx.2, neg_abs_le (F 0), le_abs_self (F 1),
      abs_nonneg (F 0), abs_nonneg (F 1)]
  have hmid' : (∫ p : ℝ × ℝ, J p*(e p.1-e p.2)^2/(|p.1-p.2|+|e p.1-e p.2|)
      ∂LEANANC.rowMeasure.prod LEANANC.rowMeasure) ≤ 32*b^2 := by
    rw [LEANANC.rowMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p _ => ?_).le.trans hmid
    have hw : (F p.2-p.2)-(F p.1-p.1) = -(e p.1-e p.2) := by dsimp only [e]; ring
    dsimp only [middleEnergy]
    rw [hw, neg_sq, abs_neg, abs_sub_comm p.2 p.1]
    ring
  have hremoved' := hremoved hu (fun x _ => (abs_of_nonneg (huF x).1).trans_le (huF x).2)
    huL he ⟨B₀,heB⟩ heLp (by simpa only [preliminaryRadius, neg_div] using heE)
    (by simpa only [b, preliminaryRadius, neg_div] using hmid')
  have hid := rough_starting_pairing_identity hJ hcap hu he (show 0 ≤ B₀ by positivity) heB hscorei hresi
  change |∫ x, e x*g x ∂LEANANC.rowMeasure| / h ≤ _
  rw [hid]
  refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)) hh.le).trans ?_
  rw [add_div, add_div]
  refine add_le_add (add_le_add ?_ ?_) hremoved'
  · refine (div_le_div_of_nonneg_right hscoreb hh.le).trans_eq ?_
    dsimp only [b, preliminaryRadius, h, S, ξ]
    simp only [neg_div]
    ring
  · refine (div_le_div_of_nonneg_right hresb hh.le).trans_eq ?_
    dsimp only [E, b, preliminaryRadius, h, S, τ, δ, ε, H]
    field_simp [hh.ne']
    ring

#print axioms rough_starting_moment_uniform

end GW.LEANFULLC
