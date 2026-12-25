import GW.LEANFULLC.RemovedRate
import GW.LEANFULLC.RemovedPairing
import GW.LEANFULLC.RemovedDistance

/-! Apply the removed-pair estimate to the actual error and test on the
two preliminary fitting balls. -/

open Filter Set MeasureTheory
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANANC (rowMeasure)
private abbrev I := LEANANC.unitInterval
open private visit_q_bounds visit_q_measurable from GW.LEANFULLC.JumpDisplacement

private theorem visit_q_abs_sub_le {x v : ℝ} (hx : x ∈ I) (hv : v ∈ I) :
    |GW.q x-GW.q v| ≤ |x-v| := by
  rw [show GW.q x-GW.q v = (x-v)*(1-(x+v)) by unfold GW.q; ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
    ⟨by linarith only [hx.2,hv.2],by linarith only [hx.1,hv.1]⟩)

private theorem sqrt_sum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

set_option maxHeartbeats 600000 in
theorem rough_removed_uniform_bound {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x v, J (x,v) = J (v,x)) {M C d γ F A B : ℝ}
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hC : 0 ≤ C) (hd : 0 < d) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hreg : ∀ x ∈ I, ∀ v ∈ I, ∀ w ∈ I, |x-v| ≤ 2*d → |x-w| ≤ 2*d →
      |J (x,v)-J (x,w)| ≤ C * |v-w| ^ γ) :
    ∃ m : ℝ → ℝ, Tendsto m atTop (𝓝 0) ∧ ∀ᶠ n : ℝ in atTop,
      let α := γ/(1+γ)
      let P := 1+768/(α*γ)
      let ξ := 1/(12*P)
      let S := n^(-ξ)
      let τ := S^(8/α)
      let δ := τ^(8/γ)
      let ε := δ^(4 : ℕ)
      let H := Real.log (2/ε)
      let h := n^(-1/3 : ℝ)
      let b := B*h*(Real.log n)^(1/6 : ℝ)
      ∀ {u e : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L u →
        (∀ x ∈ I, |u x| ≤ F/S) → (L : ℝ) ≤ A*(1+H)/(S*(τ*δ)) →
        Measurable e → (∃ B₀ : ℝ, ∀ x ∈ I, |e x| ≤ B₀) →
        MemLp (fun x => e x*Real.sqrt (pooledRowMass J x)) 2 rowMeasure →
        Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure) ≤ Real.sqrt 2*b →
        (∫ p : ℝ × ℝ, J p*(e p.1-e p.2)^2/(|p.1-p.2|+|e p.1-e p.2|)
          ∂rowMeasure.prod rowMeasure) ≤ 32*b^2 →
        |∫ p : ℝ × ℝ, removedVisits J τ p*((u p.1-u p.2)/|p.1-p.2|)*(e p.1*GW.q p.2)
          ∂rowMeasure.prod rowMeasure| / h ≤ m n := by
  let α := γ/(1+γ)
  let P := 1+768/(α*γ)
  let ξ := 1/(12*P)
  have hα : 0 < α := by dsimp [α]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  let D := Real.sqrt ((1+C)*(4*A^2+16*F^2)+8*F^2/d)
  let B₁ := Real.sqrt 32*B
  let B₂ := Real.sqrt 2*B
  let R := A^2*(Real.sqrt (2*M)*B₂)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K₁ := B₁*D/2+F*B₂
  let K₂ := B₁*Real.sqrt R/2
  refine ⟨_, rough_removed_normalized_majorant (γ := γ) hξ K₁ K₂, ?_⟩
  have hsmall : ∀ᶠ n : ℝ in atTop, n^((-ξ)*(8/α)*(1/(1+γ))) < d := by
    have hp : 0 < -((-ξ)*(8/α)*(1/(1+γ))) :=
      neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hξ) (by positivity))
        (by positivity))
    have ht := (tendsto_rpow_neg_atTop hp).eventually_lt_const hd
    simpa only [neg_neg] using ht
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsmall] with n hn hnsmall
  intro α' P' ξ' S τ δ ε H h b u e L hu huF hL he heB heLp heE hmid
  obtain ⟨B₀,hB₀⟩ := heB
  have hn₀ : 0 < n := zero_lt_one.trans hn
  have hS : 0 < S := Real.rpow_pos_of_pos hn₀ _
  have hS₁ : S ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn.le (neg_nonpos.mpr hξ.le)
  obtain ⟨hτ,hδ,hε,hε₁,_⟩ := rough_smoothing_scales hS hS₁ hγ
  obtain ⟨_,hτS,_,hscale⟩ := rough_removed_slope_scales hS hS₁ hγ hγ₁
  have hτ₁ : τ ≤ 1 := hτS.trans (pow_le_one₀ hS.le hS₁)
  have hr : τ^(1/(1+γ) : ℝ) ≤ d := by
    change ((n^(-ξ))^(8/α))^(1/(1+γ) : ℝ) ≤ _
    rw [← Real.rpow_mul hn₀.le, ← Real.rpow_mul hn₀.le]
    exact hnsmall.le
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  let Q := 1+H
  let ell := (Real.log n)^(1/6 : ℝ)
  have hQ : 1 ≤ Q := by dsimp only [Q]; linarith
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hell : 0 ≤ ell := Real.rpow_nonneg (Real.log_nonneg hn.le) _
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hnorm : S^(-P) = n^(1/12 : ℝ) := by
    change (n^(-ξ))^(-P) = _
    rw [← Real.rpow_mul hn₀.le]
    congr 1
    dsimp only [ξ]
    field_simp [hP.ne']
    ring
  have hL' : (L : ℝ) ≤ A*Q*n^(1/12 : ℝ) := calc
    _ ≤ A*Q*(1/(S*(τ*δ))) := hL.trans_eq (by ring)
    _ ≤ A*Q*S^(-P) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by rw [hnorm]
  let U := ((1+C)*τ^α)*(2*((L : ℝ)*ε)^2+8*(F/S)^2)*(2*H) +
    (4*(F/S)^2/d)*(2*τ)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let W := B₁*h*ell
  let E := B₂*h*ell
  have hW : 0 ≤ W := by positivity
  have hE : 0 ≤ E := by positivity
  have hm : (∫ p : ℝ × ℝ, J p*(e p.1-e p.2)^2/(|p.1-p.2|+|e p.1-e p.2|)
      ∂rowMeasure.prod rowMeasure) ≤ W^2 := by
    refine hmid.trans_eq ?_
    have hw : W = Real.sqrt 32*b := by dsimp only [W, B₁, b, ell]; ring
    rw [hw, mul_pow (Real.sqrt 32) b, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  have hE' : Real.sqrt (∫ x, (e x*Real.sqrt (pooledRowMass J x))^2 ∂rowMeasure) ≤ E := by
    refine heE.trans_eq ?_
    dsimp only [E, B₂, b, ell]; ring
  have hDtest : Real.sqrt U ≤ D*(Q^2*S^3) :=
    rough_removed_distance_majorant hS hS₁ hγ hγ₁ L.coe_nonneg hA hF hC hd hL
  have hRineq : (L : ℝ)^2*(Real.sqrt (2*M)*E) ≤
      R*(Q^2*(ell*n^(-1/6 : ℝ))) := calc
    _ ≤ (A*Q*n^(1/12 : ℝ))^2*(Real.sqrt (2*M)*E) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ L.coe_nonneg hL' 2) (by positivity)
    _ = _ := by
      have heq : (n^(1/12 : ℝ))^2*h = n^(-1/6 : ℝ) := by
        change (n^(1/12 : ℝ))^2*n^(-1/3 : ℝ) = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀.le, ← Real.rpow_add hn₀]
        norm_num
      dsimp only [E,R]
      calc
        _ = A^2*(Real.sqrt (2*M)*B₂)*(Q^2*(ell*((n^(1/12 : ℝ))^2*h))) := by ring
        _ = _ := by rw [heq]
  have hpair := removed_pairing_le (U := U) hJ hsym he visit_q_measurable hu hcap hτ hB₀
    (fun v hv => (abs_of_nonneg (visit_q_bounds hv).1).trans_le (visit_q_bounds hv).2)
    (fun _ hx _ hv => visit_q_abs_sub_le hx hv) huF hW heLp hE' hm
    (removedVisits_distance_energy hJ hcap hsym hC hγ.le hd hreg hτ hτ₁ hr hε hε₁ hu huF)
  have hroot : Real.sqrt (U+(L : ℝ)^2*(Real.sqrt (2*M)*E)) ≤
      D*(Q^2*S^3)+Real.sqrt (R*(Q^2*(ell*n^(-1/6 : ℝ)))) :=
    (sqrt_sum_le hU (by positivity)).trans (add_le_add hDtest (Real.sqrt_le_sqrt hRineq))
  have hτroot := (rough_cutoff_scale_inequalities hS hS₁ hγ hγ₁).2.2.2.2
  have hterm : 2*(F/S)*(Real.sqrt τ*E) ≤ 2*F*E*(Q^2*S^3) := calc
    _ = 2*F*E*(Real.sqrt τ/S) := by ring
    _ ≤ 2*F*E*S^3 := mul_le_mul_of_nonneg_left hτroot (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hQ))
      (by positivity)
  refine (div_le_div_of_nonneg_right (hpair.trans
    (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hroot hW) hterm) (by norm_num))) hh.le).trans_eq ?_
  change (_ : ℝ) = K₁*ell*(Q^2*S^3)+K₂*Real.sqrt (Q^2*(ell^3*n^(-1/6 : ℝ)))
  have hrw : ell*Real.sqrt (R*(Q^2*(ell*n^(-1/6 : ℝ)))) =
      Real.sqrt R*Real.sqrt (Q^2*(ell^3*n^(-1/6 : ℝ))) := by
    rw [Real.sqrt_mul hR, mul_left_comm]
    apply congrArg (fun z : ℝ => Real.sqrt R*z)
    calc
      _ = Real.sqrt (ell^2)*Real.sqrt (Q^2*(ell*n^(-1/6 : ℝ))) := by rw [Real.sqrt_sq hell]
      _ = _ := by rw [← Real.sqrt_mul (sq_nonneg ell)]; congr 1; ring
  calc
    _ = K₁*ell*(Q^2*S^3)+(B₁/2)*(ell*Real.sqrt (R*(Q^2*(ell*n^(-1/6 : ℝ))))) := by
      dsimp only [W,E,K₁]
      field_simp [hh.ne']
      ring
    _ = _ := by rw [hrw]; dsimp only [K₂]; ring

#print axioms rough_removed_uniform_bound

end GW.LEANFULLC
