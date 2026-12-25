import GW.LEANFULLC.CombEarlyAnchorLog
import GW.LEANFULLC.CombEarlySignedMean
import GW.LEANFULLC.CombEarlyRetainedPairing
import GW.LEANFULLD.CombWitness

/-! The fixed-anchor sign (S10.16) and the exact threshold in Theorem 8. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANJ4A
open LEANQR (symmetricRow)
open GW.LEANFULLD (CombAnchor S10_16 combSchedule)

noncomputable section

private theorem eventual_comb_signed_errors {D : CombDesign} (hD : D.allowed)
    {P K W δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop,
      let n := (D.n j:ℝ)
      let a := D.a j
      let h := n^(-1/3:ℝ)
      W*K*D.length j ≤ δ ∧
      W*(n^(-(2:ℤ))/2) ≤ δ*a*h ∧ P*n^(-6/1000:ℝ) ≤ δ*a := by
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ((strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop)
  have hl := ((comb_mass_summable hD).1.tendsto_atTop_zero.div_const 4).const_mul (W*K)
  let β := -(1/1000:ℝ)+(-1/3)
  have ht := ((tendsto_rpow_neg_atTop (by norm_num [β] : 0 < 2+β)).comp hcast).const_mul (W/2)
  have hp := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/1000)).comp hcast).const_mul P
  filter_upwards [hl.eventually_le_const (by simpa only [zero_div,mul_zero] using hδ),
    ht.eventually_le_const (by simpa only [mul_zero] using hδ),
    hp.eventually_le_const (by simpa only [mul_zero] using hδ)] with j hl ht hp
  intro n a h
  have hn₀ : 0 < n := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have ha : n^(-(1/1000:ℝ)) ≤ a := (hseq j).1
  have hh : 0 ≤ h := Real.rpow_nonneg hn₀.le _
  refine ⟨hl,?_,?_⟩
  · have hta : n^β ≤ a*h := by
      rw [show n^β = n^(-(1/1000:ℝ))*h by dsimp only [β,h]; rw [Real.rpow_add hn₀]]
      exact mul_le_mul_of_nonneg_right ha hh
    have hpow : n^(-(2:ℤ)) = n^β*n^(-(2+β)) := by
      rw [← Real.rpow_intCast,← Real.rpow_add hn₀]
      congr 1
      push_cast
      ring
    rw [hpow, show W*(n^β*n^(-(2+β))/2) = (W/2*n^(-(2+β)))*n^β by ring]
    exact ((mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hn₀.le _)).trans
      (mul_le_mul_of_nonneg_left hta hδ.le)).trans_eq (by ring)
  · rw [show (-6/1000:ℝ) = -(5/1000:ℝ)+(-(1/1000:ℝ)) by norm_num,
      Real.rpow_add hn₀, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn₀.le _)).trans
      (mul_le_mul_of_nonneg_left ha hδ.le)

set_option maxHeartbeats 1400000 in
/-- The cutoff uses Track D's fixed anchor, with a positive coefficient
chosen independently of the allotted exception probability. -/
theorem comb_signed_anchor {D : CombDesign} (hD : D.allowed) {t : ℝ} (A : CombAnchor t)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (d : Observation) : S10_16 D t A.radius A.inner A.outer μ := by
  obtain ⟨c,hc,hsign⟩ := eventual_comb_early_signed_mean hD μ hμ d
  obtain ⟨q,hq,hmin⟩ := comb_regularized_inverse_mass_minimum hD 1
  let r := q*(D.kappa/1000)
  let δ := r*c/8
  let N := D.kappa+D.kappa*A.innerBound+D.kappa*A.outerBound
  let W := (25*(2/D.peakWidth))*(D.kappa/10)
  have hκ := comb_kappa_pos hD
  have hwidth := hD.2.2.2.2.2.1
  have hN : 0 ≤ N := by
    have := A.innerBound_nonneg
    have := A.outerBound_nonneg
    dsimp only [N]
    positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨r*c/2,by positivity,?_⟩
  intro ε hε
  have hqε : 0 < ε/3 := by positivity
  obtain ⟨B,hB,hball⟩ := eventual_comb_return_initial_ball hD μ hμ d hqε
  obtain ⟨K,_,hslab⟩ := eventual_comb_return_slab_rate hD μ hμ d hqε
  obtain ⟨P,hP,hpair⟩ := comb_pairing_rate hD 1 hB.le hκ.le hN
  have hseq := hD.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : Tendsto D.n atTop atTop :=
    (strictMono_nat_of_lt_succ fun j => (hseq j).2.2.2.1).tendsto_atTop
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
  have hE : ENNReal.ofReal (ε/3) + (ENNReal.ofReal (ε/3)+ENNReal.ofReal (ε/3)) =
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hqε.le hqε.le,← ENNReal.ofReal_add hqε.le (by positivity)]
    congr 1
    ring
  filter_upwards [hsign (ε/3) hqε,hn.eventually hball,hn.eventually hslab,hn.eventually hpair,
    hn.eventually (eventual_comb_early_anchor_log hD A),hlog,eventual_comb_signed_errors hD
      (P := P) (K := K) (W := W) hδ] with j hs hb hslab hp hanchor hlog herr
  intro n h₀ S₀
  simp only [h₀,S₀,neg_div]
  let h := (n:ℝ)^(-1/3:ℝ)
  let S := (n:ℝ)^(-1/1000:ℝ)
  let a := D.a j
  let L := Real.log n
  let Q := combEarlyStripLaw D j
  let Γ := combEarlyRetainedLaw D j
  let V := Icc (D.start j) (combReturnEnd D)
  let η := (n:ℝ)^(-3/100:ℝ)
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.2 (comb_stage_positive hD j).2
  have ha : 0 < a := (comb_stage_positive hD j).1
  have hh : 0 < h := Real.rpow_pos_of_pos hn₀ _
  have hη : 0 < η := Real.rpow_pos_of_pos hn₀ _
  have hL₁ : 1 ≤ L := hlog
  have hL : 0 ≤ L := zero_le_one.trans hL₁
  have hj := comb_construction_stage hD j
  refine (hs.union (hb.union (hslab j hj.1 hj.2))).mono hE.le ?_
  intro w hw F hF y hy
  let e u := F u-u
  let g x := anchorProfile D.kappa A.inner A.outer S |x-y|
  obtain ⟨hg,hGlo,hGhi,hgc,dg,hdgc,hdg⟩ := hanchor y hy
  obtain ⟨v,hv,hvEq,hvFit⟩ := hp j hj.2 hgc hdgc (fun x hx => (hdg x hx).1)
    (fun x hx => (hg x hx).2) (fun x hx => (hdg x hx).2)
  have hvFit' := hvFit μ hμ hw.2.1.1 hF (by
    simpa only [preliminaryRadius,neg_div] using (hw.2.1.2 F hF).1)
  let Ψ := combLinkTest (combCoreLaw 1) (D.peakAt 1) v
  have hpair : |(∫ x, e x*g x ∂combCoreLaw 1) - (∫ u, e u*Ψ u ∂Γ)| ≤
      P*(h*(n:ℝ)^(-6/1000:ℝ)) := by
    simpa only [compl_compl,combEarlyRetainedLaw,Γ,e,g,Ψ,V,n,h,S] using hvFit'
  obtain ⟨hv₀,hvM,hvmin⟩ := hmin Vᶜ hη (fun x hx => (hg x hx).1) hv hvEq
  have hG₀ : 0 ≤ ∫ x, g x ∂combCoreLaw 1 :=
    integral_nonneg_of_ae ((comb_core_ae 1).mono fun x hx => (hg x hx).1)
  have hψ : r*L ≤ Ψ (combEarlyStageCentre D j) := by
    calc
      _ = q*((D.kappa/1000)*L) := by dsimp only [r]; ring
      _ ≤ q*(∫ x, g x ∂combCoreLaw 1) := mul_le_mul_of_nonneg_left hGlo hq.le
      _ ≤ _ := comb_early_link_test_lower hD hv (mul_nonneg hq.le hG₀) hvmin
        (comb_early_stage_centre_range hD j)
  have hvabs : (∫ x, |v x| ∂combCoreLaw 1) = ∫ x, v x ∂combCoreLaw 1 :=
    integral_congr_ae ((comb_core_ae 1).mono fun x hx => abs_of_nonneg (hv₀ x hx))
  let m := (25*(2/D.peakWidth))*(∫ x, |v x| ∂combCoreLaw 1)
  have hm : m ≤ W*L := by
    have hM := hvM.trans (mul_le_mul_of_nonneg_left hGhi (by norm_num))
    calc
      m = (25*(2/D.peakWidth))*(∫ x, v x ∂combCoreLaw 1) := by dsimp only [m]; rw [hvabs]
      _ ≤ (25*(2/D.peakWidth))*(50*(D.kappa/500*L)) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = W*L := by dsimp only [W]; ring
  have hQe : (∫ u, |e u| ∂Q) ≤ K*a*h :=
    (comb_early_current_abs_error hD j hF.1).trans (hw.2.2 F hF).1
  have hnmean : (∫ u, e u ∂Q) ≤ -(c*a*h) := hw.1 F hF
  have hmain : Ψ (combEarlyStageCentre D j)*(∫ u, e u ∂Q) ≤ -(r*c*L*a*h) :=
    calc
      _ ≤ Ψ (combEarlyStageCentre D j)*(-(c*a*h)) :=
        mul_le_mul_of_nonneg_left hnmean ((mul_nonneg hr.le hL).trans hψ)
      _ ≤ (r*L)*(-(c*a*h)) := mul_le_mul_of_nonpos_right hψ (neg_nonpos.mpr (by positivity))
      _ = _ := by ring
  have hTail : m*(D.length j*(∫ u, |e u| ∂Q)+(n:ℝ)^(-(2:ℤ))/2) ≤ 2*δ*L*a*h := by
    have hℓ : 0 ≤ D.length j := div_nonneg ha.le (by norm_num)
    have hA : 0 ≤ ∫ u, |e u| ∂Q := integral_nonneg (fun _ => abs_nonneg _)
    have h₁ : (W*L)*(D.length j*(∫ u, |e u| ∂Q)) ≤ δ*L*a*h := by
      calc
        _ ≤ (W*L)*(D.length j*(K*a*h)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQe hℓ) (mul_nonneg hW hL)
        _ = (W*K*D.length j)*(L*a*h) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right herr.1 (by positivity)).trans_eq (by ring)
    have h₂ : (W*L)*((n:ℝ)^(-(2:ℤ))/2) ≤ δ*L*a*h := by
      have H : W*((n:ℝ)^(-(2:ℤ))/2) ≤ δ*a*h := herr.2.1
      have H' := mul_le_mul_of_nonneg_right H hL
      linarith only [H']
    refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
    rw [mul_add]
    linarith only [h₁,h₂]
  have hrem : P*(h*(n:ℝ)^(-6/1000:ℝ)) ≤ δ*L*a*h := by
    have H : P*(n:ℝ)^(-6/1000:ℝ) ≤ δ*a := herr.2.2
    have H' := mul_le_mul_of_nonneg_right H hh.le
    have H'' := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (show 0 ≤ a*h by positivity) hL₁) hδ.le
    linarith only [H',H'']
  have hΓ := comb_early_retained_pairing_bound hD j hF.1 hv
  change (∫ u, e u*Ψ u ∂Γ) ≤ _ at hΓ
  rw [comb_anchor_moment_core hD A.radius_pos.le (A.flat y hy) A.outer_zero]
  rw [show (-(1/1000):ℝ) = (-1/1000:ℝ) by ring,
    show (-(1/3):ℝ) = (-1/3:ℝ) by ring]
  change (∫ x, e x*g x ∂combCoreLaw 1) ≤ -(r*c/2*L*a*h)
  have hpair₀ := (le_abs_self ((∫ x, e x*g x ∂combCoreLaw 1) - (∫ u, e u*Ψ u ∂Γ))).trans hpair
  have hΓ' : (∫ u, e u*Ψ u ∂Γ) ≤ -(r*c*L*a*h)+2*δ*L*a*h :=
    hΓ.trans (add_le_add hmain hTail)
  have hscale : 0 ≤ r*c*L*a*h := by positivity
  dsimp only [δ] at hrem hΓ'
  linarith only [hpair₀,hrem,hΓ',hscale]

theorem comb_S10_16 (D : CombDesign) (hD : D.allowed)
    (t : ℝ) (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) :
    ∃ A : CombAnchor t, S10_16 D t A.radius A.inner A.outer (combSchedule D) := by
  letI := GW.LEANFULLD.comb_schedule_probability hD
  obtain ⟨A⟩ := GW.LEANFULLD.comb_anchor_nonempty ht
  obtain ⟨v,_⟩ := nonempty_of_measure_ne_zero (show (combSchedule D) univ ≠ 0 by simp)
  exact ⟨A,comb_signed_anchor hD A (combSchedule D) (GW.LEANFULLD.comb_schedule_pair D) (v,0)⟩

/-- Theorem 8, including its sufficiency, converse and upper-envelope escape. -/
theorem comb_threshold : CombThresholdStatement :=
  GW.LEANFULLD.comb_threshold_of_S10_16 comb_S10_16

/-- The admissible class in Theorem 8 contains a smooth design. -/
theorem comb_threshold_with_allowed_design : CombThresholdStatement ∧ ∃ D : CombDesign, D.allowed :=
  ⟨comb_threshold,GW.LEANFULLD.comb_allowed_exists⟩

#print axioms comb_signed_anchor
#print axioms comb_S10_16
#print axioms comb_threshold
#print axioms comb_threshold_with_allowed_design

end

end GW.LEANFULLC
