import GW.LEANUNIF.Uniform
import GW.LEANFULLC.WindowTiltCut
import GW.LEANFULLC.WindowExteriorRate

/-! Uniform fitted and discarded prefix scores for a rough visit density. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators NNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANPEEL2 LEANFBALL FG_GWC4 LEANQR LEANTILT LEANUNIF
open private eligibleCounts_enlarge from GW.LEANUNIF.Uniform
open private scale_mul_clock_pow from GW.LEANUNIF.Scales

private abbrev VisitInterval := Icc (0 : ℝ) 1

noncomputable section

set_option maxHeartbeats 1100000 in
/-- Uniformity over actual cuts comes from a rectangle event and clipped
dyadic parents. The auxiliary band only changes the population tilt by a
vanishing amount. Short marks retain the original window cutoff. -/
theorem eventual_rough_uniform_exterior
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {K y D W B BLoc width C : ℝ} {A γ : ℝ≥0}
    (hK : 0 < K) (hD : 0 < D) (hwidth : D < width) (hγ : 0 < γ)
    (hcap : ∀ p ∈ VisitInterval ×ˢ VisitInterval, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict VisitInterval,
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1) (hW : 0 ≤ W) (hB : 0 ≤ B) (hBloc : 0 ≤ BLoc)
    (l P : ℕ → ℝ) (w : ℕ → ℝ → ℝ)
    (hgeom : ∀ᶠ n in atTop,
      let r := LEANI1.scale n
      let a := W*(r*clock n^4)
      0 ≤ P n ∧ y-a ≤ l n ∧ l n+r*P n ≤ y+a ∧
      Monotone (w n) ∧ (∀ z, |w n z-y| ≤ a))
    (τ : ℕ → ℝ) {β : ℕ → ℝ≥0∞}
    (hfit : ∀ᶠ n in atTop,
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      LEANG3.Except (sampleLaw μ id n) (β n) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B BLoc n F ∧
          |LEANTILT.radialTilt (LEANTILT.foldedRow (fun x u => J (x,u)) F y) D b /
              (r*Real.log n)| ≤ τ n)) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        let t := clock n
        let r := LEANI1.scale n
        let b := LEANI1.cutoff (5/12) n
        let Q := Nat.clog 2 ⌈max (P n) 1⌉₊ + 1
        let ξ := (Real.sqrt t)⁻¹
        LEANG3.Except (sampleLaw μ id n)
          ((ENNReal.ofReal (12 / ((n : ℝ)+1)^4) +
            (2*Q : ℕ) * ENNReal.ofReal (Real.exp (-t^3)) +
            ENNReal.ofReal ((Q : ℝ)*(4*n*K*r*b^2)/ξ)) + β n)
          (fun row =>
            (∀ i j, (row i).1.val j ≠ l n ∧ (row i).1.val j ≠ l n+r*P n) ∧
            ∀ F ∈ fits row, ∀ p : ℝ, 0 ≤ p → p ≤ P n →
              |r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b| +
                (∑ i, shortRow (Ico (l n) (l n+r*P n)) (Ioo (y-b) (y+b))
                  (l n+r*p) (row i)) ≤
                δ n*(p+Real.sqrt p+1)+τ n*p+ξ*max 1 (2*p)) := by
  let H₀ := Real.sqrt C*Real.sqrt 2
  obtain ⟨δ, hδ, hbudget⟩ := normalized_exterior_budgets_vanish
    (B := BLoc) (C := B) (A := W) (M := K) (K := 0) (U₀ := 40)
    (H := H₀) (N₀ := 3) (D := D) hBloc hB hW hK.le le_rfl
    (by norm_num) (by dsimp [H₀]; positivity)
  obtain ⟨δF,hδF,hrate⟩ := rough_window_freeze_rate
    hW hBloc hK.le (NNReal.coe_nonneg A) (NNReal.coe_pos.2 hγ) hD (by linarith)
  let δT (n : ℕ) := 2*K*BLoc*(LEANI1.scale n*clock n^4) *
    Real.log ((LEANI1.scale n*clock n^24)/LEANI1.cutoff (5/12) n)/(LEANI1.scale n*Real.log n)
  have hδT : Tendsto δT atTop (𝓝 0) := rough_window_cutoff_rate (2*K*BLoc)
  refine ⟨fun n => δ n+|δF n|+|δT n|, ?_, ?_⟩
  · simpa only [abs_zero,add_zero] using (hδ.add hδF.abs).add hδT.abs
  have hsub : orderedTriangle 0 1 ⊆ VisitInterval ×ˢ VisitInterval := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 8*K ≤ (n : ℝ)^3 := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 1 (8*K))]
      with n hn
    exact ((le_max_right _ _).trans hn).trans (by
      have ho := (le_max_left (1 : ℝ) (8*K)).trans hn
      nlinarith only [ho,mul_nonneg (sub_nonneg.mpr ho) (sq_nonneg (n : ℝ)),
        mul_nonneg (sub_nonneg.mpr ho) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hclock := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/12)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hwidth' : ∀ᶠ n : ℕ in atTop, W*(LEANI1.scale n*clock n^4) ≤ width-D := by
    have hlim : Tendsto (fun n => W*(LEANI1.scale n*clock n^4)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (scale_mul_clock_pow 4).const_mul W
    exact hlim.eventually_le_const (sub_pos.mpr hwidth)
  filter_upwards [hbudget, eventual_exterior_band_depths hD, hgeom, hfit, hlarge, hwidth', hrate,
    hclock.eventually_ge_atTop (max 1 (8*(W+BLoc))), eventually_gt_atTop (1 : ℕ)]
    with n hbud hdepth ⟨hP₀,hlo,hhi,hw,hlevel⟩ hfin hnlarge hwidthn hrate hcn hn
  dsimp only at hbud hdepth hfin ⊢
  let r := LEANI1.scale n
  let t := clock n
  let a := W*(r*t^4)
  let b := LEANI1.cutoff (5/12) n
  let d := r*t^24
  let U := 40*t^12
  change y-a ≤ l n at hlo
  change a ≤ width-D at hwidthn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL := Real.log_pos hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn') hL) _)
  have ht : 1 ≤ t := (le_max_left _ _).trans hcn
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hT,hb,hm,hE⟩ := fitting_radii_on_clock hn B BLoc
  change b = r*t^5 at hb
  have hb₀ : 0 < b := by rw [hb]; positivity
  obtain ⟨N,H,hbd,hdD,hdepthN,hdepthH,hdepthC⟩ := hdepth
  rw [← hb] at hbd hdepthN
  have hnorm : (n : ℝ)*r^3*t^12 = 1 := by
    rw [show t^12 = Real.log n from hT]
    exact LEANG4.cube_root_normalization (zero_lt_one.trans hn') hL
  have hbuf : 8*(a+LEANJ4A.fittingFloor BLoc n) ≤ b := by
    rw [hm,hb]
    have h := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hcn)
      (show 0 ≤ r*t^4 by positivity)
    change 8*(W+BLoc)*(r*t^4) ≤ t*(r*t^4) at h
    dsimp [a]
    nlinarith only [h]
  have hab : a ≤ b := by
    have hm₀ : 0 ≤ LEANJ4A.fittingFloor BLoc n := by rw [hm]; positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    linarith only [ha,hm₀,hbuf]
  have hlog : 20*Real.log ((n : ℝ)+1) ≤ U := by
    have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnm : (n : ℝ)+1 ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-1)]
    have hh := Real.strictMonoOn_log.monotoneOn
      (show (n : ℝ)+1 ∈ Ioi 0 by change 0 < (n : ℝ)+1; positivity)
      (show (n : ℝ)^2 ∈ Ioi 0 by change 0 < (n : ℝ)^2; positivity) hnm
    rw [Real.log_pow] at hh
    norm_num at hh
    change _ ≤ 40*t^12
    rw [show t^12 = Real.log n from hT]
    linarith only [hh]
  have hsample := growing_sampling_event μ hJ hμ hK.le (fun p hp => (hcap p (hsub hp)).2)
    (zero_lt_one.trans hn) hnlarge N hr hP₀ hlo hhi hab hb₀
    (x := t^3) (by positivity) (ε := (Real.sqrt t)⁻¹) (by positivity) (d := d)
  refine (hsample.union hfin).mono le_rfl ?_
  intro row hrow
  refine ⟨hrow.1.2.1,fun F hF p hp hpp => ?_⟩
  obtain ⟨hshort,j,hcover,hinner⟩ := hrow.1.2.2 p hp hpp
  obtain ⟨hball,hτ⟩ := hrow.2 F hF
  have htmem : l n+r*p ≤ y+a := (add_le_add_left (mul_le_mul_of_nonneg_left hpp hr.le) _).trans hhi
  have hlt : l n ≤ l n+r*p := le_add_of_nonneg_right (mul_nonneg hr.le hp)
  have hball' (v : ℝ) (hv : |v-y| ≤ D) : |F v-v| ≤ LEANJ4A.fittingFloor BLoc n := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hv
    exact hball.2 v ⟨by linarith,by linarith⟩
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hm₀ : 0 ≤ LEANJ4A.fittingFloor BLoc n := by rw [hm]; positivity
  have haD : a ≤ D := by linarith only [hbuf,hbd,hdD,hm₀,ha]
  have hR2' := hR2.mono fun x hx (hxt : x ∈ Ioc (l n) (l n+r*p)) =>
    hx (show x ∈ Icc (y-D) (y+D) from
      ⟨by linarith only [hlo,haD,hxt.1],by linarith only [htmem,haD,hxt.2]⟩)
  have hs := rough_window_exterior_prefix μ hJ hμ hsym hK.le hcap hreg row hlt hcover hlo htmem
    hm₀ hb₀ hbd hdD hbuf hD₀ hD₁ (by linarith : D+a ≤ width) N H hdepthN hdepthH hF.1
    hw hlevel hball' (show 0 ≤ U by dsimp [U]; positivity)
    (eligibleCounts_enlarge hlog hrow.1.1) hinner hR2' hball.1
  dsimp only at hs
  rw [add_sub_cancel_left, hm, hE, hb] at hs
  have hqJ : Measurable (foldedRow (fun x u => J (x,u)) F y) := by
    unfold foldedRow
    exact ((hJ.comp (measurable_const.prodMk (measurable_const.add measurable_id))).mul
        ((hF.1.1.measurable.comp (measurable_const.add measurable_id)).sub
          (measurable_const.add measurable_id))).add
      ((hJ.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
        ((hF.1.1.measurable.comp (measurable_const.sub measurable_id)).sub
          (measurable_const.sub measurable_id)))
  have hqB (v : ℝ) (hv : v ∈ Icc 0 D) :
      |foldedRow (fun x u => J (x,u)) F y v| ≤ 2*K*(BLoc*(r*t^4)) := by
    have h₁ := hball' (y+v) (by rw [add_sub_cancel_left,abs_of_nonneg hv.1]; exact hv.2)
    have h₂ := hball' (y-v) (by rw [show y-v-y = -v by ring,abs_neg,abs_of_nonneg hv.1]; exact hv.2)
    rw [hm] at h₁ h₂
    have hJ' (x : ℝ) (hx : x ∈ VisitInterval) : |J (y,x)| ≤ K := by
      have h := hcap (y,x) ⟨⟨by linarith,by linarith⟩,hx⟩
      rw [abs_of_nonneg h.1]
      exact h.2
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have h₁' := mul_le_mul (hJ' (y+v) ⟨by linarith [hv.1],by linarith [hv.2]⟩)
      h₁ (abs_nonneg _) hK.le
    have h₂' := mul_le_mul (hJ' (y-v) ⟨by linarith [hv.2],by linarith [hv.1]⟩)
      h₂ (abs_nonneg _) hK.le
    exact (add_le_add h₁' h₂').trans_eq (by ring)
  have hshift := radialTilt_cutoff_difference hqJ hqB hb₀ hbd hdD
  have hτ' : |radialTilt (foldedRow (fun x u => J (x,u)) F y) D d/(r*Real.log n)| ≤
      τ n+|δT n| := by
    let Q := foldedRow (fun x u => J (x,u)) F y
    have hscale : 0 < r*Real.log n := mul_pos hr hL
    have hloss :
        |(radialTilt Q D b-radialTilt Q D d)/(r*Real.log n)| ≤ |δT n| := by
      rw [abs_div,abs_of_pos hscale]
      exact ((div_le_div_of_nonneg_right hshift hscale.le).trans_eq (by dsimp [δT]; ring))
        |>.trans (le_abs_self _)
    calc
      _ = |radialTilt Q D b/(r*Real.log n) -
          (radialTilt Q D b-radialTilt Q D d)/(r*Real.log n)| := by rw [sub_div,sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hτ hloss)
  have hbase := exterior_budget_scaling (B := BLoc) (C := B) (A := W) (M := K) (K := 0)
    (D := D) (U₀ := 40) (H := H₀) (q := max 1 (2*p)) (p := p)
    (N := (N : ℝ)) hr ht₀ hnorm
  dsimp only at hbase
  rw [mul_comm (max 1 (2*p)) r] at hbase
  have herr := scaled_prefix_of_signed_tilt hr hL hp (by
    rw [← hT]; exact hnorm) hs hτ'
  have hfinal := hbud p _ N hp (zero_le_one.trans (le_max_left _ _)) le_rfl
    (Nat.cast_nonneg _) hdepthC
  let cost := (2*(A : ℝ)*a^(γ : ℝ)+K*a/d)*((BLoc*(r*t^4))*Real.log (D/d))
  have hf : r*((n : ℝ)*(r*p*(2*cost))) ≤ |δF n| * p := by
    have hnrm : (n : ℝ)*r^3*Real.log n = 1 := by rw [← hT]; exact hnorm
    have hiden : r*((n : ℝ)*(r*p*(2*cost))) = (2*cost/(r*Real.log n))*p := by
      have hh : r*((n : ℝ)*(r*p*(2*cost))) = (p*(2*cost))/(r*Real.log n) := by
        apply (eq_div_iff (mul_pos hr hL).ne').2
        calc
          _ = ((n : ℝ)*r^3*Real.log n)*(p*(2*cost)) := by ring
          _ = _ := by rw [hnrm,one_mul]
      rw [hh]
      field_simp [hr.ne',hL.ne']; ring
    exact hiden.le.trans (mul_le_mul_of_nonneg_right (hrate.trans (le_abs_self _)) hp)
  have hsum : |r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b| ≤
      δ n*(p+Real.sqrt p+1)+|δF n| * p+p*(τ n+|δT n|) := by
    dsimp only [a,d,U,r,t] at herr hf
    dsimp only [H₀,r,t] at hbase hfinal
    have hE₁ :
        (r*p)*(Real.sqrt C*(Real.sqrt 2*(B*(r*t^6)))) =
          (Real.sqrt C*Real.sqrt 2)*(r*p)*(B*(r*t^6)) := by ring
    dsimp only [r,t] at hE₁
    rw [hE₁] at herr
    dsimp only [cost,a,d,r,t] at hf
    have hmissing : 0 ≤ (n : ℝ)*(2*(r*p)*((0+K)*(W*(r*t^4))*(BLoc*(r*t^4))/(r*t^24))) := by
      positivity
    have hmissing' := mul_nonneg hr.le hmissing
    dsimp only [r,t] at hmissing' ⊢
    rw [hb]
    nlinarith only [herr,hbase,hfinal,hf,hmissing']
  have hS : p ≤ p+Real.sqrt p+1 := by linarith [Real.sqrt_nonneg p]
  have hf' := mul_le_mul_of_nonneg_left hS (abs_nonneg (δF n))
  have ht' := mul_le_mul_of_nonneg_left hS (abs_nonneg (δT n))
  have hsum' := add_le_add hsum hshort
  rw [show (δ n+|δF n|+|δT n|)*(p+Real.sqrt p+1) =
    δ n*(p+Real.sqrt p+1)+|δF n| * (p+Real.sqrt p+1)+|δT n| * (p+Real.sqrt p+1) by ring]
  change _ ≤ _ at hsum'
  dsimp only [r,t,b] at hsum' ⊢
  nlinarith only [hsum',hf',ht']

#print axioms eventual_rough_uniform_exterior

end
end GW.LEANFULLC
