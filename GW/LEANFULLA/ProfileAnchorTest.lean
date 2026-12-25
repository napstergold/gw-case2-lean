import GW.LEANFULLA.ProfileNotchInterior
import GW.LEANFULLA.ProfileInverse
import GW.LEANFULLA.ProfileWeakScore
import GW.LEANFULLA.Anchor

/-! Use a smooth test that fixes the pin to bound the pairing for the
unmodified inverse witness. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GW.LEANFULLA

open LEANANC (anchorBeta anchorOperator infoOnProduct lowerMass rowMeasure upperMass)
open LEANANCH (anchorScale fitScale)

open private supportedRow_measurable supportedPair supportedPair_row_eq
  from GW.LEANFULLA.AnchorGeometry
open private symmetricRow_continuousOn from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

private theorem exists_test_lipschitz {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) :
    ∃ L : ℝ≥0, LipschitzOnWith L u I := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := I) (hu.continuous_deriv (by norm_num)).continuousOn
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨L, (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => hu.differentiable (by norm_num) x) ?_⟩
  intro x hx
  change ‖deriv u x‖ ≤ max C 0
  exact (hC x hx).trans (le_max_left _ _)

private theorem info_add {J : ℝ → ℝ → ℝ} {s₀ s₁ f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ I) (hJ : ContinuousOn (J x) I)
    (hflow : s₀ x + lowerMass J x = s₁ x + upperMass J x)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) :
    infoOnProduct J s₀ s₁ (f+g) x =
      infoOnProduct J s₀ s₁ f x + infoOnProduct J s₀ s₁ g x := by
  obtain ⟨L, hL⟩ := exists_test_lipschitz hf
  obtain ⟨M, hM⟩ := exists_test_lipschitz hg
  have hJi : IntegrableOn (J x) I (volume : Measure ℝ) := hJ.integrableOn_Icc
  have hi {z : ℝ → ℝ} {K : ℝ≥0} (hz : LipschitzOnWith K z I) :
      anchorOperator J s₀ s₁ 0 z x = infoOnProduct J s₀ s₁ z x :=
    LEANANC.anchorOperator_zero_eq_infoOnProduct_of_lipschitz hx hJi hflow hz
  rw [← hi (z := f+g) (hL.add hM), ← hi hL, ← hi hM]
  have hj (z : ℝ → ℝ) (K : ℝ≥0) (hz : LipschitzOnWith K z I) :
      Integrable (fun v => J x v * q v * ((z x-z v)/(|x-v|+0))) rowMeasure := by
    simpa only [add_zero] using LEANANC.unregularized_jump_integrableOn hx hJi hz
  have hsum : (fun v => J x v * q v * (((f+g) x-(f+g) v)/(|x-v|+0))) =
      fun v => J x v * q v * ((f x-f v)/(|x-v|+0)) +
        J x v * q v * ((g x-g v)/(|x-v|+0)) := by
    funext v
    simp only [Pi.add_apply, div_eq_mul_inv]
    ring
  rw [anchorOperator, anchorOperator, anchorOperator, hsum, integral_add (hj f L hL) (hj g M hM)]
  simp only [Pi.add_apply]
  ring

private theorem smooth_mixed_info_measurable {J : ℝ × ℝ → ℝ} {s₀ s₁ u : ℝ → ℝ}
    (hJ : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ContinuousOn s₀ I) (h₁ : ContinuousOn s₁ I) (hu : Continuous u) :
    AEStronglyMeasurable (infoOnProduct (LEANQR.symmetricRow J) s₀ s₁ u) rowMeasure := by
  let S := LEANQR.symmetricRow (supportedPair J)
  let f₀ := I.piecewise s₀ (fun _ => 0)
  let f₁ := I.piecewise s₁ (fun _ => 0)
  have hf₀ : Measurable f₀ := h₀.measurable_piecewise continuousOn_const measurableSet_Icc
  have hf₁ : Measurable f₁ := h₁.measurable_piecewise continuousOn_const measurableSet_Icc
  have hq : Continuous (fun x => q x*u x) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul hu
  have hkernel : Measurable (fun p : ℝ × ℝ => S p.1 p.2 *
      ((q p.1*u p.1-q p.2*u p.2)/|p.1-p.2|)) :=
    (supportedRow_measurable hJ).mul
      (((hq.measurable.comp measurable_fst).sub (hq.measurable.comp measurable_snd)).div
        (measurable_fst.sub measurable_snd).abs)
  have hm : Measurable (infoOnProduct S f₀ f₁ u) := by
    unfold infoOnProduct
    exact (((measurable_const.sub measurable_id).mul hf₀).add
      (measurable_id.mul hf₁)).mul hu.measurable |>.add
      hkernel.stronglyMeasurable.integral_prod_right'.measurable
  refine hm.aestronglyMeasurable.congr (LEANANC.ae_mem_interval.mono fun x hx => ?_)
  have hrow : (∫ v in I, S x v * ((q x*u x-q v*u v)/|x-v|)) =
      ∫ v in I, LEANQR.symmetricRow J x v * ((q x*u x-q v*u v)/|x-v|) := by
    apply integral_congr_ae
    filter_upwards [LEANANC.ae_mem_interval] with v hv
    dsimp only [S]
    rw [supportedPair_row_eq J hx hv]
  simp only [infoOnProduct, f₀, f₁, piecewise_eq_of_mem I _ _ hx, hrow]

/-- The logarithmic cost of the local notch has the same vanishing rate
as the existing anchor-scale pairing budget. -/
theorem pinned_notch_log_budget (B : ℝ) :
    Tendsto (fun n => B * (fitScale n * (Real.log n)^(1/6 : ℝ)) *
      anchorScale n * (1 + Real.log (2/anchorScale n^200)) / fitScale n) atTop (𝓝 0) := by
  have hmain := (pinned_notch_pairing_limit B).const_mul 200
  have hlog := (LeanHalv.power_log_vanishes (p := -1/1200) (by norm_num) (1/6)).const_mul
    ((1+Real.log 2-200)*B)
  have h := hmain.add hlog
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
  have hpos : 0 < n := zero_lt_one.trans hn
  have hh : fitScale n ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hs : 0 < anchorScale n := Real.rpow_pos_of_pos hpos _
  have hs₁ : anchorScale n ≤ 1 := by
    rw [anchorScale]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn.le (by norm_num)
  have habs : |Real.log (anchorScale n)| = -Real.log (anchorScale n) :=
    abs_of_nonpos (Real.log_nonpos hs.le hs₁)
  rw [habs, Real.log_div (by norm_num) (pow_ne_zero 200 hs.ne'), Real.log_pow]
  rw [← show anchorScale n = n ^ (-1/1200 : ℝ) by unfold anchorScale; congr 1; ring]
  field_simp [hh]
  ring

#print axioms pinned_notch_log_budget

/-- A pinned weak score controls the original inverse witness after
paying for the removed bump. Both pairings are Bochner integrable. -/
theorem pinned_inverse_score
    {J : ℝ × ℝ → ℝ} {s₀ s₁ u m e χ : ℝ → ℝ}
    {s y D C H G T k E A B weak : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hD : 0 < D) (hsD : 2*s^4 ≤ D)
    (hl : 0 ≤ y-s^4) (hr : y+s^4 ≤ 1)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (hk : 0 < k) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJc : ContinuousOn J (closedTriangle 0 1))
    (h₀ : ContinuousOn s₀ I) (h₁ : ContinuousOn s₁ I)
    (hflow : ∀ x ∈ I, s₀ x + lowerMass (LEANQR.symmetricRow J) x =
      s₁ x + upperMass (LEANQR.symmetricRow J) x)
    (hweight : ∀ x ∈ I, |x-y| ≤ D → k ≤ Real.sqrt (m x))
    (hJ : ∀ x ∈ I, ∀ v ∈ I, |LEANQR.symmetricRow J x v| ≤ H)
    (hJfar : ∀ x ∈ I, D ≤ |x-y| → ∀ v ∈ Icc (y-s^4) (y+s^4),
      |LEANQR.symmetricRow J x v| ≤ G*Real.sqrt (m x))
    (hTails : ∀ x ∈ I, |(1-x)*s₀ x+x*s₁ x| ≤ T)
    (hχ : ContDiff ℝ 3 χ) (hχ₀ : χ 0 = 1)
    (hχbound : ∀ x, χ x ∈ I) (hχsupp : ∀ x, 1 ≤ |x| → χ x = 0)
    (hχder : ∀ j ≤ 3, ∀ x, |iteratedDeriv j χ x| ≤ B)
    (hu : ContDiff ℝ 3 u) (hub : ∀ x ∈ I, |u x| ≤ C/s)
    (hφb : ∀ x ∈ I, |q x*u x| ≤ C/s)
    (hder : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun t => q t*u t) x| ≤ A/s^181)
    (he : Measurable e)
    (hW : MemLp (fun x => e x * Real.sqrt (m x)) 2 rowMeasure)
    (hEn : Real.sqrt (∫ x, (e x * Real.sqrt (m x))^2 ∂rowMeasure) ≤ E)
    (hscore : ∀ z : ℝ → ℝ, z y = 0 → ContDiff ℝ 3 (fun x => q x*z x) →
      (∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun t => q t*z t) x| ≤ (8*A*(1+B))/s^193) →
      Integrable (fun x => e x * infoOnProduct (LEANQR.symmetricRow J) s₀ s₁ z x) rowMeasure ∧
        |∫ x, e x * infoOnProduct (LEANQR.symmetricRow J) s₀ s₁ z x ∂rowMeasure| ≤ weak) :
    let L := A + 8*A*(1+B)
    let M := (3*(T*C+4*H*C+2*H*L)+6*H*C)/k + 8*G*C/D
    Integrable (fun x => e x * infoOnProduct (LEANQR.symmetricRow J) s₀ s₁ u x) rowMeasure ∧
      |∫ x, e x * infoOnProduct (LEANQR.symmetricRow J) s₀ s₁ u x ∂rowMeasure| ≤
        weak + M * Real.sqrt 2 * E * s * (1+Real.log (2/s^200)) := by
  let S := LEANQR.symmetricRow J
  let β (x : ℝ) := χ ((x-y)/s^4)
  let z (x : ℝ) := u x*(1-β x)
  let g (x : ℝ) := u x*β x
  let A' := 8*A*(1+B)
  let L := A + A'
  have hL : 0 ≤ L := by dsimp [L,A']; positivity
  have hβ : ContDiff ℝ 3 β :=
    hχ.comp ((contDiff_id.sub contDiff_const).div contDiff_const fun _ => pow_ne_zero _ hs.ne')
  have hz : ContDiff ℝ 3 z := hu.mul (contDiff_const.sub hβ)
  have hg : ContDiff ℝ 3 g := hu.mul hβ
  have hqc : ContDiff ℝ 3 q := contDiff_id.mul (contDiff_const.sub contDiff_id)
  have hφz : (fun x => q x*z x) = (fun x => (q x*u x)*(1-χ ((x-y)/s^4))) := by
    funext x; dsimp [z,β]; ring
  obtain ⟨_, _, _, hdz⟩ := pinned_notch hs hs₁ hA hB (hqc.mul hu) hχ hχ₀ hχsupp hder hχder
  have hdz' : ∀ j ≤ 3, ∀ x ∈ I, |iteratedDeriv j (fun t => q t*z t) x| ≤ A'/s^193 := by
    simpa only [hφz, A'] using hdz
  obtain ⟨hiz, hsz⟩ := hscore z (by simp [z,β,hχ₀]) (hqc.mul hz) hdz'
  have hzero (x : ℝ) (hx : x ∉ Icc (y-s^4) (y+s^4)) : g x = 0 := by
    have hn : s^4 ≤ |x-y| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
    have hs4 := pow_pos hs 4
    have hcut : 1 ≤ |(x-y)/s^4| := by rwa [abs_div, abs_of_pos hs4, le_div_iff₀ hs4, one_mul]
    simp [g,β,hχsupp _ hcut]
  have hβb (x : ℝ) : |β x| ≤ 1 :=
    (abs_of_nonneg (hχbound _).1).le.trans (hχbound _).2
  have hgb (x : ℝ) (hx : x ∈ I) : |g x| ≤ C/s := by
    rw [show g x = u x*β x by rfl, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hβb x)).trans (hub x hx)
  have hqgb (x : ℝ) (hx : x ∈ I) : |q x*g x| ≤ C/s := by
    rw [show q x*g x = (q x*u x)*β x by dsimp [g]; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hβb x)).trans (hφb x hx)
  have hsplit : (fun x => q x*g x) = (fun x => q x*u x) - (fun x => q x*z x) := by
    funext x; dsimp [g,z]; ring
  have hLip : LipschitzOnWith ⟨L/s^193, div_nonneg hL (pow_nonneg hs.le _)⟩
      (fun v => q v*g v) I := by
    apply (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (hqc.mul hg).differentiable (by norm_num) x)
    intro x hx
    change |deriv (fun v => q v*g v) x| ≤ L/s^193
    rw [hsplit]
    change |deriv (fun v => q v*u v-q v*z v) x| ≤ _
    rw [deriv_sub ((hqc.mul hu).differentiable (by norm_num) x)
      ((hqc.mul hz).differentiable (by norm_num) x)]
    have h₁' := hder 1 (by decide) x hx
    have h₂' := hdz' 1 (by decide) x hx
    simp only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] at h₁' h₂'
    have hsmall : A/s^181 ≤ A/s^193 :=
      div_le_div_of_nonneg_left hA (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs₁ (by decide))
    exact (abs_sub _ _).trans
      ((add_le_add (h₁'.trans hsmall) h₂').trans_eq (by rw [← add_div]))
  have hrow (x : ℝ) (hx : x ∈ I) : ContinuousOn (S x) I :=
    symmetricRow_continuousOn hJc hx
  have hmeas : AEStronglyMeasurable (fun x => e x * infoOnProduct S s₀ s₁ g x) rowMeasure :=
    he.aestronglyMeasurable.mul (smooth_mixed_info_measurable hJc h₀ h₁ hg.continuous)
  obtain ⟨hig, hsg⟩ := pinned_notch_interior_pairing hs hs₁ hD hsD hl hr hC hH hG hT hL hk hE
    hweight hrow hJ hJfar hTails hzero hgb hqgb hLip hmeas hW hEn
  have hu' : u = z+g := by funext x; dsimp [z,g]; ring
  have hpair : (fun x => e x*infoOnProduct S s₀ s₁ u x) =ᵐ[rowMeasure]
      (fun x => e x*infoOnProduct S s₀ s₁ z x + e x*infoOnProduct S s₀ s₁ g x) := by
    filter_upwards [LEANANC.ae_mem_interval] with x hx
    conv_lhs => rw [hu']
    rw [info_add hx (hrow x hx) (hflow x hx) hz hg, mul_add]
  refine ⟨(hiz.add hig).congr hpair.symm, ?_⟩
  change |∫ x, e x*infoOnProduct S s₀ s₁ u x ∂rowMeasure| ≤ _
  rw [integral_congr_ae hpair, integral_add hiz hig]
  exact (abs_add_le _ _).trans (add_le_add hsz hsg)

#print axioms pinned_inverse_score

end GW.LEANFULLA
