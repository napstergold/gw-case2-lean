import GW.LEANFULLA.ProfileAnchorTest

/-! The sharp inverse-test anchor for true-pinned ordinary fits. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GW.LEANFULLA

open LEANANC (anchorBeta infoOnProduct rowMeasure)
open LEANANCH (anchorScale fitScale cutoffForcing unit_row_probability)
open LEANFBALL (weightedError)
open LEANJ4A (preliminaryRadius)
open LEANMIX (ValidCDF cellBase reducedLikelihood)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)

open private mixed_cutoff_integrable from GW.LEANFULLA.Anchor
open private symmetricRow_comm from GW.LEANFULLA.AnchorGeometry
open private orderedPair_mem from GW.LEANFULLA.VisitDensity

private abbrev I := Icc (0 : ℝ) 1

private theorem pinned_truth_superlevel {n : ℕ} {row : CellSample n} {F : ℝ → ℝ}
    {y : ℝ} (hy : y ∈ I) (hF : IsCDF F) (hlegal : ∀ i, row i ∈ legalCells)
    (hmax : ∀ G, IsCDF G → G y = y → reducedLikelihood row G ≤ reducedLikelihood row F) :
    F ∈ superlevel row := by
  classical
  let U (x : ℝ) := max 0 (min 1 x)
  have hUeq {x : ℝ} (hx : x ∈ I) : U x = x := by
    dsimp only [U]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  have hu : Continuous U := continuous_const.max (continuous_const.min continuous_id)
  have hU : IsCDF U := by
    refine ⟨fun x z h => max_le_max le_rfl (min_le_min_left _ h),
      fun x => hu.continuousWithinAt, ?_, ?_⟩
    · exact tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx => by
        simp [U, min_eq_right (hx.trans zero_le_one), max_eq_left hx])
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => by
        simp [U, min_eq_left hx])
  have hmass (c : LEANMIX.Cell) (hc : c ∈ legalCells) :
      LEANMIX.cellMass U c = LEANMIX.cellMass id c := by
    rcases c with x | p | x
    · exact hUeq (Ioo_subset_Icc_self hc)
    · simp only [LEANMIX.cellMass, id_eq,
        hUeq (Ioo_subset_Icc_self hc.1), hUeq (Ioo_subset_Icc_self hc.2.1)]
    · simp only [LEANMIX.cellMass, id_eq, hUeq (Ioo_subset_Icc_self hc)]
  have hden (G : ℝ → ℝ) (i : Fin n) :
      density G (row i) = LEANMIX.cellMass G (row i) :=
    piecewise_eq_of_mem _ _ _ (hlegal i)
  refine ⟨isCDF_valid hF, ?_⟩
  change (∏ i, density id (row i)) ≤ ∏ i, density F (row i)
  simp_rw [hden]
  have hprod : (∏ i, LEANMIX.cellMass id (row i)) = reducedLikelihood row U :=
    Finset.prod_congr rfl fun i _ => (hmass (row i) (hlegal i)).symm
  rw [hprod]
  exact hmax U hU (hUeq hy)

set_option maxHeartbeats 1000000 in
/-- The true pin leaves the sharp anchor valid on the common preliminary
fitting ball. The remainder is uniform over the fits and local centers. -/
theorem mixed_pinned_anchor_of_fitting {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) (b₀ : ℝ) :
    let μ := transformDesign η hH hI
    let S := symmetricRow J
    ∃ K > (0 : ℝ), ∃ R : ℝ → ℝ, Tendsto (fun n => R n / fitScale n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F, IsCDF F → F y₀ = y₀ →
      (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood row G ≤ reducedLikelihood row F) →
      weightedError μ F ≤ preliminaryRadius b₀ n →
      ∀ Δ ≥ (0 : ℝ), (∀ x ∈ I, |x-y| ≤ 2*anchorScale n → |F x-x| ≤ Δ) →
      |radialTilt (foldedRow S F y) D (anchorScale n)| ≤
        4*K*Δ + (Real.sqrt (4*K)/D)*weightedError μ F + R n := by
  let μ := transformDesign η hH hI
  let S := symmetricRow J
  let m := mixedVisitWeight s₀ s₁ J
  obtain ⟨dS, β', A, L, B, P, C, W, K, hP, hC, hW, hK, rows, hweights, hder⟩ :=
    mixed_anchor_rows hm hH hI hd
  obtain ⟨χ, ω, χ', ω', U, V, hU, hV, hχ, hω, hχ0, hχ1, hω0, hω1, hχ', hω',
    hcχ, hcω, hbχ, hbω⟩ := LEANANCH2.exists_anchor_cutoffs hD
  obtain ⟨ζ,Z,hZ,hζ,hζ0,hζb,hζs,hζd⟩ := exists_profile_notch_cutoff
  obtain ⟨Q,hQ,hwitness⟩ := quantitative_pinned_anchor_witness
  let b := κ*(D/2)^2
  have hb : 0 < b := by dsimp [b]; positivity
  let k := Real.sqrt b
  have hk : 0 < k := Real.sqrt_pos.2 hb
  let G := (B : ℝ)+K+K*U+K*V
  let M := K/b
  let L₀ := G+P*M+4*B*M
  let C₀ := M+L₀
  let T₀ := Q*M
  let T₁ := 8*T₀*(1+Z)
  let L₁ := T₀+T₁
  let H₀ := Real.sqrt (4*K)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hyI (y : ℝ) (hy : |y-y₀| ≤ D) : y ∈ I :=
    ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩
  have hS₀ (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) : 0 ≤ S x v :=
    hd.2.2.2.2.2.1 _ (orderedPair_mem hx hv)
  have hlocal (x : ℝ) (hx : x ∈ I) (hxy : |x-y₀| ≤ 3*D) : b ≤ anchorBeta S s₀ s₁ x :=
    LEANANCH.anchor_beta_lower_of_interior_square hD hκ hlo.le hhi.le rows.row_cont hS₀
      hd.2.2.2.1 hd.2.2.2.2.1 hpositive hx hxy
  have hlocWeight (x : ℝ) (hx : x ∈ I) (hy : |x-y₀| ≤ D) : k ≤ Real.sqrt (m x) :=
    Real.sqrt_le_sqrt ((hlocal x hx (by linarith)).trans ((le_abs_self _).trans (rows.beta_mass x hx)))
  have htailc : ContinuousOn (fun x => (1-x)*s₀ x+x*s₁ x) I :=
    (((continuous_const.sub continuous_id).continuousOn).mul hd.1.continuousOn).add
      (continuous_id.continuousOn.mul hd.2.1.continuousOn)
  obtain ⟨T,hT⟩ := isCompact_Icc.exists_bound_of_continuousOn htailc
  let T' := max T 0
  have hT' : 0 ≤ T' := le_max_right _ _
  have htail (x : ℝ) (hx : x ∈ I) : |(1-x)*s₀ x+x*s₁ x| ≤ T' :=
    (by simpa only [Real.norm_eq_abs] using hT x hx : |(1-x)*s₀ x+x*s₁ x| ≤ T).trans
      (le_max_left _ _)
  let C₁ := (3*(T'*C₀+4*K*C₀+2*K*L₁)+6*K*C₀)/k+8*H₀*C₀/D
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁,L₁]; positivity
  let s := anchorScale
  let ball (n : ℝ) := b₀*(fitScale n*(Real.log n)^(1/6 : ℝ))
  let residual (n : ℝ) := M*s n^11 + 4*C*M*s n^3*Real.log (2/s n^60) +
    L₀*s n^34*(W+6*C*Real.log (2/s n^60))
  let weak (n : ℝ) := (2571*T₁/s n^193) *
    (b₀^2*(fitScale n*(Real.log n)^(1/6 : ℝ))^2 + n^(-1/2 : ℝ)*(Real.log n)^(1/2 : ℝ))
  let notch (n : ℝ) := C₁*Real.sqrt 2*ball n*s n*(1+Real.log (2/s n^200))
  let R (n : ℝ) := residual n*ball n+weak n+notch n
  have hR : Tendsto (fun n => R n/fitScale n) atTop (𝓝 0) := by
    have ha := (LEANANCH.anchor_residual_limit M L₀ W C).const_mul b₀
    have hb' := pinned_notch_weak_limit (2571*T₁) (b₀^2) 1
    have hc := pinned_notch_log_budget (C₁*Real.sqrt 2*b₀)
    have ht := (ha.add hb').add hc
    simp only [mul_zero, add_zero, one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hh : fitScale n ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).ne'
    have hprod : residual n * ball n / fitScale n =
        b₀ * (residual n * (Real.log n)^(1/6 : ℝ)) := by
      apply (div_eq_iff hh).2
      dsimp only [ball]
      ring
    change b₀ * (residual n * (Real.log n)^(1/6 : ℝ)) + weak n / fitScale n +
      (C₁*Real.sqrt 2*b₀*(fitScale n*(Real.log n)^(1/6 : ℝ))*s n*
        (1+Real.log (2/s n^200)))/fitScale n = R n / fitScale n
    dsimp only [R]
    rw [add_div, add_div, hprod]
    congr 1
    dsimp only [notch, ball]
    ring
  refine ⟨K,hK,R,hR,?_⟩
  have hnS := LEANANCH.anchorScale_tendsto_zero.eventually_lt_const
    (show 0 < min 1 (min (D/2) (b^(1/24 : ℝ))) by positivity)
  have hnL := LEANANCH.anchor_scale_log.eventually_lt_const zero_lt_one
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hnat.eventually hnS, hnat.eventually hnL, eventually_ge_atTop (2 : ℕ)]
    with n hnS hnL hn
  intro y hy row hlegal hrect F hF hpin hmax hball Δ hΔ hnear
  have hsup := pinned_truth_superlevel (hyI y₀ (by simpa using hD.le)) hF hlegal hmax
  let sₙ := s n
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < sₙ := Real.rpow_pos_of_pos hn₀ _
  have hs₁ : sₙ ≤ 1 := hnS.le.trans (min_le_left _ _)
  have hsmallD : sₙ ≤ D/2 := hnS.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsD : 2*sₙ ≤ D := by linarith
  have hsb : sₙ^24 ≤ b := by
    have hp := hnS.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine (pow_le_pow_left₀ hs.le hp 24).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le,
      show (1/24 : ℝ)*(24 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hs4 : sₙ^4 ≤ sₙ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hs.le hs₁ (by decide : 1 ≤ 4)
  have hJs := hd.2.2.1.continuousOn
  have hmχ := (continuous_iff_continuousAt.mpr fun x => (hχ' x).continuousAt).measurable
  have hmω := (continuous_iff_continuousAt.mpr fun x => (hω' x).continuousAt).measurable
  have hzS (x : ℝ) (hx : x ∈ I) : |S y x| ≤ K := (hweights y (hyI y hy) x hx).1
  have hwS (x : ℝ) (hx : x ∈ I) : |S y x| ≤ H₀*Real.sqrt (m x) := by
    rw [show S y x = S x y from symmetricRow_comm J y x]
    exact (hweights x hx y (hyI y hy)).2
  have hFr := isCDF_valid hF
  obtain ⟨hLp, _, hEnergy⟩ := anchor_energy_of_mixed_design hm hH hI hd hFr
  obtain ⟨hsharp,hcut⟩ := mixed_cutoff_integrable hJs hFr hs (hyI y hy) hK.le hzS
    hmχ hmω hχ hω hχ0
  let e (x : ℝ) := F x-x
  let E := weightedError μ F
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hEb : E ≤ ball n := by
    simpa only [ball, preliminaryRadius, fitScale, neg_div, mul_assoc] using hball
  obtain ⟨hg,hsmall⟩ := LEANANCH.cutoff_forcing_bounds hs hb hK.le hχ hω hχ0 hω0 hzS
    rows.beta_nonneg (fun x hx => (le_abs_self _).trans (rows.beta_mass x hx)) (fun x hx hxy =>
      hlocal x hx ((calc
        |x-y₀| = |(x-y)+(y-y₀)| := by ring_nf
        _ ≤ |x-y|+|y-y₀| := abs_add_le _ _).trans (by linarith)))
  have hRev : (fun z => S z y) = S y := funext fun z => symmetricRow_comm J z y
  obtain ⟨g',hgc,hg'⟩ := LEANANCH.cutoff_forcing_derivative hs hs₁ hχ hω hχ0 hχ' hω' hcχ hcω
    hbχ hbω hzS
    (fun x hx hxy => by rw [← hRev]; exact (hder x hx y (hyI y hy) hxy.symm).1)
    (fun x hx hxy => (hder x hx y (hyI y hy) hxy.symm).2.1)
    (fun x hx hxy => (hder x hx y (hyI y hy) hxy.symm).2.2)
  obtain ⟨u,hu,_,_,_,hderu,hub,hφb,hur⟩ :=
    hwitness rows hP hC hW hG hM hs hs₁ hnL.le
      (fun x hx => (hg' x hx).1) hgc (fun x hx => (hg' x hx).2) hg (hsmall _ hsb)
  have hcut₀ : 0 ≤ y₀-sₙ^4 := by linarith
  have hcut₁ : y₀+sₙ^4 ≤ 1 := by linarith
  obtain ⟨hInt,hscore⟩ :=
    pinned_inverse_score (m := m) (e := e) (E := E) (weak := weak n)
      hs hs₁ hD (by linarith) hcut₀ hcut₁ hC₀ hK.le (Real.sqrt_nonneg _) hT' hk hE hT₀ hZ
      hJs hd.1.continuousOn hd.2.1.continuousOn rows.balance hlocWeight
      (fun x hx v hv => (hweights x hx v hv).1)
      (fun x hx _ v hv => (hweights x hx v (Icc_subset_Icc hcut₀ hcut₁ hv)).2)
      htail hζ hζ0 hζb hζs hζd hu (fun x _ => hub x) hφb hderu
      (hF.1.measurable.sub measurable_id) hLp hEnergy.ge (fun z hz hzc hdz => by
        obtain ⟨hi,hsc⟩ := pinned_anchor_score hm hH hI hd hn hlegal hrect hF hpin hmax hsup hz
          hzc (div_nonneg hT₁ (pow_nonneg hs.le _)) hdz
        refine ⟨hi,hsc.trans ?_⟩
        dsimp only [weak,T₁]
        rw [show 2571*(8*T₀*(1+Z)/sₙ^193) = 2571*(8*T₀*(1+Z))/sₙ^193 by ring]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← mul_pow]
        exact add_le_add_right (pow_le_pow_left₀ hE hEb 2) _)
  have hlog : 0 ≤ Real.log (2/sₙ^200) :=
    Real.log_nonneg ((le_div_iff₀ (pow_pos hs 200)).2 (by linarith [pow_le_one₀ hs.le hs₁ (n := 200)]))
  have hscore' :
      |∫ x, e x * infoOnProduct S s₀ s₁ u x ∂rowMeasure| ≤ weak n+notch n := by
    refine hscore.trans (add_le_add_left ?_ _)
    change (C₁*Real.sqrt 2)*E*sₙ*(1+Real.log (2/sₙ^200)) ≤ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEb (by positivity)) hs.le) (by positivity)
  have hsLog : 0 ≤ Real.log (2/sₙ^60) :=
    Real.log_nonneg ((le_div_iff₀ (pow_pos hs 60)).2 (by linarith [pow_le_one₀ hs.le hs₁ (n := 60)]))
  have hres : 0 ≤ residual n := by
    change 0 ≤ M*sₙ^11 + 4*C*M*sₙ^3*Real.log (2/sₙ^60) +
      L₀*sₙ^34*(W+6*C*Real.log (2/sₙ^60))
    exact add_nonneg
      (add_nonneg (mul_nonneg hM (pow_nonneg hs.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) hM)
          (pow_nonneg hs.le _)) hsLog))
      (mul_nonneg (mul_nonneg hL₀ (pow_nonneg hs.le _))
        (add_nonneg hW (mul_nonneg (mul_nonneg (by norm_num) hC) hsLog)))
  letI := unit_row_probability
  have hsharp' := LEANANCH.cutoff_to_sharp_anchor hs hsD hK.le (Real.sqrt_nonneg _) hΔ hχ hω
    hχ0 hχ1 hω1 hzS hwS hnear hLp hEnergy.ge hsharp hcut
  have hpair := LEANTILT.anchor_of_weighted_weak_score rowMeasure hres hLp hEnergy.ge
    (LEANANC.ae_mem_interval.mono fun x hx => by rw [abs_sub_comm]; exact hur x hx)
      hcut hInt hscore' hsharp'
  have hrem := mul_le_mul_of_nonneg_left hEb hres
  have hy' := abs_le.mp hy
  rw [mixed_radial_eq_sharp hJs hFr hs (by linarith) (by linarith [hy'.1])
    (by linarith [hy'.2]) hK.le hzS]
  change |LEANANCH.sharpAnchor S e y sₙ D| ≤ 4*K*Δ + (H₀/D)*E + R n
  have hpair' : |LEANANCH.sharpAnchor S e y sₙ D| ≤
      4*K*Δ + (H₀/D)*E + residual n*E + (weak n+notch n) := hpair
  refine hpair'.trans ((add_le_add_right (add_le_add_left hrem _) _).trans_eq ?_)
  dsimp only [R]
  ring

#print axioms mixed_pinned_anchor_of_fitting

end GW.LEANFULLA
