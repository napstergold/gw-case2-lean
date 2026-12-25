import GW.LEANFULLA.ExteriorGrowingModel
import GW.LEANFULLA.ExteriorGrowingRates
import GW.LEANFULLA.FixedExteriorGeometry
import GW.LEANFULLA.RetainedFitting

/-! On a fixed window one parent controls the exterior error at every cut. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANG1 (orderedTriangle originalDesign)
open LEANG3 (Except)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private ordered_subset_closed from GW.LEANFULLA.Marginals

/-- Markov's inequality places a measurable exceptional set around any
number of comparisons controlled by the same nonnegative envelope. -/
theorem exterior_envelope_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) {d ξ : ℝ}
    (hmean : (∫⁻ s, ENNReal.ofReal (W s) ∂μ) ≤ ENNReal.ofReal d) (hξ : 0 < ξ) :
    Except μ (ENNReal.ofReal d / ENNReal.ofReal ξ) (fun s => W s ≤ ξ) := by
  refine ⟨{s | ENNReal.ofReal ξ ≤ ENNReal.ofReal (W s)},
    measurableSet_le measurable_const hW.ennreal_ofReal, ?_, ?_⟩
  · intro s hs
    exact (ENNReal.ofReal_le_ofReal_iff hξ.le).mp (le_of_lt (lt_of_not_ge hs))
  · exact (meas_ge_le_lintegral_div hW.ennreal_ofReal.aemeasurable
      (ENNReal.ofReal_pos.mpr hξ).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hmean _)

set_option maxHeartbeats 1000000 in
/-- A single measurable envelope controls all prefixes, after removing the
signed population tilt. Its expectation tends to zero for fixed ball
radii and fixed window width. -/
theorem mixed_fixed_exterior_uniform_envelope {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y D K M B BLoc R Klev : ℝ} (hD : 0 < D) (hL : 0 < y-D) (hR : y+D < 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B) (hBLoc : 1 ≤ BLoc) (hR₀ : 0 < R) (hKlev : 0 ≤ Klev)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      let a := y-r*R
      ∃ W : CellSample n → ℝ, Measurable W ∧ Integrable W (cellSampleLaw μ n) ∧
        (∀ s, 0 ≤ W s) ∧ (∫ s, W s ∂cellSampleLaw μ n) ≤ δ n ∧
        ∀ s F, (∀ j, s j ∈ legalCells) → LEANFULLB.IsCDF F →
          LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) →
          weightedError μ F ≤ preliminaryRadius B n →
          ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ Klev →
            |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => y+r*z) -
              (p+R)*(radialTilt (foldedRow (symmetricRow J) F y) D b/(r*Real.log n))| ≤ W s := by
  obtain ⟨C,hC,hparent⟩ :=
    mixed_retained_exterior_parent hμ hJ hbase hmass₀ hmassTop hD hL hR hK hM hJ₀ hJM hJreg
  let α : ℝ := 5/12
  let q := 2*R
  let A := BLoc+|Klev|
  let δ (n : ℕ) := ((C*BLoc*A+2*(K+M)*R*BLoc)*q)*(Real.log n)^(-(1/3+α)) +
    (C*Real.sqrt BLoc*Real.sqrt q)*(Real.log n)^(-(1/3+α/2)) +
    (C*Real.sqrt q+C*B*q)*(Real.log n)^(-(1/2 : ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨δ, LEANP13.exterior_rate_tendsto hlog (by norm_num [α]), ?_⟩
  filter_upwards [eventually_mixed_fixed_exterior_geometry (z := Klev) hD hL hR hR₀ hBLoc]
    with n hgeom
  let L := Real.log n
  let r := LEANI1.scale n
  let h := r*L^(1/3 : ℝ)
  let b := LEANI1.cutoff α n
  let a := y-r*R
  let u := y+r*R
  obtain ⟨hn,hr,hL₀,hh,ha,hau,hu,hlen,hm,hmb,hbD,hbuf,hG,hmD,hgeom⟩ := hgeom
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans hn
  have hnorm : (n:ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization hn₀ hL₀
  change h = LEANFULLB.cubeRate n at hh
  have hb : 0 < b := hm.trans_le hmb
  have hBloc₀ : 0 ≤ BLoc := zero_le_one.trans hBLoc
  have hlen₀ : 0 ≤ u-a := sub_nonneg.mpr hau.le
  have hRdist : 0 ≤ R*h := by dsimp [h]; positivity
  obtain ⟨V,hV,hVI,hV₀,hbound,hmean⟩ :=
    hparent n ha hau hu hm hmb hbD hbuf hG hRdist hmD (fun t ht => ⟨(hgeom t ht).1,(hgeom t ht).2.1⟩)
  let E := B*r*L^(1/2 : ℝ)
  let Q := (n:ℝ)*(2*(u-a)*((K+M)*(R*h)*(BLoc*h)/b))
  let P := C*(n:ℝ)*(u-a)*E
  let W (s : CellSample n) := r*(V s+Q+P)
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    positivity
  have hP : 0 ≤ P := by
    dsimp only [P,E]
    positivity
  have hQI : Integrable (fun _ : CellSample n => Q) (cellSampleLaw μ n) := integrable_const Q
  have hPI : Integrable (fun _ : CellSample n => P) (cellSampleLaw μ n) := integrable_const P
  refine ⟨W,measurable_const.mul ((hV.add measurable_const).add measurable_const),
    ((hVI.add hQI).add hPI).const_mul _,fun s => mul_nonneg hr.le (add_nonneg (add_nonneg (hV₀ s) hQ) hP), ?_, ?_⟩
  · change (∫ s, r*(V s+Q+P) ∂cellSampleLaw μ n) ≤ _
    rw [integral_const_mul]
    have hIQ : (∫ s, V s + Q ∂cellSampleLaw μ n) =
        (∫ s, V s ∂cellSampleLaw μ n) + (∫ _ : CellSample n, Q ∂cellSampleLaw μ n) :=
      integral_add hVI hQI
    have hIP : (∫ s, V s + Q + P ∂cellSampleLaw μ n) =
        (∫ s, V s + Q ∂cellSampleLaw μ n) + (∫ _ : CellSample n, P ∂cellSampleLaw μ n) :=
      integral_add (hVI.add hQI) hPI
    rw [hIP,hIQ]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hmean _) _) hr.le).trans ?_
    exact mixed_exterior_scale_budget (α := α) (B := B) (M := BLoc)
      (G := A) (Δ := R) hr hL₀ hn₀.le hnorm hlen.le (by dsimp [q]; positivity)
      hC.le (add_nonneg hK hM) hB (zero_le_one.trans hBLoc) (by dsimp [A]; positivity) hR₀.le
  · intro s F hs hF hfit hweight p hp z hz
    have hc : y+r*p ∈ Icc a u := by
      change y-r*R ≤ y+r*p ∧ y+r*p ≤ y+r*R
      have hlp := mul_le_mul_of_nonneg_left hp.1 hr.le
      have hup := mul_le_mul_of_nonneg_left hp.2 hr.le
      rw [mul_neg] at hlp
      constructor <;> linarith
    have hfit' v (hv : |v-y| ≤ D) : |F v-v| ≤ BLoc*h := by
      have hv' := abs_le.mp hv
      rw [hh]
      exact hfit v ⟨by linarith only [hv'.1],by linarith only [hv'.2]⟩
    have hweight' : weightedError μ F ≤ E := hweight.trans_eq (by
      calc
        preliminaryRadius B n = B*r*(L^(1/3 : ℝ)*L^(1/6 : ℝ)) := by
          change B*LEANFULLB.cubeRate n*L^(1/6 : ℝ) = _
          rw [← hh]
          dsimp only [h]
          ring
        _ = E := by rw [← Real.rpow_add hL₀]; norm_num; rfl)
    let T := radialTilt (foldedRow (symmetricRow J) F y) D b
    have hlevel : |y+r*z-y| ≤ |y+r*Klev-y| := by
      rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg hKlev]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg r)
    have hraw := hbound s (y+r*p) F (fun _ => y+r*z) hs hc hF hfit'
      (fun t ht => (add_le_add_right hlevel _).trans (hgeom t ht).2.2)
    have hprefix : y+r*p-a = r*(p+R) := by dsimp [a]; ring
    have htilt : (p+R)*(T/(r*L)) = r*((n:ℝ)*(y+r*p-a)*T) := by
      have hinv : (n:ℝ)*r^2 = 1/(r*L) := by
        apply (eq_div_iff (mul_pos hr hL₀).ne').mpr
        linear_combination hnorm
      rw [hprefix]
      calc
        _ = (p+R)*T*((n:ℝ)*r^2) := by rw [hinv]; ring
        _ = _ := by ring
    have hcost := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 a)
      (show 0 ≤ (n:ℝ)*2*((K+M)*(R*h)*(BLoc*h)/b) by positivity)
    have hcost' := mul_le_mul_of_nonneg_left hweight'
      (show 0 ≤ C*(n:ℝ)*(u-a) by have := sub_nonneg.mpr hau.le; positivity)
    change |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => y+r*z) -
      (p+R)*(T/(r*L))| ≤ W s
    rw [htilt, ← mul_sub, abs_mul, abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    change |retainedExteriorCorrection s y b a (y+r*p) F (fun _ => y+r*z) -
      n*(y+r*p-a)*T| ≤ V s+Q+P
    dsimp only [Q,P]
    exact hraw.trans (add_le_add (add_le_add_left (by linarith only [hcost]) _) hcost')

/-- The fixed trial level is a special case of the common envelope. -/
theorem mixed_fixed_exterior_envelope {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y D K M B BLoc R z : ℝ} (hD : 0 < D) (hL : 0 < y-D) (hR : y+D < 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B) (hBLoc : 1 ≤ BLoc) (hR₀ : 0 < R)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let b := LEANI1.cutoff (5/12) n
      let a := y-r*R
      let x := y+r*z
      ∃ W : CellSample n → ℝ, Measurable W ∧ Integrable W (cellSampleLaw μ n) ∧
        (∀ s, 0 ≤ W s) ∧ (∫ s, W s ∂cellSampleLaw μ n) ≤ δ n ∧
        ∀ s F, (∀ j, s j ∈ legalCells) → LEANFULLB.IsCDF F →
          LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) →
          weightedError μ F ≤ preliminaryRadius B n →
          ∀ p ∈ Icc (-R) R,
            |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => x) -
              (p+R)*(radialTilt (foldedRow (symmetricRow J) F y) D b/(r*Real.log n))| ≤ W s := by
  obtain ⟨δ,hδ,he⟩ := mixed_fixed_exterior_uniform_envelope (Klev := |z|)
    hμ hJ hbase hmass₀ hmassTop hD hL hR hK hM hB hBLoc hR₀ (abs_nonneg z) hJ₀ hJM hJreg
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he] with n ⟨W,hm,hi,hn,hmean,hbound⟩
  exact ⟨W,hm,hi,hn,hmean,fun s F hs hF hf hw p hp => hbound s F hs hF hf hw p hp z le_rfl⟩

#print axioms mixed_fixed_exterior_uniform_envelope

#print axioms mixed_fixed_exterior_envelope

set_option maxHeartbeats 1000000 in
/-- Choose both fitting balls before the width and the score tolerance.
The retained exterior correction is then small on every fixed-window
prefix, simultaneously for all maximizing CDFs. -/
theorem eventual_mixed_fixed_uniform_exterior {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign η hH hI
    ∃ D > 0, 0 < y-D ∧ y+D < 1 ∧
      ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ BLoc ≥ (1:ℝ), ∀ {R Klev ξ : ℝ}, 0 < R → 0 ≤ Klev → 0 < ξ →
        ∀ᶠ n : ℕ in atTop,
          let r := LEANI1.scale n
          let b := LEANI1.cutoff (5/12) n
          let a := y-r*R
          Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun s =>
            (∀ i, s i ∈ legalCells) ∧ ∀ F ∈ maximizingFits reducedLikelihood s,
              weightedError μ F ≤ preliminaryRadius B n ∧
              LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) ∧
              ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ Klev →
                |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => y+r*z)| ≤ ξ) := by
  let μ := transformDesign η hH hI
  obtain ⟨G,hdG,hG,heq,K,hK,hreg⟩ := mixed_smooth_extension hd
  have hyJ : (y,y) ∈ closedTriangle 0 1 :=
    ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy,le_rfl⟩
  have hdiagG : 0 < G (y,y) := (heq hyJ).symm ▸ hdiag
  have hμ := mixed_smooth_for_halving hm hH hI hdG
  have hbase := occupied_base_of_mixed_design hm hH hI hdG
  obtain ⟨_, hprob⟩ := mixed_cellLaw_instances hm hH hI hdG
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  obtain ⟨M,hM,_,_,hcap⟩ := mixed_density_caps hμ
  have hG₀ p (hp : p ∈ orderedTriangle 0 1) : 0 ≤ G p :=
    hdG.2.2.2.2.2.1 p (ordered_subset_closed hp)
  have hGM p (hp : p ∈ orderedTriangle 0 1) : |G p| ≤ M := by
    rw [abs_of_nonneg (hG₀ p hp)]
    exact hcap p hp
  obtain ⟨hmass₀,hmassTop⟩ := mixed_adjacent_pair_mass hdG.2.2.1.continuousOn hy hdiagG
  obtain ⟨D,hD,hD₀,hD₁,hfit⟩ := eventual_mixed_retained_fitting hm hH hI hdG hy hdiagG
  have hL : 0 < y-D := by linarith only [hD₀,hD]
  have hR : y+D < 1 := by linarith only [hD₁,hD]
  refine ⟨D,hD,hL,hR,?_⟩
  intro ε hε
  obtain ⟨B,hB,BLoc,hBLoc,θ,hθ,hfit⟩ := hfit (ε/2) (half_pos hε)
  refine ⟨B,hB,BLoc,hBLoc,?_⟩
  intro R Klev ξ hR₀ hKlev hξ
  obtain ⟨δ,hδ,henv⟩ := mixed_fixed_exterior_uniform_envelope (Klev := Klev)
    hμ hG hbase hmass₀ hmassTop hD hL hR hK hM hB hBLoc hR₀ hKlev hG₀ hGM hreg
  have hξR : 0 < ξ/(4*R) := by positivity
  have hξε : 0 < (ξ/2)*(ε/2) := by positivity
  filter_upwards [hfit,henv,hθ.eventually_le_const hξR,hδ.eventually_le_const hξε]
    with n hfit henv hθ' hδ'
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let a := y-r*R
  obtain ⟨W,hW,hWI,hW₀,hmean,hcorr⟩ := henv
  have hmean' : (∫⁻ s, ENNReal.ofReal (W s) ∂cellSampleLaw μ n) ≤ ENNReal.ofReal (δ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hWI (ae_of_all _ hW₀)]
    exact ENNReal.ofReal_le_ofReal hmean
  let fitted (s : CellSample n) (F : ℝ → ℝ) (p z : ℝ) :=
    r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => y+r*z)
  let tilt (F : ℝ → ℝ) :=
    radialTilt (foldedRow (symmetricRow G) F y) D b/(r*Real.log n)
  let err (s : CellSample n) (F : ℝ → ℝ) (p z : ℝ) := fitted s F p z - (p+R)*tilt F
  have hExc := exterior_envelope_small hW hmean' (half_pos hξ)
  have hδ'' : δ n / (ξ/2) ≤ ε/2 := by
    apply (div_le_iff₀ (half_pos hξ)).mpr
    simpa only [mul_comm] using hδ'
  have hbudget : ENNReal.ofReal (ε/2) + ENNReal.ofReal (δ n)/ENNReal.ofReal (ξ/2) ≤
      ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_div_of_pos (half_pos hξ)]
    refine (add_le_add_left (ENNReal.ofReal_le_ofReal hδ'') _).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]
  refine (hfit.union hExc).mono hbudget ?_
  rintro s ⟨⟨hs,_,hfit⟩,he⟩
  refine ⟨hs,fun F hF => ?_⟩
  obtain ⟨hw,hl,hT⟩ := hfit F hF
  refine ⟨hw,hl,fun p hp z hz => ?_⟩
  have herr : |err s F p z| ≤ ξ/2 :=
    (hcorr s F hs (mixed_isCDF_iff.mp hF.1) hl hw p hp z hz).trans (he)
  have hnonneg : 0 ≤ p+R := by linarith only [hp.1]
  have hle : p+R ≤ 2*R := by linarith only [hp.2]
  have htilt : |(p+R)*tilt F| ≤ ξ/2 := by
    rw [abs_mul,abs_of_nonneg hnonneg]
    calc
      _ ≤ (p+R)*(ξ/(4*R)) := mul_le_mul_of_nonneg_left (hT.trans hθ') hnonneg
      _ ≤ (2*R)*(ξ/(4*R)) := mul_le_mul_of_nonneg_right hle hξR.le
      _ = _ := by field_simp; ring
  change |fitted s F p z| ≤ ξ
  rw [show fitted s F p z = err s F p z + (p+R)*tilt F by dsimp [err]; ring]
  exact (abs_add_le _ _).trans ((add_le_add herr htilt).trans_eq (add_halves ξ))

/-- The comparison at one fixed trial level follows from the common band. -/
theorem eventual_mixed_fixed_exterior {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) :
    let μ := transformDesign η hH hI
    ∃ D > 0, 0 < y-D ∧ y+D < 1 ∧
      ∀ ε > 0, ∃ B ≥ (0:ℝ), ∃ BLoc ≥ (1:ℝ), ∀ {R z ξ : ℝ}, 0 < R → 0 < ξ →
        ∀ᶠ n : ℕ in atTop,
          let r := LEANI1.scale n
          let b := LEANI1.cutoff (5/12) n
          let a := y-r*R
          let x := y+r*z
          Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun s =>
            (∀ i, s i ∈ legalCells) ∧ ∀ F ∈ maximizingFits reducedLikelihood s,
              weightedError μ F ≤ preliminaryRadius B n ∧
              LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) ∧
              ∀ p ∈ Icc (-R) R,
                |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => x)| ≤ ξ) := by
  obtain ⟨D,hD,hL,hR,hball⟩ := eventual_mixed_fixed_uniform_exterior hm hH hI hd hy hdiag
  refine ⟨D,hD,hL,hR,?_⟩
  intro ε hε
  obtain ⟨B,hB,BLoc,hBLoc,he⟩ := hball ε hε
  refine ⟨B,hB,BLoc,hBLoc,?_⟩
  intro R z ξ hR₀ hξ
  filter_upwards [he (Klev := |z|) hR₀ (abs_nonneg z) hξ] with n h
  exact h.mono le_rfl (fun s ⟨hs,hf⟩ =>
    ⟨hs,fun F hF => let ⟨hw,hl,hh⟩ := hf F hF; ⟨hw,hl,fun p hp => hh p hp z le_rfl⟩⟩)

#print axioms eventual_mixed_fixed_uniform_exterior

#print axioms eventual_mixed_fixed_exterior

end GW.LEANFULLA
