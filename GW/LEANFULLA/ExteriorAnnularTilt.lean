import GW.LEANFULLA.ExteriorAnnularExpectation
import GW.LEANFULLA.ExteriorNormalization

/-! Identify the mixed annular population score with the signed radial tilt. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1
open LEANPEEL (partnerDistance)
open LEANQR (symmetricRow annulusSide)
open LEANTILT (radialTilt foldedRow)
open private chart annulusSide_measurable annulusSide_bound from GW.LEANQR.Tilt

set_option maxHeartbeats 1000000 in
/-- In the true mixed law, the linearized mean over the retained annulus
equals the signed radial tilt up to the density error in Lemma S5. -/
theorem mixed_exterior_linear_mean_tilt {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y a c b D δ m K M : ℝ} (hac : a ≤ c) (hb : 0 < b) (hD : b ≤ D)
    (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : 0 < y-D) (hR : y+D < 1)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q)
    {F : ℝ → ℝ} (hF : Measurable F) (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m)
    (hlocal : ∀ t ∈ Ioc a c, |t-y| < b ∧ |t-y| ≤ δ) :
    let mean (upper : Bool) := exteriorLinearMean μ upper (Ioc a c)
      (partnerDistance upper y ⁻¹' Ico b D) y F
    |mean false + mean true - (c-a) * radialTilt (foldedRow (symmetricRow J) F y) D b| ≤
      2*(c-a)*((K+M)*δ*m/b) := by
  intro mean
  obtain ⟨C, hC, ν, hprob, hν⟩ := normalize_adjacent_pair_law hJ hmass₀ hmassTop
  letI : IsProbabilityMeasure ν := hprob
  let j (p : ℝ × ℝ) := J p / C
  have hj : Measurable j := hJ.div_const C
  have hj₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ j p := fun p hp => div_nonneg (hJ₀ p hp) hC.le
  have hjM : ∀ p ∈ orderedTriangle 0 1, |j p| ≤ M/C := by
    intro p hp
    rw [show j p = J p/C from rfl, abs_div, abs_of_pos hC]
    exact div_le_div_of_nonneg_right (hJM p hp) hC.le
  have hjreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1,
      |j p-j q| ≤ (K/C)*dist p q := by
    intro p hp q hq
    change |J p/C-J q/C| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hC, div_mul_eq_mul_div₀]
    exact div_le_div_of_nonneg_right (hJreg p hp q hq) hC.le
  have hscale p : J p = C*j p := by
    dsimp [j]
    field_simp [hC.ne']
  have hVol : (volume : Measure (ℝ × ℝ)).restrict (Ioc a c ×ˢ Ico b D) =
      volume.restrict (Ioc a c ×ˢ Icc b D) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ico_eq_restrict_Icc,
      Measure.prod_restrict]
  let A (upper : Bool) := ∫ o, annulusSide upper y a c b D F o ∂observationLaw ν id
  have hmeans (upper : Bool) : mean upper = C * A upper := by
    dsimp only [mean, A]
    rw [mixed_exterior_linear_mean_radial hμ upper measurableSet_Ioc hb.le hL hR
      (fun t ht => (hlocal t ht).1) hF,
      LEANQR.annulus_side_mean ν hj hν hj₀ upper hb hm hF hfit (fun t ht => (hlocal t ht).1) hL hR,
      hVol, ← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc)
    intro p _
    dsimp only
    rw [hscale (chart upper y p)]
    ring
  have htilt : radialTilt (foldedRow (symmetricRow J) F y) D b =
      C * radialTilt (foldedRow (symmetricRow j) F y) D b := by
    unfold radialTilt
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext d
    unfold foldedRow symmetricRow
    rw [hscale (min y (y+d), max y (y+d)), hscale (min y (y-d), max y (y-d))]
    ring
  letI := observationLaw_probability ν validCDF_id
  have hI (upper : Bool) : Integrable (annulusSide upper y a c b D F) (observationLaw ν id) := by
    refine ⟨(annulusSide_measurable upper y a c b D hF).aestronglyMeasurable, ?_⟩
    exact hasFiniteIntegral_of_bounded (ae_of_all _ fun o => by
      rw [Real.norm_eq_abs]
      exact annulusSide_bound upper hb hm hfit o)
  have h := LEANQR.annulus_population_tilt ν hj hν hac hb hD hδ hm
    (div_nonneg hK hC.le) (div_nonneg hM hC.le) hL hR hj₀ hjM hjreg hF hfit hlocal
  rw [integral_add (hI false) (hI true)] at h
  rw [hmeans false, hmeans true, htilt]
  let T := radialTilt (foldedRow (symmetricRow j) F y) D b
  change |C*A false+C*A true-(c-a)*(C*T)| ≤ _
  rw [show C*A false+C*A true-(c-a)*(C*T) = C*(A false+A true-(c-a)*T) by ring,
    abs_mul, abs_of_pos hC]
  refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
  field_simp [hC.ne', hb.ne']
  ring

#print axioms mixed_exterior_linear_mean_tilt

set_option maxHeartbeats 1000000 in
/-- One data-only bound works for both partner orientations and every
prefix of the growing comparison interval. The remaining deterministic
error is proportional to the length of the chosen prefix. -/
theorem mixed_annular_score_vs_tilt_expectation {μ : Design}
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y a u b D δ m K M G : ℝ} (hau : a ≤ u) (hm : 0 < m) (hmb : m ≤ b) (hD : b ≤ D)
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hG : 0 ≤ G) (hbuf : 4*G ≤ b)
    (hL : 0 < y-D) (hR : y+D < 1)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q)
    (hloc : ∀ t ∈ Icc a u, |t-y| < b ∧ |t-y| ≤ δ)
    (N : ℕ) (hN : D ≤ FG_GWC2.dyad b N) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s, 0 ≤ V s) ∧
      (∀ s (c : ℝ) (F w : ℝ → ℝ), c ∈ Icc a u → Monotone F →
        (∀ v, |v-y| ≤ D → |F v-v| ≤ m) → (∀ t ∈ Icc a u, |w t-y|+m ≤ G) →
        let score (upper : Bool) := exteriorScoreCorrection s upper (Ioc a c)
          (partnerDistance upper y ⁻¹' Ico b D) F w
        |score false + score true - n*(c-a)*radialTilt (foldedRow (symmetricRow J) F y) D b| ≤
          V s + n*(2*(c-a)*((K+M)*δ*m/b))) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤
        2*(384 * Real.sqrt (n*(3*M)*(u-a)*m/b) / (1 - (2 : ℝ) ^ (-(1/2 : ℝ))) +
          36*n*M*(u-a)*m*G/b) := by
  have hl : y-b ≤ a := by
    have h := abs_lt.mp (hloc a ⟨le_rfl, hau⟩).1
    linarith [h.1]
  have hu : u ≤ y+b := by
    have h := abs_lt.mp (hloc u ⟨hau, le_rfl⟩).1
    linarith [h.2]
  have hcap p hp := (le_abs_self _).trans (hJM p hp)
  obtain ⟨L, hLmeas, hLint, hL₀, hLdom, hLmean⟩ :=
    mixed_annular_score_expectation μ n hJ hbase hM hcap false
      hau hm hmb hG hbuf hl hu N hN
  obtain ⟨U, hUmeas, hUint, hU₀, hUdom, hUmean⟩ :=
    mixed_annular_score_expectation μ n hJ hbase hM hcap true
      hau hm hmb hG hbuf hl hu N hN
  refine ⟨fun s => L s+U s, hLmeas.add hUmeas, hLint.add hUint,
    (fun s => add_nonneg (hL₀ s) (hU₀ s)), ?_, ?_⟩
  · intro s c F w hc hF hfit hw score
    have hS : Icc a u ∩ Ioc a c = Ioc a c :=
      inter_eq_right.mpr (fun _ ht => ⟨ht.1.le, ht.2.trans hc.2⟩)
    let pop (upper : Bool) := exteriorLinearMean μ upper (Ioc a c)
      (partnerDistance upper y ⁻¹' Ico b D) y F
    let tilt := (c-a)*radialTilt (foldedRow (symmetricRow J) F y) D b
    have hf := hLdom s (Ioc a c) F w ordConnected_Ioc hF hfit hw
    have ht := hUdom s (Ioc a c) F w ordConnected_Ioc hF hfit hw
    rw [hS] at hf ht
    have hPop := mixed_exterior_linear_mean_tilt hμ hJ hmass₀ hmassTop hc.1 (hm.trans_le hmb)
      hD hδ hm.le hK hM hL hR hJ₀ hJM hJreg hF.measurable
      (fun v hv => hfit v hv.2) (fun t ht => hloc t ⟨ht.1.le, ht.2.trans hc.2⟩)
    change |pop false + pop true - tilt| ≤ _ at hPop
    rw [mul_assoc (n:ℝ) (c-a)]
    change |score false + score true - n*tilt| ≤ _
    rw [show score false + score true - n*tilt =
      ((score false - n*pop false) + (score true - n*pop true)) + n*(pop false+pop true-tilt) by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hf ht)) ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact mul_le_mul_of_nonneg_left hPop (Nat.cast_nonneg n)
  · rw [integral_add hLint hUint, two_mul]
    exact add_le_add hLmean hUmean

#print axioms mixed_annular_score_vs_tilt_expectation

end GW.LEANFULLA
