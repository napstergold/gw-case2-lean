import GW.LEANFULLA.ExteriorPopulationLaw
import GW.LEANFULLA.ExteriorNormalization
import GW.LEANFULLA.ExteriorMass
import GW.LEANHALV2.Population

/-! Population linearization of a retained annulus on the mixed law. -/

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANBRK FG_GWC4 LEANFBALL LEANFBALL2 LEANPEEL
open LEANQR (symmetricRow)
open private tilt_integrable from GW.LEANHALV2.Population
open LEANTILT (radialTilt foldedRow)

/-- The mixed mean has the compact radial linearization on each band.
The normalization factor cancels from both the leading term and its error. -/
theorem mixed_preliminary_band_population_tilt {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ L*dist p q)
    {y Δ c a B m : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (ha : 0 < a) (haB : a ≤ B) (hm : 0 ≤ m) (hbuf : 8*(3*Δ+m) ≤ a)
    (hy₀ : 0 < y-B) (hy₁ : y+B < 1) (N : ℕ) (hN : B ≤ FG_GWC2.dyad a N)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hball : ∀ v, |v-y| ≤ B → |F v-v| ≤ m) :
    let means (upper : Bool) := ∑ k : Fin N, ∫ o,
      cellScore upper (preliminaryPrefix y Δ c) (partnerBand upper y a B k)
        F (comparisonLevel y Δ) o ∂exteriorLaw μ
    let len := c-(y-Δ/8)
    |means false + means true - len * radialTilt (foldedRow (symmetricRow J) F y) B a| ≤
      2*(12*m*(3*Δ+m)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*m/a) := by
  intro means len
  obtain ⟨C,hC,ν,hprob,hν⟩ := normalize_adjacent_pair_law hJ hmass₀ hmassTop
  letI : IsProbabilityMeasure ν := hprob
  let j := fun p : ℝ × ℝ => J p / C
  have hj : Measurable j := hJ.div_const C
  have hj₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ j p := fun p hp => div_nonneg (hJ₀ p hp) hC.le
  have hjM : ∀ p ∈ orderedTriangle 0 1, |j p| ≤ M/C := by
    intro p hp
    rw [show j p = J p / C from rfl, abs_div, abs_of_pos hC]
    exact div_le_div_of_nonneg_right (hJM p hp) hC.le
  have hjreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1,
      |j p-j q| ≤ (L/C)*dist p q := by
    intro p hp q hq
    change |J p/C-J q/C| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hC, div_mul_eq_mul_div₀]
    exact div_le_div_of_nonneg_right (hreg p hp q hq) hC.le
  have hscale (p : ℝ × ℝ) : J p = C*j p := by
    dsimp [j]
    field_simp [hC.ne']
  let S := preliminaryPrefix y Δ c
  let w := comparisonLevel y Δ
  let f (p : ℝ × ℝ) := (w p.1-F p.2)⁻¹-(w p.1-p.2)⁻¹
  have hw : Measurable w := by
    unfold w comparisonLevel
    exact (measurable_id.add_const _).div_const _
  have hf : Measurable f :=
    ((hw.comp measurable_fst).sub (hF.comp measurable_snd)).inv.sub
      (((hw.comp measurable_fst).sub measurable_snd).inv)
  have hS : MeasurableSet S := measurableSet_Ico.inter measurableSet_Iic
  have hmeans (upper : Bool) :
      means upper = C * ∑ k : Fin N, ∫ o, cellScore upper S
        (partnerBand upper y a B k) F w o ∂observationLaw ν id := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    let V := partnerBand upper y a B k
    have hV : MeasurableSet V := (LEANPEEL.partnerBand_ordConnected upper y a B k).measurableSet
    have hEligible : MeasurableSet (eligible upper S V) := measurable_eligible upper hS hV
    change (∫ o, (eligible upper S V).indicator (fun o => f (visits upper o)) o ∂exteriorLaw μ) =
      C * ∫ o, (eligible upper S V).indicator (fun o => f (visits upper o)) o ∂observationLaw ν id
    rw [integral_indicator hEligible, integral_indicator hEligible]
    exact rescale_exterior_middle_integral hμ ν hj hν hj₀ (fun p _ => hscale p) upper hS hV hf
  have htilt : radialTilt (foldedRow (symmetricRow J) F y) B a =
      C * radialTilt (foldedRow (symmetricRow j) F y) B a := by
    unfold radialTilt
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext d
    unfold foldedRow symmetricRow
    rw [hscale (min y (y+d), max y (y+d)), hscale (min y (y-d), max y (y-d))]
    ring
  have h := LEANHALV2.preliminary_band_population_tilt ν hj hν
    (div_nonneg hM hC.le) (div_nonneg hL hC.le) hj₀ hjM hjreg
    hΔ hc ha haB hm hbuf hy₀ hy₁ N hN hF hball
  dsimp only at h
  rw [hmeans false, hmeans true, htilt]
  let A (upper : Bool) := ∑ k : Fin N, ∫ o, cellScore upper S
    (partnerBand upper y a B k) F w o ∂observationLaw ν id
  let T := radialTilt (foldedRow (symmetricRow j) F y) B a
  change |C*A false+C*A true-len*(C*T)| ≤ _
  rw [show C*A false+C*A true-len*(C*T) = C*(A false+A true-len*T) by ring,
    abs_mul, abs_of_pos hC]
  refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
  change C * (2*(12*m*(3*Δ+m)*(3*(M/C)*len)/a)+2*len*((L/C+M/C)*(3*Δ)*m/a)) = _
  field_simp [hC.ne']
  ring

/-- The two fitted zones consume a single signed annular budget at the
retained radius. Their respective nonlinear errors are paid separately. -/
theorem mixed_preliminary_two_annuli_tilt {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    {y₀ : ℝ} (hy₀' : y₀ ∈ Ioo 0 1) (hpos : 0 < J (y₀,y₀))
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ L*dist p q)
    {y Δ c b d D m : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D) (hm : 0 ≤ m)
    (hbuf : 32*Δ ≤ b) (hbuf' : 8*(3*Δ+m) ≤ d)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hlocal : ∀ v, |v-y| ≤ d → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ m) :
    let P := exteriorLaw μ
    let S := preliminaryPrefix y Δ c
    let w := comparisonLevel y Δ
    let mean (upper : Bool) :=
      (∑ j : Fin K, ∫ o, cellScore upper S (partnerBand upper y b d j) F w o ∂P) +
        (∑ j : Fin H, ∫ o, cellScore upper S (partnerBand upper y d D j) F w o ∂P)
    let len := c-(y-Δ/8)
    let cost a e := 2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*e/a)
    |mean false + mean true -
      len*LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b| ≤ cost b Δ + cost d m := by
  intro P S w mean len cost
  obtain ⟨hzero,hfinite⟩ :=
    mixed_adjacent_pair_mass hμ.2.2.2.2.2.1.continuousOn hy₀' hpos
  have hd := hb.trans_le hbd
  have h₁ := mixed_preliminary_band_population_tilt hμ hJ hzero hfinite hM hL hJ₀ hJM hreg hΔ hc
    hb hbd hΔ.le (by linarith) (by linarith) (by linarith) K hK hF.1.measurable hlocal
  have h₂ := mixed_preliminary_band_population_tilt hμ hJ hzero hfinite hM hL hJ₀ hJM hreg hΔ hc
    hd hdD hm hbuf' hy₀ hy₁ H hH hF.1.measurable hcoarse
  have hTilt :
      LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) d b +
        LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d =
        LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b :=
    intervalIntegral.integral_add_adjacent_intervals
      (tilt_integrable hJ hJM hF hb hbd (by linarith) (by linarith))
      (tilt_integrable hJ hJM hF hd hdD hy₀ hy₁)
  rw [← hTilt]
  dsimp only [mean,cost,P,S,w,len]
  dsimp only at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

#print axioms mixed_preliminary_band_population_tilt
#print axioms mixed_preliminary_two_annuli_tilt

end GW.LEANFULLA
