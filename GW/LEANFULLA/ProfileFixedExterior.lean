import GW.LEANFULLA.FixedExterior
import GW.LEANFULLA.ProfileRetainedFitting

/-! The fixed-window score transfer for a true-pinned exterior. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANFBALL LEANJ4A
open LEANG3 (Except)
open LEANG1 (orderedTriangle)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private ordered_subset_closed from GW.LEANFULLA.Marginals

set_option maxHeartbeats 1000000 in
/-- Choose both fitting balls before the width and the score tolerance.
The retained exterior correction is then small on every fixed-window
prefix, simultaneously for all true-pinned CDF maxima. -/
theorem eventual_mixed_pinned_fixed_uniform_exterior {t₀ t₁ : ℝ} {H : ℝ → ℝ}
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
            (∀ i, s i ∈ legalCells) ∧ ∀ F, IsCDF F → F y = y →
              (∀ G, IsCDF G → G y = y → reducedLikelihood s G ≤ reducedLikelihood s F) →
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
  obtain ⟨D,hD,hD₀,hD₁,hfit⟩ := eventual_mixed_pinned_retained_fitting hm hH hI hdG hy hdiagG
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
  refine ⟨hs,fun F hF hpin hmax => ?_⟩
  obtain ⟨hw,hl,hT⟩ := hfit F hF hpin hmax
  refine ⟨hw,hl,fun p hp z hz => ?_⟩
  have herr : |err s F p z| ≤ ξ/2 :=
    (hcorr s F hs (mixed_isCDF_iff.mp hF) hl hw p hp z hz).trans (he)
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

/-- The pinned comparison at one trial level follows from the common band. -/
theorem eventual_mixed_pinned_fixed_exterior {t₀ t₁ : ℝ} {H : ℝ → ℝ}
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
            (∀ i, s i ∈ legalCells) ∧ ∀ F, IsCDF F → F y = y →
              (∀ G, IsCDF G → G y = y → reducedLikelihood s G ≤ reducedLikelihood s F) →
              weightedError μ F ≤ preliminaryRadius B n ∧
              LeanHalv.fitsOn F y D (BLoc*LEANFULLB.cubeRate n) ∧
              ∀ p ∈ Icc (-R) R,
                |r*retainedExteriorCorrection s y b a (y+r*p) F (fun _ => x)| ≤ ξ) := by
  obtain ⟨D,hD,hL,hR,hball⟩ := eventual_mixed_pinned_fixed_uniform_exterior hm hH hI hd hy hdiag
  refine ⟨D,hD,hL,hR,?_⟩
  intro ε hε
  obtain ⟨B,hB,BLoc,hBLoc,he⟩ := hball ε hε
  refine ⟨B,hB,BLoc,hBLoc,?_⟩
  intro R z ξ hR₀ hξ
  filter_upwards [he (Klev := |z|) hR₀ (abs_nonneg z) hξ] with n h
  exact h.mono le_rfl (fun s ⟨hs,hf⟩ =>
    ⟨hs,fun F hF hp hm => let ⟨hw,hl,hh⟩ := hf F hF hp hm; ⟨hw,hl,fun p hp => hh p hp z le_rfl⟩⟩)

#print axioms eventual_mixed_pinned_fixed_uniform_exterior

/-- The fitted exterior corrections are small on the same sample event
for both fits and every prefix and trial level in the two bands. -/
theorem eventual_mixed_profile_uniform_exteriors {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) {R Klev ξ ε : ℝ} (hR : 0 < R) (hKlev : 0 ≤ Klev) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let cutoff := LEANI1.cutoff (5/12) n
      Except (cellSampleLaw (transformDesign η hH hI) n) (ENNReal.ofReal ε) (fun cells =>
        let good (F : ℝ → ℝ) := ∀ p ∈ Icc (-R) R, ∀ z : ℝ, |z| ≤ Klev →
          |r*retainedExteriorCorrection cells y cutoff (y-r*R) (y+r*p) F (fun _ => y+r*z)| ≤ ξ
        (∀ F ∈ maximizingFits reducedLikelihood cells, good F) ∧
        (∀ F, IsCDF F → F y = y →
          (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
          good F)) := by
  have hhalf := half_pos hε
  obtain ⟨_,_,_,_,hfree⟩ := eventual_mixed_fixed_uniform_exterior hm hH hI hd hy hdiag
  obtain ⟨_,_,_,_,hpin⟩ := eventual_mixed_pinned_fixed_uniform_exterior hm hH hI hd hy hdiag
  obtain ⟨_,_,_,_,hfree⟩ := hfree (ε/2) hhalf
  obtain ⟨_,_,_,_,hpin⟩ := hpin (ε/2) hhalf
  filter_upwards [hfree (Klev := Klev) hR hKlev hξ, hpin (Klev := Klev) hR hKlev hξ] with n hfree hpin
  refine (hfree.union hpin).mono ?_ ?_
  · rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]
  · rintro cells ⟨⟨_,hfree⟩,_,hpin⟩
    exact ⟨fun F hF => (hfree F hF).2.2,fun F hF hp hm => (hpin F hF hp hm).2.2⟩

#print axioms eventual_mixed_profile_uniform_exteriors

/-- At a fixed trial level, the fitted exterior corrections for both
global fits are small on the same occupied-cell event. -/
theorem eventual_mixed_profile_fixed_exteriors {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hdiag : 0 < J (y,y)) {R z ξ ε : ℝ} (hR : 0 < R) (hξ : 0 < ξ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let cutoff := LEANI1.cutoff (5/12) n
      Except (cellSampleLaw (transformDesign η hH hI) n) (ENNReal.ofReal ε) (fun cells =>
        let good (F : ℝ → ℝ) := ∀ p ∈ Icc (-R) R,
          |r*retainedExteriorCorrection cells y cutoff (y-r*R) (y+r*p) F (fun _ => y+r*z)| ≤ ξ
        (∀ F ∈ maximizingFits reducedLikelihood cells, good F) ∧
        (∀ F, IsCDF F → F y = y →
          (∀ G, IsCDF G → G y = y → reducedLikelihood cells G ≤ reducedLikelihood cells F) →
          good F)) := by
  filter_upwards [eventual_mixed_profile_uniform_exteriors hm hH hI hd hy hdiag
    hR (abs_nonneg z) hξ hε] with n h
  exact h.mono le_rfl (fun s ⟨hf,hp⟩ =>
    ⟨fun F hF p hp₁ => hf F hF p hp₁ z le_rfl,
      fun F hF hpin hmax p hp₁ => hp F hF hpin hmax p hp₁ z le_rfl⟩)

#print axioms eventual_mixed_profile_fixed_exteriors
#print axioms eventual_mixed_pinned_fixed_exterior

end GW.LEANFULLA
