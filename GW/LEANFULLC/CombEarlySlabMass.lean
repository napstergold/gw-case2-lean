import GW.LEANFULLC.CombEarlySample
import GW.LEANFULLC.CombReturnSlabCount

/-! The non-left sampling probabilities of the two teeth, gap and buffer. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open private comb_return_labelled_slab_mass from GW.LEANFULLC.CombReturnSlabCount
open private observation_visit_ne from GW.LEANI2.Geometry

noncomputable section

private theorem comb_slab_single_profile {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (i : Fin 3) {a b p q : ℝ} (hband : Ioc a b ⊆ combCheckpointBand)
    (hprofile : ∀ u ∈ Ioc a b, u ≠ p → u ≠ q → u ∈ D.profileRegion i) :
    observationLaw μ id (combReturnSlab a b) =
      ENNReal.ofReal (combNonLeftMass D i) * ENNReal.ofReal (D.profileHeight i) *
        ENNReal.ofReal (b-a) := by
  have he : combReturnSlab a b =ᵐ[observationLaw μ id]
      (combReturnSlab a b ∩ combReturnRowEvent D i : Set Observation) := by
    filter_upwards [observation_visit_ne μ hμ 1 p, observation_visit_ne μ hμ 1 q] with o hp hq
    apply propext
    exact ⟨fun ho => ⟨ho,⟨⟨hband ho.1,hprofile _ ho.1 hp hq⟩,ho.2⟩⟩,And.left⟩
  have hae (t : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
    change ({t}ᶜ : Set ℝ) ∈ ae volume
    exact compl_mem_ae_iff.2 (measure_singleton t)
  have hv : (Ioc a b ∩ D.profileRegion i : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioc a b := by
    filter_upwards [hae p,hae q] with u hp hq
    exact propext ⟨And.left,fun hu => ⟨hu,hprofile u hu hp hq⟩⟩
  rw [measure_congr he, comb_return_labelled_slab_mass hD μ hμ i hband,
    measure_congr hv, Real.volume_Ioc]

/-- Multiplying these visit probabilities by the sample size gives
the count means used before (S10.13). The atomless marginals handle
both shared strip endpoints. -/
theorem comb_early_cell_slab_masses {D : CombDesign} (hD : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (j : ℕ) (i : Fin (D.cells j)) :
    let P := fun a b => observationLaw μ id (combReturnSlab a b)
    let s := D.spacing j
    let w := D.stripWidth j
    let z := D.center j i
    let a := z-s/2+s/8
    let Z := combNonLeftMass D
    P (z-2*w) (z-w) = ENNReal.ofReal (2*s*Z 1) ∧
    P (z-w) (z+w) = ENNReal.ofReal (2*w*D.filler*Z 0) ∧
    P (z+w) (z+2*w) = ENNReal.ofReal (2*s*Z 2) ∧
    P a (z-2*w) = ENNReal.ofReal ((3*s/8-2*w)*D.filler*Z 0) := by
  intro P s w z a Z
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃,_⟩ := comb_early_cell_cut_window hD j i
  have hband {a' b' : ℝ} (ha' : a ≤ a') (hb' : b' ≤ z+2*w) :
      Ioc a' b' ⊆ combCheckpointBand := fun _ hu =>
    ⟨(ha.trans ha').trans hu.1.le, hu.2.trans (hb'.trans hb)⟩
  have hs (p : Fin 3) {a' b' : ℝ} (ha' : a ≤ a') (hb' : b' ≤ z+2*w)
      (hh : ∀ u ∈ Ioc a' b', u ≠ z-2*w → u ≠ z+w → u ∈ D.profileRegion p) :
      P a' b' = ENNReal.ofReal (Z p * D.profileHeight p * (b'-a')) := by
    have hp := comb_slab_single_profile hD μ hμ p (hband ha' hb') hh
    have hZ : 0 ≤ Z p := (by norm_num : (0:ℝ) ≤ 44/100).trans (comb_non_left_mass hD p).1
    have hH : 0 ≤ D.profileHeight p := by
      unfold CombDesign.profileHeight
      split_ifs
      · exact hD.2.2.2.2.2.2.2.2.1.le
      · exact div_nonneg (by norm_num) hD.2.2.1.le
    change observationLaw μ id (combReturnSlab a' b') = _
    rw [hp, ← ENNReal.ofReal_mul hZ, ← ENNReal.ofReal_mul (mul_nonneg hZ hH)]
  have hht (p : Fin 3) (hp : p ≠ 0) : D.profileHeight p*w = 2*s := by
    have hθ := hD.2.2.1.ne'
    rw [CombDesign.profileHeight, if_neg hp]
    change (8/D.theta)*(D.theta*s/4) = 2*s
    field_simp
    ring
  have he := hs 1 h₀ (h₂.trans h₃) (fun u hu hp hq =>
    (comb_early_cell_visit_profiles hD j i hp hq).2.1 hu)
  have hg := hs 0 (h₀.trans h₁) h₃ (fun u hu hp hq =>
    (comb_early_cell_visit_profiles hD j i hp hq).2.2.1 hu)
  have hl := hs 2 (h₀.trans (h₁.trans h₂)) le_rfl (fun u hu hp hq =>
    (comb_early_cell_visit_profiles hD j i hp hq).2.2.2 hu)
  have hbuf := hs 0 le_rfl (h₁.trans (h₂.trans h₃)) (fun u hu hp hq =>
    (comb_early_cell_visit_profiles hD j i hp hq).1 hu)
  have hfill : D.profileHeight 0 = D.filler := by simp [CombDesign.profileHeight]
  refine ⟨?_,?_,?_,?_⟩
  · rw [he, show z-w-(z-2*w) = w by ring, mul_assoc, hht 1 (by decide), mul_comm]
  · rw [hg,hfill]
    congr 1
    ring
  · rw [hl, show z+2*w-(z+w) = w by ring, mul_assoc, hht 2 (by decide), mul_comm]
  · rw [hbuf,hfill]
    congr 1
    dsimp only [a]
    ring

#print axioms comb_early_cell_slab_masses

end

end GW.LEANFULLC
