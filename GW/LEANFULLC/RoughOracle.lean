import GW.LEANFULLC.Preliminary
import GW.LEANK1.Moving
import GW.LEANJ3.Mesh

/-! The retained oracle needs boundedness and continuity at the target
on the diagonal. The same marked sample law can use a bounded density
outside the probability square. -/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace GW.LEANFULLC

open LEANG1 LEANH2 LEANINT2 LEANI1 LEANJ5B LEANMIX

private abbrev I := Icc (0 : ℝ) 1

private theorem bounded_oracle_density (μ : Measure (Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y M w : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hw : 0 < w) (hγ : 0 < γ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hreg : HolderOnWith A γ J (diagonalStrip w)) :
    ∃ G : ℝ × ℝ → ℝ, Measurable G ∧ (∀ p, |G p| ≤ M) ∧
      μ.map visitPair = originalDesign 0 1 G ∧ ContinuousAt G (y,y) ∧ G (y,y) = J (y,y) := by
  have hy' : (y,y) ∈ I ×ˢ I := ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩
  have hM : 0 ≤ M := (hcap _ hy').1.trans (hcap _ hy').2
  let G (p : ℝ × ℝ) := min M (max 0 (J p))
  have hsame (p) (hp : p ∈ I ×ˢ I) : G p = J p := by
    dsimp [G]
    rw [max_eq_right (hcap p hp).1,min_eq_right (hcap p hp).2]
  have hg : Measurable G := measurable_const.min (measurable_const.max hJ)
  have hgc : ContinuousAt G (y,y) := continuousAt_const.min
    (continuousAt_const.max (continuousAt_holder_diagonal hy hw hγ hreg))
  refine ⟨G,hg,fun p => ?_,?_,hgc,hsame _ hy'⟩
  · rw [abs_of_nonneg (le_min hM (le_max_left _ _))]
    exact min_le_left _ _
  · rw [hμ]
    unfold originalDesign
    apply withDensity_congr_ae
    have htri : MeasurableSet (orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    filter_upwards [ae_restrict_mem (μ := volume) htri] with p hp
    exact congrArg ENNReal.ofReal (hsame p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩).symm

/-- The fixed-window process for the retained oracle has the same Brownian
coefficient and quadratic drift under the rough visit hypotheses. -/
theorem rough_retained_oracle_window (obs : Observation)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y M w α z : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hw : 0 < w) (hγ : 0 < γ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hreg : HolderOnWith A γ J (diagonalStrip w))
    (hα : 0 < α) (hα' : α < 1) {R : ℕ} (hR : 0 < R) :
    LEANINT2.WindowLimit (rowProbability obs μ inferInstance) brownianProbability R
      (LEANG5.oracleScore (B := LEANH3.continuousDyadic) (Real.sqrt (2*J (y,y)/3)) z)
      (LEANINT3.retainedOracle y α z R) := by
  obtain ⟨G,hG,hGM,hμG,hGc,hGdiag⟩ := bounded_oracle_density μ hJ hμ hy hw hγ hcap hreg
  have hG₀ : 0 ≤ G (y,y) := by
    rw [hGdiag]
    exact (hcap _ ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩).1
  rw [← hGdiag]
  have hσ : (Real.sqrt (2*G (y,y)/3))^2 = 2*G (y,y)/3 := Real.sq_sqrt (by positivity)
  apply windowLimit_of_cell_moments_and_mesh obs μ hG hμG (fun p _ => hGM p) hy.1 hy.2 hα R
  · intro s t hs hst ht
    rw [hσ]
    exact LEANJ1.tendsto_cell_mean μ hG hμG hGM hGc hG₀ hy.1 hy.2 hα hα' hs hst ht
  · intro s t _ hst _
    rw [hσ]
    exact LEANJ2.tendsto_cell_second_moment μ hG hμG hGM hy.1 hy.2 hα hGc hG₀ hst
  · exact LEANJ3.retained_row_mesh obs μ hG hμG hGM hGc hG₀ hy.1 hy.2 hα hα' hR
      (fun _ _ _ hst _ => LEANJ2.tendsto_cell_second_moment μ hG hμG hGM hy.1 hy.2 hα hGc hG₀ hst)

/-- The moving-level oracle has quadratic drift on the growing cube-root
strip for bounded designs with a positive diagonal. -/
theorem rough_growing_oracle_drift (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y M w α C : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hw : 0 < w) (hγ : 0 < γ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hreg : HolderOnWith A γ J (diagonalStrip w))
    (hdiag : 0 < J (y,y)) (hα : 1/3 < α) (hα' : α < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ a z p : ℝ, 1 ≤ a → z ≤ a/2 → 0 ≤ p →
      scale n * |z| ≤ C*cutoff (1/3) n → scale n * |a+p| ≤ C*cutoff (1/3) n →
      let r := scale n
      let c := cutoff α n
      let x := LEANINT.testLevel y z n
      (2*J (y,y)/3)/16 * (p*(2*a+p)) ≤
        (n : ℝ) * ∫ o, growingMark y c r (y+r*a) (y+r*(a+p))
          (LEANK1.midpointLevel y c x) o ∂observationLaw μ id := by
  obtain ⟨G,hG,hGM,hμG,hGc,hGdiag⟩ := bounded_oracle_density μ hJ hμ hy hw hγ hcap hreg
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C) hα
  have hG₀ : 0 < G (y,y) := hGdiag ▸ hdiag
  simpa only [hGdiag] using LEANK1.eventual_growing_prefix_drift μ hG hμG hGM hGc hG₀
    hy.1 hy.2 (by linarith) hα' _ hwidth hratio

/-- The center-level oracle has a second moment proportional to the
rescaled length of each growing parent prefix. -/
theorem rough_growing_oracle_second_moment (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y M w α C : ℝ} {A γ : ℝ≥0} (hy : y ∈ Ioo 0 1) (hw : 0 < w) (hγ : 0 < γ)
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hreg : HolderOnWith A γ J (diagonalStrip w))
    (hα : 1/3 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ l b : ℝ, l ≤ b → |l-y| ≤ C*cutoff (1/3) n →
      |b-y| ≤ C*cutoff (1/3) n →
      let r := scale n
      let c := cutoff α n
      (n : ℝ) * (∫ o : Observation, LEANH2.retained y c r y l b (visitPair o.1) o.2 ^ 2
        ∂observationLaw μ id) ≤ 2*(2*J (y,y)/3 + 1) * ((b-l)/r) := by
  obtain ⟨G,hG,hGM,hμG,hGc,hGdiag⟩ := bounded_oracle_density μ hJ hμ hy hw hγ hcap hreg
  obtain ⟨hwidth,hratio⟩ := LEANK1.cube_root_strip_limits (C := C) hα
  have hG₀ : 0 ≤ G (y,y) := by
    rw [hGdiag]
    exact (hcap _ ⟨Ioo_subset_Icc_self hy,Ioo_subset_Icc_self hy⟩).1
  simpa only [hGdiag] using LEANK1.eventual_center_parent_second μ hG hμG hGM hGc hG₀
    hy.1 hy.2 (by linarith) _ hwidth hratio

#print axioms rough_retained_oracle_window
#print axioms rough_growing_oracle_drift
#print axioms rough_growing_oracle_second_moment

end GW.LEANFULLC
