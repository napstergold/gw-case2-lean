import GW.LEANFULLD.Envelope

/-! The translated lower bound implies escape of the upper envelope. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANFULLC LEANINT3 LEANINT10

set_option maxHeartbeats 650000 in
theorem comb_escape_of_one_sided {D : CombDesign} (hD : D.allowed)
    [IsProbabilityMeasure D.visitLaw] {t : ℝ} (ht : t ∈ Ioo 0 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict (Icc 0 1))
    (hside : CombOneSided D t ν) (indices : ℕ → ℕ) (hindices : StrictMono indices)
    (hdiverge : Tendsto (D.threshold ∘ indices) atTop atTop) :
    EscapesLeft ν D.visitLaw t (D.n ∘ indices) := by
  intro z
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  let ε' := min ε (1/2 : ℝ≥0∞)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hbelow : 1-ε' < (1 : ℝ≥0∞) := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε'.ne'
  obtain ⟨c,hc,hshift⟩ := hside
  let W := chernoffLaw.map
    (measurable_const.mul measurable_id : Measurable (fun w : ℝ => cherScale 1 D.kappa*w)).aemeasurable
  have hcdf : Tendsto (fun w : ℝ => (W : Measure ℝ) (Iic w)) atTop (𝓝 1) := by
    simpa only [measure_univ] using tendsto_measure_Iic_atTop (W : Measure ℝ)
  obtain ⟨u,hu⟩ := (hcdf.eventually_const_lt hbelow).exists
  let d := max 1 ((u-z)/c)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  have hdu : u ≤ z+c*d := by
    have h := (div_le_iff₀ hc).mp (le_max_right 1 ((u-z)/c))
    linarith
  have hW : (W : Measure ℝ) (Iic (z+c*d)) =
      (chernoffLaw : Measure ℝ) {v | cherScale 1 D.kappa*v ≤ z+c*d} :=
    ProbabilityMeasure.map_apply' _ _ measurableSet_Iic
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hdiverge.eventually_ge_atTop d)
  let tail (j : ℕ) := indices (j+N)
  have htail : StrictMono tail := fun _ _ h => hindices (Nat.add_lt_add_right h N)
  have htail₁ (j : ℕ) : d ≤ D.threshold (tail j) :=
    hN (j+N) (Nat.le_add_left N j)
  let p (j : ℕ) := originalSampleLaw ν D.visitLaw (D.n (tail j)) {s | highestScaledFit t s ≤ z}
  have hinf : 1-ε' < liminf p atTop := hu.trans_le
    ((measure_mono (Iic_subset_Iic.mpr hdu)).trans (hW.le.trans (hshift tail htail d hd htail₁ z)))
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hinf)
  refine eventually_atTop.2 ⟨J+N,fun j hj => ?_⟩
  let n := D.n (indices j)
  let M := originalSampleLaw ν D.visitLaw n
  let A := {s : OriginalSample n | highestScaledFit t s ≤ z}
  have hcomp : {s : OriginalSample n | z < highestScaledFit t s} = Aᶜ := by
    ext s
    simp only [A,mem_setOf_eq,mem_compl_iff,not_le]
  have hsmall : 1-ε' < M A := by
    have h := hJ (j-N) (by omega)
    change 1-ε' < originalSampleLaw ν D.visitLaw (D.n (indices (j-N+N)))
      {s | highestScaledFit t s ≤ z} at h
    rwa [Nat.sub_add_cancel (by omega : N ≤ j)] at h
  rw [show (D.n ∘ indices) j = n from rfl,hcomp,
    measure_compl₀ (nullMeasurableSet_upper_envelope_le hD ht ν hν n z) (measure_ne_top _ _),
    measure_univ]
  have hεle : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hMle : M A ≤ 1 := (measure_mono (subset_univ A)).trans_eq measure_univ
  have hsum := (ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top ENNReal.one_ne_top hεle) hεle).1
    hsmall
  have hbound := (ENNReal.sub_lt_iff_lt_right (measure_ne_top M A) hMle).2
    (by simpa only [add_comm] using hsum : 1 < ε'+M A)
  exact hbound.le.trans (min_le_left _ _)

#print axioms comb_escape_of_one_sided

end GW.LEANFULLD
