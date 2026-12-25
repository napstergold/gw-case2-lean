import GW.LEANFULLB.FixedTruthCompactTail
import GW.LEANFULLB.FixedTruthCompactZero

/-! The fixed-truth Chernoff criterion in both inspection models. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANFULLA (OriginalSchedule stratum firstIntensity lastIntensity adjacentIntensity SmoothMixedDesign)
open LEANANC (upperMass lowerMass)
open LEANQR (symmetricRow)
open private stratum_of_one_map stratum_of_one_map_other from GW.LEANFULLA.JointCompactDesign
open private halfRowMass_nonneg from GW.LEANFULLA.VisitDensity

private theorem compact_schedule_intensity_marginals {a b : ℝ}
    (ρ : Measure (OriginalSchedule a b 1)) {H : ℝ → ℝ} (hm : Measurable H) :
    let η := ρ.map (Sigma.mk 1)
    firstIntensity η H = (adjacentIntensity η H).map Prod.fst ∧
    lastIntensity η H = (adjacentIntensity η H).map Prod.snd := by
  let η := ρ.map (Sigma.mk 1)
  have hstratum : stratum η 1 = ρ := stratum_of_one_map ρ
  have hzero {m : ℕ} (hm' : m ≠ 1) : stratum η m = 0 := stratum_of_one_map_other ρ hm'
  have hsingle {α : Type} [MeasurableSpace α] (M : ℕ → Measure α) (hM : ∀ m ≠ 1, M m = 0) :
      Measure.sum M = M 1 := by
    ext A hA
    rw [Measure.sum_apply _ hA, tsum_eq_single 1]
    intro m h
    simp [hM m h]
  have hpair : adjacentIntensity η H = ρ.map (fun s => (H (s.val 0), H (s.val 1))) := by
    rw [adjacentIntensity, hsingle _ (fun m h => by simp [hzero h]), hstratum, Fin.sum_univ_one]
    rfl
  have hp : Measurable (fun s : OriginalSchedule a b 1 => (H (s.val 0), H (s.val 1))) :=
    (hm.comp ((measurable_pi_apply 0).comp measurable_subtype_coe)).prodMk
      (hm.comp ((measurable_pi_apply 1).comp measurable_subtype_coe))
  constructor
  · rw [firstIntensity, hsingle _ (fun m h => by
      change (stratum η m).map _ = 0
      rw [hzero h, Measure.map_zero]), hstratum, hpair,
      Measure.map_map measurable_fst hp]
    rfl
  · rw [lastIntensity, hsingle _ (fun m h => by
      change (stratum η m).map _ = 0
      rw [hzero h, Measure.map_zero]), hstratum, hpair,
      Measure.map_map measurable_snd hp]
    rfl

private theorem continuous_density_eqOn {s r : ℝ → ℝ}
    (hs : ContinuousOn s (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1))
    (hs₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ s x) (hr₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ r x)
    (h : densityOn (Ioo 0 1) s = densityOn (Ioo 0 1) r) : EqOn s r (Ioo 0 1) := by
  have hs' := hs.mono Ioo_subset_Icc_self
  have hr' := hr.mono Ioo_subset_Icc_self
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (hs'.aemeasurable measurableSet_Ioo).ennreal_ofReal
    (hr'.aemeasurable measurableSet_Ioo).ennreal_ofReal).mp h
  apply (volume : Measure ℝ).eqOn_open_of_ae_eq ?_ isOpen_Ioo hs' hr'
  filter_upwards [hae, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx hI
  have he := congrArg ENNReal.toReal hx
  simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hs₀ x (Ioo_subset_Icc_self hI)),
    ENNReal.toReal_ofReal (hr₀ x (Ioo_subset_Icc_self hI))] using he

/-- The two compact tail densities in the schedule model are locally
twice continuously differentiable at every interior quantile. -/
theorem fixed_truth_compact_schedule_tail_smooth {a b : ℝ}
    (ρ : Measure (OriginalSchedule a b 1)) {H s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H)
    (hd : SmoothMixedDesign (ρ.map (Sigma.mk 1)) H s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    ContDiffAt ℝ 2 s₀ y ∧ ContDiffAt ℝ 2 s₁ y := by
  obtain ⟨hs₀,hs₁,hJ,hn₀,hn₁,hnJ,h₀,h₁,hpair,_⟩ := hd
  obtain ⟨hf, hl⟩ := compact_schedule_intensity_marginals ρ hm
  rw [hpair, h₀] at hf
  rw [hpair, h₁] at hl
  obtain ⟨ha, hb⟩ := LEANFULLA.adjacent_marginals_of_continuous hJ.continuousOn hnJ
  obtain ⟨hu, hd⟩ := fixed_truth_compact_half_rows_contDiff hJ
  have hEq₀ := continuous_density_eqOn hs₀.continuousOn hu.continuousOn hn₀
    (fun x hx => halfRowMass_nonneg hnJ hx (Ioi x)) (hf.trans ha)
  have hEq₁ := continuous_density_eqOn hs₁.continuousOn hd.continuousOn hn₁
    (fun x hx => halfRowMass_nonneg hnJ hx (Iio x)) (hl.trans hb)
  have hI : ∀ᶠ x in 𝓝 y, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhds hy.1 hy.2
  have hC := mem_of_superset hI Ioo_subset_Icc_self
  exact ⟨((hu y (Ioo_subset_Icc_self hy)).contDiffAt hC).congr_of_eventuallyEq
      (hI.mono fun _ hx => hEq₀ hx),
    ((hd y (Ioo_subset_Icc_self hy)).contDiffAt hC).congr_of_eventuallyEq
      (hI.mono fun _ hx => hEq₁ hx)⟩

theorem fixed_truth_compact : FixedTruthCompact := by
  intro a b t ν ι f k hf hk ht hvisit
  have hk₀ : 0 ≤ k (t,t) := hk.nonneg (t,t)
    ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self ht, le_rfl⟩
  rcases hk₀.eq_or_lt with hzero | hpos
  · have hf' : LEANFULLA.SmoothEventLaw a b ν f := by
      obtain ⟨c,hc,hlower⟩ := hf.positive
      exact ⟨hf.smooth, fun u hu => hc.trans_le (hlower u hu), hf.law⟩
    letI : IsProbabilityMeasure (LEANG1.originalDesign a b k) := hk.law ▸ inferInstance
    obtain ⟨ρ, s₀, s₁, J, hpair, hd, hdiag⟩ := LEANFULLA.compact_joint_design
      (ht.1.trans ht.2) ν.toMeasure hf' hk.smooth hk.nonneg
    have hp := fixed_truth_compact_schedule_tail_smooth ρ.toMeasure (monotone_cdf _).measurable hd
      ((LEANFULLA.cdf_clock (ht.1.trans ht.2) hf').2 ht)
    have hJzero : J (cdf (ν : Measure ℝ) t, cdf (ν : Measure ℝ) t) = 0 := by
      rw [hdiag t ht, ← hzero, zero_div]
    exact fixed_truth_compact_zero_of_tail_smooth ν ι hf hk ht hvisit hzero.symm ρ
      (hpair.trans hk.law.symm) hd hJzero hp.1 hp.2
  · exact compact_fixed_truth_of_positive ht ν ι hf hk hpos

/-- Theorem 3 for ordinary NPMLEs, with the escape and agreement
statements quantified over every maximizing interpolation. -/
theorem fixed_truth_iff : fixedTruthIffStatement :=
  ⟨fixed_truth_compact, fixed_truth_mixed⟩

end GW.LEANFULLB
