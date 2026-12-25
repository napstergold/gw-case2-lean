import GW.LEANFULLB.FixedTruthRecordedScore
import GW.LEANFULLB.FixedTruthShortGap

/-! The two middle-row budgets for the preceding window in S15.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX (Cell Design cellBase cellMass reduced_mass_univ validCDF_id)
open LEANG1 (orderedTriangle)

noncomputable section

def precedingWindowWidth (n : ℕ) : ℝ := (n : ℝ) ^ (-(11/18) : ℝ)
def precedingGapCutoff (n : ℕ) : ℝ := (n : ℝ) ^ (-(1/6) : ℝ)

private theorem precedingWindowWidth_le_cutoff {n : ℕ} (hn : 1 ≤ n) :
    precedingWindowWidth n ≤ precedingGapCutoff n := by
  unfold precedingWindowWidth precedingGapCutoff
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

private theorem preceding_short_bound_power {n : ℕ} (hn : 0 < n) :
    (n : ℝ)*precedingWindowWidth n*precedingGapCutoff n^3 = (n : ℝ)^(-(1/9) : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold precedingWindowWidth precedingGapCutoff
  rw [← Real.rpow_mul_natCast hn₀.le]
  conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
  rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
  norm_num

/-- No middle row in the preceding window has gap at most the cutoff,
except on an event of vanishing probability. The bound also holds for
the larger closed window of the same radius. -/
theorem fixed_truth_preceding_short_gap_event {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) :
    Tendsto (fun n : ℕ => mixedSamples μ n {row | ∃ i : Fin n,
      row i ∈ fixedTruthShortCells y (precedingWindowWidth n) (precedingGapCutoff n)})
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hlocal⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 hy hzero
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (1/9))).comp hNat).const_mul (8*K)
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [Function.comp_apply, mul_zero, ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let w := precedingWindowWidth n
  let D := precedingGapCutoff n
  let S := fixedTruthShortCells y w D
  have hw : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hwD : w ≤ D := precedingWindowWidth_le_cutoff hn
  have hS : MeasurableSet S := measurableSet_fixedTruthShortCells ..
  have hUnion : {row : Rows Cell n | ∃ i : Fin n, row i ∈ S} =
      ⋃ i : Fin n, (fun row : Rows Cell n => row i) ⁻¹' S := by
    ext row
    simp
  change mixedSamples μ n {row : Rows Cell n | ∃ i : Fin n, row i ∈ S} ≤ _
  rw [hUnion]
  calc
    _ ≤ ∑ i : Fin n, mixedSamples μ n ((fun row => row i) ⁻¹' S) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (4*K*w*(w+D)*D^2) := by
      apply Finset.sum_le_sum
      intro i _
      change (Measure.pi fun _ : Fin n => P) ((fun row => row i) ⁻¹' S) ≤ _
      rw [← Measure.map_apply (measurable_pi_apply i) hS, GW.BT3L_GAUSS.map_eval_pi]
      exact fixed_truth_short_gap_one_record hμ hw hD hK hlocal
    _ = ENNReal.ofReal ((n : ℝ)*(4*K*w*(w+D)*D^2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (8*K*(n : ℝ)^(-(1/9) : ℝ)) := by
      rw [← preceding_short_bound_power (Nat.zero_lt_of_lt hn)]
      apply ENNReal.ofReal_le_ofReal
      have hc : (n : ℝ)*(4*K*w)*D^2 ≥ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (show w+D ≤ 2*D by linarith) hc
      linarith only [show (n : ℝ)*(4*K*w*(w+D)*D^2) = ((n : ℝ)*(4*K*w)*D^2)*(w+D) by ring,
        show 8*K*((n : ℝ)*w*D^3) = ((n : ℝ)*(4*K*w)*D^2)*(2*D) by ring, hmul]

private theorem fixed_truth_window_invSq_nonneg (W : Set ℝ) (D : ℝ) (c : Cell) :
    0 ≤ fixedTruthWindowInvSq W D c := by
  classical
  rcases c with x | ⟨t,u⟩ | x
  · simp [fixedTruthWindowInvSq]
  · simp only [fixedTruthWindowInvSq]
    split_ifs <;> positivity
  · simp [fixedTruthWindowInvSq]

/-- After multiplying by the marked density, the reciprocal weight is
bounded on the two endpoint strips. Here the cutoff exceeds the window
width, so the short-distance integral is unnecessary. -/
theorem fixed_truth_preceding_invSq_one_record {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y w D K : ℝ} (hw : 0 ≤ w) (hwD : w ≤ D) (hK : 0 ≤ K)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1 - y| + (p.2 - p.1)) ∧
      J p ≤ K * (|p.2 - y| + (p.2 - p.1))) :
    (∫⁻ c, ENNReal.ofReal (fixedTruthWindowInvSq (Ioc (y-w) y) D c)
      ∂(cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))) ≤
      ENNReal.ofReal (4*K*w) := by
  classical
  let W := Ioc (y-w) y
  let T := orderedTriangle (0 : ℝ) 1
  let S := (W ×ˢ Icc (0:ℝ) 1) ∪ (Icc (0:ℝ) 1 ×ˢ W)
  let g (p : ℝ × ℝ) := ENNReal.ofReal (fixedTruthWindowInvSq W D (.inr (.inl p)))
  let q (p : ℝ × ℝ) := ENNReal.ofReal (J p * (p.2-p.1))
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hS : MeasurableSet S := (measurableSet_Ioc.prod measurableSet_Icc).union
    (measurableSet_Icc.prod measurableSet_Ioc)
  have hsub : T ⊆ closedTriangle 0 1 :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩
  have hJ : AEMeasurable J (volume.restrict T) :=
    ((hμ.2.2.2.2.2.1.continuousOn).mono hsub).aemeasurable hT
  have hq : AEMeasurable q (volume.restrict T) :=
    (hJ.mul (measurable_snd.sub measurable_fst).aemeasurable).ennreal_ofReal
  have hg : Measurable g := ((measurable_fixedTruthWindowInvSq measurableSet_Ioc D).comp
    (measurable_inr.comp measurable_inl)).ennreal_ofReal
  have hrepr : (fun c => ENNReal.ofReal (fixedTruthWindowInvSq W D c)) =
      Sum.elim (fun _ => 0) (Sum.elim g (fun _ => 0)) := by
    funext c
    rcases c with x | p | x <;> simp [g, fixedTruthWindowInvSq]
  rw [hrepr, mixed_middle_lintegral hμ hg]
  change (∫⁻ p, g p ∂(volume.restrict T).withDensity q) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hq hg.aemeasurable]
  have hvol₁ : volume (W ×ˢ Icc (0:ℝ) 1) = ENNReal.ofReal w := by
    change ((volume : Measure ℝ).prod volume) _ = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    congr 1
    ring
  have hvol₂ : volume (Icc (0:ℝ) 1 ×ˢ W) = ENNReal.ofReal w := by
    change ((volume : Measure ℝ).prod volume) _ = _
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
    congr 1
    ring
  calc
    _ ≤ ∫⁻ p, S.indicator (fun _ => ENNReal.ofReal (2*K)) p ∂volume.restrict T := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) hT] with p hp
      change q p * g p ≤ _
      have hgap : 0 < p.2-p.1 := sub_pos.mpr hp.2.2
      by_cases hh : (p.1 ∈ W ∨ p.2 ∈ W) ∧ D < p.2-p.1
      · have habs {x : ℝ} (hx : x ∈ W) : |x-y| ≤ w :=
          abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hstrip : p ∈ S := hh.1.elim
          (fun h => Or.inl ⟨h,(hsub hp).2.1⟩) (fun h => Or.inr ⟨(hsub hp).1,h⟩)
        have hJbound : J p ≤ 2*K*(p.2-p.1) := by
          have hb {x : ℝ} (hx : x ∈ W) : K*(|x-y|+(p.2-p.1)) ≤ 2*K*(p.2-p.1) := by
            have h := mul_le_mul_of_nonneg_left (show |x-y|+(p.2-p.1) ≤ 2*(p.2-p.1) by
              linarith [habs hx, hh.2]) hK
            linarith only [h, show K*(2*(p.2-p.1)) = 2*K*(p.2-p.1) by ring]
          exact hh.1.elim (fun hx => (hlocal p (hsub hp)).1.trans (hb hx))
            (fun hx => (hlocal p (hsub hp)).2.trans (hb hx))
        simp only [g, q, fixedTruthWindowInvSq, if_pos hh, indicator_of_mem hstrip]
        rw [← ENNReal.ofReal_mul (mul_nonneg (hμ.2.2.2.2.2.2.1 p (hsub hp)) hgap.le)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_one_div, div_le_iff₀ (sq_pos_of_pos hgap), pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hJbound hgap.le
      · simp [g, fixedTruthWindowInvSq, hh]
    _ = ENNReal.ofReal (2*K) * (volume.restrict T) S := by
      rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (2*K) * (ENNReal.ofReal w + ENNReal.ofReal w) := by
      apply mul_le_mul_left'
      calc
        (volume.restrict T) S ≤ volume S := Measure.restrict_le_self S
        _ ≤ _ := by simpa only [hvol₁, hvol₂] using
          (measure_union_le (μ := volume) (W ×ˢ Icc (0:ℝ) 1) (Icc 0 1 ×ˢ W))
    _ = _ := by
      rw [← ENNReal.ofReal_add hw hw, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Markov's inequality bounds the probability that the whole sample
exceeds the reciprocal budget. -/
theorem fixed_truth_preceding_invSq_sample {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y w D K t : ℝ} (hw : 0 ≤ w) (hwD : w ≤ D) (hK : 0 ≤ K) (ht : 0 < t)
    (hlocal : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K * (|p.1 - y| + (p.2 - p.1)) ∧
      J p ≤ K * (|p.2 - y| + (p.2 - p.1))) (n : ℕ) :
    mixedSamples μ n {row | t ≤ ∑ i : Fin n, fixedTruthWindowInvSq (Ioc (y-w) y) D (row i)} ≤
      ENNReal.ofReal ((4*K*w*n)/t) := by
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  let f := fixedTruthWindowInvSq (Ioc (y-w) y) D
  have hf : Measurable f := measurable_fixedTruthWindowInvSq measurableSet_Ioc D
  have h₀ : ∀ c, 0 ≤ f c := fun c => fixed_truth_window_invSq_nonneg _ _ c
  let g (row : Rows Cell n) := ENNReal.ofReal (∑ i, f (row i))
  have hg : Measurable g :=
    (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).ennreal_ofReal
  have hsum : (∫⁻ row, g row ∂mixedSamples μ n) ≤ ENNReal.ofReal (4*K*w*n) := by
    have hgSum : g = fun row => ∑ i, ENNReal.ofReal (f (row i)) := by
      funext row
      exact ENNReal.ofReal_sum_of_nonneg (fun i _ => h₀ (row i))
    rw [hgSum, lintegral_finset_sum (f := fun i (row : Rows Cell n) => ENNReal.ofReal (f (row i)))
      _ (fun i _ => hf.ennreal_ofReal.comp (measurable_pi_apply i))]
    calc
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal (4*K*w) := by
        apply Finset.sum_le_sum
        intro i _
        change (∫⁻ row : Rows Cell n, ENNReal.ofReal (f (row i)) ∂Measure.pi (fun _ => P)) ≤ _
        rw [← lintegral_map hf.ennreal_ofReal (measurable_pi_apply i), GW.BT3L_GAUSS.map_eval_pi]
        exact fixed_truth_preceding_invSq_one_record hμ hw hwD hK hlocal
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        simpa only [ENNReal.ofReal_natCast] using
          (ENNReal.ofReal_mul (q := (n : ℝ)) (show 0 ≤ 4*K*w by positivity)).symm
  calc
    _ ≤ mixedSamples μ n {row | ENNReal.ofReal t ≤ g row} :=
      measure_mono (fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ ≤ (∫⁻ row, g row ∂mixedSamples μ n) / ENNReal.ofReal t :=
      meas_ge_le_lintegral_div hg.aemeasurable (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4*K*w*n) / ENNReal.ofReal t := ENNReal.div_le_div_right hsum _
    _ = _ := (ENNReal.ofReal_div_of_pos ht).symm

/-- At the paper's window and cutoff the (L T_n) budget holds
with probability tending to one. -/
theorem fixed_truth_preceding_invSq_event {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y : ℝ} (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) :
    Tendsto (fun n : ℕ => mixedSamples μ n {row |
      Real.log n*((n : ℝ)*precedingWindowWidth n) ≤ ∑ i : Fin n,
        fixedTruthWindowInvSq (Ioc (y-precedingWindowWidth n) y) (precedingGapCutoff n) (row i)})
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hlocal⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 hy hzero
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  have hlim := (tendsto_const_nhds (x := 4*K)).div_atTop hlog
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [Function.comp_apply, ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn'
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : 0 < precedingWindowWidth n := Real.rpow_pos_of_pos hn₀ _
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  have h := fixed_truth_preceding_invSq_sample hμ hw.le (precedingWindowWidth_le_cutoff hn'.le)
    hK (mul_pos hL (mul_pos hn₀ hw)) hlocal n
  rw [show 4*K*precedingWindowWidth n*n/(Real.log n*((n : ℝ)*precedingWindowWidth n)) =
      4*K/Real.log n by field_simp; ring] at h
  exact h

#print axioms fixed_truth_preceding_short_gap_event
#print axioms fixed_truth_preceding_invSq_one_record
#print axioms fixed_truth_preceding_invSq_sample
#print axioms fixed_truth_preceding_invSq_event

end
end GW.LEANFULLB
