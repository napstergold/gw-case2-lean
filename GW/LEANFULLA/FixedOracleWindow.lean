import GW.LEANFULLA.FixedOracleMesh

/-! The mixed oracle satisfies the fixed-window limit used by the likelihood switch. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment
open private integrable_of_abs_le from GW.LEANFULLA.InformationPairing

/-- The mean of the anchored oracle converges uniformly on the whole window. -/
theorem uniform_mixed_oracle_window_mean {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y α R : ℝ}
    (hy : y ∈ Ioo 0 1) (hα : 1/3 < α) (hα' : α < 1) (hR : 0 ≤ R) (z : ℝ) :
    ∀ a > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ t : LEANG4.Window R,
      dist (∫ w, mixedOracleWindow y α z R n w t ∂cellSampleLaw μ n)
        ((2*J (y,y)/3)/2*((t-z)^2-(-R-z)^2)) ≤ a := by
  letI : IsProbabilityMeasure (cellLaw μ) := ⟨by
    rw [cellLaw, withDensity_eq_occupied, reduced_mass_univ μ validCDF_id, hμ.1]⟩
  intro a ha
  let δ := a/(2*R+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hα₀ : 0 < α := by linarith
  filter_upwards [eventually_cutoff_geometry (z := z) (R := R) hy.1 hy.2 hα₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    eventually_mixed_retained_oracle_mean_error hμ hy hα hα' (-R) R z δ hδ]
    with n ⟨hb,hy₀,hy₁,hz,_⟩ hn he t
  let g := mixedOracleIncrement y α z (-R) t n
  have hg := measurable_mixedOracleIncrement y α z (-R) t n
  have hcap c := abs_mixedOracleIncrement_le (scale_pos hn).le hb hy₀ hy₁ hz (-R) t c
  have hint i : Integrable (fun w : CellSample n => g (w i)) (cellSampleLaw μ n) :=
    integrable_of_abs_le (hg.comp (measurable_pi_apply i)) (ae_of_all _ fun w => hcap (w i))
  have heval i : (∫ w : CellSample n, g (w i) ∂cellSampleLaw μ n) = ∫ c, g c ∂cellLaw μ := by
    rw [← (cell_sample_iid μ n).2 i,
      integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable]
  change dist (∫ w : CellSample n, ∑ i, g (w i) ∂cellSampleLaw μ n) _ ≤ _
  rw [integral_finset_sum _ (fun i _ => hint i),Real.dist_eq]
  simp_rw [heval]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    g,mixedOracleIncrement,integral_const_mul,← mul_assoc]
  refine (he (-R) t le_rfl t.property.1 t.property.2).trans ?_
  calc
    _ ≤ δ*(2*R+1) := mul_le_mul_of_nonneg_left (by linarith [t.property.2]) hδ.le
    _ = _ := by dsimp [δ]; field_simp

/-- All finite sample sizes embed in one measurable space as their disjoint union. -/
abbrev MixedOracleRows := Sigma CellSample

private theorem measurableSet_mixedRows (S : Set MixedOracleRows) :
    MeasurableSet S ↔ ∀ n, MeasurableSet ((Sigma.mk n : CellSample n → MixedOracleRows) ⁻¹' S) := by
  unfold MeasurableSet
  exact MeasurableSpace.measurableSet_iInf

private theorem measurable_mixed_row_iff {E : Type*} [MeasurableSpace E]
    (f : MixedOracleRows → E) : Measurable f ↔ ∀ n, Measurable (f ∘ Sigma.mk n) := by
  constructor
  · intro hf n S hS
    exact (measurableSet_mixedRows _).mp (hf hS) n
  · intro hf S hS
    exact (measurableSet_mixedRows _).mpr fun n => hf n hS

private theorem measurableEmbedding_mixed_row (n : ℕ) :
    MeasurableEmbedding (Sigma.mk n : CellSample n → MixedOracleRows) := by
  have hi : Function.Injective (Sigma.mk n : CellSample n → MixedOracleRows) := by
    intro x y h
    injection h
  refine ⟨hi, ?_, ?_⟩
  · exact fun _ hs => (measurableSet_mixedRows _).mp hs n
  · intro S hS
    apply (measurableSet_mixedRows _).mpr
    intro m
    change MeasurableSet ((Sigma.mk m : CellSample m → MixedOracleRows) ⁻¹'
      ((Sigma.mk n : CellSample n → MixedOracleRows) '' S))
    by_cases h : m = n
    · subst m
      simpa only [hi.preimage_image] using hS
    · have hz : (Sigma.mk m : CellSample m → MixedOracleRows) ⁻¹'
          ((Sigma.mk n : CellSample n → MixedOracleRows) '' S) = ∅ := by
        apply eq_empty_iff_forall_not_mem.mpr
        rintro w ⟨v,_,hv⟩
        exact h (congrArg Sigma.fst hv).symm
      rw [hz]
      exact MeasurableSet.empty

/-- The iid row law placed in its component of the common sample space. -/
def mixedOracleRowsProbability {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (n : ℕ) : ProbabilityMeasure MixedOracleRows :=
  (mixedOracleSampleProbability hμ n).map (measurableEmbedding_mixed_row n).measurable.aemeasurable

private theorem mixed_oracle_window_bounded (y α z R : ℝ) (n : ℕ) (w : CellSample n) :
    BddBelow (mixedOracleWindow y α z R n w '' Icc (-R) R) := by
  classical
  let r := LEANI1.scale n
  let x := y+r*z
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg (mul_nonneg (by positivity)
    (Real.log_natCast_nonneg n)) _)
  let B : Cell → ℝ := Sum.elim (fun _ => |1/x|)
    (Sum.elim (fun p : ℝ × ℝ => |1/(x-p.2)|+|1/(x-p.1)|) (fun _ => |1/(x-1)|))
  have hcap (c : Cell) (t : ℝ) :
      |mixedMovingOracle y (cutoff α n) (Ioc (y+r*(-R)) (y+r*t)) (fun _ => x) c| ≤ B c := by
    rcases c with v | p | v
    · simp only [mixedMovingOracle,Sum.elim_inl,B]
      by_cases hv : v ∈ Ioc (y+r*(-R)) (y+r*t)
      · rw [indicator_of_mem hv]
      · rw [indicator_of_not_mem hv,abs_zero]; positivity
    · simp only [mixedMovingOracle,Sum.elim_inr,Sum.elim_inl,LEANFBALL.movingOracle,
        show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,B]
      split
      · exact le_add_of_nonneg_right (abs_nonneg _)
      · split
        · exact le_add_of_nonneg_left (abs_nonneg _)
        · simpa only [abs_zero] using add_nonneg (abs_nonneg (1/(x-p.2))) (abs_nonneg (1/(x-p.1)))
    · simp only [mixedMovingOracle,Sum.elim_inr,B]
      by_cases hv : v ∈ Ioc (y+r*(-R)) (y+r*t)
      · rw [indicator_of_mem hv]
      · rw [indicator_of_not_mem hv,abs_zero]; positivity
  refine ⟨∑ i, -(r*B (w i)), ?_⟩
  rintro _ ⟨t,_,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  change -(r*B (w i)) ≤ r*mixedMovingOracle y (cutoff α n)
    (Ioc (y+r*(-R)) (y+r*t)) (fun _ => x) (w i)
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hcap (w i) t)) hr

local instance (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
local instance (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

/-- The retained oracle has the fixed-window Brownian limit required for
the mixed likelihood argument. -/
theorem mixed_oracle_window_limit {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y α : ℝ} (hy : y ∈ Ioo 0 1)
    (hα : 1/3 < α) (hα' : α < 1) {R : ℕ} (hR : 0 < R) (z : ℝ) :
    LEANINT2.WindowLimit (mixedOracleRowsProbability hμ) LEANI1.brownianProbability R
      (LEANG5.oracleScore (B := LEANH3.continuousDyadic) (Real.sqrt (2*J (y,y)/3)) z)
      (fun _ w => mixedOracleWindow y α z R w.1 w.2) := by
  let P := mixedOracleRowsProbability hμ
  let σ := Real.sqrt (2*J (y,y)/3)
  let F (w : MixedOracleRows) (t : ℝ) := mixedOracleWindow y α z R w.1 w.2 t
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hmeas (t : ℝ) : Measurable (fun w => F w t) :=
    (measurable_mixed_row_iff _).mpr fun n => measurable_mixedOracleWindow y α z R n t
  refine ⟨fun _ => hmeas, fun _ w => mixed_oracle_window_bounded y α z R w.1 w.2, ?_, ?_⟩
  · obtain ⟨X,hX,hmatch⟩ := LEANI1.measurable_brownian_window R σ z
    refine ⟨X,hX,ae_of_all _ hmatch,?_⟩
    intro I _ q
    have hlim := tendsto_mixed_oracle_traces hμ hy hα hα' hR'.le z q
    convert hlim using 1
    · funext n
      apply Subtype.ext
      change Measure.map (fun w => fun i => F w (q i)) (Measure.map (Sigma.mk n) (cellSampleLaw μ n)) =
        Measure.map (fun w => fun i => mixedOracleWindow y α z R n w (q i)) (cellSampleLaw μ n)
      rw [Measure.map_map (measurable_pi_lambda _ (fun i => hmeas (q i)))
        (measurableEmbedding_mixed_row n).measurable]
      rfl
    · congr 1
      apply Subtype.ext
      apply Measure.map_congr
      exact ae_of_all _ fun w => funext (fun i => hmatch w (q i))
  · let M n t := ∫ w, mixedOracleWindow y α z R n w t ∂cellSampleLaw μ n
    let D : C(LEANG4.Window (R:ℝ),ℝ) :=
      ⟨fun t => (2*J (y,y)/3)/2*((t-z)^2-(-(R:ℝ)-z)^2), by fun_prop⟩
    let Fc n (w : MixedOracleRows) (t : LEANG4.Window (R:ℝ)) := F w t - M n t
    have hcenter := mixed_oracle_centered_mesh hμ hy hα hR' z
    let ζ n := 2*LEANI1.scale n/cutoff α n
    have hα₀ : 0 < α := by linarith
    have hζ : Tendsto ζ atTop (𝓝 0) := by
      have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have hh := ((tendsto_rpow_neg_atTop hα₀).comp hlog).const_mul 2
      rw [mul_zero] at hh
      refine hh.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1] with n hn
      have hl := Real.log_pos hn
      change 2*Real.log n ^ (-α) = ζ n
      simp only [ζ,cutoff,Real.rpow_neg hl.le]
      field_simp [(scale_pos hn).ne',(Real.rpow_pos_of_pos hl α).ne']
      ring
    have hmesh : ∀ a > 0, ∃ C ≥ (0:ℝ), ∀ d ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
        (P n : Measure MixedOracleRows) (LEANFCLT3.oscFailure (Fc n) d a) ≤
        ENNReal.ofReal (C*(d+ζ n^2)) := by
      intro a ha
      obtain ⟨C,hC,hbnd⟩ := hcenter a ha
      refine ⟨C,hC,fun d hd => ?_⟩
      filter_upwards [hbnd d hd.1] with n hn
      change Measure.map (Sigma.mk n) (cellSampleLaw μ n) (LEANFCLT3.oscFailure (Fc n) d a) ≤ _
      rw [(measurableEmbedding_mixed_row n).map_apply]
      exact hn
    have hu := LEANFCLT3.osc_control_add_drift P Fc (fun n t => M n t) D
      (uniform_mixed_oracle_window_mean hμ hy hα hα' hR'.le z)
      (LEANFCLT3.osc_control_of_vanishing_mesh_bound P Fc hζ hmesh)
    simpa only [Fc,sub_add_cancel] using hu

#print axioms uniform_mixed_oracle_window_mean
#print axioms mixed_oracle_window_limit

end GW.LEANFULLA
