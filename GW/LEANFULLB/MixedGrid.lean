import GW.LEANFULLB.MixedTrial
import GW.LEANFULLB.WindowGrid

/-! Independence of the mixed retained-window trials in ESM S8. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open GW.KMONL_5B (intensityPoisson)

open private measurable_retainedCellEndpoint measurable_retainedLogTilt
  abs_retainedCellWeight_le abs_retainedLogTilt_le from GW.LEANFULLB.MixedTrial

noncomputable section

/-- A finite cap for the adjacent-pair density follows from the mixed
design hypotheses. -/
theorem mixed_adjacent_density_cap {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ orderedTriangle 0 1, J p ≤ C := by
  have hclosed : IsClosed (closedTriangle (0 : ℝ) 1) := by
    have heq : closedTriangle (0 : ℝ) 1 =
        (Icc 0 1 ×ˢ Icc 0 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p
      simp only [closedTriangle, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
    rw [heq]
    exact (isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_fst continuous_snd)
  have hcompact : IsCompact (closedTriangle (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed (fun _ hp => ⟨hp.1, hp.2.1⟩)
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hμ.2.2.2.2.2.1.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun p hp => ?_⟩
  have hbound := hM p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1, hp.2.2.le⟩
  rw [Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans (hbound.trans (le_max_left _ _))

/-- Distinct grid trials are measurable and independent under the
original Poisson law. Each event keeps the centering from its own
tilted intensity. -/
theorem mixed_window_failures_independent (ρ : Measure Cell) [IsFiniteMeasure ρ]
    {ι : Type*} [Fintype ι] (a : ι → ℝ) {h b D : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hhb : 2*h ≤ b)
    (hsep : Pairwise fun i j => D + 4*h < |a i - a j|) (cut : ℝ) :
    let ℓ := fun i => retainedLogTilt (a i) h b D
    let ν := fun i => ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (ℓ i c)))
    let failed := fun i => {w | ∃ t ∈ Icc (a i - 2*h) (a i + 2*h),
      cut < |weightedPrefix (ν i) (retainedCellEndpoint (a i) h)
        (retainedCellWeight (a i) h b D) (a i - 2*h) t w|}
    (∀ i, MeasurableSet (failed i)) ∧ iIndepSet failed (intensityPoisson ρ) := by
  dsimp only
  let ℓ := fun i => retainedLogTilt (a i) h b D
  let ν := fun i => ρ.withDensity (fun c => ENNReal.ofReal (Real.exp (ℓ i c)))
  let e := fun i => retainedCellEndpoint (a i) h
  let g := fun i => retainedCellWeight (a i) h b D
  let lo := fun i => a i - 2*h
  let hi := fun i => a i + 2*h
  let tag : ℝ × ℝ → Cell := fun p => Sum.inr (Sum.inl p)
  let W (i : ι) := tag '' retainedWindow (a i) h b D
  have hfinite (i : ι) : IsFiniteMeasure (ν i) := by
    have hdom : ν i ≤ ENNReal.ofReal (Real.exp (1/4)) • ρ := by
      change ρ.withDensity _ ≤ _
      rw [← withDensity_const]
      exact withDensity_mono (ae_of_all _ fun c => ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_retainedLogTilt_le hh hb hhb c))))
    letI : IsFiniteMeasure (ENNReal.ofReal (Real.exp (1/4)) • ρ) :=
      ρ.smul_finite ENNReal.ofReal_ne_top
    exact isFiniteMeasure_of_le _ hdom
  letI : ∀ i, IsFiniteMeasure (ν i) := hfinite
  have he (i : ι) := measurable_retainedCellEndpoint (a i) h
  have hg (i : ι) := measurable_retainedCellWeight (a i) h b D
  have hM (i : ι) : 0 ≤ (fun _ : ι => 1/b) i := (one_div_pos.mpr hb).le
  have hbounded (i : ι) (x : Cell) : |g i x| ≤ 1/b := abs_retainedCellWeight_le hb x
  have hab (i : ι) : lo i ≤ hi i := by dsimp [lo, hi]; linarith
  have hdis : Pairwise (Disjoint on W) := by
    intro i j hij
    exact disjoint_image_of_injective (Sum.inr_injective.comp Sum.inl_injective)
      (retainedWindow_disjoint hb.le (hsep hij))
  have hzero (i : ι) (x : Cell) (hx : x ∉ W i) : g i x = 0 := by
    rcases x with t | p | t
    · rfl
    · have hp : p ∉ retainedWindow (a i) h b D := fun hm => hx ⟨p, hm, rfl⟩
      simp [g, retainedCellWeight, retainedWeight, hp]
    · rfl
  exact ⟨fun i => measurableSet_weightedPrefix_failure (ν i) (he i) (hg i) (hM i)
    (hbounded i) (hab i) cut,
    iIndepSet_weightedPrefix_failure ρ ν e g he hg hM hbounded lo hi (fun _ => cut) hab hdis hzero⟩

#print axioms mixed_adjacent_density_cap
#print axioms mixed_window_failures_independent

end
end GW.LEANFULLB
