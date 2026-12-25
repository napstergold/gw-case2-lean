import GW.LEANFULLC.RoughCoefficients

/-! Pointwise bounds for the trimmed kernel in the residual of (R6). -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

private abbrev I := LEANANC.unitInterval
open LEANANC (ae_mem_interval rowMeasure)
open private rough_density_row_integrable from GW.LEANFULLC.RoughCoefficients

theorem trimmedVisits_preserved {J : ℝ × ℝ → ℝ} {τ x u : ℝ} (hτ : 0 < τ)
    (hx : 2*τ ≤ pooledRowMass J x) (hu : 2*τ ≤ pooledRowMass J u) :
    trimmedVisits J τ (x,u) = J (x,u) := by
  simp [trimmedVisits, smallRowCutoff_one hτ hx, smallRowCutoff_one hτ hu]

/-- Rows below the cutoff contribute nothing to the unsmoothed jump. -/
theorem trimmedVisits_zero_row {J : ℝ × ℝ → ℝ} {τ x u : ℝ} (hτ : 0 < τ)
    (hx : pooledRowMass J x ≤ τ) :
    trimmedVisits J τ (x,u) = 0 := by
  simp [trimmedVisits, smallRowCutoff_zero hτ hx]

theorem trimmedVisits_abs_row_shift {J : ℝ × ℝ → ℝ} {τ x y u M : ℝ}
    (hJx : J (x,u) ∈ Icc 0 M) :
    |trimmedVisits J τ (y,u) - trimmedVisits J τ (x,u)| ≤
      |J (y,u)-J (x,u)| +
        M*|smallRowCutoff τ (pooledRowMass J y)-smallRowCutoff τ (pooledRowMass J x)| := by
  let a (v : ℝ) := smallRowCutoff τ (pooledRowMass J v)
  have ha (v) : a v ∈ I := smallRowCutoff_mem _ _
  have hid : trimmedVisits J τ (y,u) - trimmedVisits J τ (x,u) =
      a y*a u*(J (y,u)-J (x,u)) + a u*J (x,u)*(a y-a x) := by
    simp only [trimmedVisits, a]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (ha y).1 (ha u).1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (ha y).2 (ha u).1 (ha u).2)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg (ha u).1 hJx.1)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hJx.1 (ha u).2).trans hJx.2) (abs_nonneg _)

/-- The global shift bound costs one inverse cutoff. The local shift can
keep the unexpanded cutoff increment. -/
theorem trimmedVisits_row_shift {J : ℝ × ℝ → ℝ} {τ x y u M : ℝ}
    (hτ : 0 < τ) (hJx : J (x,u) ∈ Icc 0 M) :
    |trimmedVisits J τ (y,u) - trimmedVisits J τ (x,u)| ≤
      |J (y,u)-J (x,u)| + (M/τ)*|pooledRowMass J y-pooledRowMass J x| := by
  have h := (smallRowCutoff_lipschitz hτ).dist_le_mul (pooledRowMass J y) (pooledRowMass J x)
  simp only [Real.dist_eq, NNReal.coe_mk] at h
  exact (trimmedVisits_abs_row_shift (τ := τ) hJx).trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left h (hJx.1.trans hJx.2)).trans_eq (by ring)) _)

theorem roughBeta_le_pooledRowMass {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x u, J (x,u) = J (u,x)) {M x : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hx : x ∈ I) :
    roughBeta J x ≤ pooledRowMass J x := by
  have hi := rough_density_row_integrable hJ hx hM
  have hn : ∀ v ∈ I, 0 ≤ J (x,v) := fun v hv => (hM (x,v) ⟨hx,hv⟩).1
  have hb := (LEANANCH2.compact_beta_bounds (S := fun z v => J (z,v)) hx hi hn).2
  change roughBeta J x ≤ ∫ v, J (x,v) ∂rowMeasure at hb
  have hni : 0 ≤ ∫ v, J (x,v) ∂rowMeasure := integral_nonneg_of_ae (ae_mem_interval.mono hn)
  have heq : pooledRowMass J x = 2 * ∫ v, J (x,v) ∂rowMeasure := by
    unfold pooledRowMass
    congr 1
    exact integral_congr_ae (ae_of_all _ fun v => hsym v x)
  rw [heq]
  linarith

/-- Both the forcing and the unsmoothed jump vanish in a small row. -/
theorem rough_small_row_forcing_zero {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hsym : ∀ x u, J (x,u) = J (u,x)) {M t y D c S τ x : ℝ}
    (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M) (hD : 0 < D) (hc : 0 < c)
    (hlo : 0 ≤ t-4*D) (hhi : t+4*D ≤ 1)
    (hfloor : ∀ x v, |x-t| ≤ 4*D → |v-t| ≤ 4*D → c ≤ J (x,v))
    (hx : x ∈ I) (hyt : |y-t| ≤ D) (hmx : pooledRowMass J x ≤ τ) (hτ : τ < c*(D/2)^2)
    {χ ω : ℝ → ℝ} (hω₀ : ∀ d, 2*D < d → ω d = 0) :
    LEANANCH.cutoffForcing (fun x v => J (x,v)) χ ω y S x = 0 := by
  have hfar : 2*D < |x-y| := by
    by_contra! h
    have hxt : |x-t| ≤ 3*D := (abs_sub_le x y t).trans (by linarith)
    exact (not_lt_of_ge ((roughBeta_lower hJ hM hD hc hlo hhi hfloor hx hxt).trans
      ((roughBeta_le_pooledRowMass hJ hsym hM hx).trans hmx))) hτ
  simp [LEANANCH.cutoffForcing, hω₀ _ hfar]

#print axioms trimmedVisits_preserved
#print axioms trimmedVisits_zero_row
#print axioms trimmedVisits_abs_row_shift
#print axioms trimmedVisits_row_shift
#print axioms roughBeta_le_pooledRowMass
#print axioms rough_small_row_forcing_zero

end GW.LEANFULLC
