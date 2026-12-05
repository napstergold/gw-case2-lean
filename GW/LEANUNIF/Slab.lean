import GW.LEANUNIF.Uniform

/-! The common uniform prefix estimate discharges the fixed-window slab
obligation under the joint fitting and signed-tilt event. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace GW.LEANUNIF

open LEANG1 LEANMIX LEANPEEL2 LEANPEEL LEANQR LEANFBALL
open private clock_tendsto from GW.LEANUNIF.Scales

noncomputable section

/-- The remaining fit-dependent input used by both the fixed slab and the
growing crossing. The annular cutoff is the actual middle-band cutoff. -/
def FittingAndTilt (μ : Measure (Schedule 1)) (J : ℝ × ℝ → ℝ) (y D : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∃ BLoc > (0 : ℝ), ∃ τ : ℕ → ℝ,
    Tendsto τ atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      let r := LEANI1.scale n
      let d := r*clock n^24
      LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B BLoc n F ∧
          |LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d /
            (r*Real.log n)| ≤ τ n)

/-- Discharge LEANINT8's fixed-window slab premise. This uses the exact
finite-sample score, with the earlier separation event doing the
conversion from the retained cells to the raw score. -/
theorem slabBudget_of_fitting_and_tilt
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D : ℝ} (hK : 0 < K) (hD : 0 < D) (hcont : ContinuousAt J (y,y))
    (hJ₀ : ∀ p ∈ closedTriangle, 0 ≤ J p) (hcap : ∀ p ∈ closedTriangle, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1) (hfit : FittingAndTilt μ J y D) :
    LEANINT8.SlabBudget μ y := by
  apply slabBudget_of_peeling_cells μ hJ hμ hcont
  intro z ε hε
  apply Eventually.of_forall
  intro R η hη
  obtain ⟨B,hB,BLoc,hBloc,τ,hτ,hfin⟩ := hfit (ε/2) (half_pos hε)
  let P : ℝ := 2*(R : ℝ)
  let A := (R : ℝ)+|z|+1
  let l (n : ℕ) := y-LEANI1.scale n*R
  let w (n : ℕ) (_ : ℝ) := LEANINT.testLevel y z n
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : ∀ᶠ n in atTop, P ≤ P*clock n^4 := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    exact le_mul_of_one_le_right hP₀ (one_le_pow₀ hn)
  have hgeom : ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let a := A*(r*clock n^4)
      0 ≤ P ∧ y-a ≤ l n ∧ l n+r*P ≤ y+a ∧
      Monotone (w n) ∧ (∀ t, |w n t-y| ≤ a) := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    dsimp only
    let r := LEANI1.scale n
    have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
    have hA₄ : A*r ≤ A*(r*clock n^4) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hA hr) (one_le_pow₀ hn)
    have hR : r*(R : ℝ) ≤ A*r :=
      by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [abs_nonneg z]) hr
    refine ⟨hP₀,?_,?_,fun _ _ _ => le_rfl,?_⟩
    · dsimp [l]; linarith only [hR,hA₄]
    · dsimp [l,P]; linarith only [hR,hA₄]
    · intro t
      change |y+(r*z)-y| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
      calc
        _ ≤ A*r := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith [show (0:ℝ) ≤ R from Nat.cast_nonneg R]) hr
        _ ≤ _ := hA₄
  obtain ⟨δ,hδ,hext⟩ := eventual_uniform_exterior μ hJ hμ hK hD hJ₀ hcap hLip hD₀ hD₁
    hA hB.le hBloc.le l (fun _ => P) w hgeom τ hfin
  let S := P+Real.sqrt P+1
  let C := max 1 (2*P)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).congr fun x => (Real.sqrt_eq_rpow x).symm
  have hξ := (tendsto_inv_atTop_zero.comp (hsqrt.comp clock_tendsto))
  have herror := (((hδ.abs.mul_const S).add (hτ.abs.mul_const P)).add (hξ.mul_const C))
  simp only [abs_zero, zero_mul, add_zero] at herror
  filter_upwards [hext, eventual_sampling_budget hK.le (half_pos hε) hP,
    herror.eventually_le_const hη]
    with n hn hprob hrate
  dsimp only at hn hprob ⊢
  refine hn.mono ?_ ?_
  · exact (add_le_add_right hprob _).trans_eq (by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  intro row hrow F hF s hs
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let p := (R : ℝ)+s
  have hp : 0 ≤ p := by dsimp [p]; linarith [hs.1]
  have hpP : p ≤ P := by dsimp [p,P]; linarith [hs.2]
  have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
  have hend : l n+r*p = y+r*s := by dsimp [l,p]; ring
  have hcut : prefixSlab y r R s = Ioc (l n) (l n+r*p) := by
    rw [fixed_prefixSlab_eq, hend, min_eq_right (add_le_add_left (mul_le_mul_of_nonneg_left hs.2 hr) y)]
  have he := hrow.2 F hF p hp hpP
  have hshort : 0 ≤ ∑ i, shortRow (Ico (l n) (l n+r*P))
      (Ioo (y-b) (y+b)) (l n+r*p) (row i) := by
    simp_rw [shortRow_eq_indicator]
    exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  change r * |∑ i, (FG_GWC4.cellScore false (prefixSlab y r R s) (Ico (y+b) 1) F (w n) (row i) +
    FG_GWC4.cellScore true (prefixSlab y r R s) (Ioc 0 (y-b)) F (w n) (row i))| ≤ η
  have hrmul (Z : ℝ) : r * |Z| = |r*Z| := by rw [abs_mul,abs_of_nonneg hr]
  rw [hcut, hrmul]
  change |r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b| ≤ η
  have hS : p+Real.sqrt p+1 ≤ S := add_le_add_right (add_le_add hpP (Real.sqrt_le_sqrt hpP)) _
  have hC : max 1 (2*p) ≤ C := max_le_max le_rfl (mul_le_mul_of_nonneg_left hpP (by norm_num))
  calc
    _ ≤ δ n*(p+Real.sqrt p+1)+τ n*p+(Real.sqrt (clock n))⁻¹*max 1 (2*p) := by linarith only [he,hshort]
    _ ≤ |δ n| * S + |τ n| * P+(Real.sqrt (clock n))⁻¹*C := by
      exact add_le_add (add_le_add
        (mul_le_mul (le_abs_self _) hS (by positivity) (abs_nonneg _))
        (mul_le_mul (le_abs_self _) hpP hp (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ ≤ _ := hrate

#print axioms slabBudget_of_fitting_and_tilt

end
end GW.LEANUNIF
