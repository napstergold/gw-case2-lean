import GW.LEANFULLD.SignedExterior
import GW.LEANFULLC.RoughSlab

/-! On fixed windows the raw fitted score differs from the raw oracle
score by the signed linear tilt and a vanishing uniform error. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG2 LEANG3 LEANMIX LEANPEEL LEANPEEL2 LEANFBALL LEANQR
  LEANUNIF LEANTILT LEANFULLC LEANI1
open private clock_tendsto from GW.LEANUNIF.Scales

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 900000 in
/-- The signed exterior approximation holds for every fit on the
given fitting ball. -/
theorem eventual_comb_signed_fixed_window_score
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {K y D width C : ℝ} {A γ : ℝ≥0} (hK : 0 < K) (hD : 0 < D)
    (hwidth : D < width) (hγ : 0 < γ) (hcont : ContinuousAt J (y,y))
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    {B Q : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (z : ℝ) (R : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
      let r := scale n
      let x := LEANINT.testLevel y z n
      ∀ F ∈ fits row, inFittingBalls (LEANJ4A.twoVisitDesign μ) y D B Q n F →
        ∀ s ∈ Icc (-(R : ℝ)) R,
          |sampleScore (observations row) F x y r R s -
            (sampleScore (observations row) id x y r R s +
              (radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) /
                (r*Real.log n))*(s+R))| ≤ η) := by
  let P : ℝ := 2*(R : ℝ)
  let W := (R : ℝ)+|z|+1
  let l (n : ℕ) := y-LEANI1.scale n*R
  let w (n : ℕ) (_ : ℝ) := LEANINT.testLevel y z n
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hP : ∀ᶠ n in atTop, P ≤ P*clock n^4 := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    exact le_mul_of_one_le_right hP₀ (one_le_pow₀ hn)
  have hgeom : ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let a := W*(r*clock n^4)
      0 ≤ P ∧ y-a ≤ l n ∧ l n+r*P ≤ y+a ∧
      Monotone (w n) ∧ (∀ t, |w n t-y| ≤ a) := by
    filter_upwards [clock_tendsto.eventually_ge_atTop (1 : ℝ)] with n hn
    dsimp only
    let r := LEANI1.scale n
    have hr : 0 ≤ r := inv_nonneg.mpr (Real.rpow_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
    have hW₄ : W*r ≤ W*(r*clock n^4) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg hW hr) (one_le_pow₀ hn)
    have hR : r*(R : ℝ) ≤ W*r :=
      by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith [abs_nonneg z]) hr
    refine ⟨hP₀,?_,?_,fun _ _ _ => le_rfl,?_⟩
    · dsimp [l]; linarith only [hR,hW₄]
    · dsimp [l,P]; linarith only [hR,hW₄]
    · intro t
      change |y+(r*z)-y| ≤ _
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr]
      calc
        _ ≤ W*r := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_right (by dsimp [W]; linarith [show (0:ℝ) ≤ R from Nat.cast_nonneg R]) hr
        _ ≤ _ := hW₄
  obtain ⟨δ,hδ,hext⟩ := eventual_signed_uniform_exterior μ hJ hμ hsym
    hK hD hwidth hγ hcap hreg hR2 hD₀ hD₁ hW hB hQ l (fun _ => P) w hgeom
  let S := P+Real.sqrt P+1
  let C := max 1 (2*P)
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).congr fun x => (Real.sqrt_eq_rpow x).symm
  have hξ := (tendsto_inv_atTop_zero.comp (hsqrt.comp clock_tendsto))
  have herror := (hδ.abs.mul_const S).add (hξ.mul_const C)
  simp only [abs_zero, zero_mul, add_zero] at herror
  filter_upwards [hext, eventual_sampling_budget hK.le (half_pos hε) hP,
    herror.eventually_le_const hη, eventual_peeling_separation hcont (half_pos hε) R]
    with n hn hprob hrate ⟨M,hM,hb,hupper,hsepBudget⟩
  have hr₀ : 0 ≤ scale n := inv_nonneg.mpr (Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) _)
  have hsep := LEANQR.separated_window μ hJ hμ n hr₀ (Nat.cast_nonneg R) hb hM hupper
  refine (hn.union hsep).mono ?_ ?_
  · exact (add_le_add hprob (ENNReal.ofReal_le_ofReal hsepBudget)).trans_eq (by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  intro row hrow
  dsimp only
  intro F hF hball s hs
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
  have he := hrow.1.2 F hF hball p hp hpP
  have hshort : 0 ≤ ∑ i, shortRow (Ico (l n) (l n+r*P))
      (Ioo (y-b) (y+b)) (l n+r*p) (row i) := by
    simp_rw [shortRow_eq_indicator]
    exact Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  let tilt := radialTilt (foldedRow (fun x u => J (x,u)) F y) D b/(r*Real.log n)
  have hchange :
      sampleScore (observations row) F (w n 0) y r R s -
        sampleScore (observations row) id (w n 0) y r R s =
      r*exteriorCorrection row F (w n) (Ioc (l n) (l n+r*p)) y b := by
    have hb' : r*(R : ℝ) ≤ b := hb
    rw [raw_prefix_eq_cell_scores row F (x := w n 0) (s := s) hb' hrow.2.2.1
      (fun i q => (hrow.2.1 i q).2), hcut]
    rfl
  have hS : p+Real.sqrt p+1 ≤ S := add_le_add_right (add_le_add hpP (Real.sqrt_le_sqrt hpP)) _
  have hC : max 1 (2*p) ≤ C := max_le_max le_rfl (mul_le_mul_of_nonneg_left hpP (by norm_num))
  change |sampleScore (observations row) F (w n 0) y r R s -
    (sampleScore (observations row) id (w n 0) y r R s + tilt*(s+R))| ≤ _
  rw [← sub_sub, hchange, show tilt*(s+R) = p*tilt by dsimp [p]; ring]
  calc
    _ ≤ δ n*(p+Real.sqrt p+1)+(Real.sqrt (clock n))⁻¹*max 1 (2*p) :=
      (le_add_of_nonneg_right hshort).trans he
    _ ≤ |δ n| * S+(Real.sqrt (clock n))⁻¹*C :=
      add_le_add (mul_le_mul (le_abs_self _) hS (by positivity) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ ≤ η := hrate

#print axioms eventual_comb_signed_fixed_window_score

end GW.LEANFULLD
