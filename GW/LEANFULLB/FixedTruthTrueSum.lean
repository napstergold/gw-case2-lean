import GW.LEANFULLB.FixedTruthTrueShell
import GW.LEANFULLB.FixedTruthRemoteCover

/-! Summing the true-score deviations over the disjoint shells in S15.3. -/

open MeasureTheory Set
open Finset (range)

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)

/-- Center the true middle score on each dyadic rectangle and add the
absolute deviations. The first shell width is the truncation distance. -/
theorem fixed_truth_true_middle_shell_sum {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {a b y K ρ s : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hs : 0 < s) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a ≤ b) (hlen : b-a ≤ s) (hA : ∀ x ∈ Ico a b, |x-y| ≤ ρ)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (upper : Bool) {k : ℕ} (hwidth : ∀ j ∈ range k, s*2^j ≤ remoteShellReach a b upper) :
    let R (j : ℕ) (hj : j ∈ range k) :=
      fixedTruthRemoteRectangle ha hb (show 0 < s*2^j by positivity) upper (hwidth j hj)
    let u := 20*Real.log ((n : ℝ)+1)
    let w := fun p : Fin 3 × (ℝ × ℝ) => if upper then 1/(p.2.2-p.2.1) else 1/(p.2.1-p.2.2)
    (∑ j ∈ (range k).attach, |(∑ i, (R j.1 j.2).event.indicator w (taggedCell (row i))) -
      (n : ℝ)*(∫ p in (R j.1 j.2).event, w p ∂(cellLaw μ).map taggedCell)|) ≤
      24*Real.sqrt (9*K*(b-a)*n*u)*(k*Real.sqrt ρ+6) + 120*u/s := by
  dsimp only
  let u := 20*Real.log ((n : ℝ)+1)
  let A := 9*K*(b-a)*n*u
  let q (j : ℕ) := (2*Real.sqrt (A*(s*2^j)^2*(ρ+s*2^j))+5*u)/(s*2^j)
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hℓ : 0 ≤ b-a := sub_nonneg.mpr hab
  have hA' : 0 ≤ A := by dsimp [A]; positivity
  have hreach : remoteShellReach a b upper ≤ 1 := by
    cases upper <;> dsimp [remoteShellReach] <;> linarith [ha.2,hb.1]
  calc
    _ ≤ ∑ j ∈ (range k).attach, 12*q j.1 := by
      apply Finset.sum_le_sum
      rintro ⟨j,hj⟩ _
      let D : ℝ := s*2^j
      have hd : 0 < D := by dsimp only [D]; positivity
      have hsd : s ≤ D := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
      let R := fixedTruthRemoteRectangle ha hb hd upper (hwidth j hj)
      obtain ⟨htag,hsizes,hremote,_,hbound⟩ :=
        fixed_truth_remote_rectangle_geometry ha hb hd upper (hwidth j hj) (hlen.trans hsd) hA
      have hends : R.a ≤ R.b ∧ R.c ≤ R.d ∧ D ≤ R.c-R.b := by
        cases upper
        · exact ⟨hab,hremote,by dsimp [R, fixedTruthRemoteRectangle]; linarith⟩
        · exact ⟨hremote,hab,by dsimp [R, fixedTruthRemoteRectangle]; linarith⟩
      refine (fixed_truth_true_middle_shell hμ hrect hK hρ hℓ hd (hlen.trans hsd) hdensity
        R htag upper hends.1 hends.2.1 hends.2.2 hsizes
        (fun p hp => (hbound p hp.1).1) (fun p hp => (hbound p hp.1).2)).trans ?_
      change (12/D)*(2*Real.sqrt (n*(3*K*(b-a)*D^2*(ρ+3*D))*u)+5*u) ≤ 12*q j
      have hsqrt : (n : ℝ)*(3*K*(b-a)*D^2*(ρ+3*D))*u ≤ A*D^2*(ρ+D) := calc
        _ = ((n : ℝ)*(3*K*(b-a)*D^2)*u)*(ρ+3*D) := by ring
        _ ≤ ((n : ℝ)*(3*K*(b-a)*D^2)*u)*(3*(ρ+D)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by dsimp only [A]; ring
      calc
        _ ≤ (12/D)*(2*Real.sqrt (A*D^2*(ρ+D))+5*u) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsqrt) (by norm_num)) _) (by positivity)
        _ = _ := by dsimp only [q, D]; ring
    _ = 12*(∑ j ∈ range k, q j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_attach (range k) (fun j => 12*q j)
    _ ≤ 12*(2*Real.sqrt A*(k*Real.sqrt ρ+6*Real.sqrt 1)+10*u/s) :=
      mul_le_mul_of_nonneg_left
        (fixed_truth_weighted_shell_deviation_sum hs zero_le_one hρ hA' hu
          (fun j hj => (hwidth j hj).trans hreach)) (by norm_num)
    _ = _ := by rw [Real.sqrt_one]; ring

#print axioms fixed_truth_true_middle_shell_sum

end GW.LEANFULLB
