import GW.LEANFULLB.FixedTruthRemoteIntegral
import GW.LEANFULLB.FixedTruthShellSums

/-! Summation of weighted remote-shell discrepancies in ESM S15.3. -/

open MeasureTheory Set
open Finset (range)

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)

/-- Sum the weighted sampling errors after centering each remote shell.
The square-root term depends on the largest width, and the logarithmic
term on the smallest width. -/
theorem fixed_truth_remote_shell_weighted_sum {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K ρ ℓ s M c E : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ)
    (hs : 0 < s) (hM : 0 ≤ M) (hρs : ρ ≤ 5*s) (hEs : E ≤ s)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    {k : ℕ} (R : ℕ → TaggedRectangle 3) (upper : Bool)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ M)
    (htag : ∀ j ∈ range k, (R j).tag = 1)
    (hsizes : ∀ j ∈ range k, if upper
      then (R j).b-(R j).a ≤ s*2^j ∧ (R j).d-(R j).c ≤ ℓ
      else (R j).b-(R j).a ≤ ℓ ∧ (R j).d-(R j).c ≤ s*2^j)
    (hanchor : ∀ j ∈ range k, ∀ p ∈ (R j).region ∩ orderedTriangle 0 1,
      |(if upper then p.2 else p.1)-y| ≤ ρ)
    (hgap : ∀ j ∈ range k, ∀ p ∈ (R j).region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*(s*2^j))
    (hlr : ∀ j ∈ range k, (if upper then (R j).a else (R j).c) ≤ (if upper then (R j).b else (R j).d))
    (hsep : ∀ j ∈ range k, ∀ v ∈ Icc (if upper then (R j).a else (R j).c)
      (if upper then (R j).b else (R j).d), s*2^j ≤ if upper then c-v else v-c)
    {F : ℝ → ℝ} (hF : Monotone F) (herr : ∀ v ∈ Icc 0 1, |F v-v| ≤ E) :
    let u := 20*Real.log ((n : ℝ)+1)
    let w := fun p : Fin 3 × (ℝ × ℝ) =>
      let v := if upper then p.2.1 else p.2.2
      2*|F v-v|/(if upper then c-v else v-c)^2
    (∑ j ∈ range k, |(∑ i, (R j).event.indicator w (taggedCell (row i))) -
      (n : ℝ)*(∫ p in (R j).event, w p ∂(cellLaw μ).map taggedCell)|) ≤
      144*Real.sqrt (24*K*ℓ*n*u)*Real.sqrt M + 120*u/s := by
  dsimp only
  let u := 20*Real.log ((n : ℝ)+1)
  let A := 24*K*ℓ*n*u
  have hu : 0 ≤ u := mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ j ∈ range k, 12*((2*Real.sqrt (A*(s*2^j)^2*(0+s*2^j))+5*u)/(s*2^j)) := by
      apply Finset.sum_le_sum
      intro j hj
      let D : ℝ := s*2^j
      have hd : 0 < D := by dsimp [D]; positivity
      have hsd : s ≤ D := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
      refine (fixed_truth_remote_shell_weighted_discrepancy hμ hrect hK hρ hℓ hd
        (hρs.trans (mul_le_mul_of_nonneg_left hsd (by norm_num))) hdensity (R j) (htag j hj)
        upper (hsizes j hj) (hanchor j hj) (hgap j hj) hF (hEs.trans hsd)
        (hlr j hj) (hsep j hj) herr).trans_eq ?_
      change (12/D)*(2*Real.sqrt (n*(24*K*ℓ*D^3)*u)+5*u) =
        12*((2*Real.sqrt (A*D^2*(0+D))+5*u)/D)
      rw [show (n : ℝ)*(24*K*ℓ*D^3)*u = A*D^2*(0+D) by dsimp [A]; ring]
      ring
    _ = 12*(∑ j ∈ range k, (2*Real.sqrt (A*(s*2^j)^2*(0+s*2^j))+5*u)/(s*2^j)) := by
      rw [Finset.mul_sum]
    _ ≤ 12*(2*Real.sqrt A*(k*Real.sqrt 0+6*Real.sqrt M)+10*u/s) :=
      mul_le_mul_of_nonneg_left (fixed_truth_weighted_shell_deviation_sum hs hM le_rfl hA hu hwidth)
        (by norm_num)
    _ = _ := by rw [Real.sqrt_zero]; ring

#print axioms fixed_truth_remote_shell_weighted_sum

end GW.LEANFULLB
