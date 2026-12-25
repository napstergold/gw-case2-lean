import GW.LEANFULLB.FixedTruthTrueAssembly
import GW.LEANFULLB.FixedTruthTrueScales

/-! The normalized true-score bound for the blocks used in S15.3. -/

open Filter Set
open scoped Topology

namespace GW.LEANFULLB

open LEANMIX (Design Cell)
open LEANFULLA (RectangleCounts legalCells)
open private slower_rate_tendsto_zero from GW.LEANFULLB.FixedTruthTrueScales

/-- The true score is uniformly bounded on the admissible cut blocks.
The constant does not depend on the block width parameter or the
initial coarse error bound. -/
theorem eventual_fixed_truth_true_block_score {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {y m : ℝ} (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ {B η ε : ℝ}, 0 < B → η ∈ Icc 0 1 → 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        let ρ := (n : ℝ)^(-(1/5) : ℝ)
        let δ := B*slowerRate n
        let ℓ := η*δ
        let U := (n : ℝ)*slowerRate n^2
        ∀ {row : Rows Cell n}, RectangleCounts μ row →
          (∀ i, row i ∈ legalCells) →
          (∀ i, row i ∉ fixedTruthShortCells y ρ (4*δ)) →
          ∀ {a : ℝ}, m ≤ a → a+ℓ ≤ 1-m → Ico a (a+ℓ) ⊆ Icc (y-ρ) (y+ρ) →
            |∑ i, blockRowScore (Ico a (a+ℓ)) id (row i)| ≤
              (C*(Real.sqrt (η*B)+1/B)+ε)*U := by
  obtain ⟨K,hK,hdensity⟩ := fixed_truth_diagonal_density hμ.2.2.2.2.2.1 hy hzero
  obtain ⟨M,hM,hbound⟩ := fixed_truth_true_block_score_bound hμ
  obtain ⟨C,hC,hscales⟩ := eventual_fixed_truth_true_envelope_scale hK hM hm
  refine ⟨C,hC,?_⟩
  intro B η ε hB hη hε
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hδzero : Tendsto (fun n => 2*(B*slowerRate n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (slower_rate_tendsto_zero.const_mul B).const_mul 2
  filter_upwards [hN.eventually_gt_atTop 1, hδzero.eventually_le_const zero_lt_one,
    hscales hη.1 hB hε] with n hn hs₁ hscale
  dsimp only at hscale ⊢
  intro row hrect hlegal hshort a hma hmb hA
  let ρ := (n : ℝ)^(-(1/5) : ℝ)
  let δ := B*slowerRate n
  let ℓ := η*δ
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hδ : 0 < δ := mul_pos hB (mul_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _) (Real.rpow_pos_of_pos (Real.log_pos hn) _))
  have hℓ : 0 ≤ ℓ := mul_nonneg hη.1 hδ.le
  have hlen : a+ℓ-a = ℓ := by ring
  have hlenδ : a+ℓ-a ≤ δ := by
    rw [hlen]
    exact mul_le_of_le_one_left hδ.le hη.2
  have h := hbound hrect hK hρ hδ hs₁ hm hma (le_add_of_nonneg_right hℓ) hmb hlenδ
    hA hdensity hlegal hshort
  dsimp only at h
  rw [hlen] at h
  exact h.trans hscale

#print axioms eventual_fixed_truth_true_block_score

end GW.LEANFULLB
