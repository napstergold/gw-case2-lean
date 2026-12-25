import GW.LEANFULLB.FixedTruthTracking
import GW.LEANFULLB.Interpolation

/-! Feasible block moves for the ordinary occupied-cell likelihood. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass)

private theorem isCDF_segment {F G : ℝ → ℝ} (hF : IsCDF F) (hG : IsCDF G)
    {τ : ℝ} (hτ : τ ∈ Icc 0 1) : IsCDF (fun t => F t + τ * (G t - F t)) := by
  obtain ⟨ν, _, rfl⟩ := hF
  obtain ⟨μ, _, rfl⟩ := hG
  let H : StieltjesFunction :=
    ⟨fun t => (1 - τ) * cdf ν t + τ * cdf μ t,
      fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left (monotone_cdf ν h) (sub_nonneg.mpr hτ.2))
        (mul_le_mul_of_nonneg_left (monotone_cdf μ h) hτ.1),
      fun t => (((cdf ν).right_continuous t).const_mul (1 - τ)).add
        (((cdf μ).right_continuous t).const_mul τ)⟩
  have hbot : Tendsto H atBot (𝓝 0) := by
    simpa [H] using ((tendsto_cdf_atBot ν).const_mul (1 - τ)).add
      ((tendsto_cdf_atBot μ).const_mul τ)
  have htop : Tendsto H atTop (𝓝 1) := by
    simpa [H] using ((tendsto_cdf_atTop ν).const_mul (1 - τ)).add
      ((tendsto_cdf_atTop μ).const_mul τ)
  refine ⟨H.measure, ⟨by rw [H.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩, ?_⟩
  rw [cdf_measure_stieltjesFunction H hbot htop]
  funext t
  change _ = (1 - τ) * cdf ν t + τ * cdf μ t
  ring

/-- A single feasible step on the grid suffices for the score inequality.
The segment of CDFs gives all smaller steps at the occupied endpoints. -/
theorem maximizing_grid_step_score_nonpos {n : ℕ} {row : Rows Cell n} {grid : Finset ℝ}
    (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    {F D : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hpos : ∀ i, 0 < cellMass F (row i))
    {δ : ℝ} (hδ : 0 < δ)
    (hmono : MonotoneOn (fun x => F x + δ * D x) grid)
    (hrange : MapsTo (fun x => F x + δ * D x) grid (Icc 0 1)) :
    (∑ i, cellSlope D (row i) / cellMass F (row i)) ≤ 0 := by
  obtain ⟨G, hG, heq⟩ := exists_cdf_eqOn_finset zero_lt_one grid hgrid hmono hrange
  have hstep (x : ℝ) (hx : x ∈ grid) : G x - F x = δ * D x := by
    rw [heq hx]
    ring
  have hslope (i : Fin n) : cellSlope (fun x => G x - F x) (row i) = δ * cellSlope D (row i) := by
    have h := hend i
    generalize row i = c at h ⊢
    rcases c with x | ⟨t,u⟩ | x
    · exact hstep x (h (by simp [cellEndpoints]))
    · simp only [cellSlope, hstep t (h (by simp [cellEndpoints])),
        hstep u (h (by simp [cellEndpoints])), mul_sub]
    · simp only [cellSlope, hstep x (h (by simp [cellEndpoints])), mul_neg]
  have hscore := maximizing_direction_score_nonpos hF hpos zero_lt_one
    (fun _ hτ => isCDF_segment hF.1 hG hτ)
  simp only [hslope, mul_div_assoc, ← Finset.mul_sum] at hscore
  exact nonpos_of_mul_nonpos_right hscore hδ

/-- A direction may decrease across a pair of grid coordinates only if
the fitted vector strictly increases there. The analogous condition at
0 and 1 prevents a boundary violation. -/
theorem exists_grid_step {grid : Finset ℝ} {F D : ℝ → ℝ}
    (hmono : MonotoneOn F grid) (hrange : MapsTo F grid (Icc 0 1))
    (hcross : ∀ x ∈ grid, ∀ z ∈ grid, x ≤ z → D z < D x → F x < F z)
    (hlow : ∀ x ∈ grid, D x < 0 → 0 < F x)
    (hhigh : ∀ x ∈ grid, 0 < D x → F x < 1) :
    ∃ δ > 0, MonotoneOn (fun t => F t + δ * D t) grid ∧
      MapsTo (fun t => F t + δ * D t) grid (Icc 0 1) := by
  let A (t x : ℝ) := F x + t * D x
  have hcont (x : ℝ) : Continuous (A · x) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hmono' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → MonotoneOn (A t) grid := by
    have hpair (x z : (grid : Set ℝ)) : ∀ᶠ t : ℝ in 𝓝 0,
        0 ≤ t → x.val ≤ z.val → A t x ≤ A t z := by
      by_cases horder : x.val ≤ z.val
      · by_cases hdir : D z < D x
        · have hnear : ∀ᶠ t : ℝ in 𝓝 0, A t x < A t z := by
            apply (isOpen_lt (hcont x) (hcont z)).mem_nhds
            simpa [A] using hcross x x.property z z.property horder hdir
          exact hnear.mono fun _ ht _ _ => ht.le
        · exact Eventually.of_forall fun t ht _ => add_le_add (hmono x.property z.property horder)
            (mul_le_mul_of_nonneg_left (le_of_not_gt hdir) ht)
      · exact Eventually.of_forall fun _ _ h => (horder h).elim
    have hnear := eventually_all.mpr fun x : (grid : Set ℝ) => eventually_all.mpr (hpair x)
    filter_upwards [hnear] with t ht ht₀ x hx z hz hxz
    exact ht ⟨x, hx⟩ ⟨z, hz⟩ ht₀ hxz
  have hrange' : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → MapsTo (A t) grid (Icc 0 1) := by
    have hlo (x : (grid : Set ℝ)) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → 0 ≤ A t x := by
      by_cases hsign : D x < 0
      · have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < A t x := by
          apply (isOpen_lt continuous_const (hcont x)).mem_nhds
          simpa [A] using hlow x x.property hsign
        exact hnear.mono fun _ ht _ => ht.le
      · exact Eventually.of_forall fun t ht => add_nonneg (hrange x.property).1
          (mul_nonneg ht (le_of_not_gt hsign))
    have hhi (x : (grid : Set ℝ)) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → A t x ≤ 1 := by
      by_cases hsign : 0 < D x
      · have hnear : ∀ᶠ t : ℝ in 𝓝 0, A t x < 1 := by
          apply (isOpen_lt (hcont x) continuous_const).mem_nhds
          simpa [A] using hhigh x x.property hsign
        exact hnear.mono fun _ ht _ => ht.le
      · exact Eventually.of_forall fun t ht => (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hsign))).trans (hrange x.property).2
    filter_upwards [eventually_all.mpr hlo, eventually_all.mpr hhi] with t hl hh ht x hx
    exact ⟨hl ⟨x, hx⟩ ht, hh ⟨x, hx⟩ ht⟩
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → MonotoneOn (A t) grid ∧
      MapsTo (A t) grid (Icc 0 1) :=
    (hmono'.and hrange').mono fun _ h ht => ⟨h.1 ht, h.2 ht⟩
  obtain ⟨ε, hε, hεnear⟩ := Metric.eventually_nhds_iff.mp hnear
  have hsmall : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  exact ⟨ε / 2, by positivity, hεnear hsmall (by positivity)⟩

private theorem grid_restriction_of_cdf {F : ℝ → ℝ} (hF : IsCDF F) (T : Set ℝ) :
    MonotoneOn F T ∧ MapsTo F T (Icc 0 1) := by
  obtain ⟨ν, _, rfl⟩ := hF
  exact ⟨(monotone_cdf ν).monotoneOn T, fun x _ => ⟨cdf_nonneg ν x, cdf_le_one ν x⟩⟩

/-- A strict increase across the left cut permits lowering the block,
so its score at the maximizer is nonnegative. -/
theorem block_score_nonneg_of_left_jump {n : ℕ} {row : Rows Cell n} {grid : Finset ℝ}
    (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hpos : ∀ i, 0 < cellMass F (row i))
    {a b : ℝ} (ha : a ∈ grid) (hF₀ : 0 < F a)
    (hjump : ∀ x ∈ grid, x < a → F x < F a) :
    0 ≤ ∑ i, blockRowScore (Ico a b) F (row i) := by
  classical
  let S := Ico a b
  let D (x : ℝ) := -blockDirection S x
  obtain ⟨hm, hr⟩ := grid_restriction_of_cdf hF.1 grid
  have hcross (x : ℝ) (hx : x ∈ grid) (z : ℝ) (hz : z ∈ grid) (hxz : x ≤ z)
      (hdelta : D z < D x) : F x < F z := by
    by_cases hxs : x ∈ S <;> by_cases hzs : z ∈ S
    all_goals norm_num [D, blockDirection, hxs, hzs] at hdelta
    have hxa : x < a := by
      by_contra! hax
      exact hxs ⟨hax, hxz.trans_lt hzs.2⟩
    exact (hjump x hx hxa).trans_le (hm ha hz hzs.1)
  have hlo (x : ℝ) (hx : x ∈ grid) (hd : D x < 0) : 0 < F x := by
    by_cases hs : x ∈ S
    · exact hF₀.trans_le (hm ha hx hs.1)
    · simp [D, blockDirection, hs] at hd
  have hhi (x : ℝ) (_ : x ∈ grid) (hd : 0 < D x) : F x < 1 := by
    by_cases hs : x ∈ S <;> norm_num [D, blockDirection, hs] at hd
  obtain ⟨δ, hδ, hmono, hrange⟩ := exists_grid_step hm hr hcross hlo hhi
  have hscore := maximizing_grid_step_score_nonpos hgrid hend hF hpos hδ hmono hrange
  have hsign (c : Cell) : cellSlope D c = -cellSlope (blockDirection S) c := by
    rcases c with x | ⟨t,u⟩ | x
    · rfl
    · simp only [D, cellSlope]; ring
    · rfl
  simp only [hsign, neg_div, Finset.sum_neg_distrib, neg_nonpos] at hscore
  exact hscore

/-- A strict increase across the right cut permits raising the block,
so its score at the maximizer is nonpositive. -/
theorem block_score_nonpos_of_right_jump {n : ℕ} {row : Rows Cell n} {grid : Finset ℝ}
    (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (hpos : ∀ i, 0 < cellMass F (row i))
    {a b : ℝ} (hb : b ∈ grid)
    (hjump : ∀ x ∈ grid, x < b → F x < F b) :
    (∑ i, blockRowScore (Ico a b) F (row i)) ≤ 0 := by
  classical
  let S := Ico a b
  let D := blockDirection S
  obtain ⟨hm, hr⟩ := grid_restriction_of_cdf hF.1 grid
  have hcross (x : ℝ) (hx : x ∈ grid) (z : ℝ) (hz : z ∈ grid) (hxz : x ≤ z)
      (hdelta : D z < D x) : F x < F z := by
    by_cases hxs : x ∈ S <;> by_cases hzs : z ∈ S
    all_goals norm_num [D, blockDirection, hxs, hzs] at hdelta
    have hbz : b ≤ z := by
      by_contra! hzb
      exact hzs ⟨hxs.1.trans hxz, hzb⟩
    exact (hjump x hx hxs.2).trans_le (hm hb hz hbz)
  have hlo (x : ℝ) (_ : x ∈ grid) (hd : D x < 0) : 0 < F x := by
    by_cases hs : x ∈ S <;> norm_num [D, blockDirection, hs] at hd
  have hhi (x : ℝ) (hx : x ∈ grid) (hd : 0 < D x) : F x < 1 := by
    by_cases hs : x ∈ S
    · exact (hjump x hx hs.2).trans_le (hr hb).2
    · simp [D, blockDirection, hs] at hd
  obtain ⟨δ, hδ, hmono, hrange⟩ := exists_grid_step hm hr hcross hlo hhi
  exact maximizing_grid_step_score_nonpos hgrid hend hF hpos hδ hmono hrange

#print axioms maximizing_grid_step_score_nonpos
#print axioms exists_grid_step
#print axioms block_score_nonneg_of_left_jump
#print axioms block_score_nonpos_of_right_jump

end GW.LEANFULLB
