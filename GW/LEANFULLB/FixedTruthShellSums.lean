import GW.LEANFULLB.FixedTruthShellMass

/-! Finite dyadic sums for the score bounds in ESM S15.3. -/

open Finset MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)

private theorem dyadic_le_next {s M : ℝ} {k : ℕ}
    (hwidth : ∀ j ∈ range k, s*2^j ≤ M) : k = 0 ∨ s*2^k ≤ 2*M := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    rw [pow_succ, ← mul_assoc]
    have h := hwidth k (mem_range.mpr (Nat.lt_succ_self k))
    linarith

/-- Half-open dyadic bands cover every distance from the first width up to
the last allowed width, including a distance equal to either cutoff. -/
theorem fixed_truth_dyadic_cover {s M : ℝ} (hs : 0 < s) (hM : s ≤ M) :
    ∃ k : ℕ, (∀ j ∈ range k, s*2^j ≤ M) ∧
      (∀ d ∈ Icc s M, ∃ j ∈ range k, d ∈ Ico (s*2^j) (2*(s*2^j))) ∧
      ((k : ℝ)-1)*Real.log 2 ≤ Real.log (M/s) := by
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near
    ((le_div_iff₀ hs).mpr (by simpa using hM)) (show 1 < (2 : ℝ) by norm_num)
  refine ⟨m+1, ?_, ?_, ?_⟩
  · intro j hj
    have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjm
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp (hpow.trans hm)
  · intro d hd
    obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near
      ((le_div_iff₀ hs).mpr (by simpa using hd.1)) (show 1 < (2 : ℝ) by norm_num)
    have hd' := div_le_div_of_nonneg_right hd.2 hs.le
    have hjm : j < m+1 := by
      by_contra h
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_gt h)
      exact (not_lt_of_ge (hpow.trans (hj.trans hd'))) hm'
    refine ⟨j, mem_range.mpr hjm, ?_, ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hs).mp hj
    · have h := (div_lt_iff₀ hs).mp hj'
      rwa [pow_succ, show (2 : ℝ)^j*2*s = 2*(s*2^j) by ring] at h
  · have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^m) hm
    rw [Real.log_pow] at h
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

/-- A partner at distance between `D` and `2D` from the block has gap
between `D` and `3D` whenever the block itself has length at most `D`. -/
theorem fixed_truth_gap_on_partner_shell {a b x v D : ℝ} (hx : x ∈ Icc a b)
    (hwidth : b-a ≤ D) (upper : Bool)
    (hv : if upper then v ∈ Ioc (a-2*D) (a-D) else v ∈ Ico (b+D) (b+2*D)) :
    (if upper then x-v else v-x) ∈ Icc D (3*D) := by
  cases upper <;> simp at hv ⊢ <;> constructor <;> linarith [hx.1, hx.2, hv.1, hv.2]

/-- The sums of widths and reciprocal widths have opposite dominant ends.
The inverse square sum can be bounded by one more inverse smallest width. -/
theorem fixed_truth_dyadic_width_sums {s M : ℝ} {k : ℕ} (hs : 0 < s) (hM : 0 ≤ M)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ M) :
    (∑ j ∈ range k, s*2^j) ≤ 2*M ∧
      (∑ j ∈ range k, 1/(s*2^j)) ≤ 2/s ∧
      (∑ j ∈ range k, 1/(s*2^j)^2) ≤ 2/s^2 := by
  have ht := geom_sum_mul (2 : ℝ) k
  norm_num at ht
  have hinv := geom_sum_mul_neg (1/2 : ℝ) k
  norm_num at hinv
  have hinv' : (∑ j ∈ range k, (1/2 : ℝ)^j) ≤ 2 := by
    have hpos : 0 ≤ (1/2 : ℝ)^k := by positivity
    linarith only [hinv, hpos]
  have hrec : (∑ j ∈ range k, 1/(s*2^j)) ≤ 2/s := by
    calc
      _ = (∑ j ∈ range k, (1/2 : ℝ)^j)/s := by
        rw [sum_div]
        apply sum_congr rfl
        intro j _
        rw [div_pow, one_pow, div_div, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right hinv' hs.le
  refine ⟨?_, hrec, ?_⟩
  · rcases dyadic_le_next hwidth with rfl | hnext
    · simp [hM]
    rw [← mul_sum, ht]
    linarith only [hnext, hs, mul_sub s (2^k) 1]
  · calc
      _ ≤ ∑ j ∈ range k, (1/(s*2^j))/s := by
        apply sum_le_sum
        intro j _
        have hd : 0 < s*2^j := by positivity
        have hbase : s ≤ s*2^j := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
        rw [div_div, pow_two]
        exact one_div_le_one_div_of_le (mul_pos hd hs) (mul_le_mul_of_nonneg_left hbase hd.le)
      _ = (∑ j ∈ range k, 1/(s*2^j))/s := (sum_div _ _ _).symm
      _ ≤ 2/s^2 := by
        rw [pow_two, ← div_div]
        exact div_le_div_of_nonneg_right hrec hs.le

/-- Square-root widths still form a geometric sum, so their sum has
the order of the square root of the largest width. -/
theorem fixed_truth_dyadic_sqrt_sum {s M : ℝ} {k : ℕ} (hs : 0 < s) (hM : 0 ≤ M)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ M) :
    (∑ j ∈ range k, Real.sqrt (s*2^j)) ≤ 6*Real.sqrt M := by
  rcases dyadic_le_next hwidth with rfl | hnext
  · simp
  have hroot (j : ℕ) : Real.sqrt (s*2^j) = Real.sqrt s*(Real.sqrt 2)^j := by
    rw [Real.sqrt_mul hs.le]
    congr 1
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2^j), ih]
  simp_rw [hroot]
  rw [← mul_sum]
  have hsq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have ht := geom_sum_mul (Real.sqrt 2) k
  have hr : (1/3 : ℝ) ≤ Real.sqrt 2-1 := by
    have h : (4/3 : ℝ) ≤ Real.sqrt 2 := by
      apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      nlinarith only [hsq]
    linarith
  have hsum : 0 ≤ ∑ j ∈ range k, Real.sqrt 2 ^ j := sum_nonneg fun _ _ => by positivity
  have hgeom : (∑ j ∈ range k, Real.sqrt 2 ^ j) ≤ 3*(Real.sqrt 2 ^ k) := by
    have h := mul_le_mul_of_nonneg_left hr hsum
    linarith only [ht, h]
  calc
    _ ≤ Real.sqrt s*(3*Real.sqrt 2^k) :=
      mul_le_mul_of_nonneg_left hgeom (Real.sqrt_nonneg _)
    _ = 3*Real.sqrt (s*2^k) := by rw [hroot]; ring
    _ ≤ 6*Real.sqrt M := by
      have h := Real.sqrt_le_sqrt (hnext.trans (show 2*M ≤ 4*M by linarith))
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]] at h
      linarith

/-- A shell count with a Bernstein deviation is at most twice the mean
upper bound plus six times the logarithmic allowance. -/
theorem fixed_truth_shell_count_le {count mean u : ℝ} (hm : 0 ≤ mean) (hu : 0 ≤ u)
    (h : |count-mean| ≤ 2*Real.sqrt (mean*u)+5*u) : count ≤ 2*mean+6*u := by
  have hroot : 2*Real.sqrt (mean*u) ≤ mean+u := by
    have hsq := Real.sq_sqrt (mul_nonneg hm hu)
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < 2*Real.sqrt (mean*u)+(mean+u) by linarith [Real.sqrt_nonneg (mean*u)])
    nlinarith only [hsq, hp, sq_nonneg (mean-u)]
  linarith only [hroot, (le_abs_self (count-mean)).trans h]

/-- The four terms in the nearby middle-score estimate of S15.3.
Here `s` is the first shell width and `k` is the number of shells. -/
theorem fixed_truth_near_shell_score_sum {s ρ ℓ q N u : ℝ} {k : ℕ} {count : ℕ → ℝ}
    (hs : 0 < s) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q)
    (hN : 0 ≤ N) (hu : 0 ≤ u)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ ρ)
    (hcount : ∀ j ∈ range k, count j ≤ 2*N*ℓ*ρ*(s*2^j)^2+6*u) :
    (∑ j ∈ range k, 4*(ℓ/(s*2^j)^2+q/(s*2^j))*count j) ≤
      8*N*ℓ^2*ρ*k+16*N*ℓ*ρ^2*q+48*u*ℓ/s^2+48*u*q/s := by
  obtain ⟨hwidth_sum, hinv, hsqinv⟩ := fixed_truth_dyadic_width_sums hs hρ hwidth
  calc
    _ ≤ ∑ j ∈ range k, (8*N*ℓ^2*ρ + (8*N*ℓ*ρ*q)*(s*2^j) +
        (24*u*ℓ)*(1/(s*2^j)^2) + (24*u*q)*(1/(s*2^j))) := by
      apply sum_le_sum
      intro j hj
      have hd : 0 < s*2^j := by positivity
      refine (mul_le_mul_of_nonneg_left (hcount j hj) (by positivity)).trans_eq ?_
      generalize heq : s*2^j = D at *
      field_simp [hd.ne']
      ring
    _ = 8*N*ℓ^2*ρ*k + (8*N*ℓ*ρ*q)*(∑ j ∈ range k, s*2^j) +
        (24*u*ℓ)*(∑ j ∈ range k, 1/(s*2^j)^2) +
        (24*u*q)*(∑ j ∈ range k, 1/(s*2^j)) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hwidth_sum (show 0 ≤ 8*N*ℓ*ρ*q by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsqinv (show 0 ≤ 24*u*ℓ by positivity)
      have h3 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 24*u*q by positivity)
      rw [show 8*N*ℓ*ρ*q*(2*ρ) = 16*N*ℓ*ρ^2*q by ring] at h1
      rw [show 24*u*ℓ*(2/s^2) = 48*u*ℓ/s^2 by ring] at h2
      rw [show 24*u*q*(2/s) = 48*u*q/s by ring] at h3
      linarith only [h1,h2,h3]

/-- On the marked rectangle event the empirical counts on one side of the
nearby block satisfy the summed score envelope. The other orientation uses
the same bound with the anchor and partner coordinates exchanged. -/
theorem fixed_truth_near_rectangles_score_sum {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K s ρ ℓ q : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    {k : ℕ} (R : ℕ → TaggedRectangle 3) (upper : Bool)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ ρ)
    (htag : ∀ j ∈ range k, (R j).tag = 1)
    (hsizes : ∀ j ∈ range k, if upper
      then (R j).b-(R j).a ≤ s*2^j ∧ (R j).d-(R j).c ≤ ℓ
      else (R j).b-(R j).a ≤ ℓ ∧ (R j).d-(R j).c ≤ s*2^j)
    (hanchor : ∀ j ∈ range k, ∀ p ∈ (R j).region ∩ orderedTriangle 0 1,
      |(if upper then p.2 else p.1)-y| ≤ ρ)
    (hgap : ∀ j ∈ range k, ∀ p ∈ (R j).region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*(s*2^j)) :
    let u := 20*Real.log ((n : ℝ)+1)
    let N := 12*K*n
    let count j := ∑ i, (R j).event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))
    (∑ j ∈ range k, 4*(ℓ/(s*2^j)^2+q/(s*2^j))*count j) ≤
      8*N*ℓ^2*ρ*k+16*N*ℓ*ρ^2*q+48*u*ℓ/s^2+48*u*q/s := by
  dsimp only
  have hu : 0 ≤ 20*Real.log ((n : ℝ)+1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  apply fixed_truth_near_shell_score_sum hs hρ hℓ hq (by positivity) hu hwidth
  intro j hj
  let D : ℝ := s*2^j
  let P := (cellLaw μ).map taggedCell
  let mass := P.real (R j).event
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hm : mass ≤ 3*K*ℓ*D^2*(ρ+3*D) := by
    change P.real ({(R j).tag} ×ˢ (R j).region) ≤ _
    rw [htag j hj]
    exact fixed_truth_shell_mass hμ hK hρ hℓ hD hdensity (R j).measurable_region
      (R j).outer upper (hsizes j hj) (hanchor j hj) (hgap j hj)
  have hm' : mass ≤ 12*K*ℓ*ρ*D^2 := calc
    _ ≤ 3*K*ℓ*D^2*(ρ+3*D) := hm
    _ ≤ 3*K*ℓ*D^2*(4*ρ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : D ≤ ρ := hwidth j hj
      linarith
    _ = _ := by ring
  have hm0 : 0 ≤ (n : ℝ)*mass := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have h := fixed_truth_shell_count_le hm0 hu (hrect (R j))
  refine h.trans ?_
  have hmean := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) n)
  change 2*((n : ℝ)*mass)+6*(20*Real.log ((n : ℝ)+1)) ≤
    2*(12*K*n)*ℓ*ρ*D^2+6*(20*Real.log ((n : ℝ)+1))
  calc
    _ ≤ 2*((n : ℝ)*(12*K*ℓ*ρ*D^2))+6*(20*Real.log ((n : ℝ)+1)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmean (by norm_num)) _
    _ = _ := by ring

/-- The square-root and logarithmic pieces of the centered-score bound
can be summed together, for both the remote (`ρ=0`) and all-shell cases. -/
theorem fixed_truth_weighted_shell_deviation_sum {s M ρ A u : ℝ} {k : ℕ}
    (hs : 0 < s) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hA : 0 ≤ A) (hu : 0 ≤ u)
    (hwidth : ∀ j ∈ range k, s*2^j ≤ M) :
    (∑ j ∈ range k, (2*Real.sqrt (A*(s*2^j)^2*(ρ+s*2^j))+5*u)/(s*2^j)) ≤
      2*Real.sqrt A*(k*Real.sqrt ρ + 6*Real.sqrt M) + 10*u/s := by
  have hinv := (fixed_truth_dyadic_width_sums hs hM hwidth).2.1
  have hroot := fixed_truth_dyadic_sqrt_sum hs hM hwidth
  calc
    _ ≤ ∑ j ∈ range k, (2*Real.sqrt A*(Real.sqrt ρ+Real.sqrt (s*2^j)) +
        (5*u)*(1/(s*2^j))) := by
      apply sum_le_sum
      intro j _
      have hd : 0 < s*2^j := by positivity
      rw [show A*(s*2^j)^2*(ρ+s*2^j) = A*((s*2^j)^2*(ρ+s*2^j)) by ring,
        Real.sqrt_mul hA, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
      have hsub : Real.sqrt (ρ+s*2^j) ≤ Real.sqrt ρ+Real.sqrt (s*2^j) := by
        have hl := Real.sq_sqrt (add_nonneg hρ hd.le)
        have hr := Real.sq_sqrt hρ
        have hright := Real.sq_sqrt hd.le
        have hp : 0 ≤ Real.sqrt ρ*Real.sqrt (s*2^j) := by positivity
        have hsquare : Real.sqrt (ρ+s*2^j)^2 ≤ (Real.sqrt ρ+Real.sqrt (s*2^j))^2 := by
          nlinarith only [hl, hr, hright, hp]
        exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [pow_two] using hsquare)
      calc
        _ = 2*Real.sqrt A*Real.sqrt (ρ+s*2^j) + (5*u)*(1/(s*2^j)) := by
          generalize s*2^j = D at *
          field_simp [hd.ne']
          ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsub (by positivity)) _
    _ = 2*Real.sqrt A*(k*Real.sqrt ρ+∑ j ∈ range k, Real.sqrt (s*2^j)) +
        (5*u)*(∑ j ∈ range k, 1/(s*2^j)) := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add_left hroot (k*Real.sqrt ρ))
        (show 0 ≤ 2*Real.sqrt A by positivity)
      have h2 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 5*u by positivity)
      rw [show 5*u*(2/s) = 10*u/s by ring] at h2
      exact add_le_add h1 h2

/-- Summing the observed rectangle deviations with inverse-width weights
gives the budget before applying the variation bounds to the scores. -/
theorem fixed_truth_rectangle_deviation_sum {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K s M ρ ℓ : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ)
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
    (hgap : ∀ j ∈ range k, ∀ p ∈ (R j).region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*(s*2^j)) :
    let u := 20*Real.log ((n : ℝ)+1)
    let A := 9*K*ℓ*n*u
    let P := (cellLaw μ).map taggedCell
    let dev j := |(∑ i, (R j).event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) -
      n*P.real (R j).event|
    (∑ j ∈ range k, dev j/(s*2^j)) ≤
      2*Real.sqrt A*(k*Real.sqrt ρ+6*Real.sqrt M)+10*u/s := by
  dsimp only
  let u := 20*Real.log ((n : ℝ)+1)
  let A := 9*K*ℓ*n*u
  have hu : 0 ≤ u :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine le_trans ?_ (fixed_truth_weighted_shell_deviation_sum hs hM hρ hA hu hwidth)
  apply sum_le_sum
  intro j hj
  let D : ℝ := s*2^j
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  apply div_le_div_of_nonneg_right _ hD
  refine (fixed_truth_shell_rectangle_counts hμ hrect hK hρ hℓ hD hdensity
    (R j) (htag j hj) upper (hsizes j hj) (hanchor j hj) (hgap j hj)).trans ?_
  apply add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  change (n : ℝ)*(3*K*ℓ*D^2*(ρ+3*D))*u ≤ A*D^2*(ρ+D)
  calc
    _ = ((n : ℝ)*(3*K*ℓ*D^2)*u)*(ρ+3*D) := by ring
    _ ≤ ((n : ℝ)*(3*K*ℓ*D^2)*u)*(3*(ρ+D)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by dsimp only [A]; ring

#print axioms fixed_truth_dyadic_cover
#print axioms fixed_truth_gap_on_partner_shell
#print axioms fixed_truth_dyadic_width_sums
#print axioms fixed_truth_dyadic_sqrt_sum
#print axioms fixed_truth_shell_count_le
#print axioms fixed_truth_near_shell_score_sum
#print axioms fixed_truth_near_rectangles_score_sum
#print axioms fixed_truth_weighted_shell_deviation_sum
#print axioms fixed_truth_rectangle_deviation_sum

end GW.LEANFULLB
