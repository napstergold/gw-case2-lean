import GW.LEANFULLB.FixedTruthCurvatureSample
import GW.LEANFULLB.FixedTruthRecordCounts

/-! The simultaneous inverse-square curvature bound in ESM S15.5. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

open LEANMIX

noncomputable section

private def curvatureWidth (s : ℝ) (j : ℕ) : ℝ := 2^j*s

private theorem curvature_width_pos {s : ℝ} (hs : 0 < s) (j : ℕ) :
    0 < curvatureWidth s j := by unfold curvatureWidth; positivity

private theorem curvature_width_mono {s : ℝ} (hs : 0 ≤ s) :
    Monotone (curvatureWidth s) :=
  fun _ _ hj => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hs

private theorem curvature_width_succ (s : ℝ) (j : ℕ) :
    curvatureWidth s (j+1) = 2*curvatureWidth s j := by
  simp [curvatureWidth, pow_succ, mul_comm, mul_left_comm]

/-- Stop at the first dyadic width that covers the requested length. -/
private theorem curvature_cover {s : ℝ} (hs : 0 < s) (d : ℝ) :
    ∃ j, d ≤ curvatureWidth s j ∧ curvatureWidth s j ≤ max s (2*d) ∧
      ∀ k, d ≤ curvatureWidth s k → j ≤ k := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (d/s) (show (1 : ℝ) < 2 by norm_num)
  have he : ∃ j, d ≤ curvatureWidth s j :=
    ⟨m, ((div_lt_iff₀ hs).mp hm).le⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_, fun _ hk => Nat.find_min' he hk⟩
  generalize hx : Nat.find he = j
  cases j with
  | zero => simp [curvatureWidth, le_max_left]
  | succ j =>
    have hh : j < Nat.find he := by rw [hx]; exact Nat.lt_succ_self j
    have hj : curvatureWidth s j < d := lt_of_not_ge (Nat.find_min he hh)
    rw [curvature_width_succ]
    exact (mul_le_mul_of_nonneg_left hj.le (by norm_num)).trans (le_max_right ..)

private def curvatureCutoff (n : ℕ) (α : ℝ) : ℝ := (Real.sqrt ((n : ℝ)*α))⁻¹

private theorem curvature_cutoff_conditions {n : ℕ} {α : ℝ}
    (hsmall : 1 ≤ (n : ℝ)*α) (hlarge : α ≤ 1) (hlog : α*Real.log n ≤ 1) :
    let γ := curvatureCutoff n α
    0 < γ ∧ γ ≤ 1 ∧ (n : ℝ)*α*γ^2 = 1 ∧ α*Real.log (1/γ) ≤ 1 := by
  have hx : 0 < (n : ℝ)*α := zero_lt_one.trans_le hsmall
  have hroot := Real.sqrt_pos.2 hx
  have hα : 0 ≤ α := (pos_of_mul_pos_right hx (Nat.cast_nonneg _)).le
  have hnroot : 1 ≤ Real.sqrt ((n : ℝ)*α) := by
    simpa using Real.sqrt_le_sqrt hsmall
  have hn : (1 : ℝ) ≤ n := hsmall.trans (by
    simpa using mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) n))
  have hrootn : Real.sqrt ((n : ℝ)*α) ≤ n := by
    have hle : (n : ℝ)*α ≤ n := by
      simpa using mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) n)
    exact (Real.sqrt_le_left (Nat.cast_nonneg n)).2
      (hle.trans (by nlinarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) n)]))
  refine ⟨inv_pos.mpr hroot, (inv_le_one₀ hroot).2 hnroot, ?_, ?_⟩
  · rw [curvatureCutoff, inv_pow, Real.sq_sqrt hx.le, mul_inv_cancel₀ hx.ne']
  · rw [curvatureCutoff, one_div, inv_inv]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hroot hrootn) hα).trans hlog

private theorem curvature_width_sum (s : ℝ) (hs : 0 ≤ s) (N : ℕ) :
    ∑ j ∈ Finset.range N, curvatureWidth s j ≤ curvatureWidth s N := by
  induction N with
  | zero => simpa [curvatureWidth] using hs
  | succ N ih =>
    rw [Finset.sum_range_succ, curvature_width_succ]
    linarith only [ih]

private theorem curvature_cutoff_step (n : ℕ) (α : ℝ) :
    curvatureCutoff n (2*α) ≤ (3/4)*curvatureCutoff n α := by
  have hroot : (4/3 : ℝ) ≤ Real.sqrt 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h₀ := Real.sqrt_nonneg 2
    by_contra! h
    nlinarith only [hs, h₀, h, mul_nonneg h₀ (sub_nonneg.mpr h.le)]
  have hi : (Real.sqrt 2)⁻¹ ≤ (3/4 : ℝ) := by
    rw [inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith only [hroot]
  unfold curvatureCutoff
  rw [show (n : ℝ)*(2*α) = 2*((n : ℝ)*α) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
  exact mul_le_mul_of_nonneg_right hi (inv_nonneg.2 (Real.sqrt_nonneg _))

private theorem curvature_cutoff_sum (n : ℕ) (s : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, curvatureCutoff n (curvatureWidth s j) +
      4*curvatureCutoff n (curvatureWidth s N) ≤ 4*curvatureCutoff n s := by
  induction N with
  | zero => simp [curvatureWidth]
  | succ N ih =>
    rw [Finset.sum_range_succ, curvature_width_succ]
    linarith only [ih, curvature_cutoff_step n (curvatureWidth s N)]

/-- The inverse-square sum over original middle rows with either endpoint in
the block. A row contributes at most once. -/
def fixedTruthBlockCurvature {n : ℕ} (row : Rows Cell n) (S : Set ℝ) : ℝ := by
  classical
  exact ∑ i, match row i with
    | Sum.inr (Sum.inl (u,v)) =>
        if v-u ∈ Ioc (0 : ℝ) 1 ∧ (u ∈ S ∨ v ∈ S) then (v-u)⁻¹ ^ 2 else 0
    | _ => 0

private def curvatureHalfSum {n : ℕ} (row : Rows Cell n) (y α : ℝ) (right : Bool) : ℝ :=
  ∑ i, (fixedTruthCurvatureWeight y α right (Ioc 0 1)
    (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) (row i)).toReal

private theorem measurable_curvatureHalfSum {n : ℕ} (y α : ℝ) (right : Bool) :
    Measurable (fun row : Rows Cell n => curvatureHalfSum row y α right) :=
  Finset.measurable_sum _ fun i _ =>
    ((measurable_fixedTruthCurvatureWeight measurableSet_Ioc
      (measurable_id.inv.pow_const 2).ennreal_ofReal).ennreal_toReal).comp (measurable_pi_apply i)

private theorem block_curvature_le_halves {n : ℕ} (row : Rows Cell n)
    {S : Set ℝ} {y l r : ℝ}
    (hS : S ⊆ fixedTruthCurvatureHalf y l false ∪ fixedTruthCurvatureHalf y r true) :
    fixedTruthBlockCurvature row S ≤
      curvatureHalfSum row y l false + curvatureHalfSum row y r true := by
  classical
  unfold fixedTruthBlockCurvature curvatureHalfSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases row i with x | ⟨u,v⟩ | x
  · simp [fixedTruthCurvatureWeight]
  · by_cases h : v-u ∈ Ioc (0 : ℝ) 1 ∧ (u ∈ S ∨ v ∈ S)
    · have hhit : (u ∈ fixedTruthCurvatureHalf y l false ∨ v ∈ fixedTruthCurvatureHalf y l false) ∨
          (u ∈ fixedTruthCurvatureHalf y r true ∨ v ∈ fixedTruthCurvatureHalf y r true) := by
        rcases h.2 with hu | hv
        · rcases hS hu with hl | hr
          · exact Or.inl (Or.inl hl)
          · exact Or.inr (Or.inl hr)
        · rcases hS hv with hl | hr
          · exact Or.inl (Or.inr hl)
          · exact Or.inr (Or.inr hr)
      rcases hhit with hl | hr
      · have hp : (u,v) ∈ fixedTruthCurvaturePairs y l false (Ioc 0 1) := ⟨h.1, hl⟩
        simpa only [h, if_true, fixedTruthCurvatureWeight, Sum.elim_inr, Sum.elim_inl,
          indicator_of_mem hp, ENNReal.toReal_ofReal (sq_nonneg (v-u)⁻¹)] using
          le_add_of_nonneg_right (ENNReal.toReal_nonneg (a :=
            fixedTruthCurvatureWeight y r true (Ioc 0 1)
              (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) (Sum.inr (Sum.inl (u,v)))))
      · have hp : (u,v) ∈ fixedTruthCurvaturePairs y r true (Ioc 0 1) := ⟨h.1, hr⟩
        simpa only [h, if_true, fixedTruthCurvatureWeight, Sum.elim_inr, Sum.elim_inl,
          indicator_of_mem hp, ENNReal.toReal_ofReal (sq_nonneg (v-u)⁻¹)] using
          le_add_of_nonneg_left (ENNReal.toReal_nonneg (a :=
            fixedTruthCurvatureWeight y l false (Ioc 0 1)
              (fun d => ENNReal.ofReal (d⁻¹ ^ 2)) (Sum.inr (Sum.inl (u,v)))))
    · simp only [h, if_false]
      positivity
  · simp [fixedTruthCurvatureWeight]

/-- One event controls every anchored interval within radius `D`. The left
half has length at least `s`, which absorbs the minimum dyadic width
when the right half is short. -/
theorem fixed_truth_curvature_event {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {s D : ℝ}, 0 < s → s ≤ D →
      1 ≤ (n : ℝ)*s → 2*D ≤ 1 → (2*D)*Real.log n ≤ 1 →
      ∃ G : Set (Rows Cell n), MeasurableSet G ∧
        mixedSamples μ n Gᶜ ≤ ENNReal.ofReal (32*K*(D+(Real.sqrt ((n : ℝ)*s))⁻¹)) ∧
        ∀ row ∈ G, ∀ {a b : ℝ}, y-D ≤ a → a ≤ y-s → y < b → b ≤ y+D →
          fixedTruthBlockCurvature row (Ico a b) ≤ 3*(4*K+1)*((n : ℝ)*(b-a)) := by
  obtain ⟨K, hK, hhalf⟩ := fixed_truth_curvature_half_failure hμ hy hzero
  refine ⟨K, hK, fun n s D hs hsD hsmall hlarge hlog => ?_⟩
  obtain ⟨N, hN₁, hN₂, _⟩ := curvature_cover hs D
  have hN : curvatureWidth s N ≤ 2*D :=
    hN₂.trans (max_le (by linarith only [hsD, hs]) le_rfl)
  let α := curvatureWidth s
  let γ := fun j => curvatureCutoff n (α j)
  let Q := mixedSamples μ n
  let bad := fun (right : Bool) (j : Fin (N+1)) => {row : Rows Cell n |
    (4*K+1)*((n : ℝ)*α j) < curvatureHalfSum row y (α j) right}
  let side := fun right : Bool => ⋃ j : Fin (N+1), bad right j
  have hn : (1 : ℝ) ≤ n := hsmall.trans (by
    have hs₁ : s ≤ 1 := by linarith only [hsD, hs, hlarge]
    simpa using mul_le_mul_of_nonneg_left hs₁ (Nat.cast_nonneg (α := ℝ) n))
  have hf (right : Bool) (j : Fin (N+1)) :
      Q (bad right j) ≤ ENNReal.ofReal (4*K*(α j+γ j)) := by
    have hα₀ := curvature_width_pos hs j
    have hαs : s ≤ α j := by
      simpa [α, curvatureWidth] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := (j : ℕ))) hs.le
    have hαN : α j ≤ 2*D :=
      (curvature_width_mono hs.le (Nat.le_of_lt_succ j.isLt)).trans hN
    have hαmin := hsmall.trans (mul_le_mul_of_nonneg_left hαs (Nat.cast_nonneg n))
    have hαlog := (mul_le_mul_of_nonneg_right hαN (Real.log_nonneg hn)).trans hlog
    obtain ⟨hγ₀, hγ₁, hscale, hγlog⟩ :=
      curvature_cutoff_conditions hαmin (hαN.trans hlarge) hαlog
    exact hhalf right n hα₀ hγ₀ hγ₁ hscale hγlog
  have hsumα : (∑ j : Fin (N+1), α j) ≤ 4*D := by
    rw [Fin.sum_univ_eq_sum_range (fun j => α j) (N+1)]
    have hsum := curvature_width_sum s hs.le (N+1)
    rw [curvature_width_succ] at hsum
    linarith only [hsum, hN]
  have hsumγ : (∑ j : Fin (N+1), γ j) ≤ 4*curvatureCutoff n s := by
    rw [Fin.sum_univ_eq_sum_range (fun j => γ j) (N+1)]
    have hsum := curvature_cutoff_sum n s (N+1)
    have hγ₀ : 0 ≤ γ (N+1) := inv_nonneg.2 (Real.sqrt_nonneg _)
    change (∑ j ∈ Finset.range (N+1), γ j) + 4*γ (N+1) ≤ _ at hsum
    linarith only [hsum, hγ₀]
  have hside (right : Bool) : Q (side right) ≤
      ENNReal.ofReal (16*K*(D+curvatureCutoff n s)) := by
    calc
      _ ≤ ∑ j : Fin (N+1), Q (bad right j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : Fin (N+1), ENNReal.ofReal (4*K*(α j+γ j)) :=
        Finset.sum_le_sum fun j _ => hf right j
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
          have hαj : 0 ≤ α j := (curvature_width_pos hs j).le
          have hγj : 0 ≤ γ j := inv_nonneg.mpr (Real.sqrt_nonneg _)
          positivity), ← Finset.mul_sum, Finset.sum_add_distrib]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hsumα hsumγ)
          (show 0 ≤ 4*K by positivity)]
  let G := (side false ∪ side true)ᶜ
  refine ⟨G, ?_, ?_, ?_⟩
  · exact ((MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const
      (measurable_curvatureHalfSum ..)).union
      (MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const
        (measurable_curvatureHalfSum ..))).compl
  · change Q ((side false ∪ side true)ᶜ)ᶜ ≤ _
    rw [compl_compl]
    refine (measure_union_le _ _).trans ((add_le_add (hside false) (hside true)).trans_eq ?_)
    have hD : 0 ≤ D := hs.le.trans hsD
    have hγ₀ : 0 ≤ curvatureCutoff n s := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold curvatureCutoff
    ring
  · intro row hrow a b ha hleft hright hb
    obtain ⟨l, hl, hlu, hlmin⟩ := curvature_cover hs (y-a)
    obtain ⟨r, hr, hru, hrmin⟩ := curvature_cover hs (b-y)
    have hlN := hlmin N (by linarith only [ha, hN₁])
    have hrN := hrmin N (by linarith only [hb, hN₁])
    have hgood (right : Bool) (j : Fin (N+1)) :
        curvatureHalfSum row y (α j) right ≤ (4*K+1)*((n : ℝ)*α j) := by
      apply le_of_not_gt
      intro hf
      have hm : row ∈ side right := mem_iUnion.2 ⟨j, hf⟩
      exact hrow (by cases right; exacts [Or.inl hm, Or.inr hm])
    have hcover : Ico a b ⊆
        fixedTruthCurvatureHalf y (α l) false ∪ fixedTruthCurvatureHalf y (α r) true := by
      intro x hx
      rcases le_or_gt x y with hxy | hxy
      · exact Or.inl ⟨by linarith only [hx.1, hl], hxy⟩
      · exact Or.inr ⟨hxy.le, by linarith only [hx.2, hr]⟩
    have hl' : α l ≤ 2*(y-a) := hlu.trans (max_le (by linarith only [hleft, hs]) le_rfl)
    have hr' : α r ≤ y-a+2*(b-y) :=
      hru.trans (max_le (by linarith only [hleft, hright]) (by linarith only [hleft, hs]))
    calc
      _ ≤ _ := block_curvature_le_halves row hcover
      _ ≤ (4*K+1)*((n : ℝ)*α l)+(4*K+1)*((n : ℝ)*α r) :=
        add_le_add (hgood false ⟨l, Nat.lt_succ_of_le hlN⟩) (hgood true ⟨r, Nat.lt_succ_of_le hrN⟩)
      _ ≤ _ := by
        have hwidth : α l+α r ≤ 3*(b-a) := by linarith only [hl', hr', hright]
        simpa only [mul_add, mul_assoc, mul_comm (3 : ℝ)] using
          mul_le_mul_of_nonneg_left hwidth (show 0 ≤ (4*K+1)*(n : ℝ) by positivity)

private theorem curvature_log_limit (B e : ℝ) :
    Tendsto (fun n : ℕ => B*(Real.log n^e/(n : ℝ)^(1/3 : ℝ))) atTop (𝓝 0) := by
  have hsmall := isLittleO_log_rpow_rpow_atTop (s := (1/3 : ℝ)) e (by norm_num)
  have h := (hsmall.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  simpa only [Function.comp_apply, mul_zero] using h

private theorem curvature_minimum_width_mul {n : ℕ} (hn : 0 < (n : ℝ)) :
    (n : ℝ)*precedingCellWidth n = (n : ℝ)^(1/3 : ℝ)*Real.log n^2 := by
  unfold precedingCellWidth
  calc
    _ = ((n : ℝ)^(1 : ℝ)*(n : ℝ)^(-(2/3) : ℝ))*Real.log n^2 := by
      rw [Real.rpow_one, mul_assoc]
    _ = _ := by rw [← Real.rpow_add hn]; norm_num

private theorem curvature_rate_scales (B : ℝ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, let s := precedingCellWidth n
      let D := 3*B*slowerRate n
      0 < s ∧ s ≤ D ∧ 1 ≤ (n : ℝ)*s ∧ 2*D ≤ 1 ∧ (2*D)*Real.log n ≤ 1 := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  filter_upwards [hN.eventually_gt_atTop 1, hL.eventually_ge_atTop 1,
    (curvature_log_limit 1 (5/3)).eventually_le_const (show 0 < 3*B by positivity),
    (curvature_log_limit (6*B) (4/3)).eventually_le_const zero_lt_one] with n hn hlog hsD hDL
  change (1 : ℝ) < n at hn
  change (1 : ℝ) ≤ Real.log n at hlog
  have hn₀ := zero_lt_one.trans hn
  have hL₀ := zero_lt_one.trans_le hlog
  have hs : 0 < precedingCellWidth n := by
    unfold precedingCellWidth
    exact mul_pos (Real.rpow_pos_of_pos hn₀ _) (sq_pos_of_pos hL₀)
  have hsc :
      precedingCellWidth n = slowerRate n*(Real.log n^(5/3 : ℝ)/(n : ℝ)^(1/3 : ℝ)) := by
    unfold precedingCellWidth slowerRate cubeRate
    simp only [div_eq_mul_inv]
    rw [← Real.rpow_neg hn₀.le]
    calc
      _ = ((n : ℝ)^(-(1/3) : ℝ)*(n : ℝ)^(-(1/3) : ℝ)) *
          (Real.log n^(1/3 : ℝ)*Real.log n^(5/3 : ℝ)) := by
        rw [← Real.rpow_add hn₀, ← Real.rpow_add hL₀]
        norm_num [Real.rpow_two]
      _ = _ := by ring_nf
  have hDlog : (2*(3*B*slowerRate n))*Real.log n =
      6*B*(Real.log n^(4/3 : ℝ)/(n : ℝ)^(1/3 : ℝ)) := by
    unfold slowerRate cubeRate
    rw [Real.rpow_neg hn₀.le, div_eq_mul_inv]
    calc
      _ = 6*B*((Real.log n^(1/3 : ℝ)*Real.log n^(1 : ℝ))*((n : ℝ)^(1/3 : ℝ))⁻¹) := by
        simp only [Real.rpow_one]
        ring_nf
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num [div_eq_mul_inv]
  have hD₀ : 0 ≤ 2*(3*B*slowerRate n) := by
    unfold slowerRate cubeRate
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hn₀.le _) (Real.rpow_nonneg hL₀.le _)))
  have hDL' : (2*(3*B*slowerRate n))*Real.log n ≤ 1 := hDlog.trans_le hDL
  refine ⟨hs, ?_, ?_, ?_, hDL'⟩
  · rw [hsc, mul_comm (3*B)]
    apply mul_le_mul_of_nonneg_left _ (by unfold slowerRate cubeRate; positivity)
    simpa only [one_mul] using hsD
  · rw [curvature_minimum_width_mul hn₀]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hn.le (by norm_num)) (one_le_pow₀ hlog)
  · have hle : 2*(3*B*slowerRate n) ≤ 2*(3*B*slowerRate n)*Real.log n := by
      simpa using mul_le_mul_of_nonneg_left hlog hD₀
    exact hle.trans hDL'

private theorem curvature_minimum_cutoff_tendsto :
    Tendsto (fun n : ℕ => curvatureCutoff n (precedingCellWidth n)) atTop (𝓝 0) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hN
  have hgrow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp hN
  have hprod : Tendsto (fun n : ℕ => (n : ℝ)*precedingCellWidth n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [hN.eventually_gt_atTop 1, hL.eventually_ge_atTop 1] with n hn hlog
    change (1 : ℝ) < n at hn
    change (1 : ℝ) ≤ Real.log n at hlog
    have hn₀ := zero_lt_one.trans hn
    change (n : ℝ)^(1/3 : ℝ) ≤ _
    rw [curvature_minimum_width_mul hn₀]
    exact le_mul_of_one_le_right (Real.rpow_nonneg hn₀.le _) (one_le_pow₀ hlog)
  have hroot : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ)*precedingCellWidth n)) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp hprod
  exact tendsto_inv_atTop_zero.comp hroot

/-- At the paper's scales a single measurable event controls the middle
curvature on every anchored interval, with failure probability tending to
zero. The curvature constant is independent of the fitting-ball radius. -/
theorem eventual_fixed_truth_curvature_event {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Icc 0 1) (hzero : J (y,y) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B ε : ℝ}, 0 < B → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ G : Set (Rows Cell n), MeasurableSet G ∧ mixedSamples μ n Gᶜ ≤ ENNReal.ofReal ε ∧
        ∀ row ∈ G, ∀ {a b : ℝ}, y-3*(B*slowerRate n) ≤ a → a ≤ y-precedingCellWidth n →
          y < b → b ≤ y+3*(B*slowerRate n) →
          fixedTruthBlockCurvature row (Ico a b) ≤ C*((n : ℝ)*(b-a)) := by
  obtain ⟨K, hK, hwindow⟩ := fixed_truth_curvature_event hμ hy hzero
  refine ⟨3*(4*K+1), by positivity, fun {B ε} hB hε => ?_⟩
  have hD : Tendsto (fun n : ℕ => 3*B*slowerRate n) atTop (𝓝 0) := by
    convert curvature_log_limit (3*B) (1/3) using 1
    funext n
    simp only [slowerRate, cubeRate, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
    exact congrArg (fun z : ℝ => 3*B*z) (mul_comm _ _)
  have herror := (hD.add curvature_minimum_cutoff_tendsto).const_mul (32*K)
  simp only [add_zero, mul_zero] at herror
  filter_upwards [curvature_rate_scales B hB, herror.eventually_le_const hε] with n hn herr
  obtain ⟨hs, hsD, hsmall, hlarge, hlog⟩ := hn
  obtain ⟨G, hG, hfail, hcurvature⟩ := hwindow n hs hsD hsmall hlarge hlog
  refine ⟨G, hG, hfail.trans (ENNReal.ofReal_le_ofReal herr), ?_⟩
  intro row hr a b ha hl hyb hb
  rw [mul_assoc] at hcurvature
  exact hcurvature row hr ha hl hyb hb

end
end GW.LEANFULLB
