import GW.LEANFULLA.RectangleExpectation

/-! A single integrable bound for real subrectangles with either edge convention. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open Classical
open private integrable_bounded from GW.LEANJ3.Mesh

/-- A countable collection of lower cuts, including the two constant cuts. -/
private def rationalLower : (ℚ ⊕ Bool) → Set ℝ :=
  Sum.elim (fun q => Iic (q : ℝ)) (fun b => if b then univ else ∅)

private theorem rationalLower_lower (q : ℚ ⊕ Bool) : IsLowerSet (rationalLower q) := by
  cases q with
  | inl q => exact isLowerSet_Iic (a := (q : ℝ))
  | inr b => cases b <;> simp [rationalLower, isLowerSet_empty, isLowerSet_univ]

private theorem rationalLower_measurable (q : ℚ ⊕ Bool) :
    MeasurableSet (rationalLower q) := by
  cases q with
  | inl q => exact measurableSet_Iic
  | inr b => cases b <;> simp [rationalLower]

/-- Rational cuts are eventually exact at each value, including at the
boundary. The approximation takes the side indicated by membership. -/
private theorem lower_cut_approx {A : Set ℝ} (hA : IsLowerSet A) :
    ∃ q : ℕ → ℚ ⊕ Bool, ∀ x, ∀ᶠ m in atTop, (x ∈ rationalLower (q m)) = (x ∈ A) := by
  by_cases hempty : A = ∅
  · exact ⟨fun _ => Sum.inr false, fun _ => Eventually.of_forall fun _ => by simp [rationalLower, hempty]⟩
  by_cases huniv : A = univ
  · exact ⟨fun _ => Sum.inr true, fun _ => Eventually.of_forall fun _ => by simp [rationalLower, huniv]⟩
  have hnonempty : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr huniv
  have hbd : BddAbove A := ⟨z, fun x hx => le_of_not_gt fun h => hz (hA h.le hx)⟩
  let t := sSup A
  have hL : Iio t ⊆ A := by
    intro x hx
    by_contra h
    exact (not_lt_of_ge (csSup_le hnonempty fun a ha =>
      le_of_not_gt fun hlt => h (hA hlt.le ha))) hx
  have hU : A ⊆ Iic t := fun _ h => le_csSup hbd h
  by_cases ht : t ∈ A
  · have heq : A = Iic t := Set.Subset.antisymm hU (hA.Iic_subset ht)
    have he (m : ℕ) : ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) :=
      exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
    choose q hq using he
    have hqLim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    refine ⟨fun m => Sum.inl (q m), fun x => ?_⟩
    change ∀ᶠ m in atTop, (x ≤ (q m : ℝ)) = (x ∈ A)
    rw [heq]
    change ∀ᶠ m in atTop, (x ≤ (q m : ℝ)) = (x ≤ t)
    by_cases hx : x ≤ t
    · exact Eventually.of_forall fun m => by simp [hx, hx.trans (hq m).1.le]
    · filter_upwards [hqLim.eventually_lt_const (lt_of_not_ge hx)] with m hm
      simp [hx, not_le_of_gt hm]
  · have heq : A = Iio t := by
      refine Set.Subset.antisymm ?_ hL
      intro x hx
      change x < t
      refine lt_of_le_of_ne (hU hx) ?_
      intro h
      exact ht (h ▸ hx)
    have he (m : ℕ) : ∃ q : ℚ, t - 1 / ((m : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < t :=
      exists_rat_btwn (sub_lt_self _ (by positivity))
    choose q hq using he
    have hqLim : Tendsto (fun m => (q m : ℝ)) atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun m => (hq m).1.le) (fun m => (hq m).2.le)
    refine ⟨fun m => Sum.inl (q m), fun x => ?_⟩
    change ∀ᶠ m in atTop, (x ≤ (q m : ℝ)) = (x ∈ A)
    rw [heq]
    change ∀ᶠ m in atTop, (x ≤ (q m : ℝ)) = (x < t)
    by_cases hx : x < t
    · filter_upwards [hqLim.eventually_const_lt hx] with m hm
      simp [hx, hm.le]
    · exact Eventually.of_forall fun m => by
        simp [hx, not_le_of_gt ((hq m).2.trans_le (le_of_not_gt hx))]

private def orthantCount {n : ℕ} (P₀ : Set Cell) (X Y : Cell → ℝ)
    (A B : Set ℝ) (s : CellSample n) : ℝ :=
  ∑ j, if s j ∈ P₀ ∧ X (s j) ∈ A ∧ Y (s j) ∈ B then 1 else 0

private theorem abs_orthantCount_le {n : ℕ} (P₀ : Set Cell) (X Y : Cell → ℝ)
    (A B : Set ℝ) (s : CellSample n) : |orthantCount P₀ X Y A B s| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => by split <;> norm_num
    _ = _ := by simp

private theorem measurable_orthantCount {n : ℕ} {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (orthantCount (n := n) P₀ X Y A B) := by
  apply Finset.measurable_sum
  intro j _
  refine measurable_const.ite ?_ measurable_const
  exact ((measurable_pi_apply j) hP₀).inter
    (((hX.comp (measurable_pi_apply j)) hA).inter ((hY.comp (measurable_pi_apply j)) hB))

set_option maxHeartbeats 700000 in
/-- One measurable bound for every real lower orthant inside a parent,
with either edge convention, at the expected square-root count scale. -/
theorem mixed_orthant_expectation (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s A B, IsLowerSet A → IsLowerSet B →
        |orthantCount P₀ X Y A B s -
          ∫ t, orthantCount P₀ X Y A B t ∂cellSampleLaw μ n| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 8 * Real.sqrt (n * (cellLaw μ).real P₀) := by
  let P := cellSampleLaw μ n
  let F (A B : Set ℝ) := orthantCount (n := n) P₀ X Y A B
  let Q := (ℚ ⊕ Bool) × (ℚ ⊕ Bool)
  let V (s : CellSample n) := ⨆ q : Q, |F (rationalLower q.1) (rationalLower q.2) s -
    ∫ t, F (rationalLower q.1) (rationalLower q.2) t ∂P|
  have hF q : Measurable (F (rationalLower (q : Q).1) (rationalLower q.2)) :=
    measurable_orthantCount hP₀ hX hY (rationalLower_measurable _) (rationalLower_measurable _)
  have hBF A B s : |F A B s| ≤ n := abs_orthantCount_le _ _ _ _ _ _
  have hAbs (q : Q) s : |F (rationalLower q.1) (rationalLower q.2) s -
      ∫ t, F (rationalLower q.1) (rationalLower q.2) t ∂P| ≤ 2 * n := by
    have hm : |∫ t, F (rationalLower q.1) (rationalLower q.2) t ∂P| ≤ n :=
      by simpa only [Real.norm_eq_abs, measureReal_univ_eq_one, mul_one] using (norm_integral_le_of_norm_le_const
        (μ := P) (f := F (rationalLower q.1) (rationalLower q.2))
        (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hBF _ _ t))
    have hh := abs_sub_le (F (rationalLower q.1) (rationalLower q.2) s) (0 : ℝ)
      (∫ t, F (rationalLower q.1) (rationalLower q.2) t ∂P)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    exact hh.trans (by linarith [hBF (rationalLower q.1) (rationalLower q.2) s])
  have hV : Measurable V := Measurable.iSup fun q => ((hF q).sub measurable_const).abs
  have hBdd s : BddAbove (range (fun q : Q => |F (rationalLower q.1) (rationalLower q.2) s -
      ∫ t, F (rationalLower q.1) (rationalLower q.2) t ∂P|)) :=
    ⟨(2 : ℝ) * n, by rintro _ ⟨q, rfl⟩; exact hAbs q s⟩
  have hVI : Integrable V P := integrable_bounded P hV fun s => by
    have h := le_ciSup (hBdd s) ((Sum.inr false, Sum.inr false) : Q)
    rw [abs_of_nonneg ((abs_nonneg _).trans h)]
    exact ciSup_le fun q => hAbs q s
  refine ⟨V, hV, hVI, ?_, ?_⟩
  · intro s A B hA hB
    obtain ⟨qa, hqa⟩ := lower_cut_approx hA
    obtain ⟨qb, hqb⟩ := lower_cut_approx hB
    let L (m : ℕ) := F (rationalLower (qa m)) (rationalLower (qb m))
    have he (t : CellSample n) : ∀ᶠ m in atTop, L m t = F A B t := by
      filter_upwards [eventually_all.mpr fun j : Fin n => hqa (X (t j)),
        eventually_all.mpr fun j : Fin n => hqb (Y (t j))] with m ha hb
      apply Finset.sum_congr rfl
      intro j _
      rw [ha j, hb j]
    have ht (t : CellSample n) : Tendsto (fun m => L m t) atTop (𝓝 (F A B t)) :=
      tendsto_const_nhds.congr' ((he t).mono fun _ => Eq.symm)
    have hMean : Tendsto (fun m => ∫ t, L m t ∂P) atTop (𝓝 (∫ t, F A B t ∂P)) :=
      tendsto_integral_of_dominated_convergence (μ := P) (fun _ => n)
        (fun m => (hF (qa m, qb m)).aestronglyMeasurable) (integrable_const _)
        (fun m => Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hBF _ _ u)
        (Eventually.of_forall ht)
    exact le_of_tendsto (((ht s).sub hMean).abs) (Eventually.of_forall fun m =>
      le_ciSup (hBdd s) (qa m, qb m))
  · exact mixed_orthant_trace_expectation μ n hP₀ hX hY
      (fun q : Q => rationalLower q.1) (fun q : Q => rationalLower q.2)
      (fun _ => rationalLower_lower _) (fun _ => rationalLower_lower _)
      (fun _ => rationalLower_measurable _) (fun _ => rationalLower_measurable _)

#print axioms mixed_orthant_expectation

private theorem measurable_lower_cut {A : Set ℝ} (hA : IsLowerSet A) : MeasurableSet A := by
  obtain ⟨q, hq⟩ := lower_cut_approx hA
  have heq : A = ⋃ j : ℕ, ⋂ k : ℕ, rationalLower (q (k + j)) := by
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := eventually_atTop.mp (hq x)
      exact ⟨j, fun k => (hj (k + j) (Nat.le_add_left _ _)).mpr hx⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hq x)
      exact (hk (k + j) (Nat.le_add_right _ _)).mp (hj k)
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => rationalLower_measurable _

set_option maxHeartbeats 700000 in
/-- The parent may already include a mark and two coordinate restrictions.
Each additional interval is a difference of lower sets. Consequently the
same measurable majorant works for all subrectangles of the parent. -/
theorem mixed_subrectangle_expectation (μ : Design) [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s A₀ A₁ B₀ B₁, IsLowerSet A₀ → IsLowerSet A₁ → IsLowerSet B₀ → IsLowerSet B₁ →
        A₀ ⊆ A₁ → B₀ ⊆ B₁ →
        let R := P₀ ∩ (X ⁻¹' (A₁ \ A₀) ∩ Y ⁻¹' (B₁ \ B₀))
        |(∑ j, R.indicator (fun _ => (1 : ℝ)) (s j)) - n * (cellLaw μ).real R| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 32 * Real.sqrt (n * (cellLaw μ).real P₀) := by
  obtain ⟨U, hU, hUI, hdom, hbudget⟩ := mixed_orthant_expectation μ n hP₀ hX hY
  refine ⟨fun s => 4 * U s, measurable_const.mul hU, hUI.const_mul 4, ?_, ?_⟩
  · intro s A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hAs hBs
    let P := cellSampleLaw μ n
    let Q := cellLaw μ
    let R := P₀ ∩ (X ⁻¹' (A₁ \ A₀) ∩ Y ⁻¹' (B₁ \ B₀))
    let C (s : CellSample n) := ∑ j, R.indicator (fun _ => (1 : ℝ)) (s j)
    let F (A B : Set ℝ) := orthantCount (n := n) P₀ X Y A B
    have hR : MeasurableSet R := hP₀.inter
      ((hX ((measurable_lower_cut hA₁).diff (measurable_lower_cut hA₀))).inter
       (hY ((measurable_lower_cut hB₁).diff (measurable_lower_cut hB₀))))
    have hmean : (∫ t, C t ∂P) = n * Q.real R := by
      have hj (j : Fin n) : (∫ t : CellSample n, R.indicator (fun _ => (1 : ℝ)) (t j) ∂P) =
          Q.real R := by
        have hm : P.map (fun t : CellSample n => t j) = Q := (cell_sample_iid μ n).2 j
        calc
          _ = ∫ c, R.indicator (fun _ => (1 : ℝ)) c ∂P.map (fun t : CellSample n => t j) :=
            (integral_map (μ := P) (φ := fun t : CellSample n => t j)
              (measurable_pi_apply j).aemeasurable
              (f := R.indicator (fun _ => (1 : ℝ)))
              (measurable_const.indicator hR).aestronglyMeasurable).symm
          _ = _ := by rw [hm, integral_indicator hR]; simp
      dsimp only [C]
      rw [integral_finset_sum (f := fun j (t : CellSample n) => R.indicator (fun _ => (1 : ℝ)) (t j)) _]
      · simp [hj]
      · intro j _
        exact integrable_bounded P ((measurable_const.indicator hR).comp (measurable_pi_apply j)) (c := 1)
          fun t => by by_cases hm : t j ∈ R <;> simp [hm]
    have hdecomp (t : CellSample n) :
        C t = F A₁ B₁ t - F A₀ B₁ t - (F A₁ B₀ t - F A₀ B₀ t) := by
      simp only [C, F, orthantCount, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hp : t j ∈ P₀
      · by_cases ha : X (t j) ∈ A₀ <;> by_cases hb : Y (t j) ∈ B₀
        · simp [R, hp, ha, hb, hAs ha, hBs hb]
        · by_cases hB : Y (t j) ∈ B₁ <;> simp [R, hp, ha, hb, hAs ha, hB]
        · by_cases hA : X (t j) ∈ A₁ <;> simp [R, hp, ha, hb, hA, hBs hb]
        · by_cases hA : X (t j) ∈ A₁ <;> by_cases hB : Y (t j) ∈ B₁ <;>
            simp [R, hp, ha, hb, hA, hB]
      · simp [R, hp]
    have hInt (A B : Set ℝ) (hA : IsLowerSet A) (hB : IsLowerSet B) : Integrable (F A B) P :=
      integrable_bounded P (measurable_orthantCount hP₀ hX hY (measurable_lower_cut hA)
        (measurable_lower_cut hB)) (abs_orthantCount_le _ _ _ _ _)
    let D A B := F A B s - ∫ t, F A B t ∂P
    have heq : C s - n * Q.real R = D A₁ B₁ - D A₀ B₁ - (D A₁ B₀ - D A₀ B₀) := by
      rw [← hmean]
      simp_rw [hdecomp]
      have hI₁ : Integrable (fun t => F A₁ B₁ t - F A₀ B₁ t) P :=
        (hInt _ _ hA₁ hB₁).sub (hInt _ _ hA₀ hB₁)
      have hI₂ : Integrable (fun t => F A₁ B₀ t - F A₀ B₀ t) P :=
        (hInt _ _ hA₁ hB₀).sub (hInt _ _ hA₀ hB₀)
      rw [integral_sub hI₁ hI₂, integral_sub (hInt _ _ hA₁ hB₁) (hInt _ _ hA₀ hB₁),
        integral_sub (hInt _ _ hA₁ hB₀) (hInt _ _ hA₀ hB₀)]
      dsimp only [D]
      ring
    have habs (a b : ℝ) : |a-b| ≤ |a|+|b| := by simpa using abs_sub_le a 0 b
    change |C s - n * Q.real R| ≤ 4 * U s
    rw [heq]
    exact (habs _ _).trans ((add_le_add (habs _ _) (habs _ _)).trans
      (by linarith [hdom s A₁ B₁ hA₁ hB₁, hdom s A₀ B₁ hA₀ hB₁,
        hdom s A₁ B₀ hA₁ hB₀, hdom s A₀ B₀ hA₀ hB₀]))
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hbudget (by norm_num)).trans_eq (by ring)

#print axioms mixed_subrectangle_expectation

/-- Any order-connected interval is the difference of its lower closure
and the portion of that closure lying strictly below the interval. -/
private theorem lower_cuts_of_interval {A : Set ℝ} (hA : A.OrdConnected) :
    ∃ L U : Set ℝ, IsLowerSet L ∧ IsLowerSet U ∧ L ⊆ U ∧ U \ L = A := by
  let U := {x | ∃ y ∈ A, x ≤ y}
  let L := U ∩ {x | ∀ y ∈ A, x < y}
  have hU : IsLowerSet U := by
    rintro x y hxy ⟨z, hz, hyz⟩
    exact ⟨z, hz, hxy.trans hyz⟩
  have hL : IsLowerSet L := by
    intro x y hxy hy
    exact ⟨hU hxy hy.1, fun z hz => hxy.trans_lt (hy.2 z hz)⟩
  refine ⟨L, U, hL, hU, inter_subset_left, ?_⟩
  ext x
  constructor
  · rintro ⟨hxu, hxl⟩
    obtain ⟨z, hz, hxz⟩ := hxu
    have hbelow : ¬∀ y ∈ A, x < y := fun h => hxl ⟨⟨z,hz,hxz⟩, h⟩
    push_neg at hbelow
    obtain ⟨y, hy, hyx⟩ := hbelow
    exact hA.out hy hz ⟨hyx, hxz⟩
  · intro hx
    exact ⟨⟨x, hx, le_rfl⟩, fun h => (lt_irrefl x) (h.2 x hx)⟩

/-- Expected subrectangle bound (S.4) on a mixed occupied-cell parent,
with interval edges represented by order-connected sets. -/
theorem mixed_interval_rectangle_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)]
    (n : ℕ) {P₀ : Set Cell} (hP₀ : MeasurableSet P₀)
    {X Y : Cell → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s A B, OrdConnected A → OrdConnected B →
        let R := P₀ ∩ (X ⁻¹' A ∩ Y ⁻¹' B)
        |(∑ j, R.indicator (fun _ => (1 : ℝ)) (s j)) - n * (cellLaw μ).real R| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 32 * Real.sqrt (n * (cellLaw μ).real P₀) := by
  obtain ⟨V,hV,hVI,hdom,hbudget⟩ := mixed_subrectangle_expectation μ n hP₀ hX hY
  refine ⟨V,hV,hVI,?_,hbudget⟩
  intro s A B hA hB
  obtain ⟨A₀,A₁,hA₀,hA₁,hAs,rfl⟩ := lower_cuts_of_interval hA
  obtain ⟨B₀,B₁,hB₀,hB₁,hBs,rfl⟩ := lower_cuts_of_interval hB
  exact hdom s A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ hAs hBs

#print axioms mixed_interval_rectangle_expectation

end GW.LEANFULLA
