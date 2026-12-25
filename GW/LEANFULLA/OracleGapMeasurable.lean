import GW.LEANFULLA.FixedOracleTrace

/-! Measurability of the fixed-window oracle minimum on each comparison interval. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANI1
open private scale_pos from GW.LEANJ2.SecondMoment

private theorem oracle_image_eq_grid {n : ℕ} (u weight : Fin n → ℝ)
    {R a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℝ) (hg : ∀ q, g q = ∑ i, if -R < u i ∧ u i ≤ q then weight i else 0) :
    g '' Icc a b = Set.range (fun i : Option (Fin n) =>
      g (i.elim a fun j => max a (min b (u j)))) := by
  classical
  let cut (i : Option (Fin n)) := i.elim a fun j => max a (min b (u j))
  have hcut i : cut i ∈ Icc a b := by
    cases i with
    | none => exact ⟨le_rfl, hab⟩
    | some i => exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine Subset.antisymm ?_ (fun _ ⟨i, hi⟩ => ⟨cut i, hcut i, hi⟩)
  rintro _ ⟨q, hq, rfl⟩
  let G := (Finset.univ.image cut).filter (fun p => p ≤ q)
  have ha : a ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem cut (Finset.mem_univ none), hq.1⟩
  have hG : G.Nonempty := ⟨a, ha⟩
  let p := G.max' hG
  have hp := Finset.mem_filter.mp (G.max'_mem hG)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp.1
  refine ⟨i, ?_⟩
  change g (cut i) = g q
  rw [hi, hg, hg]
  apply Finset.sum_congr rfl
  intro j _
  have hpu : u j ≤ p ↔ u j ≤ q := by
    refine ⟨fun h => h.trans hp.2, fun hj => ?_⟩
    have hc : cut (some j) ≤ q := max_le hq.1 (min_le_of_right_le hj)
    have hm : cut (some j) ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem cut (Finset.mem_univ _), hc⟩
    have hu : u j ≤ cut (some j) := by
      change u j ≤ max a (min b (u j))
      rw [min_eq_right (hj.trans hq.2)]
      exact le_max_right _ _
    exact hu.trans (G.le_max' _ hm)
  change (if -R < u j ∧ u j ≤ p then weight j else 0) =
    (if -R < u j ∧ u j ≤ q then weight j else 0)
  simp only [hpu]

private theorem measurable_prefix_grid_min {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (u weight : Fin n → Ω → ℝ) (hu : ∀ i, Measurable (u i)) (hw : ∀ i, Measurable (weight i))
    {R a b : ℝ} (hab : a ≤ b) :
    Measurable (fun w => sInf ((fun q =>
      ∑ i, if -R < u i w ∧ u i w ≤ q then weight i w else 0) '' Icc a b)) := by
  classical
  let cut (i : Option (Fin n)) (w : Ω) := i.elim a fun j => max a (min b (u j w))
  let val (i : Option (Fin n)) (w : Ω) :=
    ∑ j, if -R < u j w ∧ u j w ≤ cut i w then weight j w else 0
  have hcut (i : Option (Fin n)) : Measurable (cut i) := by
    cases i with
    | none => exact measurable_const
    | some i => exact measurable_const.max (measurable_const.min (hu i))
  have hval i : Measurable (val i) := Finset.measurable_sum _ fun j _ =>
    (hw j).ite ((measurableSet_lt measurable_const (hu j)).inter
      (measurableSet_le (hu j) (hcut i))) measurable_const
  apply measurable_of_Iio
  intro x
  have heq : (fun w => sInf ((fun q =>
      ∑ i, if -R < u i w ∧ u i w ≤ q then weight i w else 0) '' Icc a b)) ⁻¹' Iio x =
      ⋃ i, {w | val i w < x} := by
    ext w
    rw [mem_preimage, mem_Iio, mem_iUnion]
    rw [oracle_image_eq_grid (u · w) (weight · w) hab _ (fun _ => rfl)]
    change sInf (range (fun i => val i w)) < x ↔ _
    rw [csInf_lt_iff (finite_range _).bddBelow (range_nonempty _)]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨val i w, ⟨i, rfl⟩, hi⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt (hval i) measurable_const)

private theorem measurable_mixed_oracle_min {n : ℕ} {y α z R a b : ℝ}
    (hr : 0 < LEANI1.scale n) (hb : y + LEANI1.scale n * R < y + cutoff α n)
    (hab : a ≤ b) (hbr : b ≤ R) :
    Measurable (fun w => sInf (mixedOracleWindow y α z R n w '' Icc a b)) := by
  classical
  let r := LEANI1.scale n
  let B := cutoff α n
  let P := Ioc (y + r * (-R)) (y + r * R)
  let c := mixedRetainedCoordinate y B P
  let u (i : Fin n) (w : CellSample n) := (c (w i) - y) / r
  let v (i : Fin n) (w : CellSample n) :=
    r * mixedMovingOracle y B P (fun _ => y + r * z) (w i)
  have hP : P ⊆ Iio (y + B) := fun _ h => h.2.trans_lt hb
  have hm := measurable_prefix_grid_min (R := R) u v
    (fun i => (((measurable_mixedRetainedCoordinate measurableSet_Ioc y B).comp
      (measurable_pi_apply i)).sub measurable_const).div_const r)
    (fun i => measurable_const.mul ((measurable_mixedMovingOracle measurableSet_Ioc
      measurable_const y B).comp (measurable_pi_apply i))) hab
  convert hm using 1
  funext w
  congr 1
  apply image_congr
  intro q hq
  unfold mixedOracleWindow mixedOracleIncrement
  apply Finset.sum_congr rfl
  intro i _
  have hsub : Ioc (y + r * (-R)) (y + r * q) ⊆ P := fun _ h =>
    ⟨h.1, h.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hq.2.trans hbr) hr.le) _)⟩
  change r * mixedMovingOracle y B (Ioc (y + r * (-R)) (y + r * q))
    (fun _ => y + r * z) (w i) = _
  rw [mixed_retained_subinterval_restrict hP hsub]
  have hmem : c (w i) ∈ Ioc (y + r * (-R)) (y + r * q) ↔
      -R < u i w ∧ u i w ≤ q := by
    change _ ∧ _ ↔ _ ∧ _
    dsimp [u]
    rw [lt_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases h : c (w i) ∈ Ioc (y + r * (-R)) (y + r * q)
  · rw [indicator_of_mem h, if_pos (hmem.mp h)]
  · rw [indicator_of_not_mem h, if_neg (mt hmem.mpr h), mul_zero]

/-- In the cutoff geometry used for the oracle, every gap on a fixed
subinterval of the window is a measurable finite-sample event. -/
theorem measurableSet_mixed_oracle_gap {n : ℕ} {y α z R ξ a b : ℝ}
    (hr : 0 < LEANI1.scale n) (hb : y + LEANI1.scale n * R < y + cutoff α n)
    (ha : -R ≤ a) (hab : a ≤ b) (hbr : b ≤ R) :
    MeasurableSet (LEANINT.oracleGapSet (mixedOracleWindow y α z R n) R ξ (Icc a b)) :=
  measurableSet_lt measurable_const
    ((measurable_mixed_oracle_min hr hb hab hbr).sub
      (measurable_mixed_oracle_min hr hb (ha.trans (hab.trans hbr)) le_rfl))

#print axioms measurableSet_mixed_oracle_gap

end GW.LEANFULLA
