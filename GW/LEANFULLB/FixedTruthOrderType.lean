import GW.LEANFULLB.FixedTruthLeast

/-! An occupied sample's order type determines its least fitted vector,
including samples with tied endpoints. -/

open Function MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass reducedLikelihood)
open private cdf_restriction from GW.LEANFULLB.FixedTruthOrder

abbrev VisitLabel (n : ℕ) := Fin n × Bool

/-- Duplicate the single occupied coordinate of a tail row. This keeps
the number of labels fixed while the marks vary. -/
def labelledCoord (c : Cell) (upper : Bool) : ℝ :=
  match c with
  | .inl x => x
  | .inr (.inl (x, y)) => if upper then y else x
  | .inr (.inr y) => y

def labelledMark : Cell → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

abbrev VisitOrderType (n : ℕ) := (Fin n → Fin 3) × (VisitLabel n → VisitLabel n → Bool)

def rowCoord {n : ℕ} (row : Rows Cell n) (i : VisitLabel n) : ℝ :=
  labelledCoord (row i.1) i.2

noncomputable def visitOrderType {n : ℕ} (row : Rows Cell n) : VisitOrderType n :=
  (fun i => labelledMark (row i), fun i j => decide (rowCoord row i ≤ rowCoord row j))

private theorem measurable_labelledCoord (b : Bool) :
    Measurable (fun c : Cell => labelledCoord c b) := by
  cases b
  · exact measurable_id.sumElim (measurable_fst.sumElim measurable_id)
  · exact measurable_id.sumElim (measurable_snd.sumElim measurable_id)

theorem measurable_rowCoord {n : ℕ} (i : VisitLabel n) :
    Measurable (fun row : Rows Cell n => rowCoord row i) :=
  (measurable_labelledCoord i.2).comp (measurable_pi_apply i.1)

theorem measurable_visitOrderType {n : ℕ} :
    Measurable (visitOrderType : Rows Cell n → VisitOrderType n) := by
  have hm : Measurable labelledMark :=
    measurable_const.sumElim (measurable_const.sumElim measurable_const)
  refine (measurable_pi_lambda _ fun i => hm.comp (measurable_pi_apply i)).prodMk ?_
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  classical
  let A : Set (Rows Cell n) := {row | rowCoord row i ≤ rowCoord row j}
  have hA : MeasurableSet A := measurableSet_le (measurable_rowCoord i) (measurable_rowCoord j)
  exact measurable_const.piecewise hA measurable_const

noncomputable def labelledGrid {n : ℕ} (row : Rows Cell n) : Finset ℝ := by
  classical
  exact Finset.univ.image (rowCoord row)

theorem mem_labelledGrid {n : ℕ} {row : Rows Cell n} {x : ℝ} :
    x ∈ labelledGrid row ↔ ∃ i, rowCoord row i = x := by
  classical
  simp [labelledGrid]

theorem mem_cellEndpoints_iff_labelled {c : Cell} {x : ℝ} :
    x ∈ cellEndpoints c ↔ ∃ b, labelledCoord c b = x := by
  classical
  rcases c with t | ⟨t,u⟩ | u
  · simp [cellEndpoints, labelledCoord, eq_comm]
  · simp [cellEndpoints, labelledCoord, Bool.exists_bool, eq_comm]
  · simp [cellEndpoints, labelledCoord, eq_comm]

theorem cellEndpoints_subset_labelledGrid {n : ℕ} (row : Rows Cell n) (i : Fin n) :
    (cellEndpoints (row i) : Set ℝ) ⊆ labelledGrid row := by
  intro x hx
  obtain ⟨b, hb⟩ := mem_cellEndpoints_iff_labelled.mp hx
  exact mem_labelledGrid.mpr ⟨⟨i, b⟩, hb⟩

def OrderFeasible {n : ℕ} (k : VisitOrderType n) (v : VisitLabel n → ℝ) : Prop :=
  (∀ i, v i ∈ Icc 0 1) ∧ ∀ i j, k.2 i j = true → v i ≤ v j

noncomputable def orderLikelihood {n : ℕ} (k : VisitOrderType n) (v : VisitLabel n → ℝ) : ℝ :=
  ∏ i : Fin n, if k.1 i = 0 then v (i, false) else
    if k.1 i = 1 then v (i, true) - v (i, false) else 1 - v (i, true)

def OrderMaximizes {n : ℕ} (k : VisitOrderType n) (v : VisitLabel n → ℝ) : Prop :=
  OrderFeasible k v ∧ ∀ w, OrderFeasible k w → orderLikelihood k w ≤ orderLikelihood k v

def LeastOrderMaximizer {n : ℕ} (k : VisitOrderType n) (v : VisitLabel n → ℝ) : Prop :=
  OrderMaximizes k v ∧ ∀ w, OrderMaximizes k w → ∀ i, v i ≤ w i

private theorem orderLikelihood_eq {n : ℕ} (row : Rows Cell n) (F : ℝ → ℝ) :
    orderLikelihood (visitOrderType row) (F ∘ rowCoord row) = reducedLikelihood row F := by
  apply Finset.prod_congr rfl
  intro i _
  simp only [visitOrderType, comp_apply, rowCoord]
  rcases row i with t | ⟨t,u⟩ | u <;>
    simp [labelledMark, labelledCoord, cellMass, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem orderFeasible_of_isCDF {n : ℕ} (row : Rows Cell n)
    {F : ℝ → ℝ} (hF : IsCDF F) : OrderFeasible (visitOrderType row) (F ∘ rowCoord row) := by
  obtain ⟨hmono, hrange⟩ := cdf_restriction hF
  exact ⟨fun i => hrange _, fun i j h => hmono (of_decide_eq_true h)⟩

private theorem exists_CDF_of_orderFeasible {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    {v : VisitLabel n → ℝ} (hv : OrderFeasible (visitOrderType row) v) :
    ∃ F, IsCDF F ∧ F ∘ rowCoord row = v := by
  classical
  let e (x : ℝ) := if h : ∃ i, rowCoord row i = x then v h.choose else 0
  have hval (i : VisitLabel n) : e (rowCoord row i) = v i := by
    have hi : ∃ j, rowCoord row j = rowCoord row i := ⟨i, rfl⟩
    rw [show e (rowCoord row i) = v hi.choose by simp only [e, dif_pos hi]]
    have horder (j k : VisitLabel n) (h : rowCoord row j ≤ rowCoord row k) : v j ≤ v k :=
      hv.2 j k (decide_eq_true h)
    exact le_antisymm (horder _ _ hi.choose_spec.le) (horder _ _ hi.choose_spec.ge)
  have hm : MonotoneOn e (labelledGrid row) := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := mem_labelledGrid.mp hx
    obtain ⟨j, rfl⟩ := mem_labelledGrid.mp hy
    rw [hval, hval]
    exact hv.2 i j (decide_eq_true hxy)
  have hr : MapsTo e (labelledGrid row) (Icc 0 1) := by
    intro x hx
    obtain ⟨i, rfl⟩ := mem_labelledGrid.mp hx
    rw [hval]
    exact hv.1 i
  obtain ⟨F, hF, he⟩ := exists_cdf_eqOn_finset zero_lt_one _ hgrid hm hr
  exact ⟨F, hF, funext fun i =>
    (he (mem_labelledGrid.mpr ⟨i, rfl⟩)).trans (hval i)⟩

private theorem maximizingCDFs_iff_orderMaximizes {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    {F : ℝ → ℝ} (hF : IsCDF F) :
    F ∈ maximizingCDFs row ↔ OrderMaximizes (visitOrderType row) (F ∘ rowCoord row) := by
  constructor
  · intro hmax
    refine ⟨orderFeasible_of_isCDF row hF, fun w hw => ?_⟩
    obtain ⟨G, hG, rfl⟩ := exists_CDF_of_orderFeasible hgrid hw
    simpa only [orderLikelihood_eq] using hmax.2 G hG
  · intro hmax
    refine ⟨hF, fun G hG => ?_⟩
    simpa only [orderLikelihood_eq] using hmax.2 _ (orderFeasible_of_isCDF row hG)

noncomputable def leastOrderVector {n : ℕ} (k : VisitOrderType n) : VisitLabel n → ℝ := by
  classical
  exact if h : ∃ v, LeastOrderMaximizer k v then h.choose else fun _ => 0

private theorem leastOrderVector_spec {n : ℕ} {k : VisitOrderType n}
    (h : ∃ v, LeastOrderMaximizer k v) : LeastOrderMaximizer k (leastOrderVector k) := by
  rw [leastOrderVector, dif_pos h]
  exact h.choose_spec

theorem exists_leastOrderMaximizer {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) :
    ∃ v, LeastOrderMaximizer (visitOrderType row) v := by
  obtain ⟨F, hF, hleast⟩ := exists_least_maximizingCDF_on_grid hgrid
    (cellEndpoints_subset_labelledGrid row) htruth
  refine ⟨F ∘ rowCoord row, (maximizingCDFs_iff_orderMaximizes hgrid hF.1).mp hF, ?_⟩
  intro w hw i
  obtain ⟨G, hG, rfl⟩ := exists_CDF_of_orderFeasible hgrid hw.1
  exact hleast G ((maximizingCDFs_iff_orderMaximizes hgrid hG).mpr hw) _
    (mem_labelledGrid.mpr ⟨i, rfl⟩)

theorem leastOrderVector_range {n : ℕ} (k : VisitOrderType n) (i : VisitLabel n) :
    leastOrderVector k i ∈ Icc 0 1 := by
  classical
  by_cases h : ∃ v, LeastOrderMaximizer k v
  · exact (leastOrderVector_spec h).1.1.1 i
  · simp [leastOrderVector, h, zero_le_one]

theorem exists_CDF_eq_leastOrderVector {n : ℕ} {row : Rows Cell n}
    (hgrid : (labelledGrid row : Set ℝ) ⊆ Ioo 0 1)
    (htruth : ∀ i, 0 < cellMass id (row i)) :
    ∃ F ∈ maximizingCDFs row, F ∘ rowCoord row = leastOrderVector (visitOrderType row) ∧
      ∀ G ∈ maximizingCDFs row, ∀ t ∈ labelledGrid row, F t ≤ G t := by
  have hs := leastOrderVector_spec (exists_leastOrderMaximizer hgrid htruth)
  obtain ⟨F, hF, heq⟩ := exists_CDF_of_orderFeasible hgrid hs.1.1
  have hm : OrderMaximizes (visitOrderType row) (F ∘ rowCoord row) := heq ▸ hs.1
  refine ⟨F, (maximizingCDFs_iff_orderMaximizes hgrid hF).mpr hm, heq, fun G hG t ht => ?_⟩
  obtain ⟨i, rfl⟩ := mem_labelledGrid.mp ht
  exact (congrFun heq i).le.trans
    (hs.2 _ ((maximizingCDFs_iff_orderMaximizes hgrid hG.1).mp hG) i)

/-- Move the occupied endpoints and keep the recorded mark. -/
def mapOccupiedCoords (ψ : ℝ → ℝ) : Cell → Cell
  | .inl x => .inl (ψ x)
  | .inr (.inl (x, y)) => .inr (.inl (ψ x, ψ y))
  | .inr (.inr y) => .inr (.inr (ψ y))

theorem measurable_mapOccupiedCoords {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    Measurable (mapOccupiedCoords ψ) :=
  (measurable_inl.comp hψ).sumElim (measurable_inr.comp
    ((measurable_inl.comp ((hψ.comp measurable_fst).prodMk (hψ.comp measurable_snd))).sumElim
      (measurable_inr.comp hψ)))

@[simp] theorem rowCoord_mapped {n : ℕ} (ψ : ℝ → ℝ) (row : Rows Cell n) (i : VisitLabel n) :
    rowCoord (mapOccupiedCoords ψ ∘ row) i = ψ (rowCoord row i) := by
  rcases i with ⟨i, b⟩
  change labelledCoord (mapOccupiedCoords ψ (row i)) b = ψ (labelledCoord (row i) b)
  rcases row i with t | ⟨t, u⟩ | u <;> cases b <;> rfl

theorem visitOrderType_mapped {n : ℕ} {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (row : Rows Cell n) :
    visitOrderType (mapOccupiedCoords ψ ∘ row) = visitOrderType row := by
  apply Prod.ext
  · funext i
    change labelledMark (mapOccupiedCoords ψ (row i)) = labelledMark (row i)
    rcases row i with _ | ⟨_, _⟩ | _ <;> rfl
  · funext i j
    change decide (rowCoord (mapOccupiedCoords ψ ∘ row) i ≤
      rowCoord (mapOccupiedCoords ψ ∘ row) j) = decide (rowCoord row i ≤ rowCoord row j)
    simp only [rowCoord_mapped, hψ.le_iff_le]

#print axioms visitOrderType_mapped
#print axioms measurable_visitOrderType
#print axioms exists_CDF_eq_leastOrderVector

end GW.LEANFULLB
