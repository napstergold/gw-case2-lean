import GW.LEANINT7.Main
import GW.LEANJ4C.Transfer

/-! The adverse fitted-exterior increment on the interval between two cuts. -/

open Set Filter MeasureTheory
open scoped ENNReal

namespace GW.LEANK2

open LEANG1 LEANG2 LEANG3 LEANJ4C LEANINT7 LEANI2

noncomputable section

/-- Keep a partner exactly when its local visit belongs to the half-open slab. -/
def slabPartner (W : Set ℝ) (a b : ℝ) (o : LEANSW.Observation) : Option ℝ :=
  match cutPartner W a o with
  | none => cutPartner W b o
  | some _ => none

private theorem cutPartner_persists {W : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    {o : LEANSW.Observation} {v : ℝ} (h : cutPartner W a o = some v) :
    cutPartner W b o = some v := by
  classical
  cases o with
  | left u => simp [cutPartner] at h
  | right u => simp [cutPartner] at h
  | middle u w =>
    by_cases hu : u ∈ W
    · by_cases hua : u ≤ a
      · simpa [cutPartner, hu, hua, hua.trans hab] using h
      · simp [cutPartner, hu, hua] at h
    · by_cases hw : w ∈ W ∧ w ≤ a
      · simpa [cutPartner, hu, hw, and_true, hw.1, hw.2.trans hab] using h
      · simp [cutPartner, hu, hw] at h

private theorem slab_sum (W : Set ℝ) {a b : ℝ} (hab : a ≤ b)
    (data : List LEANSW.Observation) (f : ℝ → ℝ) :
    (data.map fun o => ((cutPartner W b o).map f).getD 0).sum -
      (data.map fun o => ((cutPartner W a o).map f).getD 0).sum =
      ((data.filterMap (slabPartner W a b)).map f).sum := by
  induction data with
  | nil => simp
  | cons o data ih =>
    simp only [List.map_cons, List.sum_cons, add_sub_add_comm, ih, List.filterMap_cons]
    cases ha : cutPartner W a o with
    | none =>
      cases hb : cutPartner W b o <;> simp [slabPartner, ha, hb]
    | some v => simp [slabPartner, ha, cutPartner_persists hab ha]

/-- A data-only nonnegative weight budget for the upper prefix also
covers the slab. In particular this applies to the dyadic count bound
for the quadratic weights. -/
theorem slab_weight_le_prefix (W : Set ℝ) {a b : ℝ} (hab : a ≤ b)
    (data : List LEANSW.Observation) (f : ℝ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ((data.filterMap (slabPartner W a b)).map f).sum ≤
      (data.map fun o => ((cutPartner W b o).map f).getD 0).sum := by
  rw [← slab_sum W hab data f]
  apply sub_le_self
  exact List.sum_nonneg fun q hq => by
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hq
    cases h : cutPartner W a o <;> simp [h, hf]

/-- Signed adverse discrepancy, with the slab oriented from the fitted cut
to the comparator. The same rows cancel before any bound is applied. -/
def adverseExterior (data : List LEANSW.Observation) (F : ℝ → ℝ)
    (x y r R cut t : ℝ) : ℝ :=
  let W := Ioo (y-r*R) (y+r*R)
  let a := y + r * min cut t
  let b := y + r * max cut t
  let jump (v : ℝ) := (x - F v)⁻¹ - (x - v)⁻¹
  (if cut ≤ t then r else -r) * ((data.filterMap (slabPartner W a b)).map jump).sum

theorem adverseExterior_eq (data : List LEANSW.Observation) (F : ℝ → ℝ)
    (x y r R cut t : ℝ) (hr : 0 ≤ r) :
    adverseExterior data F x y r R cut t =
      (sampleScore data id x y r R cut - sampleScore data id x y r R t) -
      (sampleScore data F x y r R cut - sampleScore data F x y r R t) := by
  rw [show (sampleScore data id x y r R cut - sampleScore data id x y r R t) -
      (sampleScore data F x y r R cut - sampleScore data F x y r R t) =
      (sampleScore data F x y r R t - sampleScore data id x y r R t) -
      (sampleScore data F x y r R cut - sampleScore data id x y r R cut) by ring,
    raw_score_partner_sum, raw_score_partner_sum, ← mul_sub]
  unfold adverseExterior
  by_cases h : cut ≤ t
  · rw [if_pos h, min_eq_left h, max_eq_right h,
      slab_sum _ (add_le_add_left (mul_le_mul_of_nonneg_left h hr) y)]
  · have h' := le_of_not_ge h
    rw [if_neg h, min_eq_right h', max_eq_left h']
    dsimp only
    rw [← slab_sum _ (add_le_add_left (mul_le_mul_of_nonneg_left h' hr) y)]
    ring

/-- The signed linear term retains the orientation of the cut pair.
The quadratic error uses only middle marks in the intervening slab. -/
theorem adverseExterior_le_linear (data : List LEANSW.Observation) (F : ℝ → ℝ)
    (x y r R cut t : ℝ) {m M : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hw : |x-y| + m ≤ M)
    (hpartner : ∀ v ∈ data.filterMap
      (slabPartner (Ioo (y-r*R) (y+r*R)) (y+r*min cut t) (y+r*max cut t)),
      0 < |v-y| ∧ 4*M ≤ |v-y| ∧ |F v-v| ≤ m ∧
      ((v < x ∧ F v < x) ∨ (x < v ∧ x < F v))) :
    let partners := data.filterMap
      (slabPartner (Ioo (y-r*R) (y+r*R)) (y+r*min cut t) (y+r*max cut t))
    adverseExterior data F x y r R cut t ≤
      (if cut ≤ t then r else -r) * (partners.map (fun v => (F v-v) / |v-y|^2)).sum +
      r * (partners.map (fun v => 6*m*M / |v-y|^3)).sum := by
  dsimp only [adverseExterior]
  let partners := data.filterMap
    (slabPartner (Ioo (y-r*R) (y+r*R)) (y+r*min cut t) (y+r*max cut t))
  change ∀ v ∈ partners, _ at hpartner
  change (if cut ≤ t then r else -r) * (partners.map _).sum ≤ _
  have bound (p : List ℝ)
      (hp : ∀ v ∈ p, 0 < |v-y| ∧ 4*M ≤ |v-y| ∧ |F v-v| ≤ m ∧
        ((v < x ∧ F v < x) ∨ (x < v ∧ x < F v))) :
      |(p.map (fun v => (x - F v)⁻¹ - (x - v)⁻¹)).sum -
        (p.map (fun v => (F v-v) / |v-y|^2)).sum| ≤
        (p.map (fun v => 6*m*M / |v-y|^3)).sum := by
    induction p with
    | nil => simp
    | cons v p ih =>
      obtain ⟨hd, hb, he, hor⟩ := hp v (List.mem_cons_self ..)
      have hv := LEANP13.linearization_error hm he hw hd hb
      rw [← LEANP13.reciprocal_score_difference hor] at hv
      simp only [List.map_cons, List.sum_cons, add_sub_add_comm]
      exact (abs_add_le _ _).trans
        (add_le_add hv (ih fun u hu => hp u (List.mem_cons_of_mem _ hu)))
  have h := abs_le.mp (bound partners hpartner)
  split
  · linarith only [mul_le_mul_of_nonneg_left h.2 hr]
  · linarith only [mul_le_mul_of_nonneg_left h.1 hr]

/-- The reduced sampling interface accepts any measurable exception that
controls the oriented slab at one oracle comparator per fitted cut. -/
theorem cutComparison_except_of_adverseExterior {n : ℕ}
    {μ : Measure (Sample n)} {ε : ℝ≥0∞} {y z ξ : ℝ} {R : ℕ} (hr : 0 ≤ radius n)
    (h : Except μ ε (fun w =>
      let x := LEANINT.testLevel y z n
      let raw F := sampleScore (observations w) F x y (radius n) R
      let W := Icc (-(R : ℝ)) R
      ∀ F ∈ fits w, ∀ cut ∈ W, (∀ s ∈ W, raw F cut ≤ raw F s) →
      ∃ t ∈ W, raw id t ≤ sInf (raw id '' W) + ξ ∧
        adverseExterior (observations w) F x y (radius n) R cut t ≤ ξ)) :
    Except μ ε (fun w => ∀ F ∈ fits w, CutComparison w F y z R ξ) := by
  refine h.mono le_rfl ?_
  intro w hw F hF cut hc hmin
  obtain ⟨t, ht, hnear, hadv⟩ := hw F hF cut hc hmin
  rw [adverseExterior_eq _ _ _ _ _ _ _ _ hr] at hadv
  exact ⟨t, ht, hnear, by linarith only [hadv]⟩

#print axioms slab_weight_le_prefix
#print axioms adverseExterior_eq
#print axioms adverseExterior_le_linear
#print axioms cutComparison_except_of_adverseExterior

end
end GW.LEANK2
