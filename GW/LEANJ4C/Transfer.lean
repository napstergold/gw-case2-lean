import GW.LEANG2.Switch
import GW.LEANP13.PrefixExterior

/-! Signed partner coordinates for the raw fitted-to-truth score difference. -/

open Set
open scoped BigOperators

namespace GW.LEANJ4C

open LEANSW LEANG2

/-- The partner of a middle mark contributing to the cut. The coordinate
convention is exactly the one in `Observation.localize`. -/
noncomputable def cutPartner (W : Set ℝ) (c : ℝ) : Observation → Option ℝ := by
  classical
  exact fun o => match o with
    | .middle u v =>
      if u ∈ W then (if u ≤ c then some v else none)
      else if v ∈ W ∧ v ≤ c then some u else none
    | _ => none

private theorem upper_score (v x : ℝ) :
    (Mark.upperPartner v).score x = (x - v)⁻¹ := by
  rw [Mark.score, Mark.sign, Mark.gap, neg_div, one_div,
    show x - v = -(v - x) by ring, inv_neg]

private theorem lower_score (v x : ℝ) :
    (Mark.lowerPartner v).score x = (x - v)⁻¹ := by
  rw [Mark.score, Mark.sign, Mark.gap, one_div]

/-- Tails cancel exactly and both middle orientations use the same signed
reciprocal difference. This applies to every cut, including tied visits. -/
theorem raw_score_partner_sum (data : List Observation) (F : ℝ → ℝ)
    (x y r R s : ℝ) :
    sampleScore data F x y r R s - sampleScore data id x y r R s =
      r * (data.map fun o => ((cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s) o).map
        fun v => (x - F v)⁻¹ - (x - v)⁻¹).getD 0).sum := by
  classical
  let W := Ioo (y-r*R) (y+r*R)
  let c := y+r*s
  let score (G : ℝ → ℝ) (l : List Observation) :=
    ((l.filterMap (Observation.localize W G)).map
      (fun tm => if tm.1 ≤ c then tm.2.score x else 0)).sum
  change r * score F data - r * score id data = _
  rw [← mul_sub]
  congr 1
  change score F data - score id data = (data.map fun o =>
    ((cutPartner W c o).map fun v => (x - F v)⁻¹ - (x - v)⁻¹).getD 0).sum
  induction data with
  | nil => simp [score]
  | cons o data ih =>
    change score F data - score id data = _ at ih
    cases o with
    | left u =>
      by_cases hu : u ∈ W <;>
        simp [score, Observation.localize, hu, cutPartner] at ih ⊢ <;> linarith
    | right v =>
      by_cases hv : v ∈ W <;>
        simp [score, Observation.localize, hv, cutPartner] at ih ⊢ <;> linarith
    | middle u v =>
      by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;>
        by_cases huc : u ≤ c <;> by_cases hvc : v ≤ c <;>
        simp [score, Observation.localize, hu, hv, huc, hvc, cutPartner,
          upper_score, lower_score] at ih ⊢ <;> linarith

/-- A near-band signed prefix and data-only quadratic weights control the
raw difference. The remaining term retains its sign for centering. -/
theorem raw_score_linearization (data : List Observation) (F : ℝ → ℝ)
    (x y r R s : ℝ) {m M : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hw : |x-y| + m ≤ M)
    (hpartner : ∀ o ∈ data, ∀ v ∈ cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s) o,
      0 < |v-y| ∧ 4*M ≤ |v-y| ∧ |F v-v| ≤ m ∧
      ((v < x ∧ F v < x) ∨ (x < v ∧ x < F v))) :
    let partners := data.filterMap (cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s))
    |sampleScore data F x y r R s - sampleScore data id x y r R s -
      r * (partners.map (fun v => (F v-v) / |v-y|^2)).sum| ≤
      r * (partners.map (fun v => 6*m*M / |v-y|^3)).sum := by
  dsimp only
  rw [raw_score_partner_sum, ← mul_sub, abs_mul, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  induction data with
  | nil => simp
  | cons o data ih =>
    have htail := ih fun o' ho' => hpartner o' (List.mem_cons_of_mem _ ho')
    cases hp : cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s) o with
    | none => simpa [List.filterMap_cons, hp] using htail
    | some v =>
      obtain ⟨hd, hb, he, hor⟩ := hpartner o (List.mem_cons_self ..) v (by simp [hp])
      have hpoint := LEANP13.linearization_error hm he hw hd hb
      rw [← LEANP13.reciprocal_score_difference hor] at hpoint
      simp only [List.filterMap_cons, hp, List.map_cons, List.sum_cons,
        Option.map_some, Option.getD_some]
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add hpoint htail)

#print axioms raw_score_partner_sum
#print axioms raw_score_linearization

end GW.LEANJ4C
