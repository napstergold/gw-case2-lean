import GW.LEANINT.Switch
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Assemble the finite switch from one sample and fit-uniform good-event inputs. -/

open Set
open scoped BigOperators

namespace GW.LEANG2

open LEANSW

/-- The factor contributed by the observed cell. -/
def mass (F : ℝ → ℝ) : Observation → ℝ
  | .left u => F u
  | .right v => 1 - F v
  | .middle u v => F v - F u

private theorem sum_log_eq {data : List Observation} {F : ℝ → ℝ}
    (hp : ∀ o ∈ data, 0 < mass F o) :
    (data.map (Observation.logTerm F)).sum = Real.log ((data.map (mass F)).prod) := by
  induction data with
  | nil => simp
  | cons o data ih =>
    have htail := fun t ht => hp t (List.mem_cons_of_mem o ht)
    have hprod : 0 < (data.map (mass F)).prod :=
      List.prod_pos (by simpa using htail)
    have hhead := hp o (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.prod_cons,
      Real.log_mul hhead.ne' hprod.ne', ih htail]
    cases o <;> rfl

private theorem localize_properties {a b x : ℝ} {F : ℝ → ℝ} {o : Observation}
    {tm : ℝ × Mark} (hF : Monotone F) (hx : x ∈ Ioo (0 : ℝ) 1)
    (ha : F a < x) (hb : x < F b) (huv : ∀ u v, o = .middle u v → u < v)
    (hsep : o.separated (Ioo a b))
    (hloc : o.localize (Ioo a b) F = some tm) :
    tm.1 ∈ Ioo a b ∧ tm.2.gap (F tm.1) = mass F o ∧ 0 < tm.2.gap x := by
  classical
  cases o with
  | left u =>
    by_cases hu : u ∈ Ioo a b
    · simp [Observation.localize, hu] at hloc
      subst tm
      exact ⟨hu, rfl, hx.1⟩
    · simp [Observation.localize, hu] at hloc
  | right v =>
    by_cases hv : v ∈ Ioo a b
    · simp [Observation.localize, hv] at hloc
      subst tm
      exact ⟨hv, rfl, sub_pos.mpr hx.2⟩
    · simp [Observation.localize, hv] at hloc
  | middle u v =>
    have huv' := huv u v rfl
    by_cases hu : u ∈ Ioo a b
    · have hbv : b ≤ v := le_of_not_gt fun hv => hsep ⟨hu, hu.1.trans huv', hv⟩
      simp [Observation.localize, hu] at hloc
      subst tm
      exact ⟨hu, rfl, sub_pos.mpr (hb.trans_le (hF hbv))⟩
    · by_cases hv : v ∈ Ioo a b
      · have hua : u ≤ a := le_of_not_gt fun hau => hu ⟨hau, huv'.trans hv.2⟩
        simp [Observation.localize, hu, hv] at hloc
        subst tm
        exact ⟨hv, rfl, sub_pos.mpr ((hF hua).trans_lt ha)⟩
      · simp [Observation.localize, hu, hv] at hloc

private theorem mass_eq_of_localize {W : Set ℝ} {F G : ℝ → ℝ} {o : Observation}
    (hout : EqOn G F Wᶜ) (hsep : o.separated W) :
    mass G o = match o.localize W F with
      | none => mass F o
      | some tm => tm.2.gap (G tm.1) := by
  classical
  cases o with
  | left u =>
    by_cases hu : u ∈ W
    · simp [Observation.localize, hu, mass, Mark.gap]
    · simp [Observation.localize, hu, mass, hout hu]
  | right v =>
    by_cases hv : v ∈ W
    · simp [Observation.localize, hv, mass, Mark.gap]
    · simp [Observation.localize, hv, mass, hout hv]
  | middle u v =>
    by_cases hu : u ∈ W
    · have hv : v ∉ W := fun hv => hsep ⟨hu, hv⟩
      simp [Observation.localize, hu, mass, Mark.gap, hout hv]
    · by_cases hv : v ∈ W
      · simp [Observation.localize, hu, hv, mass, Mark.gap, hout hu]
      · simp [Observation.localize, hu, hv, mass, hout hu, hout hv]

/-- Coordinates retained by a window depend only on the observations. -/
theorem localized_coords (W : Set ℝ) (F G : ℝ → ℝ) (data : List Observation) :
    ((data.filterMap (Observation.localize W F)).map Prod.fst) =
      ((data.filterMap (Observation.localize W G)).map Prod.fst) := by
  classical
  induction data with
  | nil => rfl
  | cons o data ih =>
    cases o with
    | left u => by_cases h : u ∈ W <;> simp [Observation.localize, h, ih]
    | right v => by_cases h : v ∈ W <;> simp [Observation.localize, h, ih]
    | middle u v =>
      by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;>
        simp [Observation.localize, hu, hv, ih]

/-- The score at a cut, computed directly from localized sample contributions. -/
noncomputable def sampleScore (data : List Observation) (F : ℝ → ℝ)
    (x y₀ r R s : ℝ) : ℝ := by
  classical
  exact r * ((data.filterMap (Observation.localize (Ioo (y₀ - r * R) (y₀ + r * R)) F)).map
    (fun tm => if tm.1 ≤ y₀ + r * s then tm.2.score x else 0)).sum

/-- Keep middle marks incident to the window only when the partner meets
the oracle distance cutoff. Marks outside the window contribute zero. -/
noncomputable def oracleScore (data : List Observation) (truth : ℝ → ℝ)
    (x y₀ r R b s : ℝ) : ℝ := by
  classical
  let W := Ioo (y₀ - r * R) (y₀ + r * R)
  let B := Ioo (y₀ - b) (y₀ + b)
  exact sampleScore (data.filter (fun o => match o with
    | .middle u v => decide ((u ∈ W → v ∉ B) ∧ (v ∈ W → u ∉ B))
    | _ => true)) truth x y₀ r R s

/-- Excluding near partners implies separation and identifies the raw score
at the true exterior with the cutoff oracle used in the FCLT. -/
theorem cutoff_oracle_on_good {data : List Observation} {truth : ℝ → ℝ}
    {x y₀ r R b : ℝ} (hb : r * R ≤ b)
    (remote : ∀ u v, Observation.middle u v ∈ data →
      (u ∈ Ioo (y₀ - r * R) (y₀ + r * R) → v ∉ Ioo (y₀ - b) (y₀ + b)) ∧
      (v ∈ Ioo (y₀ - r * R) (y₀ + r * R) → u ∉ Ioo (y₀ - b) (y₀ + b))) :
    (∀ o ∈ data, o.separated (Ioo (y₀ - r * R) (y₀ + r * R))) ∧
      ∀ s, oracleScore data truth x y₀ r R b s = sampleScore data truth x y₀ r R s := by
  classical
  constructor
  · intro o ho
    cases o with
    | left _ | right _ => trivial
    | middle u v =>
      intro h
      exact (remote u v ho).1 h.1
        (Ioo_subset_Ioo (sub_le_sub_left hb y₀) (add_le_add_left hb y₀) h.2)
  · intro s
    dsimp only [oracleScore]
    congr 1
    apply List.filter_eq_self.mpr
    intro o ho
    cases o with
    | left _ | right _ => rfl
    | middle u v => exact decide_eq_true (remote u v ho)

private theorem sampleScore_eq {data : List Observation} {F : ℝ → ℝ}
    {x y₀ r R δ : ℝ} (h : LEANINT.SeparatedFit F x y₀ r R δ) (s : ℝ)
    (hdata : h.data = data) :
    sampleScore data F x y₀ r R s = retainedProcess h.count h.coord h.mark x y₀ r s := by
  classical
  subst data
  unfold sampleScore retainedProcess
  rw [(h.enumerated.map _).sum_eq, List.map_ofFn, List.sum_ofFn, Finset.sum_fin_eq_sum_range,
    Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_range.mp hj])

/-- The deterministic conditions supplied on the common good event. Window
occupancy and distinctness are expressed once in terms of the raw sample. -/
structure GoodWindow (data : List Observation) (fits : Set (ℝ → ℝ))
    (x y₀ r R δ : ℝ) : Prop where
  radius : 0 < r
  width : 0 < δ
  interior : δ < R
  level : x ∈ Ioo (0 : ℝ) 1
  separated : ∀ o ∈ data, o.separated (Ioo (y₀ - r * R) (y₀ + r * R))
  distinct : ((data.filterMap
    (Observation.localize (Ioo (y₀ - r * R) (y₀ + r * R)) id)).map Prod.fst).Nodup
  occupiedLeft : ∃ t ∈ ((data.filterMap
    (Observation.localize (Ioo (y₀ - r * R) (y₀ + r * R)) id)).map Prod.fst),
      t ∈ Icc (y₀ - r * δ) y₀
  occupiedRight : ∃ t ∈ ((data.filterMap
    (Observation.localize (Ioo (y₀ - r * R) (y₀ + r * R)) id)).map Prod.fst),
      t ∈ Icc y₀ (y₀ + r * δ)
  boundary : ∀ F ∈ fits, F (y₀ - r * R) < x ∧ x < F (y₀ + r * R)

/-- Instantiate the switch input of the limit assembly on one good sample.
The common majorant is applied to the raw score before choosing any enumeration. -/
theorem switch_inputs_on_good {data : List Observation} {fits : Set (ℝ → ℝ)}
    {x y₀ r R δ majorant ξ : ℝ} {oracle : ℝ → ℝ}
    (good : GoodWindow data fits x y₀ r R δ)
    (ordered : ∀ u v, Observation.middle u v ∈ data → u < v)
    (mono : ∀ F ∈ fits, Monotone F)
    (positive : ∀ F ∈ fits, ∀ o ∈ data, 0 < mass F o)
    (maximal : ∀ F ∈ fits, ∀ G, Monotone G →
      EqOn G F (Ioo (y₀ - r * R) (y₀ + r * R))ᶜ →
      (data.map (mass G)).prod ≤ (data.map (mass F)).prod)
    (exterior : ∀ F ∈ fits, ∀ s ∈ Icc (-R) R,
      |sampleScore data F x y₀ r R s - oracle s| ≤ majorant)
    (tolerance : majorant ≤ ξ) :
    δ ≤ R ∧ ∀ F ∈ fits, ∃ h : LEANINT.SeparatedFit F x y₀ r R δ,
      ∀ s ∈ Icc (-R) R,
        |retainedProcess h.count h.coord h.mark x y₀ r s - oracle s| ≤ ξ := by
  classical
  refine ⟨good.interior.le, ?_⟩
  intro F hF
  let W := Ioo (y₀ - r * R) (y₀ + r * R)
  let raw := data.filterMap (Observation.localize W F)
  let leCoord := fun (a b : ℝ × Mark) => decide (a.1 ≤ b.1)
  let sorted := raw.mergeSort leCoord
  have hp : sorted.Perm raw := List.mergeSort_perm _ _
  have hsorted : sorted.Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [sorted, leCoord] using (List.sorted_mergeSort (le := leCoord)
      (fun a b c => by simp [leCoord]; exact le_trans)
      (fun a b => by simp [leCoord]; exact le_total _ _) raw)
  have hcoords := localized_coords W F id data
  have hdistinct : (sorted.map Prod.fst).Nodup :=
    (hp.map _).nodup_iff.mpr (hcoords.symm ▸ good.distinct)
  let item : ℕ → ℝ × Mark := fun j => sorted[j]?.getD (0, .leftTail)
  have hitem (j : ℕ) (hj : j < sorted.length) : item j = sorted[j] := by
    simp [item, List.getElem?_eq_getElem hj]
  have hen : List.ofFn (fun j : Fin sorted.length => item j) = sorted := by
    simp_rw [hitem _ (Fin.isLt _)]
    exact List.ofFn_getElem sorted
  have hloc (j : ℕ) (hj : j < sorted.length) :
      ∃ o ∈ data, o.localize W F = some (item j) := by
    apply List.mem_filterMap.mp
    exact hp.mem_iff.mp (hitem j hj ▸ List.getElem_mem hj)
  have hprop (j : ℕ) (hj : j < sorted.length) :
      (item j).1 ∈ W ∧ 0 < (item j).2.gap (F (item j).1) ∧ 0 < (item j).2.gap x := by
    obtain ⟨o, ho, hlo⟩ := hloc j hj
    obtain ⟨hi, he, hx⟩ := localize_properties (mono F hF) good.level (good.boundary F hF).1
      (good.boundary F hF).2 (fun u v he => ordered u v (he ▸ ho))
      (good.separated o ho) hlo
    exact ⟨hi, he ▸ positive F hF o ho, hx⟩
  have hocc {side : Set ℝ} (hs : ∃ t ∈
      ((data.filterMap (Observation.localize W id)).map Prod.fst), t ∈ side) :
      ∃ j < sorted.length, (item j).1 ∈ side := by
    obtain ⟨t, ht, hside⟩ := hs
    rw [← hcoords] at ht
    have ht' := (hp.map Prod.fst).mem_iff.mpr ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨j, hj, hitem j hj ▸ hside⟩
  let fit : LEANINT.SeparatedFit F x y₀ r R δ :=
    { data := data
      count := sorted.length
      coord := fun j => (item j).1
      mark := fun j => (item j).2
      mono := mono F hF
      radius := good.radius
      window := (good.width.trans good.interior).le
      lower := (good.boundary F hF).1.le
      upper := (good.boundary F hF).2
      sorted := by
        intro i hi j hj hij
        change (item i).1 < (item j).1
        rw [hitem i hi, hitem j hj]
        have hne := List.pairwise_iff_getElem.mp hdistinct i j
          (by simpa using hi) (by simpa using hj) hij
        simp only [List.getElem_map] at hne
        exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsorted i j hi hj hij) hne
      inside := fun j hj => (hprop j hj).1
      separated := good.separated
      enumerated := by simpa only [Prod.eta, hen] using hp.symm
      positive := fun j hj => (hprop j hj).2.1
      positiveAtLevel := fun j hj => (hprop j hj).2.2
      maximal := by
        intro G hG hout hg
        have hposG (o : Observation) (ho : o ∈ data) : 0 < mass G o := by
          rw [mass_eq_of_localize hout (good.separated o ho)]
          cases h : o.localize W F with
          | none => exact positive F hF o ho
          | some tm =>
            have hm : tm ∈ sorted := hp.mem_iff.mpr
              (List.mem_filterMap.mpr ⟨o, ho, h⟩)
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
            simpa only [hitem j hj] using hg j hj
        rw [sum_log_eq hposG, sum_log_eq (positive F hF)]
        apply Real.log_le_log _ (maximal F hF G hG hout)
        exact List.prod_pos (by simpa using hposG)
      occupiedRight := hocc good.occupiedRight
      occupiedLeft := hocc good.occupiedLeft }
  refine ⟨fit, fun s hs => ?_⟩
  rw [← sampleScore_eq fit s rfl]
  exact (exterior F hF s hs).trans tolerance

#print axioms localized_coords
#print axioms cutoff_oracle_on_good
#print axioms switch_inputs_on_good

end GW.LEANG2
