import GW.LEANSW.Bridge
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Decomposition of the actual finite log likelihood on the separation event. -/

open scoped BigOperators

namespace GW.LEANSW

/-- The observed likelihood factor and its corresponding examination coordinates. -/
inductive Observation
  | left (u : ℝ)
  | right (v : ℝ)
  | middle (u v : ℝ)

namespace Observation

noncomputable def logTerm (G : ℝ → ℝ) : Observation → ℝ
  | .left u => Real.log (G u)
  | .right v => Real.log (1 - G v)
  | .middle u v => Real.log (G v - G u)

/-- Middle observations may have at most one examination coordinate in the window. -/
def separated (W : Set ℝ) : Observation → Prop
  | .middle u v => ¬ (u ∈ W ∧ v ∈ W)
  | _ => True

/-- Localization retains the informative coordinate and fixes any exterior partner. -/
noncomputable def localize (W : Set ℝ) (F : ℝ → ℝ) (obs : Observation) :
    Option (ℝ × Mark) := by
  classical
  exact match obs with
  | .left u => if u ∈ W then some (u, .leftTail) else none
  | .right v => if v ∈ W then some (v, .rightTail) else none
  | .middle u v =>
      if u ∈ W then some (u, .upperPartner (F v))
      else if v ∈ W then some (v, .lowerPartner (F u)) else none

private theorem logTerm_localize {W : Set ℝ} {F G : ℝ → ℝ} {obs : Observation}
    (hout : Set.EqOn G F Wᶜ) (hsep : obs.separated W) :
    obs.logTerm G = match obs.localize W F with
      | none => obs.logTerm F
      | some (t, m) => m.logTerm (G t) := by
  classical
  cases obs with
  | left u =>
      by_cases hu : u ∈ W
      · simp only [localize, if_pos hu, logTerm, Mark.logTerm, Mark.gap]
      · simp only [localize, if_neg hu, logTerm, hout hu]
  | right v =>
      by_cases hv : v ∈ W
      · simp only [localize, if_pos hv, logTerm, Mark.logTerm, Mark.gap]
      · simp only [localize, if_neg hv, logTerm, hout hv]
  | middle u v =>
      by_cases hu : u ∈ W
      · have hv : v ∉ W := fun hv => hsep ⟨hu, hv⟩
        simp only [localize, if_pos hu, logTerm, Mark.logTerm, Mark.gap, hout hv]
      · by_cases hv : v ∈ W
        · simp only [localize, if_neg hu, if_pos hv, logTerm, Mark.logTerm, Mark.gap, hout hu]
        · simp only [localize, if_neg hu, if_neg hv, logTerm, hout hu, hout hv]

/-- The observed factors with no informative coordinate contribute an exterior constant. -/
noncomputable def exteriorLogLikelihood (W : Set ℝ) (F : ℝ → ℝ) (data : List Observation) : ℝ :=
  ((data.filter (fun obs => (obs.localize W F).isNone)).map (logTerm F)).sum

private theorem sum_logTerm_localize {W : Set ℝ} {F G : ℝ → ℝ} {data : List Observation}
    (hout : Set.EqOn G F Wᶜ) (hsep : ∀ obs ∈ data, obs.separated W) :
    (data.map (logTerm G)).sum = exteriorLogLikelihood W F data +
      ((data.filterMap (localize W F)).map (fun tm => tm.2.logTerm (G tm.1))).sum := by
  induction data with
  | nil => simp [exteriorLogLikelihood]
  | cons obs data ih =>
      have hhead := logTerm_localize hout (hsep obs (List.mem_cons_self ..))
      have htail := ih (fun o ho => hsep o (List.mem_cons_of_mem _ ho))
      cases hloc : obs.localize W F with
      | none =>
          simp only [hloc] at hhead
          simp only [exteriorLogLikelihood, List.filter_cons, List.filterMap_cons, hloc,
            Option.isNone_none, if_true, List.map_cons, List.sum_cons] at htail ⊢
          rw [hhead, htail]
          ring
      | some tm =>
          simp only [hloc] at hhead
          simp only [exteriorLogLikelihood, List.filter_cons, List.filterMap_cons, hloc,
            Option.isNone_some, Bool.false_eq_true, if_false, List.map_cons, List.sum_cons]
            at htail ⊢
          rw [hhead, htail]
          ring

/-- Sorting the localized observations gives the separable objective used by
`conditional_retainedProcess_switch`. The permutation preserves multiplicities. -/
theorem window_logLikelihood_decomposition {W : Set ℝ} {F G : ℝ → ℝ}
    {data : List Observation} {n : ℕ} {t : ℕ → ℝ} {m : ℕ → Mark}
    (hout : Set.EqOn G F Wᶜ) (hsep : ∀ obs ∈ data, obs.separated W)
    (henum : (data.filterMap (localize W F)).Perm
      (List.ofFn (fun j : Fin n => (t j, m j)))) :
    (data.map (logTerm G)).sum = exteriorLogLikelihood W F data +
      ∑ j ∈ Finset.range n, (m j).logTerm (G (t j)) := by
  rw [sum_logTerm_localize hout hsep, (henum.map fun tm => tm.2.logTerm (G tm.1)).sum_eq,
    List.map_ofFn, List.sum_ofFn, Finset.sum_fin_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_range.mp hj])

end Observation

/-- The full finite-data switch on a separated window, with marks obtained from
the observations and sorted by their informative coordinates. -/
theorem separated_window_switch {F : ℝ → ℝ} {data : List Observation}
    {n : ℕ} {t : ℕ → ℝ} {m : ℕ → Mark} {x y₀ r R : ℝ}
    (hF : Monotone F) (hr : 0 < r) (hR : 0 ≤ R)
    (hlo : F (y₀ - r * R) ≤ x) (hhi : x < F (y₀ + r * R))
    (ht : StrictMonoOn t (Set.Iio n))
    (hwin : ∀ j < n, t j ∈ Set.Ioo (y₀ - r * R) (y₀ + r * R))
    (hsep : ∀ obs ∈ data, obs.separated (Set.Ioo (y₀ - r * R) (y₀ + r * R)))
    (henum : (data.filterMap (Observation.localize (Set.Ioo (y₀ - r * R) (y₀ + r * R)) F)).Perm
      (List.ofFn (fun j : Fin n => (t j, m j))))
    (hpositive : ∀ j < n, 0 < (m j).gap (F (t j)))
    (hx : ∀ j < n, 0 < (m j).gap x)
    (hmax : ∀ G, Monotone G → Set.EqOn G F (Set.Ioo (y₀ - r * R) (y₀ + r * R))ᶜ →
      (∀ j < n, 0 < (m j).gap (G (t j))) →
      (data.map (Observation.logTerm G)).sum ≤ (data.map (Observation.logTerm F)).sum) :
    let c := cutCount n (F ∘ t) x
    let S := retainedProcess n t m x y₀ r
    IsMinOn S (Set.Icc (-R) R) (cutLocation t y₀ r R c) ∧
      cutLocation t y₀ r R c ∈ Set.Icc (-R) R ∧
      ∀ s, c < cutCount n t (y₀ + r * s) → S (cutLocation t y₀ r R c) < S s :=
  conditional_retainedProcess_switch hF hr hR hlo hhi ht hwin hpositive hx hmax
    (fun _ _ hout _ => Observation.window_logLikelihood_decomposition hout hsep henum)

#print axioms Observation.logTerm_localize
#print axioms Observation.sum_logTerm_localize
#print axioms Observation.window_logLikelihood_decomposition
#print axioms separated_window_switch

end GW.LEANSW
