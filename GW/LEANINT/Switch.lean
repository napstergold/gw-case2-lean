import GW.LEANBP.Assembly
import GW.LEANSW.Separation

/-! The sample-wise interface from the separated likelihood to the oracle gaps. -/

set_option autoImplicit false

open Set

namespace GW.LEANINT

/-- Data and good-event conditions for one fitted representative in a window.
The localized marks can depend on the exterior of that representative. -/
structure SeparatedFit (F : ℝ → ℝ) (x y₀ r R δ : ℝ) where
  data : List LEANSW.Observation
  count : ℕ
  coord : ℕ → ℝ
  mark : ℕ → LEANSW.Mark
  mono : Monotone F
  radius : 0 < r
  window : 0 ≤ R
  lower : F (y₀ - r * R) ≤ x
  upper : x < F (y₀ + r * R)
  sorted : StrictMonoOn coord (Iio count)
  inside : ∀ j < count, coord j ∈ Ioo (y₀ - r * R) (y₀ + r * R)
  separated : ∀ obs ∈ data, obs.separated (Ioo (y₀ - r * R) (y₀ + r * R))
  enumerated : (data.filterMap
    (LEANSW.Observation.localize (Ioo (y₀ - r * R) (y₀ + r * R)) F)).Perm
      (List.ofFn (fun j : Fin count => (coord j, mark j)))
  positive : ∀ j < count, 0 < (mark j).gap (F (coord j))
  positiveAtLevel : ∀ j < count, 0 < (mark j).gap x
  maximal : ∀ G, Monotone G → EqOn G F (Ioo (y₀ - r * R) (y₀ + r * R))ᶜ →
    (∀ j < count, 0 < (mark j).gap (G (coord j))) →
    (data.map (LEANSW.Observation.logTerm G)).sum ≤
      (data.map (LEANSW.Observation.logTerm F)).sum
  occupiedRight : ∃ j < count, coord j ∈ Icc y₀ (y₀ + r * δ)
  occupiedLeft : ∃ j < count, coord j ∈ Icc (y₀ - r * δ) y₀

/-- A strict oracle gap on either comparison interval forces the corresponding
threshold inequality for a maximizing fit. -/
theorem threshold_of_oracle_gap {F oracle : ℝ → ℝ} {x y₀ r R δ ξ : ℝ}
    (h : SeparatedFit F x y₀ r R δ) (hδ : δ ≤ R)
    (close : ∀ s ∈ Icc (-R) R,
      |LEANSW.retainedProcess h.count h.coord h.mark x y₀ r s - oracle s| ≤ ξ) :
    (2 * ξ < sInf (oracle '' Icc (-R) δ) - sInf (oracle '' Icc (-R) R) → F y₀ ≤ x) ∧
    (2 * ξ < sInf (oracle '' Icc (-δ) R) - sInf (oracle '' Icc (-R) R) → x < F y₀) := by
  let cut := LEANSW.cutLocation h.coord y₀ r R (LEANSW.cutCount h.count (F ∘ h.coord) x)
  obtain ⟨hmin, hcut, _⟩ := LEANSW.separated_window_switch h.mono h.radius h.window
    h.lower h.upper h.sorted h.inside h.separated h.enumerated h.positive
    h.positiveAtLevel h.maximal
  have hmin' : ∀ s ∈ Icc (-R) R, LEANSW.retainedProcess h.count h.coord h.mark x y₀ r cut ≤
    LEANSW.retainedProcess h.count h.coord h.mark x y₀ r s := hmin
  have hcut' : cut ∈ Icc (-R) R := hcut
  have hinterp := LEANSW.interpolation_threshold (x := x) (δ := δ) h.mono h.radius h.window
    h.sorted (fun j hj => ⟨(h.inside j hj).1, (h.inside j hj).2⟩)
  constructor
  · intro gap
    apply hinterp.1 h.occupiedRight
    exact lt_of_not_ge fun hle =>
      (LEANBP.oracle_gap_excludes hcut' hmin' close
        (Icc_subset_Icc le_rfl hδ) gap) ⟨hcut'.1, hle⟩
  · intro gap
    apply hinterp.2 h.occupiedLeft
    exact lt_of_not_ge fun hle =>
      (LEANBP.oracle_gap_excludes hcut' hmin' close
        (Icc_subset_Icc (neg_le_neg hδ) le_rfl) gap) ⟨hle, hcut'.2⟩

#print axioms threshold_of_oracle_gap

end GW.LEANINT
