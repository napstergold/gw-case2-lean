import GW.LEANSW.Switch

/-! The deterministic link from a fitted cut to the threshold events in the GW proof. -/

namespace GW.LEANSW

/-- An occupied interval on the corresponding side of the target suffices to place
the target value of every monotone interpolation on the required side of the test level. -/
theorem interpolation_threshold {n : ℕ} {t : ℕ → ℝ} {F : ℝ → ℝ}
    {x y₀ r R δ : ℝ} (hF : Monotone F) (hr : 0 < r) (hR : 0 ≤ R)
    (ht : StrictMonoOn t (Set.Iio n))
    (hwin : ∀ j < n, y₀ - r * R < t j ∧ t j < y₀ + r * R) :
    let u := cutLocation t y₀ r R (cutCount n (F ∘ t) x)
    ((∃ j < n, t j ∈ Set.Icc y₀ (y₀ + r * δ)) → δ < u → F y₀ ≤ x) ∧
      ((∃ j < n, t j ∈ Set.Icc (y₀ - r * δ) y₀) → u < -δ → x < F y₀) := by
  classical
  intro u
  have hf : MonotoneOn (F ∘ t) (Set.Iio n) := fun _ ha _ hb hab =>
    hF (ht.monotoneOn ha hb hab)
  have hrep : cutCount n t (y₀ + r * u) = cutCount n (F ∘ t) x :=
    (cutLocation_represents hr hR (cutCount_le n (F ∘ t) x) ht hwin).2
  have hfilter :
      (Finset.range n).filter (fun j => t j ≤ y₀ + r * u) =
        (Finset.range n).filter (fun j => (F ∘ t) j ≤ x) := by
    rw [filter_eq_range_cutCount ht.monotoneOn, filter_eq_range_cutCount hf, hrep]
  have hcut {j : ℕ} (hj : j < n) : t j ≤ y₀ + r * u ↔ F (t j) ≤ x := by
    have hm := Finset.ext_iff.mp hfilter j
    simpa only [Finset.mem_filter, Finset.mem_range, hj, true_and] using hm
  constructor
  · rintro ⟨j, hj, hloc⟩ hu
    have hcoord := add_lt_add_left (mul_lt_mul_of_pos_left hu hr) y₀
    exact (hF hloc.1).trans ((hcut hj).mp (hloc.2.trans hcoord.le))
  · rintro ⟨j, hj, hloc⟩ hu
    have hcoord : y₀ + r * u < y₀ - r * δ := by
      simpa only [mul_neg, sub_eq_add_neg] using
        add_lt_add_left (mul_lt_mul_of_pos_left hu hr) y₀
    have hlevel : x < F (t j) :=
      lt_of_not_ge fun h => (not_le_of_gt (hcoord.trans_le hloc.1)) ((hcut hj).mpr h)
    exact hlevel.trans_le (hF hloc.2)

/-- The fitted cut for the full objective minimizes the actual marked score sum
when fixing the exterior gives the stated separable log likelihood. -/
theorem conditional_retainedProcess_switch {n : ℕ} {t : ℕ → ℝ} {F : ℝ → ℝ}
    {m : ℕ → Mark} {objective : (ℝ → ℝ) → ℝ} {constant x y₀ r R : ℝ}
    (hF : Monotone F) (hr : 0 < r) (hR : 0 ≤ R)
    (hlo : F (y₀ - r * R) ≤ x) (hhi : x < F (y₀ + r * R))
    (ht : StrictMonoOn t (Set.Iio n))
    (hwin : ∀ j < n, t j ∈ Set.Ioo (y₀ - r * R) (y₀ + r * R))
    (hpositive : ∀ j < n, 0 < (m j).gap (F (t j)))
    (hx : ∀ j < n, 0 < (m j).gap x)
    (hmax : ∀ G, Monotone G → Set.EqOn G F (Set.Ioo (y₀ - r * R) (y₀ + r * R))ᶜ →
      (∀ j < n, 0 < (m j).gap (G (t j))) → objective G ≤ objective F)
    (hseparable : ∀ G, Monotone G → Set.EqOn G F (Set.Ioo (y₀ - r * R) (y₀ + r * R))ᶜ →
      (∀ j < n, 0 < (m j).gap (G (t j))) →
      objective G = constant + ∑ j ∈ Finset.range n, (m j).logTerm (G (t j))) :
    let c := cutCount n (F ∘ t) x
    let S := retainedProcess n t m x y₀ r
    IsMinOn S (Set.Icc (-R) R) (cutLocation t y₀ r R c) ∧
      cutLocation t y₀ r R c ∈ Set.Icc (-R) R ∧
      ∀ s, c < cutCount n t (y₀ + r * s) → S (cutLocation t y₀ r R c) < S s := by
  have hab : y₀ - r * R ≤ y₀ + r * R := by linarith [mul_nonneg hr.le hR]
  have hf : Admissible n (F (y₀ - r * R)) (F (y₀ + r * R)) (F ∘ t) :=
    ⟨fun _ ha _ hb hab => hF (ht.monotoneOn ha hb hab),
      fun j hj => ⟨hF (hwin j hj).1.le, hF (hwin j hj).2.le⟩⟩
  exact retainedProcess_switch hlo hhi hr hR hf hpositive hx
    (conditional_optimality hF hab ht hwin hpositive hmax hseparable) ht hwin

#print axioms interpolation_threshold
#print axioms conditional_retainedProcess_switch

end GW.LEANSW
