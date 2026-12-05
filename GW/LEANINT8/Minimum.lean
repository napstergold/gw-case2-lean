import GW.LEANG2.Switch

/-! The sample score is finite-valued, including on incomplete cut sets. -/

open Set

namespace GW.LEANINT8

open LEANG2

private theorem finite_prefix_range (rows : List (ℝ × LEANSW.Mark))
    (x y r : ℝ) :
    (Set.range (fun s : ℝ =>
      (rows.map (fun tm => if tm.1 ≤ y + r * s then tm.2.score x else 0)).sum)).Finite := by
  classical
  induction rows with
  | nil => simp
  | cons tm rows ih =>
    let tail := fun s : ℝ =>
      (rows.map (fun m => if m.1 ≤ y + r * s then m.2.score x else 0)).sum
    apply ((ih.image (fun v => tm.2.score x + v)).union ih).subset
    rintro _ ⟨s, rfl⟩
    simp only [List.map_cons, List.sum_cons, Set.mem_union]
    split_ifs with h
    · exact Or.inl ⟨tail s, ⟨s, rfl⟩, rfl⟩
    · exact Or.inr ⟨s, zero_add _ |>.symm⟩

/-- A finite sample score attains its infimum on every nonempty set of
cuts, since its range is finite. -/
theorem exists_score_minimizer (data : List LEANSW.Observation) (F : ℝ → ℝ)
    (x y r R : ℝ) {W : Set ℝ} (hW : W.Nonempty) :
    ∃ t ∈ W, sampleScore data F x y r R t =
      sInf (sampleScore data F x y r R '' W) := by
  classical
  let raw := sampleScore data F x y r R
  have hfinite : (raw '' W).Finite := by
    let rows := data.filterMap (LEANSW.Observation.localize (Ioo (y - r * R) (y + r * R)) F)
    refine ((finite_prefix_range rows x y r).image (r * ·)).subset ?_
    rintro _ ⟨s, _, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩
  obtain ⟨v, ⟨t, ht, rfl⟩, hmin⟩ :=
    Set.exists_min_image (raw '' W) id hfinite (hW.image raw)
  exact ⟨t, ht, (IsLeast.csInf_eq ⟨mem_image_of_mem raw ht, hmin⟩).symm⟩

#print axioms exists_score_minimizer

end GW.LEANINT8
