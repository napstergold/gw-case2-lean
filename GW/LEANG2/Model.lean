import GW.LEANG2.Switch
import GW.LEANMIX.Reduction

/-! Connect the finite switch to the compact-design maximizing fibre. -/

open Set
open scoped BigOperators ENNReal

namespace GW.LEANG2

open LEANSW LEANMIX

private def ofCell : Cell → Observation
  | .inl u => .left u
  | .inr (.inl (u, v)) => .middle u v
  | .inr (.inr v) => .right v

private theorem mass_ofCell (F : ℝ → ℝ) (c : Cell) :
    mass F (ofCell c) = cellMass F c := by
  rcases c with u | (⟨u, v⟩ | v) <;> rfl

/-- The actual informative cell of each observed case-2 schedule. -/
def observations {n : ℕ} (sample : (Fin n → Schedule 1 × Fin 3)) : List Observation :=
  List.ofFn (fun i => ofCell (occupied (sample i).1 (sample i).2))

private theorem observations_prod {n : ℕ} (sample : (Fin n → Schedule 1 × Fin 3)) (F : ℝ → ℝ) :
    ((observations sample).map (mass F)).prod = fullLikelihood (fun _ => 1) sample F := by
  simp [observations, List.map_ofFn, List.prod_ofFn, Function.comp_def, mass_ofCell,
    fullLikelihood]

private theorem ordered_observations {n : ℕ} {sample : (Fin n → Schedule 1 × Fin 3)} {u v : ℝ}
    (hm : Observation.middle u v ∈ observations sample) : u < v := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
  rcases hs : sample i with ⟨schedule, cell⟩
  change ofCell (occupied (sample i).1 (sample i).2) = .middle u v at hi
  rw [hs] at hi
  fin_cases cell
  · simp [ofCell] at hi
  · have hcell := occupied_middle schedule (0 : Fin 1)
    have h := schedule.property.1 (show (0 : Fin 2) < 1 by decide)
    change occupied schedule (1 : Fin 3) = .inr (.inl (schedule.val 0, schedule.val 1)) at hcell
    change ofCell (occupied schedule (1 : Fin 3)) = .middle u v at hi
    rw [hcell] at hi
    simp only [ofCell, Observation.middle.injEq] at hi
    exact hi.1 ▸ hi.2 ▸ h
  · have hcell := occupied_last schedule
    change occupied schedule (2 : Fin 3) = .inr (.inr (schedule.val 1)) at hcell
    change ofCell (occupied schedule (2 : Fin 3)) = .middle u v at hi
    simp [hcell, ofCell] at hi

private theorem positive_mass_of_fit {n : ℕ} {sample : (Fin n → Schedule 1 × Fin 3)} {F : ℝ → ℝ}
    (hfit : ValidCDF F ∧ ∀ G, ValidCDF G →
      fullLikelihood (fun _ => 1) sample G ≤ fullLikelihood (fun _ => 1) sample F)
    {o : Observation} (ho : o ∈ observations sample) : 0 < mass F o := by
  have hid (i : Fin n) : 0 < cellMass id (occupied (sample i).1 (sample i).2) := by
    rcases hs : sample i with ⟨schedule, cell⟩
    dsimp only
    fin_cases cell
    · simpa [cellMass] using (schedule.property.2 0).1
    · have h := schedule.property.1 (show (0 : Fin 2) < 1 by decide)
      change 0 < cellMass id (occupied schedule (1 : Fin 3))
      rw [show occupied schedule (1 : Fin 3) = .inr (.inl (schedule.val 0, schedule.val 1))
        from occupied_middle schedule (0 : Fin 1)]
      exact sub_pos.mpr h
    · change 0 < cellMass id (occupied schedule (2 : Fin 3))
      rw [show occupied schedule (2 : Fin 3) = .inr (.inr (schedule.val 1))
        from occupied_last schedule]
      exact sub_pos.mpr (schedule.property.2 1).2
  have hl : 0 < fullLikelihood (fun _ => 1) sample F :=
    (Finset.prod_pos (fun i _ => hid i)).trans_le (hfit.2 id validCDF_id)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
  change 0 < mass F (ofCell (occupied (sample i).1 (sample i).2))
  rw [mass_ofCell]
  refine lt_of_le_of_ne (cellMass_nonneg hfit.1 _ _) (Ne.symm ?_)
  intro hz
  exact hl.ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz)

private theorem valid_of_replacement {F G : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hF : ValidCDF F) (hG : Monotone G) (hout : EqOn G F (Ioo a b)ᶜ) : ValidCDF G := by
  refine ⟨hG, fun t ht => ?_⟩
  by_cases hwin : t ∈ Ioo a b
  · have hGa : G a = F a := hout (fun h => lt_irrefl _ h.1)
    have hGb : G b = F b := hout (fun h => lt_irrefl _ h.2)
    exact ⟨(hF.2 a ha).1.trans (hGa ▸ hG hwin.1.le),
      (hGb ▸ hG hwin.2.le).trans (hF.2 b hb).2⟩
  · rw [hout hwin]
    exact hF.2 t ht

/-- The compact-design product maximizers provide the switch inputs on every
good case-2 sample. The bound has the
extended nonnegative form supplied by the exterior-majorant interface. -/
theorem compact_switch_inputs_on_good {n : ℕ} {sample : (Fin n → Schedule 1 × Fin 3)}
    {fits : Set (ℝ → ℝ)} {x y₀ r R δ ξ : ℝ} {M : ℝ≥0∞} {oracle : ℝ → ℝ}
    (hfit : ∀ F ∈ fits, ValidCDF F ∧ ∀ G, ValidCDF G →
      fullLikelihood (fun _ => 1) sample G ≤ fullLikelihood (fun _ => 1) sample F)
    (ha : y₀ - r * R ∈ Ioo (0 : ℝ) 1) (hb : y₀ + r * R ∈ Ioo (0 : ℝ) 1)
    (good : GoodWindow (observations sample) (fits) x y₀ r R δ)
    (exterior : ∀ F ∈ fits, ∀ s ∈ Icc (-R) R,
      ENNReal.ofReal |sampleScore (observations sample) F x y₀ r R s - oracle s| ≤ M)
    (hξ : 0 ≤ ξ) (tolerance : M ≤ ENNReal.ofReal ξ) :
    δ ≤ R ∧ ∀ F ∈ fits, ∃ h : LEANINT.SeparatedFit F x y₀ r R δ,
      ∀ s ∈ Icc (-R) R,
        |retainedProcess h.count h.coord h.mark x y₀ r s - oracle s| ≤ ξ := by
  apply switch_inputs_on_good good (fun _ _ => ordered_observations)
    (fun F hF => (hfit F hF).1.1) (fun F hF _ ho => positive_mass_of_fit (hfit F hF) ho) ?_ ?_ le_rfl
  · intro F hF G hG hout
    rw [observations_prod, observations_prod]
    exact (hfit F hF).2 G (valid_of_replacement ha hb (hfit F hF).1 hG hout)
  · intro F hF s hs
    exact (ENNReal.ofReal_le_ofReal_iff hξ).mp ((exterior F hF s hs).trans tolerance)

#print axioms compact_switch_inputs_on_good

end GW.LEANG2
