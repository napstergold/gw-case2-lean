import GW.LEANG1.Design

/-! Reflection of the ordinary likelihood and the full maximizing fibre. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace GW.LEANH4

open LEANG1 LEANMIX

private def mass (F : ℝ → ℝ) (o : Observation) : ℝ := cellMass F (reduce o)

private def reflectSchedule (v : Schedule 1) : Schedule 1 :=
  ⟨fun j => 1 - v.val j.rev,
    fun _ _ hj => sub_lt_sub_left (v.property.1 (Fin.rev_lt_rev.mpr hj)) 1,
    fun j => ⟨sub_pos.mpr (v.property.2 j.rev).2,
      by change 1 - v.val j.rev < 1; linarith [(v.property.2 j.rev).1]⟩⟩

/-- Reverse the visits and exchange the two tail marks. -/
def reflectObservation (o : Observation) : Observation := (reflectSchedule o.1, o.2.rev)

/-- Reflection acts on monotone interpolations of the grid values. -/
def reflectFit (F : ℝ → ℝ) (x : ℝ) : ℝ := 1 - F (1 - x)

private theorem valid_reflect {F : ℝ → ℝ} (hF : ValidCDF F) : ValidCDF (reflectFit F) := by
  refine ⟨fun _ _ hab => sub_le_sub_left (hF.1 (sub_le_sub_left hab 1)) 1, ?_⟩
  intro x hx
  obtain ⟨hl, hr⟩ := hF.2 (1 - x) ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  exact ⟨by unfold reflectFit; linarith, by unfold reflectFit; linarith⟩

private theorem reflect_involutive (F : ℝ → ℝ) : reflectFit (reflectFit F) = F := by
  funext x
  simp [reflectFit]

private theorem reflect_mass (F : ℝ → ℝ) (o : Observation) :
    mass (reflectFit F) (reflectObservation o) = mass F o := by
  have hlast (v : Schedule 1) : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) :=
    occupied_last v
  have hmid (v : Schedule 1) : occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) :=
    occupied_middle v 0
  obtain ⟨v, j⟩ := o
  fin_cases j <;>
    simp [mass, reduce, reflectFit, reflectObservation, hlast, hmid, cellMass,
      reflectSchedule, show (0 : Fin 2).rev = 1 by decide, show (1 : Fin 2).rev = 0 by decide]

theorem reflect_likelihood {n : ℕ} (s : Sample n) (F : ℝ → ℝ) :
    fullLikelihood (fun _ => 1) (reflectObservation ∘ s) (reflectFit F) =
      fullLikelihood (fun _ => 1) s F :=
  Finset.prod_congr rfl fun i _ => reflect_mass F (s i)

theorem reflect_mem_fits {n : ℕ} {s : Sample n} {F : ℝ → ℝ}
    (hF : F ∈ fits s) : reflectFit F ∈ fits (reflectObservation ∘ s) := by
  refine ⟨valid_reflect hF.1, fun G hG => ?_⟩
  rw [← reflect_involutive G, reflect_likelihood, reflect_likelihood]
  exact hF.2 _ (valid_reflect hG)

private theorem measurable_reflectObservation : Measurable reflectObservation := by
  have hs : Measurable reflectSchedule := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro j
    exact measurable_const.sub (measurable_visit j.rev)
  exact (hs.comp measurable_fst).prodMk
    ((measurable_of_countable (fun i : Fin 3 => i.rev)).comp measurable_snd)

/-- Apply the reflection to each observed pair and mark. -/
def reflectSample {n : ℕ} (s : Sample n) : Sample n := reflectObservation ∘ s

private theorem measurable_reflectSample {n : ℕ} : Measurable (@reflectSample n) :=
  measurable_pi_lambda _ (fun i => measurable_reflectObservation.comp (measurable_pi_apply i))

/-- Samples on which some maximizing interpolation is below the threshold
at the midpoint. -/
def lowerFailure (n : ℕ) (threshold : ℝ) : Set (Sample n) :=
  {s | ∃ F ∈ fits s, F (1 / 2) ≤ threshold}

private theorem lowerFailure_measurable (n : ℕ) (threshold : ℝ) :
    MeasurableSet (lowerFailure n threshold) :=
  measurableSet_someBelow (by norm_num) threshold

/-- Two lower-tail estimates, for the original and reflected row laws,
give the uniform two-sided conclusion over the full maximizing fibre. -/
theorem collapse_of_reflected_tails (P : (n : ℕ) → Measure (Sample n))
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (hleft : ∀ ε > 0, Tendsto
      (fun n => P n (lowerFailure n (1 / 2 - ε / a n))) atTop (𝓝 0))
    (hright : ∀ ε > 0, Tendsto
      (fun n => ((P n).map reflectSample) (lowerFailure n (1 / 2 - ε / a n))) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto
      (fun n => P n {s | ∃ F ∈ fits s, ε ≤ |a n * (F (1 / 2) - 1 / 2)|}) atTop (𝓝 0) := by
  intro ε hε
  have hsum := (hleft ε hε).add (hright ε hε)
  simp only [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall (fun _ => zero_le _)) ?_
  filter_upwards [ha] with n hn
  let L := lowerFailure n (1 / 2 - ε / a n)
  let R := reflectSample ⁻¹' L
  have hR : (P n).map reflectSample L = P n R :=
    Measure.map_apply measurable_reflectSample (lowerFailure_measurable _ _)
  rw [hR]
  apply (measure_mono (t := L ∪ R) ?_).trans (measure_union_le _ _)
  rintro s ⟨F, hF, herr⟩
  rw [abs_mul, abs_of_pos hn, mul_comm] at herr
  rcases le_abs.mp ((div_le_iff₀ hn).2 herr) with h | h
  · exact Or.inr ⟨reflectFit F, reflect_mem_fits hF, by
      have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [reflectFit, he]
      linarith⟩
  · exact Or.inl ⟨F, hF, by linarith⟩

#print axioms reflect_likelihood
#print axioms reflect_mem_fits
#print axioms collapse_of_reflected_tails

end GW.LEANH4
