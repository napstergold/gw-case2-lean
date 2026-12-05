import GW.LEANFBALL2.Exterior

/-! Center the signed fitted score on preliminary dyadic parents using the
rectangle event shared with the oracle and the short-count bound. -/

open MeasureTheory Set
open scoped BigOperators

namespace GW.LEANFBALL2

open LEANG1 LEANMIX LEANFBALL FG_GWC4 LEANBRK

noncomputable section

/-- The global level-set lemma accepts bounded levels on all of ℝ. Clipping
away from the prefix preserves the score on each eligible marked cell. -/
private def boundedComparisonLevel (y Δ t : ℝ) : ℝ :=
  min (y+2*Δ) (max (y-2*Δ) (comparisonLevel y Δ t))

private theorem boundedComparisonLevel_eq {y Δ c t : ℝ} (hΔ : 0 < Δ)
    (ht : t ∈ preliminaryPrefix y Δ c) :
    boundedComparisonLevel y Δ t = comparisonLevel y Δ t := by
  have h := ht.1
  unfold comparisonWindow at h
  unfold boundedComparisonLevel comparisonLevel
  rw [max_eq_right (by linarith [h.1]),min_eq_right (by linarith [h.2])]

/-- The local and coarse dyadic zones use the same squared-radius cell mass
bound. The fit envelope can be chosen separately for each zone. -/
theorem preliminary_centered_dyadic (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {row : Sample n} {U y Δ c m d : ℝ}
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hΔ : 0 < Δ) (hm : 0 ≤ m) (hbuf : 8*(2*Δ+m) ≤ d)
    (upper : Bool) (V : ℕ → Set ℝ) (hV : ∀ k, (V k).OrdConnected) (K : ℕ)
    (hside : (∀ k, V k ⊆ Icc (y+d*2^k) (y+2*(d*2^k))) ∨
      (∀ k, V k ⊆ Icc (y-2*(d*2^k)) (y-d*2^k)))
    {F : ℝ → ℝ} (hF : Monotone F) (herr : ∀ k < K, ∀ v ∈ V k, |F v-v| ≤ m) :
    ∑ k ∈ Finset.range K, |LEANEMP.centeredCount (observationLaw μ id) row
      (cellScore upper (preliminaryPrefix y Δ c) (V k) F (comparisonLevel y Δ))| ≤
      11*Real.sqrt (U*m*n*(10*M*Δ)/d)+18*U/d := by
  letI := observationLaw_probability μ validCDF_id
  let S := preliminaryPrefix y Δ c
  let w := boundedComparisonLevel y Δ
  have hd : 0 < d := by linarith
  have hS : S.OrdConnected := ordConnected_Ico.inter ordConnected_Iic
  have hw : Monotone w := fun t u htu =>
    min_le_min le_rfl (max_le_max le_rfl (by unfold comparisonLevel; linarith))
  have hwB (t : ℝ) : |w t-y| ≤ 2*Δ := by
    unfold w boundedComparisonLevel
    refine abs_le.mpr ⟨?_, ?_⟩
    · have H := le_min (show y-2*Δ ≤ y+2*Δ by linarith)
        (le_max_left (y-2*Δ) (comparisonLevel y Δ t))
      linarith
    · linarith only [min_le_left (y+2*Δ) (max (y-2*Δ) (comparisonLevel y Δ t))]
  have hmass (k : ℕ) (_ : k < K) :
      (observationLaw μ id).real (eligible upper S (V k)) ≤ (10*M*Δ)*(d*2^k)^2 := by
    let Dk := d*2^k
    have hdk : d ≤ Dk := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    have hdk₀ : 0 ≤ Dk := hd.le.trans hdk
    have hs : S ⊆ Icc (y-Δ/8) (y+3*Δ) := fun _ ht => ⟨ht.1.1,ht.1.2.le⟩
    have hr (v₀ v₁ : ℝ) (hV' : V k ⊆ Icc v₀ v₁)
        (hlen : v₁-v₀ = Dk)
        (hVdist : ∀ v ∈ Icc v₀ v₁, |v-y| ≤ 2*Dk) :
        (observationLaw μ id).real (eligible upper S (V k)) ≤ 10*M*Δ*Dk^2 := by
      have H := eligible_mass_le μ hJ hμ hM₀ hM upper
        (by linarith : y-Δ/8 ≤ y+3*Δ) (show v₀ ≤ v₁ by linarith)
        (show 0 ≤ 3*Dk by positivity) hs hV'
        (fun t ht v hv => by
          refine (abs_sub_le v y t).trans ?_
          rw [abs_sub_comm y t]
          have htd : |t-y| ≤ Dk :=
            abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
          linarith only [hVdist v hv, htd])
      rw [hlen] at H
      refine H.trans ?_
      have h₀ : 0 ≤ M*Δ*Dk^2 := by positivity
      linarith only [h₀, show M*(3*Dk)*((y+3*Δ-(y-Δ/8))*Dk) =
        (75/8)*(M*Δ*Dk^2) by ring]
    rcases hside with h | h
    · refine hr (y+Dk) (y+2*Dk) (h k) (by ring) (fun v hv => ?_)
      change y+Dk ≤ v ∧ v ≤ y+2*Dk at hv
      exact abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    · refine hr (y-2*Dk) (y-Dk) (h k) (by ring) (fun v hv => ?_)
      change y-2*Dk ≤ v ∧ v ≤ y-Dk at hv
      exact abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hclip (k : ℕ) : cellScore upper S (V k) F (comparisonLevel y Δ) =
      cellScore upper S (V k) F w := by
    classical
    funext o
    unfold cellScore
    by_cases ho : o ∈ eligible upper S (V k)
    · rw [indicator_of_mem ho, indicator_of_mem ho]
      exact congrArg (fun x : ℝ => (x-F (visits upper o).2)⁻¹ -
        (x-(visits upper o).2)⁻¹) (boundedComparisonLevel_eq hΔ ho.2.1).symm
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho]
  change ∑ k ∈ Finset.range K, |LEANEMP.centeredCount (observationLaw μ id) row
      (cellScore upper S (V k) F (comparisonLevel y Δ))| ≤ _
  simp_rw [hclip]
  exact centered_dyadic (observationLaw μ id) row hU hrect upper hS V hV hF hw K
    hm hd hbuf (by positivity) hwB hside herr hmass

#print axioms preliminary_centered_dyadic

end
end GW.LEANFBALL2
