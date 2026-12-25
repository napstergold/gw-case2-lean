import GW.LEANFULLA.ExteriorRows
import GW.LEANFBALL2.Centered

/-! The true middle-mark cell masses on the dyadic exterior bands. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 FG_GWC4 LEANBRK
open private boundedComparisonLevel boundedComparisonLevel_eq from GW.LEANFBALL2.Centered

/-- An oriented mixed middle cell has mass bounded by the density cap,
the gap cap and the area of its enclosing rectangle. -/
theorem mixed_eligible_mass_le (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {S V : Set ℝ} {s₀' s₁' v₀ v₁ D : ℝ}
    (hs : s₀' ≤ s₁') (hv : v₀ ≤ v₁) (hD : 0 ≤ D)
    (hS : S ⊆ Icc s₀' s₁') (hV : V ⊆ Icc v₀ v₁)
    (hdist : ∀ t ∈ Icc s₀' s₁', ∀ v ∈ Icc v₀ v₁, |v-t| ≤ D) :
    (exteriorLaw μ).real (eligible upper S V) ≤ M*D*((s₁'-s₀')*(v₁-v₀)) := by
  let P := exteriorLaw μ
  let A : Set (ℝ × ℝ) :=
    if upper then Icc v₀ v₁ ×ˢ Icc s₀' s₁' else Icc s₀' s₁' ×ˢ Icc v₀ v₁
  let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ A
  have hA : MeasurableSet A := by
    cases upper <;> exact measurableSet_Icc.prod measurableSet_Icc
  have ht : Measurable LEANJ4A.tagged :=
    measurable_snd.prodMk (visitPair_embedding.measurable.comp measurable_fst)
  have hsub : eligible upper S V ⊆ LEANJ4A.tagged ⁻¹' R := by
    intro o ho
    obtain ⟨hm,hx,hy⟩ := ho
    cases upper
    · exact ⟨hm, hS hx, hV hy⟩
    · exact ⟨hm, hV hy, hS hx⟩
  refine (measureReal_mono (μ := P) hsub).trans ?_
  rw [← map_measureReal_apply ht ((measurableSet_singleton _).prod hA),
    exteriorLaw_middle_mass μ hA]
  cases upper
  · change ((cellLaw μ).map taggedCell).real ({(1 : Fin 3)} ×ˢ
      (Icc s₀' s₁' ×ˢ Icc v₀ v₁)) ≤ _
    rw [← mul_assoc]
    exact mixed_middle_rectangle_mass μ hbase hJ hs hv hM₀ hD
      (fun p hp => ⟨hM p hp.1, (le_abs_self _).trans (hdist _ hp.2.1 _ hp.2.2)⟩)
  · change ((cellLaw μ).map taggedCell).real ({(1 : Fin 3)} ×ˢ
      (Icc v₀ v₁ ×ˢ Icc s₀' s₁')) ≤ _
    rw [mul_comm (s₁'-s₀'), ← mul_assoc]
    exact mixed_middle_rectangle_mass μ hbase hJ hv hs hM₀ hD
      (fun p hp => ⟨hM p hp.1, (le_abs_self _).trans
        ((abs_sub_comm _ _).trans_le (hdist _ hp.2.2 _ hp.2.1))⟩)

/-- The local and coarse dyadic zones use the same squared-radius cell mass
bound. The fit envelope can be chosen separately for each zone. -/
theorem mixed_preliminary_centered_dyadic {μ : Design} [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} {cells : CellSample n} {row : LEANG1.Sample n} (hrow : reduce ∘ row = cells)
    {y Δ c m d : ℝ} (hrect : RectangleCounts μ cells)
    (hΔ : 0 < Δ) (hm : 0 ≤ m) (hbuf : 8*(2*Δ+m) ≤ d)
    (upper : Bool) (V : ℕ → Set ℝ) (hV : ∀ k, (V k).OrdConnected) (K : ℕ)
    (hside : (∀ k, V k ⊆ Icc (y+d*2^k) (y+2*(d*2^k))) ∨
      (∀ k, V k ⊆ Icc (y-2*(d*2^k)) (y-d*2^k)))
    {F : ℝ → ℝ} (hF : Monotone F) (herr : ∀ k < K, ∀ v ∈ V k, |F v-v| ≤ m) :
    let U := 20 * Real.log ((n:ℝ)+1)
    ∑ k ∈ Finset.range K, |LEANEMP.centeredCount (exteriorLaw μ) row
      (cellScore upper (preliminaryPrefix y Δ c) (V k) F (comparisonLevel y Δ))| ≤
      11*Real.sqrt (U*m*n*(10*M*Δ)/d)+18*U/d := by
  intro U
  have hU : 0 ≤ U := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hcounts := mixed_exterior_eligible_counts hrect hrow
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
      (exteriorLaw μ).real (eligible upper S (V k)) ≤ (10*M*Δ)*(d*2^k)^2 := by
    let Dk := d*2^k
    have hdk : d ≤ Dk := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    have hdk₀ : 0 ≤ Dk := hd.le.trans hdk
    have hs : S ⊆ Icc (y-Δ/8) (y+3*Δ) := fun _ ht => ⟨ht.1.1,ht.1.2.le⟩
    have hr (v₀ v₁ : ℝ) (hV' : V k ⊆ Icc v₀ v₁)
        (hlen : v₁-v₀ = Dk)
        (hVdist : ∀ v ∈ Icc v₀ v₁, |v-y| ≤ 2*Dk) :
        (exteriorLaw μ).real (eligible upper S (V k)) ≤ 10*M*Δ*Dk^2 := by
      have H := mixed_eligible_mass_le μ hJ hbase hM₀ hM upper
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
  change ∑ k ∈ Finset.range K, |LEANEMP.centeredCount (exteriorLaw μ) row
      (cellScore upper S (V k) F (comparisonLevel y Δ))| ≤ _
  simp_rw [hclip]
  exact centered_dyadic (exteriorLaw μ) row hU hcounts upper hS V hV hF hw K
    hm hd hbuf (by positivity) hwB hside herr hmass


#print axioms mixed_eligible_mass_le
#print axioms mixed_preliminary_centered_dyadic

end GW.LEANFULLA
