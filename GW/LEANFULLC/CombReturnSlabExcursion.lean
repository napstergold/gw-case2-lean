import GW.LEANFULLC.CombReturnSlabBridge

/-! The same measurable count and crossing event covers the excursions
of all fits satisfying the initial bounds. -/

open MeasureTheory Set Function

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

theorem comb_return_slab_failure_of_fit_excursion {D : CombDesign} (h : D.allowed)
    {n : ℕ} {w : Sample n} {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hfirst : ∀ j, (visitPair (w j).1).1 < 78/100)
    (hdist : Injective (fun j => (visitPair (w j).1).2))
    (hend : ∀ j, (visitPair (w j).1).2 ≠ 78/100 ∧ (visitPair (w j).1).2 ≠ 869/1000)
    (hpeak : ∀ (j : Fin n) (i : Fin 3),
      combReturnLabel D (w j) = some i → (visitPair (w j).1).1 ∈ combPeakInterval D i)
    (backward : Bool) {u x e₀ B : ℝ} (hx : 0 < x)
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (hB : 0 ≤ B) (hρ : 80*e₀^2 ≤ x/12) (hc : 500*D.peakWidth ≤ 1)
    (herr : ∀ i z, z ∈ combPeakInterval D i → |F z-z| ≤ e₀)
    (hband : Ioc (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)
      ⊆ combCheckpointBand) :
    let y := u + (if backward then (1 : ℝ) else -1)*(3*B+x)
    y ∈ Icc (79/100 : ℝ) (87/100) →
    F (78/100) ≤ y → y < F (869/1000) →
    (∀ i v, v ∈ combCheckpointBand →
      |∫ z, (F z-z)*combReturnForcing D i v y z ∂combCoreLaw i| ≤ B) →
    (if backward then y < F u else F u ≤ y) →
    w ∈ combReturnSlabFailure D backward u x := by
  intro y hy hlo hhi hforce hex
  let l (j : Fin n) := combReturnLabel D (w j)
  let v (j : Fin n) := (combReturnObserved (w j)).1
  have hs (direction : Bool) (cut : ℝ) :
      ∃ r, combReturnSlabOrder direction cut l v r :=
    comb_return_slab_order_exists direction cut l v hdist.injOn
  obtain ⟨r, hr⟩ := hs false 0
  obtain ⟨q, hq⟩ := hs backward (combReturnSlabCut backward u x)
  have hmin := (comb_return_full_rank_test_cut h hF hfirst hdist hend hpeak
    (fun i z hz => (herr i z hz).trans he₁) hr hy hlo hhi).1
  obtain ⟨k, hcount, hscore⟩ :=
    comb_return_slab_likelihood_score D w hF.1.1 backward u x y hr hq hband hex hmin
  by_cases hlow : combReturnSlabCount (combReturnSlabLower backward u x)
      (combReturnSlabUpper backward u x) w ≤ combReturnSlabLevel D n x
  · exact Or.inl hlow
  · have hk : ⌈combReturnSlabLevel D n x⌉₊ ≤ k.val :=
      Nat.ceil_le.2 ((lt_of_not_ge hlow).le.trans hcount)
    apply comb_return_slab_cover_of_prefix_score h hF.1.1 backward hx he₀ he₁ he₂ hB hρ hc
      hq hpeak herr hk hy ?_ hscore
    intro j _
    have hj : q.2 j ∈ combReturnSlabRows backward (combReturnSlabCut backward u x) l v :=
      hq.1 ▸ mem_range_self j
    exact hforce _ _ hj.2.1

/-- On the ordinary product law the same sample event works for
every maximizing interpolation and every test satisfying the
initial bounds. The labels and orders carry no fit dependence. -/
theorem comb_return_slab_excursions_ae {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (n : ℕ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ F ∈ fits w, ∀ backward (u x e₀ B : ℝ),
      0 < x → 0 ≤ e₀ → e₀ ≤ 1/1000 → e₀ ≤ D.peakWidth →
      0 ≤ B → 80*e₀^2 ≤ x/12 → 500*D.peakWidth ≤ 1 →
      (∀ i z, z ∈ combPeakInterval D i → |F z-z| ≤ e₀) →
      Ioc (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)
        ⊆ combCheckpointBand →
      let y := u + (if backward then (1 : ℝ) else -1)*(3*B+x)
      y ∈ Icc (79/100 : ℝ) (87/100) →
      F (78/100) ≤ y → y < F (869/1000) →
      (∀ i v, v ∈ combCheckpointBand →
        |∫ z, (F z-z)*combReturnForcing D i v y z ∂combCoreLaw i| ≤ B) →
      (if backward then y < F u else F u ≤ y) →
      w ∈ combReturnSlabFailure D backward u x := by
  filter_upwards [comb_return_sample_first_before_checkpoint h μ hμ n,
    LEANI2.ae_distinct_visits μ hμ n, comb_return_second_avoids_checkpoints μ hμ n,
    comb_return_retained_peak_ae h μ hμ n] with w hf hd he hp F hF backward u x e₀ B
  have hdist : Injective (fun j => (visitPair (w j).1).2) := fun i j hij => by
    by_contra hne
    exact hd i j hne 1 1 hij
  exact fun hx he₀ he₁ he₂ hB hρ hc herr hband =>
    comb_return_slab_failure_of_fit_excursion h hF hf hdist he hp backward
      hx he₀ he₁ he₂ hB hρ hc herr hband

#print axioms comb_return_slab_failure_of_fit_excursion
#print axioms comb_return_slab_excursions_ae

end

end GW.LEANFULLC
