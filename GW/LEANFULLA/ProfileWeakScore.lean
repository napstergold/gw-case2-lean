import GW.LEANFULLA.AnchorScore

/-! The two-sided weak score for directions that preserve the true pin. -/

open Filter Function MeasureTheory Set
open scoped Topology Classical

noncomputable section

namespace GW.LEANFULLA

open LEANMIX (cellMass reducedLikelihood)
open LEANK1B (weakScore dividedDifference dividedDifference_secant)
open private dividedDifference_bound from GW.LEANK1B.WeakScore
open private perturb_cell from GW.LEANFULLA.WeakScore

/-- A perturbation of the fitted risks gives zero score at a pinned
maximum when the test vanishes at both endpoints and at the pin. -/
theorem pinned_sample_weak_score_zero {n : ℕ} {row : CellSample n} {F φ : ℝ → ℝ}
    {y K : ℝ} {D : ℝ → ℝ → ℝ} (hF : IsCDF F) (hy : F y = y)
    (hmax : ∀ G, IsCDF G → G y = y → reducedLikelihood row G ≤ reducedLikelihood row F)
    (hsup : F ∈ superlevel row) (hl : ∀ i, row i ∈ legalCells)
    (hφ : Continuous φ) (h₀ : φ 0 = 0) (h₁ : φ 1 = 0) (hpin : φ y = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u) * D u v)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |D u v| ≤ K) :
    ∑ i, weakScore D F (row i) = 0 := by
  let G (t x : ℝ) := F x + t * φ (F x)
  have hGy (t : ℝ) : G t y = y := by simp [G, hy, hpin]
  have hg (t : ℝ) (ht : |t| * K < 1) : IsCDF (G t) := by
    have hr (x : ℝ) : F x ∈ Icc (0 : ℝ) 1 :=
      ⟨le_of_tendsto hF.2.2.1 ((eventually_le_atBot x).mono fun _ hx => hF.1 hx),
        ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop x).mono fun _ hx => hF.1 hx)⟩
    let q (u : ℝ) := u + t * φ u
    have hq : Continuous q := continuous_id.add (continuous_const.mul hφ)
    refine ⟨?_, fun x => hq.continuousAt.comp_continuousWithinAt (hF.2.1 x), ?_, ?_⟩
    · intro x z hxz
      have hpos : 0 ≤ 1 + t * D (F x) (F z) := by
        have hlow := neg_abs_le (t * D (F x) (F z))
        rw [abs_mul] at hlow
        linarith [mul_le_mul_of_nonneg_left (hbound (F x) (hr x) (F z) (hr z)) (abs_nonneg t)]
      have he : G t z - G t x = (F z - F x) * (1 + t * D (F x) (F z)) := by
        dsimp [G]
        linear_combination t * hsec (F x) (hr x) (F z) (hr z)
      exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr (hF.1 hxz)) hpos)
    · simpa only [q,h₀,mul_zero,add_zero] using hq.continuousAt.tendsto.comp hF.2.2.1
    · simpa only [q,h₁,mul_zero,add_zero] using hq.continuousAt.tendsto.comp hF.2.2.2
  have heq (H : ℝ → ℝ) (i : Fin n) : density H (row i) = cellMass H (row i) := by
    rw [density, piecewise_eq_of_mem _ _ _ (hl i)]
  have hL : 0 < reducedLikelihood row F := by
    have h := (Finset.prod_pos fun i _ => density_id_pos (row i)).trans_le hsup.2
    simpa only [reducedLikelihood, heq] using h
  let A (i : Fin n) := weakScore D F (row i)
  let p (t : ℝ) := ∏ i, (1 + t * A i)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < 1 :=
    ((continuous_abs.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const (by simp : |(0 : ℝ)| * K < 1))
  have hp : IsLocalMax p 0 := by
    filter_upwards [hn] with t ht
    have hlike := hmax (G t) (hg t ht) (hGy t)
    change (∏ i, cellMass (G t) (row i)) ≤ reducedLikelihood row F at hlike
    have he (i : Fin n) : cellMass (G t) (row i) =
        cellMass F (row i) * (1 + t * weakScore D F (row i)) :=
      perturb_cell (isCDF_valid hF) h₀ h₁ hsec t _ (hl i)
    simp_rw [he, Finset.prod_mul_distrib] at hlike
    change reducedLikelihood row F * p t ≤ reducedLikelihood row F at hlike
    change p t ≤ p 0
    have hpt : p t ≤ 1 := le_of_mul_le_mul_left (by simpa only [mul_one] using hlike) hL
    simpa [p] using hpt
  have hd : HasDerivAt p (∑ i, A i) 0 := by
    have hf (i : Fin n) : HasDerivAt (fun t : ℝ => 1 + t * A i) (A i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A i)).const_add 1
    simpa [p] using (HasDerivAt.finset_prod (u := Finset.univ) fun i _ => hf i)
  exact hp.hasDerivAt_eq_zero hd

/-- The mixed inverse-score estimate holds at a true-pinned maximum
for every smooth test that vanishes at the pin. -/
theorem pinned_anchor_score {a b : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a b)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a b)) (hI : MapsTo H (Ioo a b) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (LEANMIX.cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {n : ℕ} (hn : 2 ≤ n) {row : CellSample n} (hl : ∀ i, row i ∈ legalCells)
    (hrect : RectangleCounts (transformDesign η hH hI) row)
    {y : ℝ} {F u : ℝ → ℝ} (hF : IsCDF F) (hy : F y = y)
    (hmax : ∀ G, IsCDF G → G y = y → reducedLikelihood row G ≤ reducedLikelihood row F)
    (hsup : F ∈ superlevel row) (hu : u y = 0)
    (hφ : ContDiff ℝ 3 (fun x => GW.q x * u x)) {A : ℝ} (hA : 0 ≤ A)
    (hder : ∀ j ≤ 3, ∀ x ∈ Icc (0 : ℝ) 1, |iteratedDeriv j (fun v => GW.q v * u v) x| ≤ A) :
    let S := LEANQR.symmetricRow J
    let e := fun x => F x - x
    let E := LEANFBALL.weightedError (transformDesign η hH hI) F
    Integrable (fun x => e x * LEANANC.infoOnProduct S s₀ s₁ u x) LEANANC.rowMeasure ∧
    |∫ x, e x * LEANANC.infoOnProduct S s₀ s₁ u x ∂LEANANC.rowMeasure| ≤
      2571 * A * (E ^ 2 + (n : ℝ) ^ (-1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ)) := by
  apply mixed_anchor_score_of_stationary hm hH hI hd hn hl hrect hF hφ hA hder
  let φ (x : ℝ) := GW.q x * u x
  have hg : Continuous (deriv φ) := by
    simpa only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using
      hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |deriv φ x| ≤ A := by
    simpa only [iteratedDeriv_succ (n := 0), iteratedDeriv_zero] using hder 1 (by decide) x hx
  exact pinned_sample_weak_score_zero hF hy hmax hsup hl hφ.continuous
    (by simp [φ, GW.q]) (by simp [φ, GW.q]) (by simp [φ, hu])
    (fun _ hx _ hv => dividedDifference_secant hg
      (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt) hx hv)
    (fun _ hx _ hv => dividedDifference_bound hb hx hv)

#print axioms pinned_sample_weak_score_zero
#print axioms pinned_anchor_score

end GW.LEANFULLA
