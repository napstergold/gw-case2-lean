import GW.LEANFULLB.Supnorm

/-! Passing between the older monotone-vector model and genuine CDFs. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLB

/-- Every finite restriction of an ordered vector in `[0,1]` has a
right-continuous CDF extension. Residual mass is placed at the right
endpoint. The finite set can contain additional evaluation points. -/
theorem exists_cdf_eqOn_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Ioo a b) {F : ℝ → ℝ}
    (hmono : MonotoneOn F S) (hrange : MapsTo F S (Icc 0 1)) :
    ∃ G : ℝ → ℝ, IsCDF G ∧ EqOn G F S := by
  classical
  let values (x : ℝ) := insert (0 : ℝ) (F '' ((S : Set ℝ) ∩ Iic x))
  let G (x : ℝ) := if b ≤ x then 1 else sSup (values x)
  have hvalues (x : ℝ) : (values x).Nonempty := ⟨0, mem_insert _ _⟩
  have hbdd (x : ℝ) : BddAbove (values x) := by
    refine ⟨1, ?_⟩
    rintro z (rfl | ⟨t, ht, rfl⟩)
    · exact zero_le_one
    · exact (hrange ht.1).2
  have hmonG : Monotone G := by
    intro x y hxy
    by_cases hy : b ≤ y
    · by_cases hx : b ≤ x
      · simp [G, hx, hy]
      · simp only [G, if_neg hx, if_pos hy]
        apply csSup_le (hvalues x)
        rintro z (rfl | ⟨t, ht, rfl⟩)
        · exact zero_le_one
        · exact (hrange ht.1).2
    · have hx : ¬b ≤ x := fun h => hy (h.trans hxy)
      simp only [G, if_neg hy, if_neg hx]
      apply csSup_le_csSup (hbdd y) (hvalues x)
      exact insert_subset_insert (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)))
  have hright (x : ℝ) : ContinuousWithinAt G (Ici x) x := by
    let cut := ((S : Set ℝ) ∪ {b}) ∩ Ioi x
    have hfinite : cut.Finite :=
      (S.finite_toSet.union (finite_singleton b)).subset inter_subset_left
    have hnear : ∀ᶠ y : ℝ in 𝓝 x, ∀ t ∈ cut, y < t :=
      hfinite.eventually_all.mpr (fun t ht => Iio_mem_nhds ht.2)
    have heq : G =ᶠ[𝓝[Ici x] x] (fun _ => G x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with y hy hxy
      have hsame (t : ℝ) (ht : t ∈ (S : Set ℝ) ∪ {b}) : t ≤ y ↔ t ≤ x := by
        refine ⟨fun hty => le_of_not_gt (fun hxt => ?_), fun htx => htx.trans hxy⟩
        exact (not_lt_of_ge hty) (hy t ⟨ht, hxt⟩)
      have hset : (S : Set ℝ) ∩ Iic y = (S : Set ℝ) ∩ Iic x := by
        ext t
        exact and_congr_right (fun ht => hsame t (Or.inl ht))
      simp only [G, values, hset, hsame b (Or.inr rfl)]
    exact continuousWithinAt_const.congr_of_eventuallyEq heq (by rfl)
  let H : StieltjesFunction := ⟨G, hmonG, hright⟩
  have hbot : Tendsto H atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot a] with x hx
    have hbx : ¬b ≤ x := not_le.mpr (hx.trans_lt hab)
    have hset : (S : Set ℝ) ∩ Iic x = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro t ⟨ht, htx⟩
      exact (not_lt_of_ge (htx.trans hx)) (hS ht).1
    simp [H, G, hbx, values, hset]
  have htop : Tendsto H atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with x hx
    simp [H, G, hx]
  have hprob : IsProbabilityMeasure H.measure :=
    ⟨by rw [H.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  refine ⟨G, ⟨H.measure, hprob, ?_⟩, ?_⟩
  · rw [cdf_measure_stieltjesFunction H hbot htop]
  intro t ht
  rw [show G t = sSup (values t) by simp [G, not_le.mpr (hS ht).2]]
  apply le_antisymm
  · refine csSup_le (hvalues t) ?_
    rintro z (rfl | ⟨u, hu, rfl⟩)
    · exact (hrange ht).1
    · exact hmono hu.1 ht hu.2
  · exact le_csSup (hbdd t) (Or.inr ⟨t, ⟨ht, (by simp)⟩, rfl⟩)

open GW.LEANMIX (Cell cellMass reducedLikelihood)

noncomputable def cellEndpoints : Cell → Finset ℝ := by
  classical
  exact fun
    | .inl t => {t}
    | .inr (.inl (t,u)) => {t,u}
    | .inr (.inr u) => {u}

private theorem cellMass_eq_of_agree {F G : ℝ → ℝ} (c : Cell)
    (h : ∀ t ∈ cellEndpoints c, F t = G t) : cellMass F c = cellMass G c := by
  classical
  rcases c with t | ⟨t,u⟩ | u
  · exact h _ (by simp [cellEndpoints])
  · exact congrArg₂ Sub.sub (h _ (by simp [cellEndpoints])) (h _ (by simp [cellEndpoints]))
  · exact congrArg (fun x => 1 - x) (h _ (by simp [cellEndpoints]))

/-- On an interior sample, enlarging the competitors to monotone
interpolations leaves the likelihood maximum unchanged. -/
theorem maximizingCDFs_iff_monotone_competitors {n : ℕ} (row : Rows Cell n)
    {a b : ℝ} (hab : a < b)
    (hrow : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ Ioo a b) {F : ℝ → ℝ}
    (hF : IsCDF F) :
    F ∈ maximizingCDFs row ↔ ∀ G, Monotone G → MapsTo G (Ioo a b) (Icc 0 1) →
      reducedLikelihood row G ≤ reducedLikelihood row F := by
  classical
  constructor
  · intro hmax G hmono hrange
    let S := Finset.univ.biUnion fun i => cellEndpoints (row i)
    have hS : (S : Set ℝ) ⊆ Ioo a b := by
      intro t ht
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (show t ∈ S from ht)
      exact hrow i hi
    obtain ⟨H, hH, hHG⟩ := exists_cdf_eqOn_finset hab S hS (hmono.monotoneOn _) (hrange.mono_left hS)
    have hlik : reducedLikelihood row H = reducedLikelihood row G := by
      apply Finset.prod_congr rfl
      intro i _
      apply cellMass_eq_of_agree
      intro t ht
      exact hHG (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)
    rw [← hlik]
    exact hmax.2 H hH
  · intro hmax
    refine ⟨hF, fun G hG => ?_⟩
    obtain ⟨ν, _, rfl⟩ := hG
    exact hmax _ (monotone_cdf ν) (fun t _ => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩)

/-- The compact proof's two-visit maximizing fibre contains precisely
the CDF maximizers once its candidates are restricted to CDFs. -/
theorem maximizingCDFs_reduce_iff_fits {n : ℕ} (s : GW.LEANG1.Sample n)
    {F : ℝ → ℝ} (hF : IsCDF F) :
    F ∈ maximizingCDFs (GW.LEANG1.reduce ∘ s) ↔ F ∈ GW.LEANG1.fits s := by
  have hrow (i : Fin n) : (cellEndpoints (GW.LEANG1.reduce (s i)) : Set ℝ) ⊆ Ioo 0 1 := by
    classical
    rcases s i with ⟨v,j⟩
    have h0 := v.property.2 0
    have h1 := v.property.2 1
    fin_cases j
    · simpa [GW.LEANG1.reduce, cellEndpoints] using h0
    · have hm := GW.LEANMIX.occupied_middle v 0
      change (cellEndpoints (GW.LEANMIX.occupied v (1 : Fin 3)) : Set ℝ) ⊆ Ioo 0 1
      rw [show GW.LEANMIX.occupied v (1 : Fin 3) = .inr (.inl (v.val 0,v.val 1)) from hm]
      intro t ht
      simp only [cellEndpoints, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact h0
      · exact h1
    · have hl := GW.LEANMIX.occupied_last v
      change (cellEndpoints (GW.LEANMIX.occupied v (2 : Fin 3)) : Set ℝ) ⊆ Ioo 0 1
      rw [show GW.LEANMIX.occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from hl]
      simpa [cellEndpoints] using h1
  rw [maximizingCDFs_iff_monotone_competitors (GW.LEANG1.reduce ∘ s) zero_lt_one hrow hF,
    GW.LEANG1.fits_occupied]
  have hv : GW.LEANMIX.ValidCDF F := by
    obtain ⟨ν, _, rfl⟩ := hF
    exact ⟨monotone_cdf ν, fun t _ => ⟨cdf_nonneg ν t, cdf_le_one ν t⟩⟩
  exact ⟨fun h => ⟨hv, fun G hG => h G hG.1 hG.2⟩,
    fun h G hG hrange => h.2 G ⟨hG, hrange⟩⟩

#print axioms exists_cdf_eqOn_finset
#print axioms maximizingCDFs_iff_monotone_competitors
#print axioms maximizingCDFs_reduce_iff_fits

end GW.LEANFULLB
