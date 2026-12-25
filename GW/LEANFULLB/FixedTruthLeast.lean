import GW.LEANFULLB.FixedTruthOrder
import Mathlib.Topology.Order.Compact

/-! Existence of a least maximizing vector on any finite occupied grid. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace GW.LEANFULLB

open LEANMIX (Cell cellMass reducedLikelihood)
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private cdf_restriction from GW.LEANFULLB.FixedTruthOrder

/-- Minimize the sum of the grid values over the compact maximizing set.
Taking a meet with any other maximizer shows that the minimizer is least. -/
theorem exists_least_maximizingCDF_on_grid {n : ℕ} {row : Rows Cell n}
    {grid : Finset ℝ} (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ grid)
    (htruth : ∀ i, 0 < cellMass id (row i)) :
    ∃ f ∈ maximizingCDFs row, ∀ g ∈ maximizingCDFs row, ∀ x ∈ grid, f x ≤ g x := by
  classical
  let X := (↥(grid : Set ℝ)) → ℝ
  let ext (v : X) (x : ℝ) : ℝ := if h : x ∈ grid then v ⟨x, h⟩ else 0
  let restrict (F : ℝ → ℝ) : X := fun x => F x
  let C : Set X := (Set.pi univ (fun _ => Icc 0 1)) ∩ {v | Monotone v}
  let L (v : X) := reducedLikelihood row (ext v)
  have hc : IsCompact C := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    have heq : {v : X | Monotone v} = ⋂ x : (grid : Set ℝ), ⋂ y : (grid : Set ℝ),
        ⋂ _ : x ≤ y, {v : X | v x ≤ v y} := by
      ext v
      simp only [mem_iInter, mem_setOf_eq, Monotone]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply x) (continuous_apply y)
  have hrestrict (F : ℝ → ℝ) (hF : IsCDF F) : restrict F ∈ C := by
    obtain ⟨hm, hr⟩ := cdf_restriction hF
    exact ⟨fun x _ => hr x, fun _ _ h => hm h⟩
  have hext (v : X) (hv : v ∈ C) : ∃ F, IsCDF F ∧ EqOn F (ext v) grid := by
    refine exists_cdf_eqOn_finset zero_lt_one grid hgrid ?_ ?_
    · intro x hx y hy hxy
      simpa [ext, show x ∈ grid from hx, show y ∈ grid from hy] using
        hv.2 (show (⟨x, hx⟩ : (grid : Set ℝ)) ≤ ⟨y, hy⟩ from hxy)
    · intro x hx
      simpa [ext, show x ∈ grid from hx] using hv.1 ⟨x, hx⟩ (mem_univ _)
  have hLext {v : X} {F : ℝ → ℝ} (hF : EqOn F (ext v) grid) :
      reducedLikelihood row F = L v := by
    apply Finset.prod_congr rfl
    intro i _
    exact cellMass_eq_of_agree _ fun _ hx => hF (hend i hx)
  have hLrestrict (F : ℝ → ℝ) : reducedLikelihood row F = L (restrict F) := by
    apply hLext
    intro x hx
    simp [ext, restrict, show x ∈ grid from hx]
  have hL : Continuous L := by
    have he (x : ℝ) : Continuous fun v : X => ext v x := by
      by_cases hx : x ∈ grid
      · simpa [ext, hx] using (continuous_apply (⟨x, hx⟩ : (grid : Set ℝ)) :
          Continuous fun v : X => v ⟨x, hx⟩)
      · simpa [ext, hx] using (continuous_const : Continuous fun _ : X => (0 : ℝ))
    apply continuous_finset_prod
    intro i _
    rcases row i with x | ⟨t,u⟩ | x
    · exact he x
    · exact (he u).sub (he t)
    · exact continuous_const.sub (he x)
  have hCne : C.Nonempty := ⟨fun _ => 0, ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, monotone_const⟩⟩
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn hCne hL.continuousOn
  let A := C ∩ L ⁻¹' {L z}
  have hA : IsCompact A := hc.inter_right (isClosed_singleton.preimage hL)
  let total (v : X) : ℝ := ∑ x, v x
  have htotal : Continuous total := continuous_finset_sum _ fun x _ => continuous_apply x
  obtain ⟨v, hv, hmin⟩ := hA.exists_isMinOn (show A.Nonempty from ⟨z, hz, rfl⟩)
    htotal.continuousOn
  obtain ⟨f, hf, hfeq⟩ := hext v hv.1
  have hLv : L v = L z := hv.2
  have hfmax : f ∈ maximizingCDFs row := by
    refine ⟨hf, fun F hF => ?_⟩
    rw [hLext hfeq, hLv, hLrestrict]
    exact hmax (hrestrict F hF)
  refine ⟨f, hfmax, ?_⟩
  intro g hg x hx
  obtain ⟨m, hm, _, _, hmeq, _⟩ := maximizingCDFs_meet_join_of_replacements hgrid hend hend
    htruth htruth (fun _ => Or.inl rfl) hfmax hg
  have hmA : restrict m ∈ A := by
    refine ⟨hrestrict m hm.1, ?_⟩
    change L (restrict m) = L z
    rw [← hLrestrict, ← hLv, ← hLext hfeq]
    exact le_antisymm (hfmax.2 m hm.1) (hm.2 f hf)
  have hfe (t : (grid : Set ℝ)) : f t = v t := by
    simpa [ext, show t.val ∈ grid from t.property] using hfeq t.property
  have hmle (t : (grid : Set ℝ)) : restrict m t ≤ v t := by
    rw [← hfe t]
    exact (hmeq t.property).trans_le (min_le_left _ _)
  have ht := hmin hmA
  apply le_of_not_gt
  intro hlt
  have hstrict : restrict m ⟨x, hx⟩ < v ⟨x, hx⟩ := by
    rw [← hfe ⟨x, hx⟩]
    exact ((hmeq hx).trans_le (min_le_right _ _)).trans_lt hlt
  exact (not_lt_of_ge ht) (Finset.sum_lt_sum (fun t _ => hmle t)
    ⟨⟨x, hx⟩, Finset.mem_univ _, hstrict⟩)

/-- Keep the fitted value at the preceding occupied coordinate, with 0
before the first coordinate. Including 0 also covers an empty sample. -/
noncomputable def lowerGridValue (occupied : Finset ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup (insert 0 (f '' ((occupied : Set ℝ) ∩ Iic t)))

/-- The lower extension of a least occupied fit remains least on any
larger interior grid, with the same occupied likelihood. -/
theorem exists_least_lower_grid_extension {n : ℕ} {row : Rows Cell n}
    {occupied grid : Finset ℝ} (hgrid : (grid : Set ℝ) ⊆ Ioo 0 1)
    (hsub : (occupied : Set ℝ) ⊆ grid)
    (hend : ∀ i, (cellEndpoints (row i) : Set ℝ) ⊆ occupied)
    {f : ℝ → ℝ} (hf : f ∈ maximizingCDFs row)
    (hleast : ∀ F ∈ maximizingCDFs row, ∀ t ∈ occupied, f t ≤ F t) :
    ∃ g ∈ maximizingCDFs row, EqOn g (lowerGridValue occupied f) grid ∧
      ∀ F ∈ maximizingCDFs row, ∀ t ∈ grid, g t ≤ F t := by
  obtain ⟨hm, hr⟩ := cdf_restriction hf.1
  let V (t : ℝ) := insert 0 (f '' ((occupied : Set ℝ) ∩ Iic t))
  have hne (t : ℝ) : (V t).Nonempty := ⟨0, mem_insert _ _⟩
  have hbound (t : ℝ) : ∀ v ∈ V t, v ≤ 1 := by
    rintro _ (rfl | ⟨x, _, rfl⟩)
    · exact zero_le_one
    · exact (hr x).2
  have hbdd (t : ℝ) : BddAbove (V t) := ⟨1, hbound t⟩
  have hmono : Monotone (lowerGridValue occupied f) := by
    intro t u htu
    exact csSup_le_csSup (hbdd u) (hne t) (insert_subset_insert
      (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr htu))))
  have h01 (t : ℝ) : lowerGridValue occupied f t ∈ Icc 0 1 :=
    ⟨le_csSup (hbdd t) (mem_insert _ _), csSup_le (hne t) (hbound t)⟩
  obtain ⟨g, hg, hgeq⟩ := exists_cdf_eqOn_finset zero_lt_one grid hgrid (hmono.monotoneOn _)
    (fun t _ => h01 t)
  have hcompare {F : ℝ → ℝ} (hF : F ∈ maximizingCDFs row) (t : ℝ) :
      lowerGridValue occupied f t ≤ F t := by
    obtain ⟨hFm, hFr⟩ := cdf_restriction hF.1
    apply csSup_le (hne t)
    rintro _ (rfl | ⟨x, ⟨hx, hxt⟩, rfl⟩)
    · exact (hFr t).1
    · exact (hleast F hF x hx).trans (hFm hxt)
  have hagree {t : ℝ} (ht : t ∈ occupied) : g t = f t := by
    rw [hgeq (hsub ht)]
    exact le_antisymm (hcompare hf t)
      (le_csSup (hbdd t) (Or.inr ⟨t, ⟨ht, mem_Iic.mpr le_rfl⟩, rfl⟩))
  have hlike : reducedLikelihood row g = reducedLikelihood row f := by
    apply Finset.prod_congr rfl
    intro i _
    exact cellMass_eq_of_agree _ fun _ ht => hagree (hend i ht)
  exact ⟨g, ⟨hg, fun F hF => hlike ▸ hf.2 F hF⟩, hgeq,
    fun F hF t ht => (hgeq ht).trans_le (hcompare hF t)⟩

#print axioms exists_least_maximizingCDF_on_grid
#print axioms exists_least_lower_grid_extension

end GW.LEANFULLB
