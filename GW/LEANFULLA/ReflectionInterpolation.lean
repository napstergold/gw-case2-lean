import GW.LEANFULLA.ReflectionDesign
import GW.LEANFULLB.MixedComparison
import GW.LEANFULLB.MixedFibre
import GW.LEANHALV2.Main

/-! Preserve the exact reflected grid values and the two pointwise fitting balls. -/

open Filter Function MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (reduce fits)
open LEANFULLB (cellEndpoints)
open LEANH4 (reflectFit reflectSample)
open private valid_reflect from GW.LEANH4.Reflection
open private endpoints_quantileCell occupied_quantileCell from GW.LEANFULLB.MixedFibre
open private reflect_ball from GW.LEANHALV2.Main
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation

/-- Fill in a finite grid by a monotone right-continuous function from below.
Between grid points, the lower fitting envelopes supply any missing height. -/
theorem exists_cdf_below_on_grid {H : ℝ → ℝ} (hH : ValidCDF H)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo 0 1)
    {L : ℝ → ℝ} (hL : Monotone L)
    (hright : ∀ x, ContinuousWithinAt L (Ici x) x)
    (hbot : Tendsto L atBot (𝓝 0)) (hcap : ∀ x, L x ≤ 1)
    (hLH : ∀ x ∈ Ioo 0 1, L x ≤ H x) :
    ∃ G : ℝ → ℝ, IsCDF G ∧ EqOn G H S ∧
      ∀ x ∈ Ioo 0 1, L x ≤ G x ∧ G x ≤ H x := by
  classical
  let A (x : ℝ) := insert 0 (H '' ((S : Set ℝ) ∩ Iic x))
  let V (x : ℝ) := if 1 ≤ x then 1 else sSup (A x)
  let G := fun x => max (V x) (L x)
  have hne (x : ℝ) : (A x).Nonempty := ⟨0, mem_insert _ _⟩
  have hbound (x : ℝ) : ∀ v ∈ A x, v ≤ 1 := by
    rintro v (rfl | ⟨t, ht, rfl⟩)
    · norm_num
    · exact (hH.2 t (hS ht.1)).2
  have hmono : Monotone V := by
    intro x y hxy
    by_cases hy : 1 ≤ y
    · simp only [V, if_pos hy]
      split
      · rfl
      · exact csSup_le (hne x) (hbound x)
    · have hx : ¬1 ≤ x := fun hx => hy (hx.trans hxy)
      simp only [V, if_neg hx, if_neg hy]
      exact csSup_le_csSup ⟨1,hbound y⟩ (hne x)
        (insert_subset_insert (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy))))
  have hVright (x : ℝ) : ContinuousWithinAt V (Ici x) x := by
    let C := ((S : Set ℝ) ∪ {1}) ∩ Ioi x
    have hC : C.Finite := (S.finite_toSet.union (finite_singleton 1)).subset inter_subset_left
    have hnear : ∀ᶠ y : ℝ in 𝓝 x, ∀ t ∈ C, y < t :=
      hC.eventually_all.mpr (fun t ht => Iio_mem_nhds ht.2)
    have heq : V =ᶠ[𝓝[Ici x] x] (fun _ => V x) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, self_mem_nhdsWithin] with y hy hxy
      have hsame (t : ℝ) (ht : t ∈ (S : Set ℝ) ∪ {1}) : t ≤ y ↔ t ≤ x :=
        ⟨fun hty => le_of_not_gt fun hxt => (not_lt_of_ge hty) (hy t ⟨ht,hxt⟩),
          fun htx => htx.trans hxy⟩
      have hset : (S : Set ℝ) ∩ Iic y = (S : Set ℝ) ∩ Iic x := by
        ext t
        exact and_congr_right fun ht => hsame t (Or.inl ht)
      simp only [V, A, hset, hsame 1 (Or.inr rfl)]
    exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl
  have hVbot : Tendsto V atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    have hset : (S : Set ℝ) ∩ Iic x = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro t ⟨ht,htx⟩
      exact (not_lt_of_ge (htx.trans hx)) (hS ht).1
    simp [V,A,hset,show ¬1 ≤ x by linarith]
  have htop : Tendsto G atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp [G,V,hx,max_eq_left (hcap x)]
  have hbelow (x : ℝ) (hx : x ∈ Ioo 0 1) : G x ≤ H x := by
    apply max_le _ (hLH x hx)
    rw [show V x = sSup (A x) by simp [V, not_le.mpr hx.2]]
    apply csSup_le (hne x)
    rintro v (rfl | ⟨t,ht,rfl⟩)
    · exact (hH.2 x hx).1
    · exact hH.1 ht.2
  refine ⟨G,⟨hmono.max hL,fun x => (hVright x).max (hright x),
    by simpa using hVbot.max hbot,htop⟩,?_,fun x hx => ⟨le_max_right _ _,hbelow x hx⟩⟩
  intro x hx
  apply le_antisymm (hbelow x (hS hx))
  apply le_trans _ (le_max_left _ _)
  rw [show V x = sSup (A x) by simp [V,not_le.mpr (hS hx).2]]
  exact le_csSup ⟨1,hbound x⟩ (Or.inr ⟨x,⟨hx,mem_Iic.mpr le_rfl⟩,rfl⟩)

private def lowerEnvelope (l u e x : ℝ) : ℝ :=
  if l ≤ x then max 0 (min x u - e) else 0

private theorem lowerEnvelope_mono (l u e : ℝ) : Monotone (lowerEnvelope l u e) := by
  intro x y hxy
  by_cases hx : l ≤ x
  · simpa only [lowerEnvelope, if_pos hx, if_pos (hx.trans hxy)] using
      max_le_max_left (0:ℝ) (sub_le_sub_right (min_le_min_right u hxy) e)
  · simp only [lowerEnvelope, if_neg hx]
    split
    · exact le_max_left _ _
    · rfl

private theorem lowerEnvelope_right (l u e x : ℝ) :
    ContinuousWithinAt (lowerEnvelope l u e) (Ici x) x := by
  by_cases hx : l ≤ x
  · have h : Continuous (fun t : ℝ => max 0 (min t u - e)) :=
      continuous_const.max ((continuous_id.min continuous_const).sub continuous_const)
    apply h.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [lowerEnvelope, hx.trans (show x ≤ t from ht)]
    · simp [lowerEnvelope,hx]
  · have hzero : ContinuousWithinAt (fun _ : ℝ => (0:ℝ)) (Ici x) x := continuousWithinAt_const
    apply hzero.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))] with t ht
      simp [lowerEnvelope, not_le.mpr (show t < l from ht)]
    · simp [lowerEnvelope,hx]

private theorem lowerEnvelope_bot (l u e : ℝ) :
    Tendsto (lowerEnvelope l u e) atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot l] with t ht
  simp [lowerEnvelope,not_le.mpr ht]

private theorem lowerEnvelope_le {H : ℝ → ℝ} (hH : ValidCDF H)
    {l u e : ℝ} (hlu : l ≤ u)
    (hf : ∀ x ∈ Icc l u, x-e ≤ H x) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    lowerEnvelope l u e x ≤ H x := by
  have hn := (hH.2 x hx).1
  by_cases h : l ≤ x
  · rw [lowerEnvelope, if_pos h, max_le_iff]
    refine ⟨hn,?_⟩
    exact (hf (min x u) ⟨le_min h hlu,min_le_right _ _⟩).trans (hH.1 (min_le_left _ _))
  · simpa [lowerEnvelope,h] using hn


/-- A CDF can agree at every requested grid point while staying inside
both fitting balls wherever they lie in the open unit interval. -/
theorem exists_cdf_same_balls {H : ℝ → ℝ} (hH : ValidCDF H)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Ioo 0 1)
    {y d D Δ M : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hb : Icc (y-d) (y+d) ⊆ Ioo 0 1) (hc : Icc (y-D) (y+D) ⊆ Ioo 0 1)
    (hloc : GW.LeanHalv.fitsOn H y d Δ) (hcoarse : GW.LeanHalv.fitsOn H y D M) :
    ∃ G : ℝ → ℝ, IsCDF G ∧ EqOn G H S ∧
      GW.LeanHalv.fitsOn G y d Δ ∧ GW.LeanHalv.fitsOn G y D M := by
  let L (x : ℝ) := max (lowerEnvelope (y-d) (y+d) Δ x) (lowerEnvelope (y-D) (y+D) M x)
  have hcap {u e : ℝ} (hu : u ≤ 1) (he : 0 ≤ e) (l x : ℝ) :
      lowerEnvelope l u e x ≤ 1 := by
    unfold lowerEnvelope
    split
    · exact max_le zero_le_one ((sub_le_self _ he).trans ((min_le_right _ _).trans hu))
    · exact zero_le_one
  obtain ⟨G,hG,hgrid,hbetween⟩ := exists_cdf_below_on_grid hH S hS
    ((lowerEnvelope_mono ..).max (lowerEnvelope_mono ..))
    (fun x => (lowerEnvelope_right _ _ _ x).max (lowerEnvelope_right _ _ _ x))
    (by simpa using (lowerEnvelope_bot (y-d) (y+d) Δ).max (lowerEnvelope_bot (y-D) (y+D) M))
    (fun x => max_le
      (hcap (hb ⟨by linarith,le_rfl⟩).2.le hΔ _ x)
      (hcap (hc ⟨by linarith,le_rfl⟩).2.le hM _ x))
    (fun x hx => max_le
      (lowerEnvelope_le hH (by linarith)
        (fun t ht => by linarith [(abs_le.mp (hloc t ht)).1]) hx)
      (lowerEnvelope_le hH (by linarith)
        (fun t ht => by linarith [(abs_le.mp (hcoarse t ht)).1]) hx))
  have hbelow {r e x : ℝ} (hx : x ∈ Icc (y-r) (y+r)) :
      x-e ≤ lowerEnvelope (y-r) (y+r) e x := by
    rw [lowerEnvelope, if_pos hx.1, min_eq_left hx.2]
    exact le_max_right _ _
  refine ⟨G,hG,hgrid,?_,?_⟩
  · intro x hx
    obtain ⟨hlo,hhi⟩ := hbetween x (hb hx)
    have h := (hbelow (e := Δ) hx).trans ((le_max_left _ _).trans hlo)
    exact abs_le.mpr ⟨by linarith, (sub_le_sub_right hhi _).trans (abs_le.mp (hloc x hx)).2⟩
  · intro x hx
    obtain ⟨hlo,hhi⟩ := hbetween x (hc hx)
    have h := (hbelow (e := M) hx).trans ((le_max_right _ _).trans hlo)
    exact abs_le.mpr ⟨by linarith, (sub_le_sub_right hhi _).trans (abs_le.mp (hcoarse x hx)).2⟩

/-- For the reflected row, the augmented grid contains the comparison
center and all occupied endpoints. The extension gives an ordinary
maximizer on both reflected pointwise fitting balls. -/
theorem exists_reflected_maximizingCDF {n : ℕ} {row : LEANG1.Sample n}
    {F : ℝ → ℝ} (hF : F ∈ fits row)
    {y d D Δ M : ℝ} (hy : 1-y ∈ Ioo 0 1)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hb : Icc (1-y-d) (1-y+d) ⊆ Ioo 0 1) (hc : Icc (1-y-D) (1-y+D) ⊆ Ioo 0 1)
    (hloc : GW.LeanHalv.fitsOn F y d Δ) (hcoarse : GW.LeanHalv.fitsOn F y D M) :
    ∃ G ∈ maximizingFits reducedLikelihood (reduce ∘ reflectSample row),
      G (1-y) = 1 - F y ∧ GW.LeanHalv.fitsOn G (1-y) d Δ ∧
        GW.LeanHalv.fitsOn G (1-y) D M := by
  classical
  let r := reflectSample row
  let S := insert (1-y) (Finset.univ.biUnion fun i : Fin n => cellEndpoints (reduce (r i)))
  have hS : (S : Set ℝ) ⊆ Ioo 0 1 := by
    intro x hx
    rcases Finset.mem_insert.mp (show x ∈ S from hx) with rfl | hx
    · exact hy
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact endpoints_quantileCell (c := reduce (r i)) (occupied_quantileCell (r i).1 (r i).2) hi
  obtain ⟨G,hG,hgrid,hGloc,hGcoarse⟩ :=
    exists_cdf_same_balls (valid_reflect hF.1) S hS hd hD hΔ hM hb hc
      (reflect_ball hloc) (reflect_ball hcoarse)
  have hlik : reducedLikelihood (reduce ∘ r) G =
      reducedLikelihood (reduce ∘ r) (reflectFit F) := by
    apply Finset.prod_congr rfl
    intro i _
    apply cellMass_eq_of_agree
    intro x hx
    exact hgrid (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))
  refine ⟨G,?_,?_,hGloc,hGcoarse⟩
  · rw [mixed_maximizingCDFs_eq, LEANFULLB.maximizingCDFs_reduce_iff_fits r (mixed_isCDF_iff.mp hG)]
    rw [LEANG1.fits_occupied]
    exact ⟨isCDF_valid hG,fun H hH => hlik ▸
      (LEANG1.fits_occupied r ▸ LEANH4.reflect_mem_fits hF).2 H hH⟩
  · rw [hgrid (show 1-y ∈ S from Finset.mem_insert_self _ _)]
    simp [reflectFit]

#print axioms exists_cdf_below_on_grid
#print axioms exists_cdf_same_balls
#print axioms exists_reflected_maximizingCDF

end GW.LEANFULLA
