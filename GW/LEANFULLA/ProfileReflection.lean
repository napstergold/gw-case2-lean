import GW.LEANFULLA.ProfileOptimality

/-! Reflect a pinned fit on the augmented finite grid. -/

open Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (reduce)
open LEANMIX (reducedLikelihood)
open LEANFULLB (cellEndpoints)
open LEANH4 (reflectFit reflectSample)
open private endpoints_quantileCell occupied_quantileCell from GW.LEANFULLB.MixedFibre
open private cellMass_eq_of_agree from GW.LEANFULLB.Interpolation
open private reflect_ball from GW.LEANHALV2.Main

/-- Adding both the reflected center and pin to the grid preserves their
exact values while extending the reflected fit to an ordinary CDF. -/
theorem exists_reflected_pinned_cdf {n : ℕ} {row : LEANG1.Sample n}
    {F : ℝ → ℝ} {pin : ℝ} (hF : PinnedRowFit row pin F) (hp : 1-pin ∈ Ioo 0 1)
    {y d D Δ M : ℝ} (hy : 1-y ∈ Ioo 0 1)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hb : Icc (1-y-d) (1-y+d) ⊆ Ioo 0 1) (hc : Icc (1-y-D) (1-y+D) ⊆ Ioo 0 1)
    (hloc : GW.LeanHalv.fitsOn F y d Δ) (hcoarse : GW.LeanHalv.fitsOn F y D M) :
    ∃ G, IsCDF G ∧ G (1-pin) = 1-pin ∧
      (∀ V, IsCDF V → V (1-pin) = 1-pin →
        reducedLikelihood (reduce ∘ reflectSample row) V ≤
          reducedLikelihood (reduce ∘ reflectSample row) G) ∧
      G (1-y) = 1-F y ∧ GW.LeanHalv.fitsOn G (1-y) d Δ ∧
      GW.LeanHalv.fitsOn G (1-y) D M := by
  classical
  let r := reflectSample row
  let S := insert (1-pin) (insert (1-y) (Finset.univ.biUnion fun i : Fin n => cellEndpoints (reduce (r i))))
  have hS : (S : Set ℝ) ⊆ Ioo 0 1 := by
    intro x hx
    rcases Finset.mem_insert.mp (show x ∈ S from hx) with rfl | hx
    · exact hp
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact endpoints_quantileCell (c := reduce (r i)) (occupied_quantileCell (r i).1 (r i).2) hi
  have hr := hF.reflect
  obtain ⟨G,hG,hgrid,hGloc,hGcoarse⟩ :=
    exists_cdf_same_balls hr.1 S hS hd hD hΔ hM hb hc
      (reflect_ball hloc) (reflect_ball hcoarse)
  have hlik : reducedLikelihood (reduce ∘ r) G =
      reducedLikelihood (reduce ∘ r) (reflectFit F) := by
    apply Finset.prod_congr rfl
    intro i _
    apply cellMass_eq_of_agree
    intro x hx
    exact hgrid (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)))
  refine ⟨G,hG,(hgrid (show 1-pin ∈ S from Finset.mem_insert_self _ _)).trans hr.2.1,
    ?_,?_,hGloc,hGcoarse⟩
  · intro V hV hVp
    rw [show reflectSample row = r from rfl, hlik]
    exact hr.2.2 V (isCDF_valid hV) hVp
  · rw [hgrid (show 1-y ∈ S from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))]
    simp [reflectFit]

#print axioms exists_reflected_pinned_cdf

end GW.LEANFULLA
