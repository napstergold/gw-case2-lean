import GW.LEANFULLC.CombEarlyRankScore
import GW.LEANFULLC.CombEarlyOutgoing
import GW.LEANFULLC.CombEarlyGeometry

/-! The deterministic cell bound (S10.13), conditional on the
constructed stretch counts and the common fit estimates. -/

open Finset Function

namespace GW.LEANFULLC

open LEANG1

noncomputable section

theorem comb_early_cell_potential {D : CombDesign} (hD : D.allowed) {n : ℕ} (w : Sample n)
    {F : ℝ → ℝ} (hF : F ∈ fits w) (hpos : 0 < F (78/100))
    (hfirst : ∀ i, (visitPair (w i).1).1 < 78/100)
    (hend : ∀ i, (visitPair (w i).1).2 ≠ 78/100 ∧ (visitPair (w i).1).2 ≠ 869/1000)
    {r : CombReturnSlabRank n}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {k m g l : ℕ} (hkm : k ≤ m) (hmg : m ≤ g) (hgl : g ≤ l) (hl : l ≤ r.1.val)
    {z e₀ B N R : ℝ} (hz : z ∈ Set.Icc (79/100 : ℝ) (87/100)) (hz₀ : F (78/100) < z)
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (hB : 0 ≤ B) (hN : 0 < N) (hR : 0 ≤ R)
    (hscale : R*Real.sqrt N ≤ D.theta*D.lambda)
    (herr : ∀ i x, x ∈ combPeakInterval D i → |F x-x| ≤ e₀)
    (hforce : ∀ i u, u ∈ combCheckpointBand →
      |∫ x, (F x-x)*combReturnForcing D i u z x ∂combCoreLaw i| ≤ B) :
    let E := Ico k m
    let G := Ico m g
    let L := Ico g l
    let T := combReturnRankFirst w r
    let U := combReturnRankVisit w r
    let X := combReturnRankOracle w r
    let A := combReturnRankDiscrepancy D w r
    (E.card : ℝ) ≤ N → (G.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
    (∀ j ∈ E, T j ∈ combPeakInterval D 1) →
    (∀ j ∈ G, T j ∈ combPeakInterval D 0) →
    (∀ j ∈ L, T j ∈ combPeakInterval D 2) →
    (∀ j ∈ Ico k l, |U j-z| ≤ R) →
    max 0 (min (X E) (-X L)) - |X G| - 410*D.theta*D.lambda*Real.sqrt N -
      2*N*(3*B+80*e₀^2) - 500*D.peakWidth*(A E 1+A G 0+A L 2) ≤
      combPrefixPotential w F (combReturnRankCut w r m) := by
  intro E G L T U X A hE hG hL hTE hTG hTL hnear
  let S (J : Finset ℕ) := ∑ j ∈ J, (combReturnRankMark w r F j).score z
  let Q := 205*R+3*B+80*e₀^2
  let H := 500*D.peakWidth
  let C := |X G|+2*N*Q+H*(A E 1+A G 0+A L 2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hH : 0 ≤ H := mul_nonneg (by norm_num) hD.2.2.2.2.2.1.le
  have hs (J : Finset ℕ) (i : Fin 3) (hJ : J ⊆ Ico k l)
      (hc : (J.card : ℝ) ≤ N) (hp : ∀ j ∈ J, T j ∈ combPeakInterval D i) :
      0 ≤ A J i ∧ |S J-X J| ≤ N*Q+H*A J i := by
    have hrank (j : ℕ) (hj : j ∈ J) : j < r.1.val := (mem_Ico.1 (hJ hj)).2.trans_le hl
    have hband (j : ℕ) (hj : j ∈ J) : U j ∈ combCheckpointBand := by
      let jj : Fin r.1.val := ⟨j,hrank j hj⟩
      have hm := Set.mem_range_self (f := r.2) jj
      rw [hr.1, comb_return_likelihood_rows D w hend] at hm
      simpa only [U, combReturnRankVisit, dif_pos (hrank j hj)] using ⟨hm.1.1.le,hm.1.2.le⟩
    obtain ⟨ha, hb⟩ := comb_return_rank_near_test hD w r J i hF.1.1 hz he₀ he₁ he₂ hB
      herr hrank hp hband (fun j hj => hnear j (hJ hj)) (hforce i)
    exact ⟨ha, hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc hQ) _)⟩
  obtain ⟨hAE, hSE⟩ := hs E 1 (fun _ hj =>
    mem_Ico.2 ⟨(mem_Ico.1 hj).1,(mem_Ico.1 hj).2.trans_le (hmg.trans hgl)⟩) hE hTE
  obtain ⟨hAG, hSG⟩ := hs G 0 (fun _ hj =>
    mem_Ico.2 ⟨hkm.trans (mem_Ico.1 hj).1,(mem_Ico.1 hj).2.trans_le hgl⟩) hG hTG
  obtain ⟨hAL, hSL⟩ := hs L 2 (fun _ hj =>
    mem_Ico.2 ⟨(hkm.trans hmg).trans (mem_Ico.1 hj).1,(mem_Ico.1 hj).2⟩) hL hTL
  have hC : 0 ≤ C :=
    add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (by linarith only [hN]) hQ))
      (mul_nonneg hH (add_nonneg (add_nonneg hAE hAG) hAL))
  have hCe : X E-C ≤ S E := by
    dsimp only [C]
    linarith only [neg_le_of_abs_le hSE, abs_nonneg (X G), mul_nonneg hN.le hQ,
      mul_nonneg hH hAG, mul_nonneg hH hAL]
  have hCl : -X L-C ≤ -(∑ j ∈ Ico m l, (combReturnRankMark w r F j).score z) := by
    rw [← sum_Ico_consecutive _ hmg hgl]
    change -X L-C ≤ -(S G+S L)
    dsimp only [C]
    linarith only [le_of_abs_le hSG, le_of_abs_le hSL, le_abs_self (X G), mul_nonneg hH hAE]
  have hp := comb_early_fitted_outgoing_bound D w hF hpos hfirst hend hr hkm (hmg.trans hgl) hl
    hC hz₀ (hz.2.trans_lt (by norm_num)) hCe hCl
  have hwidth : R*N ≤ D.theta*D.lambda*Real.sqrt N := by
    have h := mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg N)
    rwa [mul_assoc R, ← pow_two, Real.sq_sqrt hN.le] at h
  change max 0 (min (X E) (-X L)) - C ≤ _ at hp
  dsimp only [C,Q,H] at hp
  nlinarith only [hp,hwidth]

/-- At a construction size the geometry supplies the test range and
the numerical spacing bound. The stretch labels identify the three
first-visit peaks, including the filler peak in the inner gap. -/
theorem comb_early_cell_potential_at_size {D : CombDesign} (hD : D.allowed)
    (stage : ℕ) (i : Fin (D.cells stage)) (w : Sample (D.n stage))
    {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hleft : |F (78/100)-78/100| ≤ 1/1000)
    (hfirst : ∀ a, (visitPair (w a).1).1 < 78/100)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hpeak : ∀ a b, combReturnLabel D (w a) = some b →
      (visitPair (w a).1).1 ∈ combPeakInterval D b)
    {r : CombReturnSlabRank (D.n stage)}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {k m g l : ℕ} (hkm : k ≤ m) (hmg : m ≤ g) (hgl : g ≤ l) (hl : l ≤ r.1.val)
    {e₀ B : ℝ} (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (hB : 0 ≤ B) (herr : ∀ b x, x ∈ combPeakInterval D b → |F x-x| ≤ e₀) :
    let z := D.center stage i
    let R := 2*D.stripWidth stage
    let N := (D.n stage : ℝ)*D.a stage/D.cells stage
    let E := Ico k m
    let G := Ico m g
    let L := Ico g l
    let X := combReturnRankOracle w r
    let A := combReturnRankDiscrepancy D w r
    (E.card : ℝ) ≤ N → (G.card : ℝ) ≤ N → (L.card : ℝ) ≤ N →
    (∀ j : Fin r.1.val, j.val ∈ E → combReturnLabel D (w (r.2 j)) = some 1) →
    (∀ j : Fin r.1.val, j.val ∈ G → combReturnLabel D (w (r.2 j)) = some 0) →
    (∀ j : Fin r.1.val, j.val ∈ L → combReturnLabel D (w (r.2 j)) = some 2) →
    (∀ j ∈ Ico k l, combReturnRankVisit w r j ∈ Set.Icc (z-R) (z+R)) →
    (∀ b u, u ∈ combCheckpointBand →
      |∫ x, (F x-x)*combReturnForcing D b u z x ∂combCoreLaw b| ≤ B) →
    max 0 (min (X E) (-X L)) - |X G| - 410*D.theta*D.lambda*Real.sqrt N -
      2*N*(3*B+80*e₀^2) - 500*D.peakWidth*(A E 1+A G 0+A L 2) ≤
      combPrefixPotential w F (combReturnRankCut w r m) := by
  intro z R N E G L X A hE hG hL hTE hTG hTL hU hforce
  have hz := (comb_early_cell_tests hD stage i).2
  have hz' : z ∈ Set.Icc (79/100 : ℝ) (87/100) :=
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hpos : 0 < F (78/100) := by linarith only [(abs_le.1 hleft).1]
  have htest : F (78/100) < z := by linarith only [(abs_le.1 hleft).2,hz.1]
  obtain ⟨hR, _, _, _, hnear⟩ := comb_early_cell_offsets hD stage i
  obtain ⟨hN, _, _, hscale⟩ := comb_early_cell_scale hD stage
  have hp {J : Finset ℕ} {b : Fin 3} (hJ : ∀ j ∈ J, j < r.1.val)
      (hlabel : ∀ j : Fin r.1.val, j.val ∈ J → combReturnLabel D (w (r.2 j)) = some b) :
      ∀ j ∈ J, combReturnRankFirst w r j ∈ combPeakInterval D b := by
    intro j hj
    have hj' := hJ j hj
    simpa only [combReturnRankFirst,dif_pos hj'] using
      hpeak _ _ (hlabel ⟨j,hj'⟩ hj)
  exact comb_early_cell_potential hD w hF hpos hfirst hend hr hkm hmg hgl hl hz'
    htest he₀ he₁ he₂ hB hN hR hscale herr hforce hE hG hL
    (hp (fun _ hj => (mem_Ico.1 hj).2.trans_le (hmg.trans (hgl.trans hl))) hTE)
    (hp (fun _ hj => (mem_Ico.1 hj).2.trans_le (hgl.trans hl)) hTG)
    (hp (fun _ hj => (mem_Ico.1 hj).2.trans_le hl) hTL)
    (fun j hj => hnear _ (hU j hj))

#print axioms comb_early_cell_potential
#print axioms comb_early_cell_potential_at_size

end

end GW.LEANFULLC
