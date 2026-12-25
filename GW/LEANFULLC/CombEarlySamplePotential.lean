import GW.LEANFULLC.CombEarlySample

/-! Apply the outgoing bound to the cell cuts in the ordinary likelihood. -/

open Finset

namespace GW.LEANFULLC

open LEANG1 LEANSW

noncomputable section

/-- The counted intervals are the actual cell intervals. The only
remaining sample inputs are the upper counts and common fitting bounds. -/
theorem comb_early_cell_potential_of_sample_counts {D : CombDesign} (hD : D.allowed)
    (stage : ℕ) (i : Fin (D.cells stage)) (w : Sample (D.n stage))
    {F : ℝ → ℝ} (hF : F ∈ fits w)
    (hleft : |F (78/100)-78/100| ≤ 1/1000)
    (hfirst : ∀ a, (visitPair (w a).1).1 < 78/100)
    (hend : ∀ a, (visitPair (w a).1).2 ≠ 78/100 ∧ (visitPair (w a).1).2 ≠ 869/1000)
    (hends : ∀ a, (visitPair (w a).1).2 ≠ D.center stage i-2*D.stripWidth stage ∧
      (visitPair (w a).1).2 ≠ D.center stage i+D.stripWidth stage)
    (hpeak : ∀ a b, combReturnLabel D (w a) = some b →
      (visitPair (w a).1).1 ∈ combPeakInterval D b)
    {r : CombReturnSlabRank (D.n stage)}
    (hr : combReturnSlabOrder false 0 (fun j => combReturnLabel D (w j))
      (fun j => (combReturnObserved (w j)).1) r)
    {e₀ B : ℝ} (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1/1000) (he₂ : e₀ ≤ D.peakWidth)
    (hB : 0 ≤ B) (herr : ∀ b x, x ∈ combPeakInterval D b → |F x-x| ≤ e₀) :
    let z := D.center stage i
    let d := D.stripWidth stage
    let N := (D.n stage : ℝ)*D.a stage/D.cells stage
    let c := combReturnVisitCut w r
    let k := c (z-2*d)
    let m := c (z-d)
    let g := c (z+d)
    let l := c (z+2*d)
    let E := Ico k m
    let G := Ico m g
    let L := Ico g l
    let X := combReturnRankOracle w r
    let A := combReturnRankDiscrepancy D w r
    let count x y := ((univ.filter (fun j => (visitPair (w j).1).2 ∈ Set.Ioc x y ∧
      (w j).2 ≠ 0)).card : ℝ)
    count (z-2*d) (z-d) ≤ N → count (z-d) (z+d) ≤ N → count (z+d) (z+2*d) ≤ N →
    (∀ b u, u ∈ combCheckpointBand →
      |∫ x, (F x-x)*combReturnForcing D b u z x ∂combCoreLaw b| ≤ B) →
    max 0 (min (X E) (-X L)) - |X G| - 410*D.theta*D.lambda*Real.sqrt N -
      2*N*(3*B+80*e₀^2) - 500*D.peakWidth*(A E 1+A G 0+A L 2) ≤
      combPrefixPotential w F (combReturnRankCut w r m) := by
  intro z d N c k m g l E G L X A count hE hG hL hforce
  obtain ⟨ha,hb,h₀,h₁,h₂,h₃,_⟩ := comb_early_cell_cut_window hD stage i
  obtain ⟨_,he,hg,hl⟩ := comb_early_cell_rank_profiles hD stage i w hend hends hr
  have hc := comb_return_visit_cut_mono w r
  have hz₀ : (78:ℝ)/100 ≤ z-2*d := ha.trans h₀
  have hkm : k ≤ m := hc h₁
  have hmg : m ≤ g := hc h₂
  have hgl : g ≤ l := hc h₃
  have hlr : l ≤ r.1.val := cutCount_le _ _ _
  have hcount (a b : ℝ) (ha : (78:ℝ)/100 ≤ a) (hb : b ≤ (869:ℝ)/1000) :
      ((Ico (c a) (c b)).card : ℝ) = count a b :=
    congrArg (fun n : ℕ => (n : ℝ)) (comb_return_visit_stretch_card D w hend hr ha hb)
  refine comb_early_cell_potential_at_size hD stage i w hF hleft hfirst hend hpeak hr
    hkm hmg hgl hlr he₀ he₁ he₂ hB herr ?_ ?_ ?_ he hg hl ?_ hforce
  · exact (hcount _ _ hz₀ (h₂.trans (h₃.trans hb))).trans_le hE
  · exact (hcount _ _ (hz₀.trans h₁) (h₃.trans hb)).trans_le hG
  · exact (hcount _ _ (hz₀.trans (h₁.trans h₂)) hb).trans_le hL
  · intro j hj
    have hu := ((comb_return_visit_stretch_mem D w hr (z-2*d) (z+2*d) j).1 hj).2
    exact ⟨hu.1.le,hu.2⟩

#print axioms comb_early_cell_potential_of_sample_counts

end

end GW.LEANFULLC
