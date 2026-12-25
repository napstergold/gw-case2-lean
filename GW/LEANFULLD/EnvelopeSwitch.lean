import GW.LEANFULLD.OneSidedSwitch
import GW.LEANFULLD.SignedFixedWindow
import GW.LEANINT6.Main

/-! On the finite sample, a strict gap for the shifted retained oracle
forces every maximizing interpolation below the test level. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG2 LEANG3 LEANMIX LEANFULLC LEANFBALL LEANJ4A LEANTILT LEANI1

private abbrev I := Icc (0 : ℝ) 1

private theorem right_witness_of_gap {F : ℝ → ℝ} {R δ ξ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδR : δ ≤ R) (hξ : 0 < ξ)
    (hbound : BddBelow (F '' Icc (-R) R))
    (hgap : 2*ξ < sInf (F '' Icc (-R) δ) - sInf (F '' Icc (-R) R)) :
    ∃ q ∈ Icc 0 R, ∀ s ∈ Icc (-R) 0, F q+ξ < F s := by
  have hw : (Icc (-R) R).Nonempty := ⟨0, neg_nonpos.mpr hR,hR⟩
  obtain ⟨_,⟨q,hq,rfl⟩,hqinf⟩ := exists_lt_of_csInf_lt (hw.image F)
    (lt_add_of_pos_right (sInf (F '' Icc (-R) R)) hξ)
  have hleft := hbound.mono (image_mono (Icc_subset_Icc le_rfl hδR))
  have hq₀ : 0 ≤ q := by
    by_contra! hneg
    have hle := csInf_le hleft (mem_image_of_mem F (show q ∈ Icc (-R) δ from ⟨hq.1,hneg.le.trans hδ⟩))
    linarith only [hle,hqinf,hgap,hξ]
  refine ⟨q,⟨hq₀,hq.2⟩,fun s hs => ?_⟩
  have hle := csInf_le hleft (mem_image_of_mem F (show s ∈ Icc (-R) δ from ⟨hs.1,hs.2.trans hδ⟩))
  linarith only [hle,hqinf,hgap]

set_option maxHeartbeats 850000 in
/-- The one-sided finite-row implication uses the left crossing, the
signed approximation and the retained-oracle gap on the same sample. -/
theorem eventual_shifted_gap_implies_all_below
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {K y D width C : ℝ} {A γ : ℝ≥0} (hK : 0 < K) (hD : 0 < D)
    (hwidth : D < width) (hγ : 0 < γ) (hcont : ContinuousAt J (y,y)) (hdiag : 0 < J (y,y))
    (hcap : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 K)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (y-D) (y+D) → RowIntegralBound J x C)
    (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    {f : Filter ℕ} (hf : f ≤ atTop) {m : ℝ} (z : ℝ) (R : ℕ) {B Q δ ξ ε : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hδ : 0 < δ) (hδR : δ < R) (hξ : 0 < ξ) (hε : 0 < ε)
    (hleft : ∀ᶠ n in f, Except (sampleLaw μ id n) (ENNReal.ofReal (ε/5)) (fun row =>
      ∀ F ∈ fits row, F (y-scale n*R) < LEANINT.testLevel y z n))
    (hfit : ∀ᶠ n in f, Except (sampleLaw μ id n) (ENNReal.ofReal (ε/5)) (fun row =>
      ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B Q n F ∧
        radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n) /
          (scale n*Real.log n) ≤ -m)) :
    ∀ᶠ n in f, Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
      let oracle := LEANH2.oracle y (cutoff (5/12) n) (scale n) (LEANINT.testLevel y z n) R row
      row ∈ LEANINT.oracleGapSet (fun _ s => oracle s-m*(s+R)) R ξ (Icc (-(R : ℝ)) δ) →
        ∀ F ∈ fits row, F y ≤ LEANINT.testLevel y z n) := by
  have hε₅ : 0 < ε/5 := by positivity
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hscore := eventual_comb_signed_fixed_window_score μ hJ hμ hsym hK hD hwidth hγ
    hcont hcap hreg hR2 hD₀ hD₁ hB hQ z R hε₅ (half_pos hξ)
  have hgeom := LEANI2.eventual_geometry μ hJ hμ hy hcont hdiag z R δ hδ hδR hε₅
  have horacle := LEANINT6.eventual_raw_score_eq_retained μ hJ hμ hcont z R hε₅
  have hret := eventually_cutoff_geometry (α := 5/12) (z := z) (R := R) hy.1 hy.2 (by norm_num)
  filter_upwards [hleft,hfit,hf hscore,hf hgeom,hf horacle,hf hret] with n hl hfball hs hg ho hret
  have hbudget : ENNReal.ofReal (ε/5)+(ENNReal.ofReal (ε/5)+(ENNReal.ofReal (ε/5)+
      (ENNReal.ofReal (ε/5)+ENNReal.ofReal (ε/5)))) = ENNReal.ofReal ε := by
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine (hl.union (hfball.union (hs.union (hg.union ho)))).mono hbudget.le ?_
  rintro row ⟨hleft,hfit,hscore,⟨ha,hb,hgeom⟩,htruth⟩
  dsimp only
  intro hgap F hF
  let r := scale n
  let x := LEANINT.testLevel y z n
  let o := LEANH2.oracle y (cutoff (5/12) n) r x R row
  let tilt := radialTilt (foldedRow (fun x u => J (x,u)) F y) D (cutoff (5/12) n)/(r*Real.log n)
  obtain ⟨hball,htilt⟩ := hfit F hF
  have hcmp (s : ℝ) (hs : s ∈ Icc (-(R:ℝ)) R) :
      |sampleScore (observations row) F x y r R s-(o s+tilt*(s+R))| ≤ ξ/2 := by
    have hp := hscore F hF hball s hs
    change |sampleScore (observations row) F x y r R s-
      (sampleScore (observations row) id x y r R s+tilt*(s+R))| ≤ _ at hp
    have heq : sampleScore (observations row) id x y r R s = o s := htruth s hs
    rwa [heq] at hp
  obtain ⟨hc,hc₀,hc₁,hcut,_⟩ := hret
  have hraw : BddBelow (o '' Icc (-(R : ℝ)) R) :=
    LEANH2.oracle_bddBelow hgeom.radius.le hc hcut hc₀ hc₁ row
  obtain ⟨L,hL⟩ := hraw
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  have hbound : BddBelow ((fun s => o s-m*(s+R)) '' Icc (-(R : ℝ)) R) := by
    refine ⟨L-|m| * (2*R),?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hs₀ : 0 ≤ s+R := by linarith [hs.1]
    have hs₁ : s+R ≤ 2*R := by linarith [hs.2]
    have hmul := mul_le_mul (le_abs_self m) hs₁ hs₀ (abs_nonneg m)
    have hl := hL (mem_image_of_mem o hs)
    change L ≤ o s at hl
    change L-|m| * (2*R) ≤ o s-m*(s+R)
    linarith only [hl,hmul]
  obtain ⟨q,hq,hqgap⟩ := right_witness_of_gap hR hδ.le hδR.le hξ hbound hgap
  apply comb_one_sided_likelihood_switch hF hR ha hb hgeom (hleft F hF) htilt hcmp
  refine ⟨q,hq,fun s hs => ?_⟩
  have hqgap' := hqgap s hs
  linarith only [hqgap']

#print axioms right_witness_of_gap
#print axioms eventual_shifted_gap_implies_all_below

end GW.LEANFULLD
