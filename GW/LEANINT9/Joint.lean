import GW.LEANINT9.Annular

/-! Close the joint-event handoff without asking for a final-scale
population tilt or any of the downstream crossing/slab events. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANINT9

open LEANG1 LEANMIX LEANG3 LEANANN2 LEANTILT LEANQR LEANFBALL LEANJ4A LEANUNIF

noncomputable section

/-- The exact remaining anchor estimate at the polynomial radius, on
the compact rectangle and fitting events. The two constants of the
fitting balls are fixed before the sample size is sent to infinity. -/
def AnchorEvent (μ : Measure (Schedule 1)) (J : ℝ × ℝ → ℝ) (y D : ℝ) : Prop :=
  ∀ B > 0, ∀ A ≥ 1, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
    ∀ row : Sample n, RectangleCounts μ row →
      ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) y D B A n F →
        |radialTilt (foldedRow (symmetricRow J) F y) D (LEANANCH.anchorScale n)| ≤
          C*(A*LEANANCH.fitScale n + preliminaryRadius B n)

/-- Intersect the measurable fitting and rectangle exceptions first.
Then the deterministic score equation holds for all fits and all radii
on the same event, and Volterra propagation gives the required tilt. -/
theorem fitting_and_tilt_from_compact_sampling
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (d : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p)
    (hmargins : HalvingEvent μ y D) (hanchor : AnchorEvent μ J y D) :
    FittingAndTilt μ J y D := by
  have hcapT (p) (_ : p ∈ orderedTriangle 0 1) : J p ≤ K := (le_abs_self _).trans (hcap p)
  have hpos' : ∀ p ∈ Icc (y-D) (y+2*D) ×ˢ Icc (y-D) (y+2*D), κ ≤ J p := by
    intro p hp
    exact hpositive p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hlo' : 0 < y-D := by linarith
  have hhi' : y+2*D < 1 := by linarith
  obtain ⟨φ,hφ,Ceq,hCeq,hboxes⟩ :=
    score_boxes_of_fitting μ hJ hμ hK hJ₀ hcap hLip hD hκ hlo' hhi' hpos'
  intro ε hε
  obtain ⟨B,hB,A₀,hA₀,hball⟩ := fitting_event_of_halving μ d hJ hμ hK.le hcapT
    hD hκ hlo hhi hpositive hmargins (half_pos hε)
  let A := max 1 A₀
  have hA : 1 ≤ A := le_max_left _ _
  have hAp : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨Canc,hCanc,ha⟩ := hanchor B hB A hA
  let C₀ := Ceq+Canc
  let W := max 1 (1/Real.sqrt (κ*D))
  let θ : ℝ := 1/1200
  let C := 2*(C₀+2*K+4*K*Real.log 2)/θ+14*K
  let τ (n : ℕ) := C*(W*B*(Real.log n)^(-1/2:ℝ) +
    A*(Real.log n)^(-2/3:ℝ)*(1+Real.log (Real.log n)))
  refine ⟨B,hB,A,hAp,τ,normalized_volterra_rate A (W*B) C,?_⟩
  filter_upwards [hball, compact_annular_rectangle_event μ hJ hμ hK.le hcapT (half_pos hε),
    ha, hboxes B A hA, eventual_volterra_scales hA hD] with n hfit hrect ha hscore hscale
  have hεadd : ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
    congr 1
    ring
  refine (hfit.union hrect).mono hεadd.le ?_
  intro row hrow F hF
  let L := Real.log n
  let r := LEANI1.scale n
  let Δ := A*LEANANCH.fitScale n
  let dRet := r*clock n^24
  let E₀ := preliminaryRadius B n
  let E := W*E₀
  obtain ⟨hn,hL,hr,hΔ,_,_,hdlo,hdhi,hsep,h8,hbD,hlog⟩ := hscale
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hN₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hE₀ : 0 ≤ E₀ := by unfold E₀ preliminaryRadius; positivity
  have hWE : 0 ≤ E := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hE₀
  obtain ⟨_,_,hΔeq,hEeq⟩ := fitting_radii_on_clock hn B A
  have hclock4 : clock n ^ 4 = L^(1/3:ℝ) := by
    unfold clock
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num
  have hclock6 : clock n ^ 6 = L^(1/2:ℝ) := by
    unfold clock
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num
  rw [hclock4] at hΔeq
  rw [hclock6] at hEeq
  have hΔnorm : Δ ≤ A*r*L^(1/3:ℝ) := by
    have heq : Δ = fittingFloor A n := by simp only [Δ, fittingFloor, LEANANCH.fitScale, neg_div]
    rw [heq, hΔeq, mul_assoc]
  have hEnorm : E ≤ W*B*r*L^(1/2:ℝ) := by
    dsimp only [E,E₀]
    rw [hEeq]
    exact le_of_eq (by ring)
  have hfitA : inFittingBalls (twoVisitDesign μ) y D B A n F :=
    ⟨(hrow.1 F hF).1, fun t ht =>
      ((hrow.1 F hF).2 t ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN₀.le _))⟩
  refine ⟨hfitA,?_⟩
  have hf (v : ℝ) (hv : |v-y| ≤ D) : |F v-v| ≤ Δ := by
    simpa only [Δ, fittingFloor, LEANANCH.fitScale, neg_div] using
      hfitA.2 v ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  have hanchoreq : LEANANCH.anchorScale n = Real.exp (-(θ*L)) := by
    rw [LEANANCH.anchorScale, Real.rpow_def_of_pos hN₀]
    congr 1
    dsimp [θ,L]
    ring
  have hsD : 3*Real.exp (-(θ*L)) ≤ D := by
    rw [← hanchoreq]
    linarith [h8,hbD, Real.rpow_pos_of_pos hN₀ (-1/1200 : ℝ)]
  have hgeo (v : ℝ) (hv : |v-y| ≤ D) :
      (min y v,max y v) ∈ closedTriangle ∧ dist (min y v,max y v) (y,y) ≤ |v-y| := by
    have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have hv₀ : v ∈ Icc (0:ℝ) 1 := ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩
    constructor
    · exact ⟨⟨le_min hy.1 hv₀.1,(min_le_left _ _).trans hy.2⟩,
        ⟨hy.1.trans (le_max_left _ _),max_le hy.2 hv₀.2⟩,(min_le_left _ _).trans (le_max_left _ _)⟩
    · rcases le_total y v with h | h
      · simp [min_eq_left h,max_eq_right h,Prod.dist_eq,Real.dist_eq]
      · simp [min_eq_right h,max_eq_left h,Prod.dist_eq,Real.dist_eq]
  have hyT : (y,y) ∈ closedTriangle :=
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,le_rfl⟩
  have hJrow (v : ℝ) (hv : |v-y| ≤ D) :
      |symmetricRow J y v - J (y,y)| ≤ K*|v-y| :=
    (hLip _ (hgeo v hv).1 _ hyT).trans (mul_le_mul_of_nonneg_left (hgeo v hv).2 hK.le)
  have hEle : E₀ ≤ E := le_mul_of_one_le_left hE₀ (le_max_left _ _)
  apply normalized_tilt_of_anchored_score_boxes (φ := φ) (K := K) (Kq := K) (C₀ := C₀)
    (E := E) (Δ := Δ) (BLoc := A) (B₁ := W*B) (b := dRet)
    (θ := θ) hF.1.1.measurable hJ hφ (by norm_num [θ]) hL hr hΔ hWE hK.le hK.le
    (by dsimp [C₀]; positivity)
    hdlo hdhi (hsep.trans_eq hanchoreq) hsD hlog hf
    (fun v hv => hf v (by linarith [Real.exp_pos (-(θ*L))]))
    (fun v _ => hcap _) hJrow hΔnorm hEnorm
  · rw [← hanchoreq]
    exact (ha row hrow.2 F hF hfitA).trans
      (mul_le_mul (by dsimp [C₀]; linarith) (add_le_add_left hEle _)
        (add_nonneg hΔ.le hE₀) (by dsimp [C₀]; positivity))
  · intro s hs
    rw [← hanchoreq] at hs
    exact (hscore row hrow.2 F hF hfitA s hs).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (add_nonneg hΔ.le hWE))

#print axioms fitting_and_tilt_from_compact_sampling

end
end GW.LEANINT9
