import GW.LEANPRE2.Assembly
import GW.LEANANCH2.Cutoffs
import GW.LEANANCH2.RowData

/-! Equation (9) in the preliminary induction. The two centre windows
share the outer cutoff and the compact row data. -/

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace GW.LEANPRE2

open LEANG1 LEANMIX LEANANC LEANQR LEANUNIF LEANTILT LEANANCH LEANINT9 LEANFBALL LEANJ4A LEANANCH2
open private cutoff_integrable from GW.LEANANCH2.Event

private abbrev I := Icc (0 : ℝ) 1

private theorem halving_anchor_on_window_of_rows (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hcap : ∀ p, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-4*D) (hhi : y+4*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 4*D → |v-y| ≤ 4*D → κ ≤ symmetricRow J x v)
    {dw : ℝ → ℝ → ℝ} {β' : ℝ → ℝ} {A L B' : ℝ≥0} {P C W : ℝ}
    (hp : 0 ≤ P) (hc : 0 ≤ C) (hw : 0 ≤ W)
    (rows : AnchorRows (symmetricRow J) (upperMass (symmetricRow J)) (lowerMass (symmetricRow J))
      (fun x => ∫ v, symmetricRow J x v ∂LEANANC.rowMeasure) dw β' A L B' P C W)
    {χ ω χ' ω' : ℝ → ℝ} {U V N : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0) (hχ1 : ∀ d, 2 ≤ d → χ d = 1)
    (hω0 : ∀ d, 2 * D ≤ d → ω d = 0) (hω1 : ∀ d, d ≤ D → ω d = 1)
    (hχ' : ∀ d, HasDerivAt χ (χ' d) d) (hω' : ∀ d, HasDerivAt ω (ω' d) d)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hbχ : ∀ d, |χ' d| ≤ U) (hbω : ∀ d, |ω' d| ≤ V)
    {dJ : ℝ → ℝ → ℝ}
    (hJ' : ∀ z, |z-y| ≤ D → ∀ x ∈ I, x ≠ z →
      HasDerivWithinAt (symmetricRow J z) (dJ z x) I x)
    (hcJ' : ∀ z, |z-y| ≤ D → ∀ x ∈ I, x ≠ z → ContinuousWithinAt (dJ z) I x)
    (hnJ : ∀ z, |z-y| ≤ D → ∀ x ∈ I, x ≠ z → |dJ z x| ≤ N) :
    ∀ B > 0, ∀ K₀ ≥ (1:ℝ), ∃ C₀ ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ z, |z-y| ≤ D → ∀ row : Sample n, RectangleCounts μ row →
      ∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
      ∀ Δ ∈ Icc (fittingFloor K₀ n) (coarseRadius n),
      (∀ v, |v-z| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ) →
      |radialTilt (foldedRow (symmetricRow J) F z) D (anchorScale n)| ≤
        C₀*(Δ+preliminaryRadius B n) := by
  intro b hb a ha
  let S := symmetricRow J
  have hS₀ (x v : ℝ) : 0 ≤ S x v := hJ₀ _
  have hScap (x v : ℝ) : |S x v| ≤ K := (abs_of_nonneg (hS₀ x v)).trans_le (hcap _)
  have hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2) :=
    hJ.comp ((measurable_fst.min measurable_snd).prodMk (measurable_fst.max measurable_snd))
  have hweights (z : ℝ) (hz : |z-y| ≤ D) (x : ℝ) (hx : x ∈ I) :
      |S z x| ≤ Real.sqrt (4*K) *
        Real.sqrt (∫ v, S x v ∂LEANANC.rowMeasure) := by
    have hz' := abs_le.mp hz
    have hzI : z ∈ I := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have hh := compact_row_sqrt_bound hJ hJ₀ hK (fun p _ => hcap p) hLip hx hzI
    rw [visit_weight_eq_mass hJ₀] at hh
    rw [abs_of_nonneg (hS₀ z x)]
    have hsym : S z x = S x z := by simp only [S, symmetricRow, min_comm, max_comm]
    rw [hsym]
    exact hh
  obtain ⟨R,hR,hestimate⟩ := anchor_equation (B₁ := b) (C₇ := 2571)
    rows hp hc hw hN hU hV hκ hD hK.le (Real.sqrt_nonneg _) (by norm_num)
    hχ hω hχ0 hχ1 hω0 hω1 (fun z _ x _ => hScap z x) hweights hlo.le hhi.le
    (fun x _ v _ => hS₀ x v)
    (fun x _ => integral_nonneg (indicator_nonneg (fun _ _ => hS₀ x _)))
    (fun x _ => integral_nonneg (indicator_nonneg (fun _ _ => hS₀ x _)))
    hpositive hχ' hω' hcχ hcω hbχ hbω hJ' hcJ' hnJ
  have hNa := tendsto_natCast_atTop_atTop (R := ℝ)
  have hR' := (hR.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let c := 4*K + Real.sqrt (4*K)/D + 1
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [hNa.eventually hestimate, hNa.eventually hR',
    eventual_preliminary_volterra_scales hD ha, eventually_ge_atTop (2:ℕ)] with n hest hrem hscale hn
  intro z hz row hrect F hF hfit Δ hΔ hlocal
  obtain ⟨hN,_,hΔ₀,hfloor,_,_,_,hbuf,hbufD,_⟩ := hscale Δ hΔ
  have hz' := abs_le.mp hz
  have hs : 0 < anchorScale n := Real.rpow_pos_of_pos hN _
  have hf : 0 < fitScale n := Real.rpow_pos_of_pos hN _
  have hE : 0 ≤ preliminaryRadius b n := (Real.sqrt_nonneg _).trans hfit
  have hrest : R n ≤ fitScale n := by
    change R n / fitScale n < 1 at hrem
    exact le_of_lt (by simpa using (div_lt_iff₀ hf).mp hrem)
  obtain ⟨hi,henergy⟩ := anchor_energy_of_fitting μ hJ hJ₀ hμ hK.le (fun p _ => hcap p) hF.1 hfit
  obtain ⟨hsharp,hcut⟩ := cutoff_integrable hS hF.1 hs hK.le (hScap z)
    (continuous_iff_continuousAt.mpr fun x => (hχ' x).continuousAt).measurable
    (continuous_iff_continuousAt.mpr fun x => (hω' x).continuousAt).measurable hχ hω hχ0
  have hmain := hest z hz (fun x => F x-x) Δ (preliminaryRadius b n)
    hΔ₀.le hE (fun x _ hx => hlocal x (hx.trans (by linarith only [hs,hbuf])))
    hi henergy (by unfold preliminaryRadius fitScale; norm_num [mul_assoc]) hsharp hcut
    (fun u t hφ h₀ h₁ ht hder =>
      compact_information_weak_score μ hJ hJ₀ hμ hK.le hcap hn hrect hF hfit hφ h₀ h₁ ht hder)
  rw [radial_eq_sharp hS hF.1 hs (by linarith only [hs,hbuf,hbufD])
    (by linarith only [hlo,hD,hz'.1]) (by linarith only [hhi,hD,hz'.2]) hK.le (hScap z)]
  apply hmain.trans
  dsimp [c]
  nlinarith only [hfloor,hrest,mul_nonneg hΔ₀.le (div_nonneg (Real.sqrt_nonneg (4*K)) hD.le),
    mul_nonneg hE hK.le, hE]

/-- Compact signed weak-score and weighted-row normalization give the
preliminary anchor uniformly throughout both overlapping windows. -/
theorem halving_anchor_of_rows (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hcap : ∀ p, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-5*D) (hhi : y+5*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 5*D → |v-y| ≤ 5*D → κ ≤ symmetricRow J x v)
    {dw : ℝ → ℝ → ℝ} {β' : ℝ → ℝ} {A L B' : ℝ≥0} {P C W : ℝ}
    (hp : 0 ≤ P) (hc : 0 ≤ C) (hw₀ : 0 ≤ W)
    (rows : AnchorRows (symmetricRow J) (upperMass (symmetricRow J)) (lowerMass (symmetricRow J))
      (fun x => ∫ v, symmetricRow J x v ∂LEANANC.rowMeasure) dw β' A L B' P C W)
    {χ ω χ' ω' : ℝ → ℝ} {U V N : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0) (hχ1 : ∀ d, 2 ≤ d → χ d = 1)
    (hω0 : ∀ d, 2 * D ≤ d → ω d = 0) (hω1 : ∀ d, d ≤ D → ω d = 1)
    (hχ' : ∀ d, HasDerivAt χ (χ' d) d) (hω' : ∀ d, HasDerivAt ω (ω' d) d)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hbχ : ∀ d, |χ' d| ≤ U) (hbω : ∀ d, |ω' d| ≤ V)
    {dJ : ℝ → ℝ → ℝ}
    (hJ' : ∀ z, |z-y| ≤ 2*D → ∀ x ∈ I, x ≠ z →
      HasDerivWithinAt (symmetricRow J z) (dJ z x) I x)
    (hcJ' : ∀ z, |z-y| ≤ 2*D → ∀ x ∈ I, x ≠ z → ContinuousWithinAt (dJ z) I x)
    (hnJ : ∀ z, |z-y| ≤ 2*D → ∀ x ∈ I, x ≠ z → |dJ z x| ≤ N) :
    HalvingAnchor μ J y D := by
  have hanchor (w : ℝ) (hw : |w-y| ≤ D) :
      ∀ B > 0, ∀ K₀ ≥ (1:ℝ), ∃ C₀ ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
        ∀ z, |z-w| ≤ D → ∀ row : Sample n, RectangleCounts μ row →
        ∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
        ∀ Δ ∈ Icc (fittingFloor K₀ n) (coarseRadius n),
        (∀ v, |v-z| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ) →
        |radialTilt (foldedRow (symmetricRow J) F z) D (anchorScale n)| ≤
          C₀*(Δ+preliminaryRadius B n) := by
    have hw' := abs_le.mp hw
    have hdist {z r : ℝ} (hz : |z-w| ≤ r) : |z-y| ≤ r+D := by
      rw [show z-y = (z-w)+(w-y) by ring]
      exact (abs_add_le _ _).trans (add_le_add hz hw)
    have hder {z : ℝ} (hz : |z-w| ≤ D) : |z-y| ≤ 2*D :=
      (hdist hz).trans_eq (by ring)
    exact halving_anchor_on_window_of_rows μ hJ hJ₀ hμ hK hcap hLip hD hκ
      (by linarith [hw'.1]) (by linarith [hw'.2])
      (fun x v hx hv => hpositive x v ((hdist hx).trans_eq (by ring)) ((hdist hv).trans_eq (by ring)))
      hp hc hw₀ rows hU hV hN hχ hω hχ0 hχ1 hω0 hω1 hχ' hω' hcχ hcω hbχ hbω
      (fun z hz => hJ' z (hder hz)) (fun z hz => hcJ' z (hder hz)) (fun z hz => hnJ z (hder hz))
  intro B hB K₀ hK₀
  obtain ⟨CL,hCL,hleft⟩ := hanchor (y-D) (by simpa only [sub_sub_cancel_left,abs_neg,abs_of_pos hD] using (le_refl D)) B hB K₀ hK₀
  obtain ⟨CR,hCR,hright⟩ := hanchor (y+D) (by simpa only [add_sub_cancel_left,abs_of_pos hD] using (le_refl D)) B hB K₀ hK₀
  refine ⟨max CL CR,hCL.trans (le_max_left _ _),?_⟩
  filter_upwards [hleft,hright] with n hleft hright
  intro z hz row hrect F hF henergy Δ hΔ hlocal
  have hE : 0 ≤ Δ + preliminaryRadius B n := by
    have hΔ' : 0 ≤ Δ := (show 0 ≤ fittingFloor K₀ n by
      unfold fittingFloor; exact mul_nonneg (zero_le_one.trans hK₀) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hΔ.1
    exact add_nonneg hΔ' ((Real.sqrt_nonneg _).trans henergy)
  rcases le_total z y with hz' | hz'
  · have hdist : |z-(y-D)| ≤ D := abs_le.mpr ⟨by linarith [hz.1],by linarith⟩
    exact (hleft z hdist row hrect F hF henergy Δ hΔ hlocal).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  · have hdist : |z-(y+D)| ≤ D := abs_le.mpr ⟨by linarith,by linarith [hz.2]⟩
    exact (hright z hdist row hrect F hF henergy Δ hΔ hlocal).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)

/-- A density with the closed-interval derivative and half-row
curvature data supplies the halving anchor through the same compact row
constructor and smooth cutoffs as the final anchor. -/
theorem halving_anchor_of_row_derivatives
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K : ℝ≥0} (hK : 0 < (K:ℝ)) (hcap : ∀ p, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    {y D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-5*D) (hhi : y+5*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 5*D → |v-y| ≤ 5*D → κ ≤ symmetricRow J x v)
    {C P : ℝ} (hC : 0 ≤ C)
    (hcurv : ∀ x ∈ I,
      ConcaveOn ℝ (Icc 0 x) (fun t => symmetricRow J x t-C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => symmetricRow J x t-C*t^2))
    {β' : ℝ → ℝ}
    (hb : ∀ x ∈ I, HasDerivWithinAt
      (anchorBeta (symmetricRow J) (upperMass (symmetricRow J)) (lowerMass (symmetricRow J)))
      (β' x) I x)
    (hbc : ContinuousOn β' I) (hbp : ∀ x ∈ I, |β' x| ≤ P)
    {dS : ℝ → ℝ → ℝ} {B : ℝ≥0}
    (hd : ∀ x ∈ I, ∀ v ∈ I, v ≠ x →
      HasDerivWithinAt (fun z => symmetricRow J z v) (dS x v) I x)
    (hdm : ∀ x ∈ I, AEStronglyMeasurable (dS x) rowMeasure)
    (hdb : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → |dS x v| ≤ B)
    (hdc : ∀ x ∈ I, ∀ v ∈ I, v ≠ x → ContinuousWithinAt (fun z => dS z v) I x) :
    HalvingAnchor μ J y D := by
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ0,hχ1,hω0,hω1,hχ',hω',hcχ,hcω,hbχ,hbω⟩ :=
    exists_anchor_cutoffs hD
  have hP : 0 ≤ P := (abs_nonneg _).trans (hbp 0 (by norm_num [I]))
  have hzI {z : ℝ} (hz : |z-y| ≤ 2*D) : z ∈ I :=
    ⟨by linarith [(abs_le.mp hz).1],by linarith [(abs_le.mp hz).2]⟩
  have hs (z : ℝ) : symmetricRow J z = fun x => symmetricRow J x z := by
    funext x
    exact congrArg J (Prod.ext (min_comm z x) (max_comm z x))
  exact halving_anchor_of_rows μ hJ hJ₀ hμ hK hcap hLip hD hκ hlo hhi hpositive
    hP ((Real.sqrt_nonneg _).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
    (anchor_rows_of_derivatives hJ hJ₀ hK (fun p _ => hcap p) hLip hC hcurv hb hbc hbp hd hdm hdb hdc)
    hU hV B.2 hχ hω hχ0 hχ1 hω0 hω1 hχ' hω' hcχ hcω hbχ hbω
    (dJ := fun z x => dS x z)
    (fun z hz x hx hne => by rw [hs]; exact hd x hx z (hzI hz) (Ne.symm hne))
    (fun z hz x hx hne => hdc x hx z (hzI hz) (Ne.symm hne))
    (fun z hz x hx hne => hdb x hx z (hzI hz) (Ne.symm hne))

#print axioms halving_anchor_on_window_of_rows
#print axioms halving_anchor_of_rows
#print axioms halving_anchor_of_row_derivatives

end GW.LEANPRE2
