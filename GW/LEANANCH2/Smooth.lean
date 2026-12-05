import GW.LEANANCH2.Beta
import GW.LEANANCH2.Cutoffs

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace GW.LEANANCH2

open LEANG1 LEANMIX LEANQR LEANUNIF LEANANC LEANINT9

open private ordered_mem from GW.LEANUNIF.Energy

private abbrev I := Icc (0 : ℝ) 1

private theorem sectionDerivative {G : ℝ × ℝ → ℝ} (hG : Differentiable ℝ G) (x v : ℝ) :
    HasDerivAt (fun z => G (z,v)) (fderiv ℝ G (x,v) (1,0)) x ∧
    HasDerivAt (fun z => G (v,z)) (fderiv ℝ G (v,x) (0,1)) x := by
  exact ⟨(hG (x,v)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x v)),
    (hG (v,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x v).prodMk (hasDerivAt_id x))⟩

/-- The two smooth ordered sections give a common upper quadratic
curvature bound for all half-rows, including rows through either endpoint. -/
private theorem smooth_row_curvature {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) :
    ∃ C ≥ (0:ℝ), ∀ x ∈ I,
      ConcaveOn ℝ (Icc 0 x) (fun t => G (t,x)-C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => G (x,t)-C*t^2) := by
  let P₁ (p : ℝ × ℝ) := fderiv ℝ G p (1,0)
  let P₂ (p : ℝ × ℝ) := fderiv ℝ G p (0,1)
  have hp : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hp₁ : ContDiff ℝ 1 P₁ := hp.clm_apply contDiff_const
  have hp₂ : ContDiff ℝ 1 P₂ := hp.clm_apply contDiff_const
  let Q₁ (p : ℝ × ℝ) := fderiv ℝ P₁ p (1,0)
  let Q₂ (p : ℝ × ℝ) := fderiv ℝ P₂ p (0,1)
  have hQ₁ : Continuous Q₁ := (hp₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hQ₂ : Continuous Q₂ := (hp₂.continuous_fderiv (by norm_num)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image
    ((hQ₁.abs.max hQ₂.abs).continuousOn)
  have hb (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : Q₁ p ≤ C ∧ Q₂ p ≤ C := by
    have h := hC (mem_image_of_mem (fun p => max |Q₁ p| |Q₂ p|) hp)
    exact ⟨(le_abs_self _).trans ((le_max_left _ _).trans h),
      (le_abs_self _).trans ((le_max_right _ _).trans h)⟩
  have hnonneg : 0 ≤ C := (abs_nonneg (Q₁ (0,0))).trans
    ((le_max_left _ _).trans (hC (mem_image_of_mem _ (by simp : (0,0) ∈ I ×ˢ I))))
  refine ⟨C, hnonneg, ?_⟩
  intro x hx
  have hconc {D : Set ℝ} (hD : Convex ℝ D) {f p Q : ℝ → ℝ}
      (hf : ∀ t, HasDerivAt f (p t) t) (hp' : ∀ t, HasDerivAt p (Q t) t)
      (hq : ∀ t ∈ D, Q t ≤ C) : ConcaveOn ℝ D (fun t => f t-C*t^2) := by
    let l (t : ℝ) := f t-C*t^2
    have hl (t : ℝ) : HasDerivAt l (p t-C*(2*t)) t := by
      simpa only [l, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, mul_one] using
        (hf t).sub (((hasDerivAt_id t).pow 2).const_mul C)
    have hl' : deriv l = fun t => p t-C*(2*t) := funext fun t => (hl t).deriv
    have hll (t : ℝ) : HasDerivAt (deriv l) (Q t-C*2) t := by
      rw [hl']
      simpa using (hp' t).sub (((hasDerivAt_id t).const_mul 2).const_mul C)
    apply concaveOn_of_deriv2_nonpos hD
      (fun t _ => (hl t).continuousAt.continuousWithinAt)
      (fun t _ => (hl t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hll t).differentiableAt.differentiableWithinAt)
    intro t ht
    change deriv (deriv l) t ≤ 0
    rw [(hll t).deriv]
    linarith [hq t (interior_subset ht)]
  constructor
  · exact hconc (convex_Icc ..)
      (fun t => (sectionDerivative (hG.differentiable (by norm_num)) t x).1)
      (fun t => (sectionDerivative (hp₁.differentiable (by norm_num)) t x).1)
      (fun t ht => (hb (t,x) ⟨⟨ht.1,ht.2.trans hx.2⟩,hx⟩).1)
  · exact hconc (convex_Icc ..)
      (fun t => (sectionDerivative (hG.differentiable (by norm_num)) t x).2)
      (fun t => (sectionDerivative (hp₂.differentiable (by norm_num)) t x).2)
      (fun t ht => (hb (x,t) ⟨hx,⟨hx.1.trans ht.1,ht.2⟩⟩).2)

/-- The exact compact-sampling anchor event of LEANINT9. The closed-triangle
(C^2) density is supplied as the restriction of a smooth representative.
All anchor estimates, cutoffs and row coefficients are constructed. -/
theorem anchor_event_of_smooth_density (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J G : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hcap : ∀ p, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hG : ContDiff ℝ 2 G) (hJG : EqOn J G closedTriangle)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-4*D) (hhi : y+4*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 4*D → |v-y| ≤ 4*D → κ ≤ symmetricRow J x v) :
    AnchorEvent μ J y D := by
  let S := symmetricRow J
  let Sg := symmetricRow G
  have hsG (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : S x v = Sg x v :=
    hJG (ordered_mem hx hv)
  have hxwindow (z : ℝ) (hz : |z-y| ≤ D) : z ∈ I := by
    have hz' := abs_le.mp hz
    exact ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  obtain ⟨C,hC,hcurv⟩ := smooth_row_curvature hG
  have hcurv' (x : ℝ) (hx : x ∈ I) :
      ConcaveOn ℝ (Icc 0 x) (fun t => S x t-C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => S x t-C*t^2) := by
    obtain ⟨hl,hr⟩ := hcurv x hx
    refine ⟨hl.congr ?_,hr.congr ?_⟩
    · intro t ht
      change G (t,x)-C*t^2 = S x t-C*t^2
      rw [hsG x t hx ⟨ht.1,ht.2.trans hx.2⟩]
      simp [Sg, symmetricRow, min_eq_right ht.2, max_eq_left ht.2]
    · intro t ht
      change G (x,t)-C*t^2 = S x t-C*t^2
      rw [hsG x t hx ⟨hx.1.trans ht.1,ht.2⟩]
      simp [Sg, symmetricRow, min_eq_left ht.1, max_eq_right ht.1]
  have hβeq (x : ℝ) (hx : x ∈ I) :
      anchorBeta Sg (upperMass Sg) (lowerMass Sg) x =
        anchorBeta S (upperMass S) (lowerMass S) x := by
    unfold anchorBeta
    have hu : upperMass Sg x = upperMass S x := by
      apply integral_congr_ae
      filter_upwards [ae_mem_interval] with v hv
      by_cases h : v ∈ Ioi x <;> simp [h, hsG x v hx hv]
    have hl : lowerMass Sg x = lowerMass S x := by
      apply integral_congr_ae
      filter_upwards [ae_mem_interval] with v hv
      by_cases h : v ∈ Iio x <;> simp [h, hsG x v hx hv]
    rw [hu,hl]
    congr 1
    exact integral_congr_ae (ae_mem_interval.mono fun v hv =>
      congrArg (fun a => a*|x-v|) (hsG x v hx hv).symm)
  obtain ⟨β',P,hP,hβc,hβg,hβb⟩ := compact_beta_derivative (hG.of_le (by norm_num))
  have hβ (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt (anchorBeta S (upperMass S) (lowerMass S)) (β' x) I x :=
    (hβg x hx).congr (fun t ht => (hβeq t ht).symm) (hβeq x hx).symm
  let P₁ (p : ℝ × ℝ) := fderiv ℝ G p (1,0)
  let P₂ (p : ℝ × ℝ) := fderiv ℝ G p (0,1)
  let dS (x v : ℝ) := if x < v then P₁ (x,v) else P₂ (v,x)
  have hPg := hG.continuous_fderiv (by norm_num)
  have hP₁ : Continuous P₁ := hPg.clm_apply continuous_const
  have hP₂ : Continuous P₂ := hPg.clm_apply continuous_const
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).bddAbove_image
    ((hP₁.abs.max hP₂.abs).continuousOn)
  let B := Real.toNNReal M
  have hdball (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : |dS x v| ≤ B := by
    have h (p : ℝ × ℝ) (hp : p ∈ I ×ˢ I) : max |P₁ p| |P₂ p| ≤ (B : ℝ) :=
      (hM (mem_image_of_mem _ hp)).trans (Real.le_coe_toNNReal M)
    dsimp only [dS]
    split
    · exact (le_max_left _ _).trans (h _ ⟨hx,hv⟩)
    · exact (le_max_right _ _).trans (h _ ⟨hv,hx⟩)
  have hd (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) (hne : v ≠ x) :
      HasDerivWithinAt (fun z => S z v) (dS x v) I x := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show dS x v = P₂ (v,x) from if_neg (not_lt_of_ge h.le)]
      have hh : HasDerivWithinAt (fun z => G (v,z)) (P₂ (v,x)) I x :=
        (sectionDerivative (hG.differentiable (by norm_num)) x v).2.hasDerivWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz hz'
      rw [hsG z v hz hv]
      have hlt : v < z := hz'
      simp [Sg,symmetricRow,min_eq_right hlt.le,max_eq_left hlt.le]
    · rw [show dS x v = P₁ (x,v) from if_pos h]
      have hh : HasDerivWithinAt (fun z => G (z,v)) (P₁ (x,v)) I x :=
        (sectionDerivative (hG.differentiable (by norm_num)) x v).1.hasDerivWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with z hz hz'
      rw [hsG z v hz hv]
      have hlt : z < v := hz'
      simp [Sg,symmetricRow,min_eq_left hlt.le,max_eq_right hlt.le]
  have hdc (x : ℝ) (hx : x ∈ I) (v : ℝ) (_ : v ∈ I) (hne : v ≠ x) :
      ContinuousWithinAt (fun z => dS z v) I x := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : ContinuousWithinAt (fun z => P₂ (v,z)) I x :=
        (hP₂.comp (continuous_const.prodMk continuous_id)).continuousWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with z hz
      exact if_neg (not_lt_of_ge (mem_Ioi.mp hz).le)
    · have hh : ContinuousWithinAt (fun z => P₁ (z,v)) I x :=
        (hP₁.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with z hz
      exact if_pos (mem_Iio.mp hz)
  have hdm (x : ℝ) (_ : x ∈ I) : AEStronglyMeasurable (dS x) rowMeasure :=
    ((hP₁.measurable.comp (measurable_const.prodMk measurable_id)).ite measurableSet_Ioi
      (hP₂.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hK' : 0 < (Real.toNNReal K : ℝ) := by rwa [Real.coe_toNNReal _ hK.le]
  have hcap' (p : ℝ × ℝ) (_ : p ∈ closedTriangle) : J p ≤ (Real.toNNReal K : ℝ) := by
    rw [Real.coe_toNNReal _ hK.le]
    exact hcap p
  have hLip' (p) (hp : p ∈ closedTriangle) (q) (hq : q ∈ closedTriangle) :
      |J p-J q| ≤ (Real.toNNReal K : ℝ)*dist p q := by
    rw [Real.coe_toNNReal _ hK.le]
    exact hLip p hp q hq
  have rows := anchor_rows_of_derivatives hJ hJ₀ hK' hcap' hLip' hC hcurv' hβ hβc hβb
    hd hdm (fun x hx v hv _ => hdball x v hx hv) hdc
  obtain ⟨χ,ω,χ',ω',U,V,hU,hV,hχ,hω,hχ0,hχ1,hω0,hω1,hχ',hω',hcχ,hcω,hbχ,hbω⟩ :=
    exists_anchor_cutoffs hD
  have hs (z : ℝ) : (fun t => S z t) = fun t => S t z := by
    funext t
    exact congrArg J (Prod.ext (min_comm _ _) (max_comm _ _))
  apply anchor_event_of_rows μ hJ hJ₀ hμ hK hcap hLip hD hκ hlo hhi hpositive hP
    (le_trans (Real.sqrt_nonneg _) (le_max_left _ _)) (Real.sqrt_nonneg _) rows
    hU hV B.2 hχ hω hχ0 hχ1 hω0 hω1 hχ' hω' hcχ hcω hbχ hbω
    (dJ := fun z x => dS x z)
  · intro z hz x hx hne
    change HasDerivWithinAt (fun t => S z t) (dS x z) I x
    rw [hs z]
    exact hd x hx z (hxwindow z hz) hne.symm
  · exact fun z hz x hx hne => hdc x hx z (hxwindow z hz) hne.symm
  · exact fun z hz x hx _ => hdball x z hx (hxwindow z hz)

/-- Specialize the construction to the positive window supplied by
`LEANINT9.compact_window_of_positive_diagonal`. -/
theorem anchor_event_of_compact_window (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J G : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hcap : ∀ p, |J p| ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hG : ContDiff ℝ 2 G) (hJG : EqOn J G closedTriangle)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpos : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p) :
    AnchorEvent μ J y D := by
  apply anchor_event_of_smooth_density μ hJ hJ₀ hμ hK
    (fun p => (le_abs_self _).trans (hcap p)) hLip hG hJG hD hκ (by linarith) (by linarith)
  intro x v hx hv
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  exact hpos (min x v,max x v) ⟨⟨le_min (by linarith) (by linarith),
    min_le_of_left_le (by linarith)⟩,
    ⟨le_max_of_le_left (by linarith),max_le (by linarith) (by linarith)⟩⟩

#print axioms anchor_event_of_smooth_density
#print axioms anchor_event_of_compact_window

end GW.LEANANCH2
