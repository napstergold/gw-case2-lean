import GW.LEANPRE2.Anchor
import GW.LEANANCH2.Smooth

/-! The smooth ordered density supplies the preliminary anchor on both
compact visiting laws, without a fitted-ball premise at the final radius. -/

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace GW.LEANPRE2

open LEANG1 LEANMIX LEANQR LEANUNIF LEANANC LEANJ5B LEANANCH2
open private ordered_mem from GW.LEANUNIF.Energy
open private smooth_row_curvature sectionDerivative from GW.LEANANCH2.Smooth

private abbrev I := Icc (0 : ℝ) 1

/-- Construct the moving-centre anchor from the smooth compact
density, using the same row construction as the final anchor. -/
theorem halving_anchor_of_smooth_density (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J G : ℝ × ℝ → ℝ} (hJ : Measurable J) (hJ₀ : ∀ p, 0 ≤ J p)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y D κ : ℝ} (hK : 0 < K) (hcap : ∀ p, J p ≤ K)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ K*dist p q)
    (hG : ContDiff ℝ 2 G) (hJG : EqOn J G closedTriangle)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-5*D) (hhi : y+5*D < 1)
    (hpositive : ∀ x v, |x-y| ≤ 5*D → |v-y| ≤ 5*D → κ ≤ symmetricRow J x v) :
    HalvingAnchor μ J y D := by
  let S := symmetricRow J
  let Sg := symmetricRow G
  have hsG (x v : ℝ) (hx : x ∈ I) (hv : v ∈ I) : S x v = Sg x v :=
    hJG (ordered_mem hx hv)
  obtain ⟨C,hC,hcurv⟩ := smooth_row_curvature hG
  have hcurv' (x : ℝ) (hx : x ∈ I) :
      ConcaveOn ℝ (Icc 0 x) (fun t => S x t-C*t^2) ∧
      ConcaveOn ℝ (Icc x 1) (fun t => S x t-C*t^2) := by
    obtain ⟨hl,hr⟩ := hcurv x hx
    refine ⟨hl.congr ?_,hr.congr ?_⟩
    · intro t ht
      dsimp only
      rw [hsG x t hx ⟨ht.1,ht.2.trans hx.2⟩]
      simp [Sg, symmetricRow, min_eq_right ht.2, max_eq_left ht.2]
    · intro t ht
      dsimp only
      rw [hsG x t hx ⟨hx.1.trans ht.1,ht.2⟩]
      simp [Sg, symmetricRow, min_eq_left ht.1, max_eq_right ht.1]
  have hβeq (x : ℝ) (hx : x ∈ I) :
      anchorBeta Sg (upperMass Sg) (lowerMass Sg) x =
        anchorBeta S (upperMass S) (lowerMass S) x := by
    unfold anchorBeta
    have hu : upperMass Sg x = upperMass S x := by
      apply integral_congr_ae
      filter_upwards [ae_mem_interval] with v hv
      by_cases h : v ∈ Ioi x <;> simp [upperMass, lowerMass, h, hsG x v hx hv]
    have hl : lowerMass Sg x = lowerMass S x := by
      apply integral_congr_ae
      filter_upwards [ae_mem_interval] with v hv
      by_cases h : v ∈ Iio x <;> simp [upperMass, lowerMass, h, hsG x v hx hv]
    rw [hu,hl]
    congr 1
    exact integral_congr_ae (ae_mem_interval.mono fun v hv => by dsimp only; rw [hsG x v hx hv])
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
  have hgt {x v : ℝ} (h : v < x) : ∀ᶠ z in 𝓝 x, v < z := Ioi_mem_nhds h
  have hlt {x v : ℝ} (h : x < v) : ∀ᶠ z in 𝓝 x, z < v := Iio_mem_nhds h
  have hd (x : ℝ) (hx : x ∈ I) (v : ℝ) (hv : v ∈ I) (hne : v ≠ x) :
      HasDerivWithinAt (fun z => S z v) (dS x v) I x := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show dS x v = P₂ (v,x) from if_neg (not_lt_of_ge h.le)]
      have hh : HasDerivWithinAt (fun z => G (v,z)) (P₂ (v,x)) I x :=
        (sectionDerivative (hG.differentiable (by norm_num)) x v).2.hasDerivWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin,
        (hgt h).filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hsG z v hz hv]
      have hlt : v < z := hz'
      simp [Sg,symmetricRow,min_eq_right hlt.le,max_eq_left hlt.le]
    · rw [show dS x v = P₁ (x,v) from if_pos h]
      have hh : HasDerivWithinAt (fun z => G (z,v)) (P₁ (x,v)) I x :=
        (sectionDerivative (hG.differentiable (by norm_num)) x v).1.hasDerivWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [self_mem_nhdsWithin,
        (hlt h).filter_mono nhdsWithin_le_nhds] with z hz hz'
      rw [hsG z v hz hv]
      have hlt : z < v := hz'
      simp [Sg,symmetricRow,min_eq_left hlt.le,max_eq_right hlt.le]
  have hdc (x : ℝ) (hx : x ∈ I) (v : ℝ) (_ : v ∈ I) (hne : v ≠ x) :
      ContinuousWithinAt (fun z => dS z v) I x := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hh : ContinuousWithinAt (fun z => P₂ (v,z)) I x :=
        (hP₂.comp (continuous_const.prodMk continuous_id)).continuousWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [(hgt h).filter_mono (nhdsWithin_le_nhds (s := I))] with z hz
      exact if_neg (not_lt_of_ge hz.le)
    · have hh : ContinuousWithinAt (fun z => P₁ (z,v)) I x :=
        (hP₁.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      refine hh.congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [(hlt h).filter_mono (nhdsWithin_le_nhds (s := I))] with z hz
      exact if_pos hz
  have hdm (x : ℝ) (_ : x ∈ I) : AEStronglyMeasurable (dS x) rowMeasure :=
    ((hP₁.measurable.comp (measurable_const.prodMk measurable_id)).ite measurableSet_Ioi
      (hP₂.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hK' : 0 < (Real.toNNReal K : ℝ) := by rwa [Real.coe_toNNReal _ hK.le]
  have hcap' (p : ℝ × ℝ) : J p ≤ (Real.toNNReal K : ℝ) := by
    rw [Real.coe_toNNReal _ hK.le]
    exact hcap p
  have hLip' (p) (hp : p ∈ closedTriangle) (q) (hq : q ∈ closedTriangle) :
      |J p-J q| ≤ (Real.toNNReal K : ℝ)*dist p q := by
    rw [Real.coe_toNNReal _ hK.le]
    exact hLip p hp q hq
  exact halving_anchor_of_row_derivatives μ hJ hJ₀ hμ hK' hcap' hLip' hD hκ hlo hhi hpositive
    hC hcurv' hβ hβc hβb hd hdm (fun x hx v hv _ => hdball x v hx hv) hdc

/-- The full preliminary fitted exterior event in LEANINT9 under the
compact sampling and smooth quantile-density assumptions. -/
theorem preliminaryExteriorEvent_of_smooth_density
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J G : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M y D κ : ℝ} (hM : 0 < M) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ M)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ M*dist p q)
    (hG : ContDiff ℝ 2 G) (hJG : EqOn J G closedTriangle)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p) :
    LEANINT9.PreliminaryExteriorEvent μ y D κ := by
  let ν := μ.map reverseVisits
  let R (p : ℝ × ℝ) : ℝ × ℝ := (1-p.2,1-p.1)
  let J' := J ∘ R
  let G' := G ∘ R
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hν : ν.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  have hG' : ContDiff ℝ 2 G' := hG.comp (show ContDiff ℝ 2 R by unfold R; fun_prop)
  have hR {p : ℝ × ℝ} (hp : p ∈ closedTriangle) : R p ∈ closedTriangle := by
    exact ⟨⟨by dsimp [R]; linarith [hp.2.1.2],by dsimp [R]; linarith [hp.2.1.1]⟩,
      ⟨by dsimp [R]; linarith [hp.1.2],by dsimp [R]; linarith [hp.1.1]⟩,
      by dsimp [R]; linarith [hp.2.2]⟩
  have hJG' : EqOn J' G' closedTriangle := fun _ hp => hJG (hR hp)
  have hLip' (p : ℝ × ℝ) (hp : p ∈ closedTriangle) (q : ℝ × ℝ) (hq : q ∈ closedTriangle) :
      |J' p-J' q| ≤ M*dist p q := by
    have hdist : dist (R p) (R q) = dist p q := by
      simp only [R,Prod.dist_eq,Prod.fst,Prod.snd,Real.dist_eq]
      rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring,
        show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,abs_neg,abs_neg,max_comm]
    simpa only [J',Function.comp_apply,hdist] using hLip (R p) (hR hp) (R q) (hR hq)
  have hpos (x v : ℝ) (hx : |x-y| ≤ 5*D) (hv : |v-y| ≤ 5*D) : κ ≤ symmetricRow J x v := by
    have hx' := abs_le.mp hx
    have hv' := abs_le.mp hv
    exact hpositive _ ⟨⟨le_min (by linarith [hx'.1]) (by linarith [hv'.1]),(min_le_left _ _).trans (by linarith [hx'.2])⟩,
      ⟨(by linarith [hx'.1] : y-18*D ≤ x).trans (le_max_left _ _),
        max_le (by linarith [hx'.2]) (by linarith [hv'.2])⟩⟩
  have hpos' (x v : ℝ) (hx : |x-(1-y)| ≤ 5*D) (hv : |v-(1-y)| ≤ 5*D) :
      κ ≤ symmetricRow J' x v := by
    have hg {t : ℝ} (ht : |t-(1-y)| ≤ 5*D) : |1-t-y| ≤ 5*D := by
      rw [show 1-t-y = -(t-(1-y)) by ring,abs_neg]
      exact ht
    rcases le_total x v with h | h
    · simpa only [symmetricRow,J',Function.comp_apply,R,min_eq_left h,max_eq_right h,
        min_eq_right (sub_le_sub_left h _),max_eq_left (sub_le_sub_left h _)]
        using hpos (1-x) (1-v) (hg hx) (hg hv)
    · simpa only [symmetricRow,J',Function.comp_apply,R,min_eq_right h,max_eq_left h,
        min_eq_left (sub_le_sub_left h _),max_eq_right (sub_le_sub_left h _)]
        using hpos (1-x) (1-v) (hg hx) (hg hv)
  exact preliminaryExteriorEvent_of_halving_anchor μ hJ hμ hM hJ₀ hcap hLip hD hκ hlo hhi hpositive
    (halving_anchor_of_smooth_density μ hJ hJ₀ hμ hM (fun p => (le_abs_self _).trans (hcap p))
      hLip hG hJG hD hκ (by linarith) (by linarith) hpos)
    (halving_anchor_of_smooth_density ν hJ' (fun p => hJ₀ (R p)) hν hM
      (fun p => (le_abs_self _).trans (hcap (R p))) hLip' hG' hJG' hD hκ
      (by linarith) (by linarith) hpos')

#print axioms halving_anchor_of_smooth_density
#print axioms preliminaryExteriorEvent_of_smooth_density

end GW.LEANPRE2
