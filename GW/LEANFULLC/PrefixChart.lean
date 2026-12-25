import GW.LEANFULLC.PrefixDensity
import GW.LEANFULLC.VisitGeometry
import GW.LEANQR.Tilt

/-! Freeze one orientation of the actual marked prefix law on the
regular strip. -/

open Filter MeasureTheory Set
open scoped Interval NNReal

namespace GW.LEANFULLC

open LEANG1 LEANMIX LEANQR

set_option maxHeartbeats 500000 in
/-- The marked prefix law has separate gap and visit-density costs.
The two partner moments are kept so they can be bounded on different
parts of the fitting ball. -/
theorem rough_annulus_side_freeze (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hsym : ∀ x u, J (x,u) = J (u,x))
    {y l t b D w width M m : ℝ} {A γ : ℝ≥0}
    (hlt : l ≤ t) (hb : 0 < b) (hD : b ≤ D) (hw : 0 ≤ w) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hL : 0 < y-D) (hR : y+D < 1) (hwidth : D+w ≤ width)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hcap : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |J p| ≤ M)
    (hreg : HolderOnWith A γ J (diagonalStrip width))
    {F : ℝ → ℝ} (hF : Measurable F)
    (hfit : ∀ v, |v-y| ∈ Icc b D → |F v-v| ≤ m)
    (hlocal : ∀ x ∈ Ioc l t, |x-y| < b ∧ |x-y| ≤ w) (upper : Bool) :
    let v (d : ℝ) := if upper then y-d else y+d
    let e (d : ℝ) := F (v d)-v d
    |(∫ o, annulusSide upper y l t b D F o ∂observationLaw μ id) -
      (t-l)*(∫ d in b..D, J (y,v d)*e d/d)| ≤
        (t-l)*(2*(A : ℝ)*w^(γ : ℝ)*(∫ d in Icc b D, |e d| / d)+
          M*w*(∫ d in Icc b D, |e d| / d^2)) := by
  intro v e
  let k (p : ℝ × ℝ) := J (p.1,v p.2)*|v p.2-p.1|
  let row (d : ℝ) := J (y,v d)
  have hv : Measurable v := by
    cases upper
    · exact measurable_const.add measurable_id
    · exact measurable_const.sub measurable_id
  have he : Measurable e := (hF.comp hv).sub hv
  have hk : Measurable k :=
    (hJ.comp (measurable_fst.prodMk (hv.comp measurable_snd))).mul
      (((hv.comp measurable_snd).sub measurable_fst).abs)
  have hrow : Measurable row := hJ.comp (measurable_const.prodMk hv)
  have hdist (d : ℝ) (hd : d ∈ Icc b D) : |v d-y| = d := by
    have hd₀ := hb.le.trans hd.1
    cases upper
    · change |y+d-y| = d
      rw [show y+d-y=d by ring, abs_of_nonneg hd₀]
    · change |y-d-y| = d
      rw [show y-d-y= -d by ring, abs_neg, abs_of_nonneg hd₀]
  have hvI (d : ℝ) (hd : d ∈ Icc b D) : v d ∈ Icc 0 1 := by
    have h := abs_le.mp ((hdist d hd).le.trans hd.2)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hyI : y ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have heBd (d : ℝ) (hd : d ∈ Icc b D) : |e d| ≤ m :=
    hfit _ (by rwa [hdist d hd])
  have hrowBd (d : ℝ) (hd : d ∈ Icc b D) : |row d| ≤ M := hcap _ ⟨hyI,hvI d hd⟩
  have hFrozen : IntegrableOn (fun d => row d*e d/d) (Icc b D) := by
    refine ((integrableOn_const (C := M*m/b)).2 (Or.inr measure_Icc_lt_top)).mono'
      ((hrow.mul he).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := b) (b := D))] with d hd
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hb.trans_le hd.1)]
    exact div_le_div₀ (mul_nonneg hM hm)
      (mul_le_mul (hrowBd d hd) (heBd d hd) (abs_nonneg _) hM) hb hd.1
  have hmoment (j : ℕ) : IntegrableOn (fun d => |e d|/d^j) (Icc b D) := by
    refine ((integrableOn_const (C := m/b^j)).2 (Or.inr measure_Icc_lt_top)).mono'
      (he.abs.div (measurable_id.pow_const j)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := b) (b := D))] with d hd
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (hb.le.trans hd.1) j))]
    exact div_le_div₀ hm (heBd d hd) (pow_pos hb j) (pow_le_pow_left₀ hb.le hd.1 j)
  have hdefect (p : ℝ × ℝ) (hp : p ∈ Ioc l t ×ˢ Icc b D) :
      |k p-row p.2*p.2| ≤ (2*(A : ℝ)*w^(γ : ℝ))*p.2+M*w := by
    have hx := hlocal _ hp.1
    have hxI : p.1 ∈ Icc 0 1 := by
      have h := abs_le.mp (hx.1.le.trans hD)
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    have hgapdiff : abs (|v p.2-p.1| - p.2) ≤ w := by
      have h : (v p.2-p.1)-(v p.2-y) = -(p.1-y) := by ring
      have hg := abs_norm_sub_norm_le (v p.2-p.1) (v p.2-y)
      simp only [Real.norm_eq_abs, hdist _ hp.2, h, abs_neg] at hg
      exact hg.trans hx.2
    have hgap : |v p.2-p.1| ≤ 2*p.2 := by
      have h := abs_sub (v p.2-y) (p.1-y)
      rw [show (v p.2-y)-(p.1-y)=v p.2-p.1 by ring, hdist _ hp.2] at h
      linarith [hx.1, hp.2.1]
    have hnear : (p.1,v p.2) ∈ diagonalStrip width := by
      refine ⟨⟨hxI,hvI _ hp.2⟩, ?_⟩
      change |v p.2-p.1| ≤ width
      have h := abs_sub (v p.2-y) (p.1-y)
      rw [show (v p.2-y)-(p.1-y)=v p.2-p.1 by ring, hdist _ hp.2] at h
      linarith [hx.2, hp.2.2]
    have hynear : (y,v p.2) ∈ diagonalStrip width :=
      ⟨⟨hyI,hvI _ hp.2⟩, by change |v p.2-y| ≤ width; rw [hdist _ hp.2]; linarith [hp.2.2]⟩
    have hdist' : dist (p.1,v p.2) (y,v p.2) ≤ w := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hx.2
    have hmod := hreg.dist_le_of_le hnear hynear hdist'
    rw [Real.dist_eq] at hmod
    change |J (p.1,v p.2)*|v p.2-p.1| - row p.2*p.2| ≤ _
    rw [show J (p.1,v p.2)*|v p.2-p.1| - row p.2*p.2 =
      (J (p.1,v p.2)-row p.2)*|v p.2-p.1| + row p.2*(|v p.2-p.1|-p.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_abs, abs_mul]
    exact (add_le_add (mul_le_mul hmod hgap (abs_nonneg _) (by positivity))
      (mul_le_mul (hrowBd _ hp.2) hgapdiff (abs_nonneg _) hM)).trans_eq (by ring)
  have hmean : (∫ o, annulusSide upper y l t b D F o ∂observationLaw μ id) =
      ∫ p in Ioc l t ×ˢ Icc b D, k p*(e p.2/p.2^2) := by
    rw [annulus_side_mean μ hJ hμ hJ₀ upper hb hm hF hfit (fun x hx => (hlocal x hx).1) hL hR]
    apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc)
    intro p hp
    have h := abs_lt.mp (hlocal _ hp.1).1
    cases upper
    · change (J (p.1,y+p.2)*((y+p.2)-p.1))*(e p.2/p.2^2) = k p*(e p.2/p.2^2)
      have hn : 0 ≤ (y+p.2)-p.1 := by linarith [h.2,hp.2.1]
      rw [show k p = J (p.1,y+p.2)*|(y+p.2)-p.1| from rfl, abs_of_nonneg hn]
    · change (J (y + -p.2,p.1)*(p.1-(y + -p.2)))*(e p.2/p.2^2) = k p*(e p.2/p.2^2)
      have hn : y-p.2-p.1 ≤ 0 := by linarith [h.1,hp.2.1]
      rw [show k p = J (p.1,y-p.2)*|y-p.2-p.1| from rfl, abs_of_nonpos hn,
        hsym (y + -p.2) p.1, ← sub_eq_add_neg]
      ring
  rw [hmean]
  exact prefix_radial_density_freeze hlt hb hD hk hrow he
    hFrozen (by simpa only [pow_one] using hmoment 1) (hmoment 2) hdefect

#print axioms rough_annulus_side_freeze

end GW.LEANFULLC
