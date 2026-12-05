import GW.LEANANN3.Chart

open Set MeasureTheory

namespace GW.LEANANN3

/-- A single comparison serves both `v = y+d` and `v = y-d`. Measurability,
fit balls and row Lipschitz continuity suffice for the two score integrals.
The directional L² norm enters only in the band past the buffer. -/
theorem directional_chart_comparison
    {y s b D Δ δ E C K A L : ℝ} {F φ ψ v : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hsb : 8*s ≤ b) (hbD : b ≤ D) (hD : D ≤ 1)
    (hΔ : 0 ≤ Δ) (hδ : 0 ≤ δ) (hΔδ : Δ ≤ 2*δ) (hE : 0 ≤ E)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hΔs : Δ ≤ s/2) (hδb : δ ≤ b/16)
    (hscale : Δ*L^6 ≤ s) (hlog : Real.log (1/s) ≤ L)
    (hroot : 1 ≤ L^6*Real.sqrt b) (houter : 16*δ^2/b ≤ Δ)
    (hwide : s ≤ b*Real.sqrt b)
    (hF : Measurable F) (hv : Measurable v) (hJ : Measurable J)
    (hrad : ∀ d ∈ Icc (8*s) D, |v d-y| = d)
    (hlocal : ∀ t, |t-y| ≤ b → |F t-t| ≤ Δ)
    (hcoarse : ∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ)
    (hder : ∀ t, HasDerivAt φ (ψ t) t) (h₀ : ∀ t, |φ t| ≤ K)
    (h₁ : ∀ t, |ψ t| ≤ K/s)
    (hcap : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D, |J (t,d)| ≤ C)
    (hLip : ∀ t ∈ Icc (y-3*s) (y+3*s), ∀ d ∈ Icc (8*s) D,
      |J (t,d)-J (y,d)| ≤ A*|t-y|)
    (hNorm : Real.sqrt (∫ d in b..D, (F (v d)-v d)^2) ≤ E) :
    let W := Icc (y-3*s) (y+3*s)
    let e := fun t => F t-t
    let k := fun d => J (y,d)
    let Af := 6*A+12*C
    |((∫ t in W, ∫ d in Ioc (8*s) D, J (t,d)*(e t-e (v d))*(φ (F t)/|F (v d)-F t|)) -
      (∫ t in W, ∫ d in Ioc (8*s) D, (k d/d)*(e t-e (v d))*φ t))/s| ≤
    6*(C*(6*K+4*K*(1/2+1))+(5/4:ℝ)*Af*K)*(Δ+E) := by
  dsimp only
  let W := Icc (y-3*s) (y+3*s)
  let e (t : ℝ) := F t-t
  let f (d : ℝ) := e (v d)
  let k (d : ℝ) := J (y,d)
  let gFit (p : ℝ × ℝ) := |F (v p.2)-F p.1|
  let gTrue (p : ℝ × ℝ) := |v p.2-p.1|
  have hW (t : ℝ) (ht : t ∈ W) : |t-y| ≤ 3*s := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hY : y ∈ W := ⟨by linarith,by linarith⟩
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt
  have hfm : Measurable f := (hF.sub measurable_id).comp hv
  have hinner (d) (hd : d ∈ Icc (8*s) b) : |f d| ≤ Δ :=
    hlocal _ (by rw [hrad d ⟨hd.1,hd.2.trans hbD⟩]; exact hd.2)
  have hbD' : 8*s ≤ D := hsb.trans hbD
  have houter' (d) (hd : d ∈ Icc b D) : |f d| ≤ 2*δ := by
    by_cases h : d = b
    · apply (hinner d ⟨hsb.trans hd.1,h.le⟩).trans hΔδ
    · have hr : |v d-y| ∈ Ioc b D := by
        rw [hrad d ⟨hsb.trans hd.1,hd.2⟩]
        exact ⟨lt_of_le_of_ne hd.1 (Ne.symm h),hd.2⟩
      exact (hcoarse _ hr).trans (by linarith)
  have hLp : MemLp f 2 (volume.restrict (Ioc b D)) :=
    MemLp.of_bound hfm.aestronglyMeasurable (2*δ)
      ((ae_restrict_mem measurableSet_Ioc).mono fun d hd => by
        simpa only [Real.norm_eq_abs] using houter' d ⟨hd.1.le,hd.2⟩)
  refine compact_buffered_chart_bound y hs hsb hbD hD hΔ hδ hΔδ hE hC hK hK
    (show 0 ≤ 6*A+12*C by positivity) hL hscale hlog hroot houter hwide
    (e := e) (f := f) (J := J) (φFit := φ ∘ F) (φ := φ) (k := k) (gFit := gFit) (gTrue := gTrue)
    hfm (hF.sub measurable_id) hJ (hc.measurable.comp hF) hc.measurable
    (hJ.comp (measurable_const.prodMk measurable_id)) (by dsimp [gFit]; fun_prop)
    (by dsimp [gTrue]; fun_prop) (fun d hd => hcap y hY d ⟨hd.1.le,hd.2⟩) hinner
    houter' hLp hNorm ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
  have ht := hW p.1 hp.1
  have hd : p.2 ∈ Icc (8*s) D := ⟨hp.2.1.le,hp.2.2⟩
  have hr := hrad p.2 hd
  have he := hlocal _ (ht.trans (by linarith))
  have hg := partner_gaps_of_fitting_balls hs hsb hΔs hδb hlocal hcoarse ht
    (show |v p.2-y| ∈ Icc (8*s) D by rwa [hr])
  rw [hr] at hg
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := (univ : Set ℝ))
    (fun t _ => (hder t).hasDerivWithinAt) (fun t _ => by simpa only [Real.norm_eq_abs] using h₁ t)
    convex_univ (mem_univ p.1) (mem_univ (F p.1))
  have hbump : |φ (F p.1)-φ p.1| ≤ K*(Δ/s) := by
    rw [← mul_div_assoc]
    simpa only [div_mul_eq_mul_div] using
      (show |φ (F p.1)-φ p.1| ≤ (K/s)*Δ from
        (by simpa only [Real.norm_eq_abs] using hmean : _ ≤ (K/s)*|F p.1-p.1|).trans
          (mul_le_mul_of_nonneg_left he (by positivity)))
  have hrow := (hLip p.1 hp.1 p.2 hd).trans (mul_le_mul_of_nonneg_left ht hA)
  have hrow' : |J p-k p.2| ≤ (3*A)*s := by
    simpa only [k, show A*(3*s) = 3*A*s by ring] using hrow
  have hc₁ := LEANANN2.chart_kernel_freeze (J := J p) (J₀ := k p.2) hs.le
    (show 0 < p.2 by linarith [hd.1]) (hd.2.trans hD) hg.2.1
    (by positivity : 0 ≤ 3*A) hrow' (hcap y hY p.2 hd) hg.2.2.2
  exact ⟨hcap _ hp.1 _ hd,he,hbump,h₀ _,hg.1,hg.2.1,hg.2.2.1.trans (add_le_add_right he _),
    hc₁.trans_eq (by ring)⟩

#print axioms directional_chart_comparison

end GW.LEANANN3
