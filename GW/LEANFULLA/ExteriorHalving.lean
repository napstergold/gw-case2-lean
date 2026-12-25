import GW.LEANFULLA.ExteriorRates
import GW.LEANFULLA.PropagationRate
import GW.LEANFULLA.ExteriorBudget
import GW.LEANHALV2.Exterior
import GW.LEANFULLA.HalvingBridge

/-! The local and coarse fitting balls yield the one-sided fitted-exterior
bound directly in the mixed schedule experiment. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANFBALL LEANFBALL2 LEANJ4A LEANQR LEANTILT
open LEANANCH (fitScale)
open LEANTERM (bandCount)
open private mixed_density_caps from GW.LEANFULLB.MixedBand
open private orderedPair_mem from GW.LEANFULLA.VisitDensity
open private ordered_subset_closed from GW.LEANFULLA.Marginals
open private measurableSet_triangle from GW.LEANG1.Design

/-- A smooth extension of the adjacent density supplies a measurable
representative and a Lipschitz constant on the closed triangle. The
experiment depends only on its values on the ordered triangle. -/
theorem mixed_smooth_extension {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hd : SmoothMixedDesign η H s₀ s₁ J) :
    ∃ G : ℝ × ℝ → ℝ, SmoothMixedDesign η H s₀ s₁ G ∧ Measurable G ∧
      EqOn G J (closedTriangle 0 1) ∧
      ∃ L ≥ (0:ℝ), ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1,
        |G p-G q| ≤ L*dist p q := by
  obtain ⟨h₀,h₁,hJ,hn₀,hn₁,hnJ,hfirst,hlast,hadj,hdom⟩ := hd
  obtain ⟨G,hG,hGJ⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  have hadjG : originalDesign 0 1 G = originalDesign 0 1 J := by
    apply withDensity_congr_ae
    exact (ae_restrict_mem (measurableSet_triangle 0 1)).mono fun _ hp =>
      congrArg ENNReal.ofReal (hGJ (ordered_subset_closed hp))
  refine ⟨G,⟨h₀,h₁,hG.contDiffOn,hn₀,hn₁,fun p hp => (hGJ hp).symm ▸ hnJ p hp,
    hfirst,hlast,hadj.trans hadjG.symm,hdom⟩,hG.continuous.measurable,hGJ,?_⟩
  let I := Icc (0:ℝ) 1
  have hcompact : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hcompact.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  have hLip : LipschitzOnWith (Real.toNNReal L) G (I ×ˢ I) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun p _ => hG.differentiable (by norm_num) p)
      (fun p hp => NNReal.coe_le_coe.mp ((hL p hp).trans (Real.le_coe_toNNReal L)))
      ((convex_Icc ..).prod (convex_Icc ..))
  refine ⟨Real.toNNReal L, by positivity, fun p hp q hq => ?_⟩
  simpa only [Real.dist_eq] using hLip.dist_le_mul p
    (show p ∈ I ×ˢ I from ⟨(ordered_subset_closed hp).1,(ordered_subset_closed hp).2.1⟩) q
    (show q ∈ I ×ˢ I from ⟨(ordered_subset_closed hq).1,(ordered_subset_closed hq).2.1⟩)

set_option maxHeartbeats 900000 in
/-- For each halving scale above the cubic floor, the fitted contribution
spends an arbitrarily small fraction of the oracle margin. This uses
(S.11) at the actual retained cutoff, with constants fixed before sampling. -/
theorem mixed_preliminary_fitted_exterior_eventually {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    {y₀ D κ r B ε : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v) :
    let μ := transformDesign η hH hI
    ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ cells : CellSample n,
      (∀ i, cells i ∈ legalCells) → RectangleCounts μ cells →
      ∀ F ∈ maximizingFits reducedLikelihood cells, weightedError μ F ≤ preliminaryRadius B n →
      ∀ row : LEANG1.Sample n, reduce ∘ row = cells →
      ∀ Δ ∈ Icc (fitScale n) (coarseRadius n),
        (∀ t, |t-y| ≤ halvingBuffer r n → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ≤ D → |F t-t| ≤ coarseRadius n) →
        ∀ c ∈ Icc y (y+3*Δ),
          -(ε*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1))) ≤
            fittedExterior row F y Δ (Δ*Real.log n^(2/5:ℝ)) c := by
  let μ := transformDesign η hH hI
  obtain ⟨G,hdG,hG,heq,L,hL,hreg⟩ := mixed_smooth_extension hd
  obtain ⟨hfinite,hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsFiniteMeasure (cellBase μ) := hfinite
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  have hμ := mixed_smooth_for_halving hm hH hI hdG
  have hbase := occupied_base_of_mixed_design hm hH hI hdG
  have hD₁ : D ≤ 1 := by linarith
  have hy₀ : y₀ ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hpositiveG (x v : ℝ) (hx : |x-y₀| ≤ 4*D) (hv : |v-y₀| ≤ 4*D) :
      κ ≤ symmetricRow G x v := by
    have hx' := abs_le.mp hx
    have hv' := abs_le.mp hv
    rw [symmetricRow,heq (orderedPair_mem ⟨by linarith,by linarith⟩
      ⟨by linarith,by linarith⟩)]
    exact hpositive x v hx hv
  have hdiag : 0 < G (y₀,y₀) := by
    have h := hpositiveG y₀ y₀ (by simpa only [sub_self,abs_zero] using (show 0 ≤ 4*D by positivity))
      (by simpa only [sub_self,abs_zero] using (show 0 ≤ 4*D by positivity))
    simpa only [symmetricRow,min_self,max_self] using hκ.trans_le h
  obtain ⟨M,hM,hs₀,hs₁,hcap⟩ := mixed_density_caps hμ
  have hnon p (hp : p ∈ orderedTriangle 0 1) : 0 ≤ G p :=
    hdG.2.2.2.2.2.1 p (ordered_subset_closed hp)
  have habs p (hp : p ∈ orderedTriangle 0 1) : |G p| ≤ M := by
    simpa only [abs_of_nonneg (hnon p hp)] using hcap p hp
  obtain ⟨C,hC,hfit⟩ := mixed_fittedExterior_of_sharp_tilt hμ hG hbase hy₀ hdiag
    hM hL hs₀ hs₁ hnon habs hreg
  let g := r/32
  have hg : 0 < g := by dsimp [g]; positivity
  have hprop := mixed_signed_propagation_small hm hH hI hdG hD hκ hg
    hlo hhi hpositiveG hB (ε/8) (by positivity)
  have hbudget := mixed_preliminary_exterior_budget_eventually (D := D)
    hg hB hC.le hM hL hε
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hprop,hbudget,LEANHALV2.eventual_preliminary_band_geometry hr hD hD₁,
    eventually_gt_atTop (0:ℕ), (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1] with
    n hprop hbudget hgeom hn hlog
  intro y hy cells hlegal hrect F hF henergy row hrow Δ hΔ hlocal hcoarse c hc
  let b := Δ*Real.log n^(2/5:ℝ)
  let d := halvingBuffer r n
  let τ := (ε/8)*(Δ*Real.log n)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hΔ₀ : 0 < Δ := (Real.rpow_pos_of_pos hn₀ _).trans_le hΔ.1
  have hm₀ : 0 ≤ coarseRadius n := Real.rpow_nonneg hn₀.le _
  obtain ⟨hb,hbd,hdD,hbuf,hdepth,hfarDepth⟩ := hgeom Δ ⟨hΔ₀,hΔ.2⟩
  have hdeq : d = g/Real.log n := by
    dsimp [d,g,halvingBuffer]
    ring
  have hret : b ∈ Icc (Δ/Real.log n) (Δ*(Real.log n)^6) := by
    have hb' : 32*Δ ≤ b := hb
    refine ⟨(div_le_self hΔ₀.le hlog).trans (by linarith only [hb',hΔ₀]),?_⟩
    apply mul_le_mul_of_nonneg_left _ hΔ₀.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  have hsmall := hprop y hy cells hlegal hrect F hF henergy Δ
    ⟨hΔ.1,hΔ.2.trans (by linarith)⟩
    (fun t ht => hlocal t (by
      change |t-y| ≤ d
      rwa [hdeq]))
    (fun t ht => hcoarse t ht.2) b hret
  have hy' := abs_le.mp hy
  have hbudget' := hbudget Δ hΔ (weightedError μ F) henergy (c-(y-Δ/8))
    ⟨by linarith [hc.1],by linarith [hc.2]⟩ τ le_rfl
  have hF' : LEANFULLB.IsCDF F := (mixed_isCDF_iff.mp hF.1)
  refine hfit hrect hrow hF' hΔ₀ hc hb hbd hdD hm₀ hbuf (by linarith) (by linarith)
    (bandCount b) (bandCount d) hdepth hfarDepth hlocal hcoarse hsmall ?_
  simpa only [← hdeq, show y+2*(2*Δ)-(y-2*(2*Δ)) = 8*Δ by ring] using hbudget'

#print axioms mixed_smooth_extension
#print axioms mixed_preliminary_fitted_exterior_eventually

end GW.LEANFULLA
