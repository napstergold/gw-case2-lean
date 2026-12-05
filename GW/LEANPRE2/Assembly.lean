import GW.LEANPRE2.Annular
import GW.LEANPRE2.Preliminary

/-! Pass the halving-ball anchor estimate to the exact LEANINT9 event. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace GW.LEANPRE2

open LEANG1 LEANMIX LEANJ4A LEANFBALL LEANFBALL2 LEANUNIF LEANTILT LEANQR
open LEANH4 LEANJ5B LEANANCH

noncomputable section

/-- The polynomial anchor needed in the preliminary induction, uniform
in the centre and current radius on the existing rectangle event. -/
def HalvingAnchor (μ : Measure (Schedule 1)) (J : ℝ × ℝ → ℝ) (y D : ℝ) : Prop :=
  ∀ B > 0, ∀ K ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ z ∈ Icc (y-2*D) (y+2*D), ∀ row : Sample n, LEANINT9.RectangleCounts μ row →
    ∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
    ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
    (∀ v, |v-z| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ) →
    |radialTilt (foldedRow (symmetricRow J) F z) D (anchorScale n)| ≤
      C*(Δ+preliminaryRadius B n)

private theorem symmetric_row_lipschitz
    {J : ℝ × ℝ → ℝ} {y D M : ℝ}
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1) (hD : 0 < D)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ M*dist p q) :
    ∀ v, |v-y| ≤ D → |symmetricRow J y v - J (y,y)| ≤ M*|v-y| := by
  intro v hv
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hv' : v ∈ Icc (0:ℝ) 1 := ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩
  unfold symmetricRow
  rcases le_total y v with h | h
  · rw [min_eq_left h,max_eq_right h]
    simpa only [Prod.dist_eq,Prod.fst,Prod.snd,dist_self,Real.dist_eq,max_eq_right (abs_nonneg (v-y))]
      using hLip (y,v) ⟨hy,hv',h⟩ (y,y) ⟨hy,hy,le_rfl⟩
  · rw [min_eq_right h,max_eq_left h]
    simpa only [Prod.dist_eq,Prod.fst,Prod.snd,dist_self,Real.dist_eq,max_eq_left (abs_nonneg (v-y))]
      using hLip (v,y) ⟨hv',hy,h⟩ (y,y) ⟨hy,hy,le_rfl⟩

/-- The right-prefix estimate through the entire preliminary induction.
Reflection can reuse this theorem with the same constants and radius. -/
theorem eventual_one_orientation_preliminary
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M y D κ : ℝ} (hM : 0 < M) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ M)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ M*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p)
    (hanchor : HalvingAnchor μ J y D) {B K η : ℝ} (hB : 0 < B) (hK : 1 ≤ K) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∀ z ∈ Icc (y-2*D) (y+2*D), ∀ row : Sample n,
      LEANTERM.RectangleCounts (observationLaw μ id) row (20*Real.log ((n:ℝ)+1)) →
      ∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n →
      ∀ Δ ∈ Icc (fittingFloor K n) (coarseRadius n),
      (∀ v, |v-z| ≤ halvingBuffer (8*D) n → |F v-v| ≤ Δ) →
      (∀ v, |v-z| ≤ D → |F v-v| ≤ coarseRadius n) →
      ∀ c ∈ Icc z (z+3*Δ),
      -(η*((n:ℝ)*Δ^2*Real.log ((n:ℝ)+1))) ≤
        fittedExterior row F z Δ (Δ*Real.log n^(2/5:ℝ)) c := by
  obtain ⟨φ,hφ,Cbox,hCbox,hboxes⟩ :=
    score_boxes_on_halving_ball μ hJ hμ hM hJ₀ hcap hLip hD hκ hlo hhi hpositive
  obtain ⟨Canc,hCanc,hanc⟩ := hanchor B hB K hK
  let W := max 1 (1/Real.sqrt (κ*D))
  let C := Canc+Cbox
  have hW : 1 ≤ W := le_max_left _ _
  have hC : 0 ≤ C := add_nonneg hCanc hCbox
  let L (n : ℕ) := Real.log (n:ℝ)
  let R (n : ℕ) := B * L n^(-5/6:ℝ)
  let m (n : ℕ) :=
    2400*(C*((L n)⁻¹+W*R n)+(2*M+4*M*Real.log 2)*(L n)⁻¹) +
      14*M*(Real.log (L n)*(L n)⁻¹)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hnat
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R,L,Function.comp_apply,mul_zero,neg_div] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/6)).comp hlog).const_mul B)
  have hi := tendsto_inv_atTop_zero.comp hlog
  have hlogdiv : Tendsto (fun n => Real.log (L n)*(L n)⁻¹) atTop (𝓝 0) := by
    have h := (LeanHalv.power_log_vanishes (by norm_num : (-1:ℝ) < 0) 1).comp hlog
    simpa only [Function.comp_apply, Real.rpow_one, Real.rpow_neg_one, mul_comm] using h
  have hm : Tendsto m atTop (𝓝 0) := by
    have h₁ := ((hi.add (hR.const_mul W)).const_mul C).add
      (hi.const_mul (2*M+4*M*Real.log 2))
    simpa only [m, mul_zero, add_zero] using (h₁.const_mul 2400).add (hlogdiv.const_mul (14*M))
  have hs := anchorScale_tendsto_zero.comp hnat
  have hD₁ : D ≤ 1 := by linarith
  filter_upwards [hboxes, hanc, eventual_preliminary_volterra_scales hD hK,
    LEANHALV2.eventual_preliminary_band_geometry (show 0 < 8*D by positivity) hD hD₁,
    eventual_preliminary_costs (show 0 < 8*D by positivity) hD hM.le hB.le hK hη,
    hm.eventually_le_const (show 0 < η/8 by positivity), hs.eventually_le_const zero_lt_one]
    with n hboxes hanc hscale hgeometry hcost hm hs
  intro z hz row hrect F hF henergy Δ hΔ hlocal hcoarse c hc
  obtain ⟨hN,hL,hΔ₀,hfloor,hb₀,hb₁,hsep,h8,hdD,hclock⟩ := hscale Δ hΔ
  obtain ⟨hb,hbd,_,hbuf,hcover,hcover'⟩ := hgeometry Δ ⟨hΔ₀,hΔ.2⟩
  have hL₀ : 0 < L n := zero_lt_one.trans_le hL
  let b := Δ*L n^(2/5:ℝ)
  let d := halvingBuffer (8*D) n
  let E₀ := preliminaryRadius B n
  let E := W*E₀
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀,preliminaryRadius]; positivity
  have hE : 0 ≤ E := mul_nonneg (zero_le_one.trans hW) hE₀
  have hEa : E₀ ≤ E := le_mul_of_one_le_left hE₀ hW
  have hCsum : 0 ≤ Δ+E := by positivity
  have hrect' : LEANINT9.RectangleCounts μ row := hrect
  have hEq10 := hboxes z hz row hrect' F hF Δ E₀ hE₀ henergy hfloor hΔ.2 hlocal hcoarse
  have hA := hanc z hz row hrect' F hF henergy Δ hΔ hlocal
  have hlo' : 0 < z-D := by linarith [hz.1]
  have hhi' : z+D < 1 := by linarith [hz.2]
  have htilt := preliminary_equation11 hF.1.1.measurable hJ hφ hN hL hΔ₀ hE hM.le hC
    hsep h8 hdD hclock hb₀ hb₁ hlocal hcoarse (fun _ => hcap _)
    (symmetric_row_lipschitz hlo' hhi' hD hLip)
    (hA.trans (mul_le_mul (show Canc ≤ C by dsimp [C]; linarith) (add_le_add_left hEa Δ)
      (by positivity) (by positivity)))
    (fun s hs => (hEq10 s hs).trans (mul_le_mul_of_nonneg_right
      (show Cbox ≤ C by dsimp [C]; linarith) hCsum))
  have hEbound := mul_le_mul_of_nonneg_left
    (preliminary_energy_normalized hB.le hK hN hL₀ hΔ.1) (show 0 ≤ W by positivity)
  change anchorScale n ≤ 1 at hs
  have hanchor' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*M*Δ by positivity)
  have hCbound := mul_le_mul_of_nonneg_left (add_le_add_left hEbound Δ) hC
  have hτ :
      |radialTilt (foldedRow (symmetricRow J) F z) D b| ≤ (η/8)*Δ*L n := by
    have hEq : m n*(Δ*L n) =
        2400*(C*(Δ+W*(R n*(Δ*L n)))+(2*M+4*M*Real.log 2)*Δ) +
          14*M*Δ*Real.log (L n) := by
      dsimp only [m]
      field_simp [hL₀.ne']
      ring
    have hfinal := mul_le_mul_of_nonneg_right hm (show 0 ≤ Δ*L n by positivity)
    rw [hEq] at hfinal
    have hsum := add_le_add_right (add_le_add hCbound hanchor') (4*M*Δ*Real.log 2)
    have hsum' := add_le_add_right (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2400))
      (14*M*Δ*Real.log (L n))
    refine htilt.trans (hsum'.trans ?_)
    convert hfinal using 1 <;> ring
  have hlen : c-(z-Δ/8) ∈ Icc (0:ℝ) (4*Δ) :=
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  exact LEANHALV2.fittedExterior_of_sharp_tilt μ hJ hμ hM (fun p _ => hJ₀ p)
    (fun p _ => (le_abs_self _).trans (hcap p)) hLip hF.1 hΔ₀ hc hb hbd hdD
    (Real.rpow_nonneg hN.le _) hbuf hlo' hhi' (LEANTERM.bandCount b) (LEANTERM.bandCount d) hcover hcover'
    (show 0 ≤ 20*Real.log ((n:ℝ)+1) from
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hN.le])))
    hrect hlocal hcoarse henergy hτ (hcost Δ hΔ _ hlen _ le_rfl)

/-- The two signed prefix certificates give the exact exterior premise
in LEANINT9. Both polynomial anchors can be supplied by a single
compact-model anchor theorem, applied to the two visiting laws. -/
theorem preliminaryExteriorEvent_of_halving_anchor
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M y D κ : ℝ} (hM : 0 < M) (hJ₀ : ∀ p, 0 ≤ J p) (hcap : ∀ p, |J p| ≤ M)
    (hLip : ∀ p ∈ closedTriangle, ∀ q ∈ closedTriangle, |J p-J q| ≤ M*dist p q)
    (hD : 0 < D) (hκ : 0 < κ) (hlo : 0 < y-18*D) (hhi : y+18*D < 1)
    (hpositive : ∀ p ∈ Icc (y-18*D) (y+18*D) ×ˢ Icc (y-18*D) (y+18*D), κ ≤ J p)
    (hanchor : HalvingAnchor μ J y D)
    (hanchor' : HalvingAnchor (μ.map reverseVisits) (fun p => J (1-p.2,1-p.1)) (1-y) D) :
    LEANINT9.PreliminaryExteriorEvent μ y D κ := by
  intro B hB K hK
  let ν := μ.map reverseVisits
  let R (p : ℝ × ℝ) : ℝ × ℝ := (1-p.2,1-p.1)
  let J' := J ∘ R
  let η := (κ*(1/20:ℝ)/384)/8
  let B' := Real.sqrt 128 * B
  have hB' : 0 < B' := by dsimp [B']; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map measurable_reverseVisits.aemeasurable
  have hν : ν.map visitPair = originalDesign 0 1 J' := reflect_compact_design μ hJ hμ
  have hJ' : Measurable J' :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  have hR {p : ℝ × ℝ} (hp : p ∈ closedTriangle) : R p ∈ closedTriangle := by
    exact ⟨⟨by dsimp [R]; linarith [hp.2.1.2],by dsimp [R]; linarith [hp.2.1.1]⟩,
      ⟨by dsimp [R]; linarith [hp.1.2],by dsimp [R]; linarith [hp.1.1]⟩,
      by dsimp [R]; linarith [hp.2.2]⟩
  have hLip' (p : ℝ × ℝ) (hp : p ∈ closedTriangle) (q : ℝ × ℝ) (hq : q ∈ closedTriangle) :
      |J' p-J' q| ≤ M*dist p q := by
    have hdist : dist (R p) (R q) = dist p q := by
      simp only [R,Prod.dist_eq,Prod.fst,Prod.snd,Real.dist_eq]
      rw [show 1-p.2-(1-q.2) = -(p.2-q.2) by ring,
        show 1-p.1-(1-q.1) = -(p.1-q.1) by ring,abs_neg,abs_neg,max_comm]
    simpa only [J',Function.comp_apply,hdist] using hLip (R p) (hR hp) (R q) (hR hq)
  have hpos' (p : ℝ × ℝ)
      (hp : p ∈ Icc (1-y-18*D) (1-y+18*D) ×ˢ Icc (1-y-18*D) (1-y+18*D)) : κ ≤ J' p := by
    apply hpositive (R p)
    exact ⟨⟨by dsimp [R]; linarith [hp.2.2],by dsimp [R]; linarith [hp.2.1]⟩,
      ⟨by dsimp [R]; linarith [hp.1.2],by dsimp [R]; linarith [hp.1.1]⟩⟩
  have hright := eventual_one_orientation_preliminary μ hJ hμ hM hJ₀ hcap hLip hD hκ
    hlo hhi hpositive hanchor hB' hK hη
  have hleft := eventual_one_orientation_preliminary ν hJ' hν hM (fun p => hJ₀ (R p))
    (fun p => hcap (R p)) hLip' hD hκ (by linarith) (by linarith) hpos' hanchor' hB' hK hη
  have hN := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hright,hleft,hN] with n hright hleft hlog
  intro row hrect hrect' F hF hweighted hcoarse k hfloor z _ hz hlocal
  let Δ := coarseRadius n / 2^k
  have hz' : z ∈ Icc (y-2*D) (y+2*D) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have href : 1-z ∈ Icc ((1-y)-2*D) ((1-y)+2*D) := ⟨by linarith [hz'.2],by linarith [hz'.1]⟩
  have hΔ : Δ ∈ Icc (fittingFloor K n) (coarseRadius n) := ⟨hfloor,
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))⟩
  have hE := weightedError_le (show 0 ≤ preliminaryRadius B n by unfold preliminaryRadius; positivity)
    hweighted
  have hE' : weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B' n := by
    simpa only [B',preliminaryRadius,mul_assoc] using hE
  have hEref : weightedError (twoVisitDesign ν) (reflectFit F) ≤ preliminaryRadius B' n := by
    rw [weightedError_reflect μ hF.1.1.measurable]
    exact hE'
  have hcoarse' (v : ℝ) (hv : |v-z| ≤ D) : |F v-v| ≤ coarseRadius n :=
    hcoarse v ⟨by linarith [hz'.1,(abs_le.mp hv).1],by linarith [hz'.2,(abs_le.mp hv).2]⟩
  have hlocal' (v : ℝ) (hv : |v-z| ≤ halvingBuffer (8*D) n) : |F v-v| ≤ Δ :=
    hlocal v ⟨by linarith [(abs_le.mp hv).1],by linarith [(abs_le.mp hv).2]⟩
  have hreflect {a m : ℝ} (h : ∀ v, |v-z| ≤ a → |F v-v| ≤ m)
      (v : ℝ) (hv : |v-(1-z)| ≤ a) : |reflectFit F v-v| ≤ m := by
    have hv' : |1-v-z| ≤ a := by rw [show 1-v-z = -(v-(1-z)) by ring,abs_neg]; exact hv
    rw [reflectFit, show 1-F (1-v)-v = -(F (1-v)-(1-v)) by ring,abs_neg]
    exact h (1-v) hv'
  exact ⟨hright z hz' row hrect F hF hE' Δ hΔ hlocal' hcoarse',
    hleft (1-z) href (reflectSample row) hrect' (reflectFit F) (reflect_mem_fits hF)
      hEref Δ hΔ (hreflect hlocal') (hreflect hcoarse')⟩

#print axioms symmetric_row_lipschitz
#print axioms eventual_one_orientation_preliminary
#print axioms preliminaryExteriorEvent_of_halving_anchor

end
end GW.LEANPRE2
