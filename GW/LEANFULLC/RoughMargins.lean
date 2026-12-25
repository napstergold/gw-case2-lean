import GW.LEANFULLC.GridComparison
import GW.LEANFULLC.JointTilt
import GW.LEANFULLC.PrefixBoth

/-! Intersect the signed rough-design event with both orientations of the
preliminary lattice comparison. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal

namespace GW.LEANFULLC

open LEANANCH LEANFBALL LEANFBALL2 LEANG1 LEANG3 LEANHALV2 LEANJ4A LEANMIX LEANUNIF

private abbrev I := Icc (0 : ℝ) 1

set_option maxHeartbeats 950000 in
/-- For each probability budget, the same exception controls the preliminary
fitting bounds and all the comparison margins for both signs. -/
theorem eventual_rough_halving_margins
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (obs : Observation)
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hJ₀ : ∀ p ∈ I ×ˢ I, 0 ≤ J p) (hsym : ∀ x u, J (x,u) = J (u,x))
    {t width v K H M : ℝ} {A γ : ℝ≥0}
    (ht : t ∈ Ioo 0 1) (hj : 0 < J (t,t)) (hwidth : 0 < width) (hv : 0 < v)
    (hK : 0 ≤ K) (hcap : ∀ p ∈ I ×ˢ I, J p ≤ K)
    (hreg : HolderOnWith A γ J (diagonalStrip width)) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hshift : ∀ s : ℝ, 0 < s → s < 1 →
      (∫ x in Icc 0 (1-s), visitRowIncrement J (x+s,x)) ≤ M*s^(γ : ℝ))
    (hR2 : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-v) (t+v) → RowIntegralBound J x H) :
    ∃ r > 0, ∃ Q ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
        (∀ F ∈ fits row, weightedError (twoVisitDesign μ) F ≤ preliminaryRadius B n ∧
          LeanHalv.fitsOn F t r (coarseRadius n)) ∧
        HalvingMargins (twoVisitDesign μ) t r B Q row) := by
  let Jpos := nonnegativeVisits J
  obtain ⟨hJpos,hJpos₀,hsympos,heq,hlaw⟩ := nonnegativeVisits_data hJ hsym hJ₀
  change EqOn Jpos J (I ×ˢ I) at heq
  have hμpos : μ.map visitPair = originalDesign 0 1 Jpos := hμ.trans hlaw.symm
  have hcapPos (p) (hp : p ∈ I ×ˢ I) : Jpos p ∈ Icc 0 K :=
    ⟨hJpos₀ p,(heq hp).le.trans (hcap p hp)⟩
  have hjpos : 0 < Jpos (t,t) := by rw [heq ⟨Ioo_subset_Icc_self ht,Ioo_subset_Icc_self ht⟩]; exact hj
  have hregpos : HolderOnWith A γ Jpos (diagonalStrip width) := by
    intro p hp q hq
    rw [heq hp.1,heq hq.1]
    exact hreg p hp q hq
  have hR2pos : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (t-v) (t+v) → RowIntegralBound Jpos x H := by
    filter_upwards [hR2,ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with x hx hI
    exact fun hx' => (rowIntegralBound_congr_square hJ heq hI).2 (hx hx')
  obtain ⟨D,hD,hlo,hhi,hDw,hDv,hsquare,htilt⟩ :=
    eventual_rough_joint_tilt μ obs hJ hμ hJ₀ hsym ht hj hwidth hv hK hcap hreg hγ₀ hγ₁ hshift hR2
  let κ := Jpos (t,t)/2
  let m := κ*(1/20:ℝ)/384
  have hκ : 0 < κ := half_pos hjpos
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨χ,ω,C,hC,htilt⟩ := htilt (D/32) (by positivity)
  have hD₁ : D ≤ 1 := by linarith
  let f := κ*((t+2*D)-(t-2*D))
  have hf : 0 < f := mul_pos hκ (by linarith)
  have hnear : Icc (t-2*D) (t+2*D) ⊆ I := Icc_subset_Icc (by linarith) (by linarith)
  have hpos (p : ℝ × ℝ) (hp : p ∈ Icc (t-2*D) (t+2*D) ×ˢ Icc (t-2*D) (t+2*D)) :
      κ ≤ Jpos p := hsquare p.1 p.2
    (abs_le.2 ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩)
    (abs_le.2 ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩)
  have hfloor := visitWeight_floor_of_positive_square hJpos hsympos hcapPos
    (show 0 ≤ t-2*D by linarith) (show t+2*D ≤ 1 by linarith)
    (show t-2*D ≤ t+2*D by linarith) hpos
  let j (p : ℝ × ℝ) := min K (Jpos p)
  have hjM : Measurable j := measurable_const.min hJpos
  have hj₀ (p) : 0 ≤ j p := le_min hK (hJpos₀ p)
  have hjcap (p) : |j p| ≤ K := by rw [abs_of_nonneg (hj₀ p)]; exact min_le_left _ _
  have hjsq (p) (hp : p ∈ I ×ˢ I) : j p = Jpos p := min_eq_right (hcapPos p hp).2
  have hμj : μ.map visitPair = originalDesign 0 1 j := by
    rw [hμpos]
    unfold originalDesign
    apply withDensity_congr_ae
    have htri : MeasurableSet (orderedTriangle 0 1) :=
      (measurable_fst measurableSet_Ioo).inter
        ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
    filter_upwards [ae_restrict_mem (μ := volume) htri] with p hp
    exact congrArg ENNReal.ofReal (hjsq p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1⟩).symm
  let design := twoVisitDesign μ
  letI : IsProbabilityMeasure (design 1) := by
    simpa [design] using (inferInstance : IsProbabilityMeasure μ)
  have hpair : (design 1).map visitPair = originalDesign 0 1 j := by simpa [design] using hμj
  obtain ⟨Q,hQ,hgrid⟩ := eventual_rough_grid_comparison design hjM hpair hj₀ hjcap
    (q := D) (D := D/2) (r := D) (y := t) hκ hD (half_pos hD)
    (by linarith) hD (by linarith) (by linarith) (by linarith) (fun x hx u hu _ => by
      have hx' : x ∈ Icc (t-2*D) (t+2*D) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hu' : u ∈ Icc (t-2*D) (t+2*D) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
      rw [hjsq _ ⟨hnear hx',hnear hu'⟩]
      exact hpos (x,u) ⟨hx',hu'⟩)
  refine ⟨D,hD,Q,hQ,fun ε hε => ?_⟩
  obtain ⟨B,hB,htilt⟩ := htilt (ε/2) (half_pos hε) (m/8/16) (by positivity)
  refine ⟨B,hB,?_⟩
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hcomp := eventual_rough_preliminary_exterior_both μ hJpos hμpos hsympos
    (C := H) (B := B) (r := D) hK hcapPos hregpos hγ₀ hf hD hD₁ (by linarith) hD hB.le
    (show 0 < m/8 by positivity)
  have hgrid' := hgrid (ε/2) (half_pos hε)
  simp only [design,twoVisitDesign_at_one] at hgrid'
  filter_upwards [htilt,hgrid',hcomp,hL] with n htilt hgrid hcomp hL
  have hbudget : ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]
  refine (htilt.union hgrid).mono hbudget.le ?_
  rintro row ⟨⟨_,hfits⟩,hrect,hrect',hgrid⟩
  refine ⟨fun F hF => ⟨(hfits F hF).1,fun x hx => (hfits F hF).2.1 x
    ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩,hgrid B ?_⟩
  intro F hF _ _ k hk s _ hs hfit
  let Δ := coarseRadius n / 2^k
  let L := Real.log (n:ℝ)
  have hΔ₁ : fitScale n ≤ Δ := by
    have hfloor : fitScale n ≤ fittingFloor Q n := by
      rw [fittingFloor,fitScale,neg_div]
      exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hQ
    exact hfloor.trans hk
  have hΔ₂ : Δ ≤ coarseRadius n :=
    div_le_self (Real.rpow_nonneg (Nat.cast_nonneg n) _) (one_le_pow₀ (by norm_num))
  have hΔ₀ : 0 ≤ Δ := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans hΔ₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs' : s ∈ Icc (t-D) (t+D) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hsub : Icc (s-D) (s+D) ⊆ Icc (t-2*D) (t+2*D) := fun x hx =>
    ⟨by linarith [hx.1,hs'.1],by linarith [hx.2,hs'.2]⟩
  have hrows : ∀ᵐ x ∂(volume : Measure ℝ).restrict I,
      x ∈ Icc (s-D) (s+D) → RowIntegralBound Jpos x H :=
    hR2pos.mono fun x hx hxs => let hh := hsub hxs; hx ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hlocal (x : ℝ) (hx : |x-s| ≤ halvingBuffer D n) : |F x-x| ≤ Δ :=
    hfit x ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩
  have hab : Δ*L^(2/5:ℝ) ∈ Icc (Δ/L) (Δ*L^6) := by
    refine ⟨(div_le_self hΔ₀ hL).trans (le_mul_of_one_le_right hΔ₀
      (Real.one_le_rpow hL (by norm_num))),?_⟩
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hΔ₀
  have htilt := ((hfits F hF).2.2 s hs').2 Δ
    ⟨hΔ₁,hΔ₂.trans (le_mul_of_one_le_left (hΔ₀.trans hΔ₂) (by norm_num))⟩
    (fun x hx => hlocal x (by simpa only [halvingBuffer,div_div] using hx)) _ hab
  exact hcomp row hrect hrect' s (by linarith [hs.1]) (by linarith [hs.2]) hrows
    (fun x hx => hfloor x (hsub hx)) F hF.1 (hfits F hF).1
    (fun x hx => (hfits F hF).2.1 x (hsub
      ⟨by linarith [(abs_le.mp hx).1],by linarith [(abs_le.mp hx).2]⟩)) Δ ⟨hΔ₁,hΔ₂⟩ hlocal htilt.2

#print axioms eventual_rough_halving_margins

end GW.LEANFULLC
