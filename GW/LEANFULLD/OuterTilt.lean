import GW.LEANFULLD.ConstructionEvent
import GW.LEANC3.Annular

/-! Reducing the outer radius to the interval controlled by halving
costs only a fixed multiple of the weighted error. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANG3 LEANANCH LEANMIX LEANFULLC LEANFBALL LEANJ4A LEANUNIF LEANTILT LEANI1
open LEANQR (symmetricRow)
open private tilt_integrable from GW.LEANHALV2.Population

set_option maxHeartbeats 650000 in
theorem outer_tilt_of_weighted_ball
    {D : CombDesign} (hD : D.allowed) {t d b : ℝ}
    (hflat : Icc (t-2*d) (t+2*d) ⊆ combAnchorFlatCore)
    (hb : 0 < b) (hbd : b ≤ d)
    (μ : Measure (Schedule 1)) (hμ : μ.map visitPair = D.visitLaw)
    {K E : ℝ} (hK : 0 ≤ K) (hcap : ∀ p, combRows D p ∈ Icc 0 K)
    {F : ℝ → ℝ} (hF : ValidCDF F) (hE : weightedError (twoVisitDesign μ) F ≤ E) :
    |radialTilt (foldedRow (symmetricRow D.density) F t) d b| ≤
      (2*K/(Real.sqrt (D.kappa/20)*Real.sqrt b))*E := by
  let J := combRows D
  let c := D.kappa/20
  have hc : 0 < c := div_pos (comb_kappa_pos hD) (by norm_num)
  have hd : 0 < d := hb.trans_le hbd
  have hflat' : Icc (t-d) (t+d) ⊆ combAnchorFlatCore :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hflat
  have hi : Icc (t-d) (t+d) ⊆ Ioo (0 : ℝ) 1 := fun _ hx =>
    ⟨(by norm_num : (0:ℝ) < 325/1000).trans_le (hflat' hx).1,
     (hflat' hx).2.trans_lt (by norm_num)⟩
  have hlo := (hi (left_mem_Icc.mpr (by linarith : t-d ≤ t+d))).1
  have hhi := (hi (right_mem_Icc.mpr (by linarith : t-d ≤ t+d))).2
  have hJ := comb_rows_measurable hD
  have hμJ : μ.map visitPair = originalDesign 0 1 J := hμ.trans (comb_rows_law D).symm
  obtain ⟨hplus,hminus⟩ := directional_energy_of_local_floor μ hJ hμJ hK
    (fun p _ => (hcap p).2) hF hE hc hb.le hbd hlo hhi
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun x hx =>
      comb_flat_visit_floor hD x (hflat' hx))
  let ep (s : ℝ) := F (t+s)-(t+s)
  let em (s : ℝ) := F (t-s)-(t-s)
  have hep : Measurable ep := (hF.1.measurable.comp (measurable_const.add measurable_id)).sub
    (measurable_const.add measurable_id)
  have hem : Measurable em := (hF.1.measurable.comp (measurable_const.sub measurable_id)).sub
    (measurable_const.sub measurable_id)
  have hbound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : |F x-x| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hF.2 x hx).1,hx.2],by linarith [(hF.2 x hx).2,hx.1]⟩
  have hp (s : ℝ) (hs : s ∈ Icc b d) : |ep s| ≤ 1 :=
    hbound _ (hi ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have hm (s : ℝ) (hs : s ∈ Icc b d) : |em s| ≤ 1 :=
    hbound _ (hi ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  have hrad {e : ℝ → ℝ} (he : Measurable e) (hbd' : ∀ s ∈ Icc b d, |e s| ≤ 1)
      (henergy : Real.sqrt (∫ s in b..d, (e s)^2) ≤ E/Real.sqrt c) :
      (∫ s in b..d, |e s|/s) ≤ (E/Real.sqrt c)/Real.sqrt b := by
    have hlp : MemLp e 2 (volume.restrict (Ioc b d)) :=
      MemLp.of_bound he.aestronglyMeasurable 1 ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
        by simpa only [Real.norm_eq_abs] using hbd' s ⟨hs.1.le,hs.2⟩)
    exact (LEANC3.radial_error_l2 hb hbd hlp).trans
      (div_le_div_of_nonneg_right henergy (Real.sqrt_nonneg b))
  have hpI := (LEANANN3.radial_integrability hb hbd hep zero_le_one zero_le_one hp).2.2.2
  have hmI := (LEANANN3.radial_integrability hb hbd hem zero_le_one zero_le_one hm).2.2.2
  have hsym : symmetricRow J = symmetricRow D.density := by
    funext x u
    rw [show symmetricRow J x u = J (min x u,max x u) from rfl]
    rcases le_total x u with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]
      exact comb_rows_symmetric D u x
  have hrow : IntervalIntegrable (fun s => foldedRow (symmetricRow D.density) F t s / s) volume b d := by
    rw [← hsym]
    exact tilt_integrable hJ (fun p _ => (abs_of_nonneg (hcap p).1).trans_le (hcap p).2) hF hb hbd hlo hhi
  change |∫ s in b..d, foldedRow (symmetricRow D.density) F t s / s| ≤ _
  refine (intervalIntegral.abs_integral_le_integral_abs hbd).trans ?_
  calc
    _ ≤ ∫ s in b..d, K*(|ep s|/s)+K*(|em s|/s) := by
      apply intervalIntegral.integral_mono_on hbd hrow.abs ((hpI.const_mul K).add (hmI.const_mul K))
      intro s hs
      rw [abs_div,abs_of_pos (hb.trans_le hs.1)]
      have h := abs_add_le (J (t,t+s)*ep s) (J (t,t-s)*em s)
      rw [abs_mul,abs_mul] at h
      have hc' (p : ℝ × ℝ) : |J p| ≤ K := (abs_of_nonneg (hcap p).1).trans_le (hcap p).2
      have hp' := mul_le_mul_of_nonneg_right (hc' (t,t+s)) (abs_nonneg (ep s))
      have hm' := mul_le_mul_of_nonneg_right (hc' (t,t-s)) (abs_nonneg (em s))
      exact (div_le_div_of_nonneg_right (h.trans (add_le_add hp' hm')) (hb.trans_le hs.1).le).trans_eq (by ring)
    _ = K*(∫ s in b..d, |ep s|/s)+K*(∫ s in b..d, |em s|/s) := by
      rw [intervalIntegral.integral_add (hpI.const_mul K) (hmI.const_mul K)]
      simp only [intervalIntegral.integral_const_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (hrad hep hp hplus) hK)
      (mul_le_mul_of_nonneg_left (hrad hem hm hminus) hK)).trans_eq (by dsimp [c]; ring)

/-- On any subsequence separated from zero, a fixed weighted fitting
budget makes the change of outer radius negligible after normalization. -/
theorem eventually_comb_outer_tilt_budget (B M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, M*preliminaryRadius B n/(scale n*Real.log n) ≤ ε := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hv := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hlog).const_mul (M*B)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually_le_const hε,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1:ℝ)] with n he hn
  have hL := Real.log_pos hn
  have hr : 0 < scale n := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) hL) _)
  have heq : M*preliminaryRadius B n/(scale n*Real.log n) =
      M*B*(Real.log n)^(-(1/2 : ℝ)) := by
    rw [preliminaryRadius, comb_fit_scale_eq n hn]
    apply (div_eq_iff (mul_pos hr hL).ne').2
    have hpow : (Real.log n)^(1/3 : ℝ)*(Real.log n)^(1/6 : ℝ) =
        (Real.log n)^(-(1/2 : ℝ))*Real.log n := by
      calc
        _ = (Real.log n)^(1/2 : ℝ) := by rw [← Real.rpow_add hL]; norm_num
        _ = (Real.log n)^(-(1/2 : ℝ))*(Real.log n)^(1 : ℝ) := by
          rw [← Real.rpow_add hL]; norm_num
        _ = _ := by rw [Real.rpow_one]
    linear_combination M*B*scale n*hpow

  rw [heq]
  exact he

set_option maxHeartbeats 650000 in
/-- At radius `d/8`, the negative tilt and the local fitting bounds
use the same interval for the exterior comparisons. -/
theorem eventual_comb_negative_tilt_on_ball {D : CombDesign} (hD : D.allowed)
    {t d : ℝ} (ht : t ∈ Ioo (325/1000 : ℝ) (375/1000)) (hd : 0 < d) (hd₁ : d ≤ 1/100)
    (hflat : ∀ y, |y-t| ≤ d → Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    (obs : Observation) (hsign : S10_16 D t d χ ω μ) :
    ∃ c > (0 : ℝ), ∃ Q > (0 : ℝ),
      ∀ (idx : ℕ → ℕ), StrictMono idx → ∀ a > (0 : ℝ),
        (∀ j, a ≤ D.threshold (idx j)) → ∀ ε > (0 : ℝ),
        ∃ B > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
          let n := D.n (idx j)
          Except (sampleLaw μ id n) (ENNReal.ofReal ε) (fun row =>
            ∀ F ∈ fits row, inFittingBalls (twoVisitDesign μ) t (d/8) B Q n F ∧
              radialTilt (foldedRow (symmetricRow D.density) F t) (d/8) (cutoff (5/12) n) /
                (scale n * Real.log n) ≤ -(c * a)) := by
  obtain ⟨c,hc,Q,hQ,hevent⟩ := eventual_comb_negative_window_event hD ht hd hd₁ hflat
    hmχ hmω hχ hω hχ₀ hχ₁ hω₀ hω₁ μ hμ obs hsign
  refine ⟨c/2,half_pos hc,Q,hQ,?_⟩
  intro idx hidx a ha hsep ε hε
  obtain ⟨B,hB,hjoint⟩ := hevent idx hidx a ha hsep ε hε
  obtain ⟨K,hK,hKbound⟩ := comb_density_bounds hD
  let M := 2*K/(Real.sqrt (D.kappa/20)*Real.sqrt (d/8))
  have hcap (p : ℝ × ℝ) : combRows D p ∈ Icc 0 K := hKbound (min p.1 p.2,max p.1 p.2)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hnTop := (comb_sizes_strictMono hD).tendsto_atTop.comp hidx.tendsto_atTop
  have hgeom := eventually_cutoff_geometry (α := 5/12) (y := d/8) (z := 0) (R := 0)
    (by linarith) (by linarith) (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [hjoint,hnTop.eventually (hcast.eventually_gt_atTop 1),hnTop.eventually hgeom,
    hnTop.eventually (eventually_comb_outer_tilt_budget B M (half_pos (mul_pos hc ha)))]
    with j hjoint hn hgeom hbudget
  let n := D.n (idx j)
  let b := cutoff (5/12) n
  change 1 < (n : ℝ) at hn
  have hb : 0 < b := hgeom.1
  have hbd : b ≤ d/8 := hgeom.2.1
  have hrL : 0 < scale n*Real.log n := mul_pos (inv_pos.mpr
    (Real.rpow_pos_of_pos (mul_pos (zero_lt_one.trans hn) (Real.log_pos hn)) _)) (Real.log_pos hn)
  have hflat₀ : Icc (t-2*d) (t+2*d) ⊆ combAnchorFlatCore := hflat t (by simpa using hd.le)
  refine hjoint.mono le_rfl fun row hrow F hF => ?_
  obtain ⟨hball,hsigned⟩ := hrow F hF
  refine ⟨hball,?_⟩
  let q := foldedRow (symmetricRow D.density) F t
  have hsplit : radialTilt q (d/8) b + radialTilt q d (d/8) = radialTilt q d b := by
    have hJ := comb_density_measurable hD
    have hcap' (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : |D.density p| ≤ K := by
      have hp' := hcap p
      simp only [combRows,symmetricRow,min_eq_left hp.2.2.le,max_eq_right hp.2.2.le] at hp'
      exact (abs_of_nonneg hp'.1).trans_le hp'.2
    exact intervalIntegral.integral_add_adjacent_intervals
      (tilt_integrable hJ hcap' hF.1 hb hbd (by linarith [ht.1]) (by linarith [ht.2]))
      (tilt_integrable hJ hcap' hF.1 (by linarith) (by linarith) (by linarith [ht.1]) (by linarith [ht.2]))
  have hband := outer_tilt_of_weighted_ball hD hflat₀ (show 0 < d/8 by linarith)
    (show d/8 ≤ d by linarith) μ hμ hK.le hcap hF.1 hball.1
  have hband' : |radialTilt q d (d/8)/(scale n*Real.log n)| ≤ c*a/2 := by
    rw [abs_div,abs_of_pos hrL]
    exact (div_le_div_of_nonneg_right hband hrL.le).trans hbudget
  change radialTilt q (d/8) b/(scale n*Real.log n) ≤ _
  have hspl : radialTilt q (d/8) b/(scale n*Real.log n) +
      radialTilt q d (d/8)/(scale n*Real.log n) = radialTilt q d b/(scale n*Real.log n) := by
    rw [← add_div, hsplit]
  have hsigned' : radialTilt q d b/(scale n*Real.log n) ≤ -(c*a) :=
    hsigned.trans (neg_le_neg (mul_le_mul_of_nonneg_left (hsep j) hc.le))
  linarith only [hspl,hsigned',(abs_le.mp hband').1]

#print axioms outer_tilt_of_weighted_ball
#print axioms eventually_comb_outer_tilt_budget
#print axioms eventual_comb_negative_tilt_on_ball

end GW.LEANFULLD
