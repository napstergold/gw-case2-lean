import GW.LEANANCH2.Fubini
import GW.LEANANCH2.Rows
import GW.LEANINT9.Joint

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace GW.LEANANCH2

open LEANG1 LEANMIX LEANANC LEANQR LEANUNIF LEANTILT LEANANCH LEANINT9 LEANFBALL LEANJ4A

open private integrable_bounded from GW.LEANANCH2.Fubini
open private intervalIntegrable_quotient from GW.LEANTILT.Population

private abbrev I := Icc (0 : ℝ) 1

private theorem cutoff_integrable {S : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2)) (hF : ValidCDF F)
    {s y D K : ℝ} (hs : 0 < s) (hK : 0 ≤ K) (hcap : ∀ x, |S y x| ≤ K)
    {χ ω : ℝ → ℝ} (hmχ : Measurable χ) (hmω : Measurable ω)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I) (hχ0 : ∀ d ∈ I, χ d = 0) :
    Integrable (({x | |x-y| ∈ Icc s D} : Set ℝ).indicator
      (fun x => (F x-x) * S y x / |x-y|)) LEANANC.rowMeasure ∧
    Integrable (fun x => (F x-x) * cutoffForcing S χ ω y s x) LEANANC.rowMeasure := by
  letI := unit_row_probability
  let g (x : ℝ) := (F x-x) * S y x / |x-y|
  have hg : Measurable g := ((hF.1.measurable.sub measurable_id).mul
    (hS.comp (measurable_const.prodMk measurable_id))).div (measurable_id.sub measurable_const).abs
  have hd := (measurable_id.sub (measurable_const (a := y))).abs
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hxs : s ≤ |x-y|) : |g x| ≤ K/s := by
    obtain ⟨h₀,h₁⟩ := hF.2 x hx
    have he : |F x-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    dsimp [g]
    rw [abs_div, abs_abs, abs_mul]
    exact (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by simpa using hcap x))
      (abs_nonneg _)).trans (div_le_div_of_nonneg_left hK hs hxs)
  have ha : ∀ᵐ x ∂LEANANC.rowMeasure, x ∈ Ioo (0:ℝ) 1 := by
    rw [show LEANANC.rowMeasure = volume.restrict (Ioo (0:ℝ) 1) from
      (Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0:ℝ) 1 =ᵐ[volume] I)).symm]
    exact ae_restrict_mem measurableSet_Ioo
  constructor
  · apply integrable_bounded (C := K/s) (hg.indicator (hd measurableSet_Icc))
    filter_upwards [ha] with x hx
    change |({x | |x-y| ∈ Icc s D} : Set ℝ).indicator g x| ≤ K/s
    by_cases h : x ∈ ({x | |x-y| ∈ Icc s D} : Set ℝ)
    · rw [indicator_of_mem h]
      exact hb x hx (show |x-y| ∈ Icc s D from h).1
    · rw [indicator_of_not_mem h, abs_zero]
      positivity
  · have heq (x : ℝ) : (F x-x) * cutoffForcing S χ ω y s x =
        g x * χ (|x-y|/s) * ω |x-y| := by unfold cutoffForcing g; ring
    simp_rw [heq]
    apply integrable_bounded (C := K/s) ((hg.mul (hmχ.comp (hd.div_const s))).mul (hmω.comp hd))
    filter_upwards [ha] with x hx
    change |g x * χ (|x-y|/s) * ω (|x-y|)| ≤ K/s
    by_cases h : |x-y| ≤ s
    · rw [hχ0 _ ⟨by positivity, (div_le_iff₀ hs).mpr (by rwa [one_mul])⟩]
      simpa using (div_nonneg hK hs.le)
    · rw [abs_mul, abs_mul, abs_of_nonneg (hχ _).1, abs_of_nonneg (hω _).1]
      exact ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hχ _).1) (hω _).2).trans
        (mul_le_of_le_one_right (abs_nonneg _) (hχ _).2)).trans (hb x hx (le_of_not_ge h))

/-- The folded radial observable in the integration interface is exactly
the original-visit sharp anchor. -/
theorem radial_eq_sharp {S : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hS : Measurable (fun p : ℝ × ℝ => S p.1 p.2)) (hF : ValidCDF F)
    {y s D K : ℝ} (hs : 0 < s) (hsD : s ≤ D) (hlo : 0 < y-D) (hhi : y+D < 1)
    (hK : 0 ≤ K) (hcap : ∀ x, |S y x| ≤ K) :
    radialTilt (foldedRow S F y) D s = sharpAnchor S (fun x => F x-x) y s D := by
  let g (x : ℝ) := (F x-x)*S y x/|x-y|
  have hg : Measurable (fun x => S y x*(F x-x)) :=
    (hS.comp (measurable_const.prodMk measurable_id)).mul (hF.1.measurable.sub measurable_id)
  have hb (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : |S y x*(F x-x)| ≤ K := by
    obtain ⟨h₀,h₁⟩ := hF.2 x hx
    rw [abs_mul]
    have he : |F x-x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (hcap x)
  have hp := intervalIntegrable_quotient (hg.comp (measurable_const.add measurable_id))
    (fun d hd => hb (y+d) ⟨by linarith [hd.1],by linarith [hd.2]⟩) hs hsD le_rfl
  have hm := intervalIntegrable_quotient (hg.comp (measurable_const.sub measurable_id))
    (fun d hd => hb (y-d) ⟨by linarith [hd.2],by linarith [hd.1]⟩) hs hsD le_rfl
  rw [radialTilt_eq_exterior S F hs hsD hp hm]
  simp_rw [mul_comm (S y _) (F _ - _)]
  change (∫ x in y+s..y+D, g x) + (∫ x in y-D..y-s, g x) = _
  rw [intervalIntegral.integral_of_le (by linarith : y+s ≤ y+D),
    intervalIntegral.integral_of_le (by linarith : y-D ≤ y-s),
    ← integral_Icc_eq_integral_Ioc (μ := volume), ← integral_Icc_eq_integral_Ioc (μ := volume)]
  have hd : Disjoint (Icc (y+s) (y+D)) (Icc (y-D) (y-s)) :=
    Set.disjoint_left.mpr fun _ ha hb => by linarith [ha.1,hb.2]
  have he : {x | |x-y| ∈ Icc s D} = Icc (y+s) (y+D) ∪ Icc (y-D) (y-s) := by
    ext x
    change (s ≤ |x-y| ∧ |x-y| ≤ D) ↔
      ((y+s ≤ x ∧ x ≤ y+D) ∨ (y-D ≤ x ∧ x ≤ y-s))
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor
      · intro hh
        exact Or.inl ⟨by linarith [hh.1],by linarith [hh.2]⟩
      · rintro (hh|hh) <;> (constructor <;> linarith [hh.1,hh.2])
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor
      · intro hh
        exact Or.inr ⟨by linarith [hh.2],by linarith [hh.1]⟩
      · rintro (hh|hh) <;> (constructor <;> linarith [hh.1,hh.2])
  have hsub : {x | |x-y| ∈ Icc s D} ⊆ I := by
    rw [he]
    rintro x (h|h)
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hsint : Integrable (({x | |x-y| ∈ Icc s D} : Set ℝ).indicator g) LEANANC.rowMeasure := by
    have h := cutoff_integrable (D := D) hS hF hs hK hcap
      (χ := fun _ => 0) (ω := fun _ => 0) measurable_const measurable_const
      (fun _ => by simp) (fun _ => by simp) (fun _ _ => rfl)
    exact h.1
  have hmeas : MeasurableSet {x | |x-y| ∈ Icc s D} := by
    rw [he]
    exact measurableSet_Icc.union measurableSet_Icc
  have hgi := (integrable_indicator_iff hmeas).mp hsint
  change Integrable g ((volume.restrict I).restrict {x | |x-y| ∈ Icc s D}) at hgi
  rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub, he] at hgi
  have hgi' : IntegrableOn g (Icc (y+s) (y+D) ∪ Icc (y-D) (y-s)) := hgi
  unfold sharpAnchor
  rw [integral_indicator hmeas]
  change _ = ∫ x, g x ∂((volume.restrict I).restrict {x | |x-y| ∈ Icc s D})
  rw [Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub, he,
    setIntegral_union hd measurableSet_Icc (hgi'.mono_set subset_union_left)
      (hgi'.mono_set subset_union_right)]

/-- Sampling discharges the weak score and energy inputs in the simultaneous
anchor event. Smooth row and cutoff data are explicit deterministic inputs. -/
theorem anchor_event_of_rows (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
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
    AnchorEvent μ J y D := by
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
  have hsmall := (anchorScale_tendsto_zero.eventually (Iio_mem_nhds (half_pos hD)))
  let c := 4*K + Real.sqrt (4*K)/D + 1
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [hNa.eventually hestimate, hNa.eventually hR', hNa.eventually hsmall,
    eventually_ge_atTop (2:ℕ)] with n hest hrem hsmall' hn row hrect F hF hfit
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hs' : 0 < anchorScale n := Real.rpow_pos_of_pos hn₀ _
  have hh' : 0 < fitScale n := Real.rpow_pos_of_pos hn₀ _
  have hfloor : fittingFloor a n = a*fitScale n := by
    unfold fittingFloor fitScale
    norm_num
  have hsD : 2*anchorScale n ≤ D := by
    change anchorScale n < D/2 at hsmall'
    linarith
  have hE : 0 ≤ preliminaryRadius b n := ((Real.sqrt_nonneg _).trans hfit.1)
  have hΔ : 0 ≤ a*fitScale n := mul_nonneg (zero_le_one.trans ha) hh'.le
  have hrest : R n ≤ fitScale n := by
    change R n / fitScale n < 1 at hrem
    exact le_of_lt (by simpa using (div_lt_iff₀ hh').mp hrem)
  obtain ⟨hi,henergy⟩ := anchor_energy_of_fitting μ hJ hJ₀ hμ hK.le (fun p _ => hcap p) hF.1 hfit.1
  obtain ⟨hsharp,hcut⟩ := cutoff_integrable hS hF.1 hs' hK.le (hScap y)
    (continuous_iff_continuousAt.mpr fun x => (hχ' x).continuousAt).measurable
    (continuous_iff_continuousAt.mpr fun x => (hω' x).continuousAt).measurable hχ hω hχ0
  have hmain := hest y (by simpa only [sub_self, abs_zero] using hD.le) (fun x => F x-x) (a*fitScale n) (preliminaryRadius b n)
    hΔ hE (fun x _ hx => by
      have hhx := abs_le.mp (hx.trans hsD)
      rw [← hfloor]
      exact hfit.2 x ⟨by linarith [hhx.1],by linarith [hhx.2]⟩)
    hi henergy (by unfold preliminaryRadius fitScale; norm_num [mul_assoc]) hsharp hcut
    (fun u t hφ h₀ h₁ ht hder =>
      compact_information_weak_score μ hJ hJ₀ hμ hK.le hcap hn hrect hF hfit.1 hφ h₀ h₁ ht hder)
  rw [radial_eq_sharp hS hF.1 hs' (by linarith) (by linarith) (by linarith) hK.le (hScap y)]
  apply hmain.trans
  dsimp [c]
  have hha : fitScale n ≤ a*fitScale n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hh'.le
  nlinarith [mul_nonneg hΔ (div_nonneg (Real.sqrt_nonneg (4*K)) hD.le),
    mul_nonneg hE hK.le]

#print axioms radial_eq_sharp
#print axioms anchor_event_of_rows

end GW.LEANANCH2
