import GW.LEANFULLB.StripeFitting

/-! The midpoint fitting bound controls the base visits and the remote band. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLB

open LEANCEX (explicitStripe)
open LEANCEX2 (triangleMeasure mixture triangle_visit_measure)
open LEANH4 (stripeSchedule stripeSchedule_pair)
open LEANJ4A (twoVisitDesign)
open LEANMIX (cellBase firstMeasure lastMeasure ValidCDF sqError hellingerTerm)
open LEANFULLA (midpointDistance midpoint_distance_sq)
open private stripe_cell_mass stripe_mixture_cells baseSchedule from GW.LEANFULLB.StripeFitting

private abbrev stripeDesign := twoVisitDesign stripeSchedule

private theorem stripe_cell_finite : IsFiniteMeasure (cellBase stripeDesign) :=
  ⟨by rw [stripe_cell_mass]; norm_num⟩

private theorem stripe_visit_lower :
    ENNReal.ofReal (2 / 3 : ℝ) • volume.restrict (Ioo (0 : ℝ) 1) ≤
      firstMeasure stripeDesign + lastMeasure stripeDesign := by
  obtain ⟨hl, hr, _⟩ := compact_visit_intensities stripeSchedule
  rw [hl, hr, stripeSchedule_pair, mixture, Measure.map_add _ _ measurable_fst,
    Measure.map_add _ _ measurable_snd]
  simp only [Measure.map_smul]
  rw [← triangle_visit_measure, smul_add]
  exact add_le_add (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le)

private theorem midpoint_valid {F : ℝ → ℝ} (hF : ValidCDF F) :
    ValidCDF (fun t => (F t + t) / 2) := by
  refine ⟨fun x y h => by linarith [hF.1 h], ?_⟩
  intro t ht
  obtain ⟨h₀, h₁⟩ := hF.2 t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The uniform component gives a global Lebesgue squared-error bound. -/
theorem stripe_midpoint_sqError {F : ℝ → ℝ} (hF : ValidCDF F) :
    (∫⁻ t in Ioo (0 : ℝ) 1, sqError F id t) ≤
      24 * ENNReal.ofReal ((midpointDistance stripeDesign F) ^ 2) := by
  letI := stripe_cell_finite
  let G (t : ℝ) := (F t + t) / 2
  let c := ENNReal.ofReal (2 / 3 : ℝ)
  have hG : ValidCDF G := midpoint_valid hF
  have hscale (t : ℝ) : sqError F id t = 4 * sqError G id t := by
    unfold sqError
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    dsimp [G]
    ring
  have hm : Measurable (sqError G id) := ((hG.1.measurable.sub measurable_id).pow_const 2).ennreal_ofReal
  have hb := (lintegral_mono' stripe_visit_lower (f := sqError G id) le_rfl).trans
    (LEANMIX.tail_error_le stripeDesign hG LEANMIX.validCDF_id)
  rw [lintegral_smul_measure, smul_eq_mul, midpoint_distance_sq hF] at hb
  change c * (∫⁻ t in Ioo (0 : ℝ) 1, sqError G id t) ≤ _ at hb
  calc
    _ = 4 * (∫⁻ t in Ioo (0 : ℝ) 1, sqError G id t) := by
      simp only [hscale, lintegral_const_mul _ hm]
    _ = 6 * (c * ∫⁻ t in Ioo (0 : ℝ) 1, sqError G id t) := by
      rw [← mul_assoc, show (6 : ℝ≥0∞) * c = 4 by
        dsimp [c]
        rw [← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num]
    _ ≤ _ := (mul_le_mul_left' hb (6 : ℝ≥0∞)).trans_eq (by rw [← mul_assoc]; norm_num)

/-- The midpoint loss also bounds the right-tail contribution on any
piece of the stripe, in particular on the remote band. -/
theorem stripe_midpoint_remote_loss {F : ℝ → ℝ} (hF : ValidCDF F) (S : Set (ℝ × ℝ)) :
    ENNReal.ofReal (2 / 3 : ℝ) *
      (∫⁻ p in S, ENNReal.ofReal
        ((Real.sqrt (1 - (F p.2 + p.2) / 2) - Real.sqrt (1 - p.2)) ^ 2) ∂explicitStripe) ≤
      ENNReal.ofReal ((midpointDistance stripeDesign F) ^ 2) := by
  letI := stripe_cell_finite
  let G (t : ℝ) := (F t + t) / 2
  let h := hellingerTerm G id
  have hm : Measurable h := LEANMIX.measurable_hellingerTerm (midpoint_valid hF).1.measurable measurable_id
  let tag (p : ℝ × ℝ) : LEANMIX.Cell := Sum.inr (Sum.inr p.2)
  have ht : Measurable tag := measurable_inr.comp (measurable_inr.comp measurable_snd)
  have hle : ENNReal.ofReal (2 / 3 : ℝ) • explicitStripe.map tag ≤ cellBase stripeDesign := by
    rw [stripe_mixture_cells]
    have hc : explicitStripe.map tag ≤ stripeCells := le_add_of_nonneg_left bot_le
    have hf := hc.trans (le_add_of_nonneg_left (bot_le :
      (0 : Measure LEANMIX.Cell) ≤ cellBase (twoVisitDesign baseSchedule)))
    intro s
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left' (hf s) _
  rw [← midpoint_distance_sq hF]
  change _ ≤ ∫⁻ c, h c ∂cellBase stripeDesign
  refine le_trans ?_ (lintegral_mono' hle le_rfl)
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm ht]
  apply mul_le_mul_left'
  exact lintegral_mono' Measure.restrict_le_self le_rfl

#print axioms stripe_midpoint_sqError
#print axioms stripe_midpoint_remote_loss

/-- When the midpoint loss is smaller than the cost of a one-sided
error of height `δ`, the bound holds throughout the interior. -/
theorem stripe_global_of_midpoint {F : ℝ → ℝ} (hF : ValidCDF F) {δ : ℝ}
    (hδ : 0 < δ) (hbudget : 24 * ENNReal.ofReal ((midpointDistance stripeDesign F) ^ 2) <
      ENNReal.ofReal (δ ^ 3 / 8)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, |F t - t| ≤ δ := by
  have hpersist (a : ℝ) (hS : Ioo a (a + δ / 2) ⊆ Ioo (0 : ℝ) 1)
      (hlarge : ∀ x ∈ Ioo a (a + δ / 2), δ / 2 ≤ |F x - x|) :
      ENNReal.ofReal (δ ^ 3 / 8) ≤ ∫⁻ x in Ioo (0 : ℝ) 1, sqError F id x := by
    let Z := Ioo a (a + δ / 2)
    calc
      _ = ∫⁻ _ in Z, ENNReal.ofReal ((δ / 2) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ ∫⁻ x in Z, sqError F id x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        unfold sqError
        apply ENNReal.ofReal_le_ofReal
        change (δ / 2) ^ 2 ≤ (F x - x) ^ 2
        rw [← sq_abs (F x - x)]
        exact pow_le_pow_left₀ (by positivity : 0 ≤ δ / 2) (hlarge x hx) 2
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ hS) le_rfl
  intro t ht
  rw [abs_le]
  constructor
  · apply le_of_not_gt
    intro h
    have ha : 0 < t - δ / 2 := by linarith [(hF.2 t ht).1]
    have hS : Ioo (t - δ / 2) (t - δ / 2 + δ / 2) ⊆ Ioo (0 : ℝ) 1 := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩
    have hlarge (x : ℝ) (hx : x ∈ Ioo (t - δ / 2) (t - δ / 2 + δ / 2)) :
        δ / 2 ≤ |F x - x| := by
      have hxt : x ≤ t := by linarith [hx.2]
      have hm := hF.1 hxt
      exact (show δ / 2 ≤ -(F x - x) by linarith [hx.1]).trans (neg_le_abs _)
    exact (not_le_of_gt hbudget) ((hpersist _ hS hlarge).trans (stripe_midpoint_sqError hF))
  · apply le_of_not_gt
    intro h
    have hb : t + δ / 2 < 1 := by linarith [(hF.2 t ht).2]
    have hS : Ioo t (t + δ / 2) ⊆ Ioo (0 : ℝ) 1 :=
      fun _ hx => ⟨ht.1.trans hx.1, hx.2.trans hb⟩
    have hlarge (x : ℝ) (hx : x ∈ Ioo t (t + δ / 2)) : δ / 2 ≤ |F x - x| := by
      have hm := hF.1 hx.1.le
      exact (show δ / 2 ≤ F x - x by linarith [hx.2]).trans (le_abs_self _)
    exact (not_le_of_gt hbudget) ((hpersist _ hS hlarge).trans (stripe_midpoint_sqError hF))

/-- On the remote band the right mark controls the fitted endpoint
through the same midpoint loss as the preliminary event. -/
theorem stripe_remote_endpoint_of_midpoint {F : ℝ → ℝ} (hF : ValidCDF F)
    {δ : ℝ} (hδ : 0 < δ) (hδ₂ : δ < 1 / 2) :
    let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
    ENNReal.ofReal (2 / 3 : ℝ) *
      (ENNReal.ofReal (1 - F (1 - δ)) * explicitStripe S) ≤
        ENNReal.ofReal (2 / 3 : ℝ) * (ENNReal.ofReal (8 * δ) * explicitStripe S) +
          4 * ENNReal.ofReal ((midpointDistance stripeDesign F) ^ 2) := by
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
  let c := ENNReal.ofReal (2 / 3 : ℝ)
  let g (p : ℝ × ℝ) :=
    ENNReal.ofReal ((Real.sqrt (1 - (F p.2 + p.2) / 2) - Real.sqrt (1 - p.2)) ^ 2)
  have hg : Measurable g := by
    have hf := hF.1.measurable
    unfold g
    fun_prop
  have hS : MeasurableSet S := measurable_snd measurableSet_Icc
  have hint :
      ENNReal.ofReal (1 - F (1 - δ)) * explicitStripe S ≤
        ENNReal.ofReal (8 * δ) * explicitStripe S + 4 * ∫⁻ p in S, g p ∂explicitStripe := by
    rw [← setLIntegral_const, ← setLIntegral_const, ← lintegral_const_mul _ hg,
      ← lintegral_add_left measurable_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS (μ := explicitStripe)] with p hp
    change p.2 ∈ Icc (1 - 2 * δ) (1 - δ) at hp
    let q := 1 - p.2
    let m := 1 - (F p.2 + p.2) / 2
    have hp₂ : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hq : 0 ≤ q := by dsimp [q]; linarith [hp.2]
    have hm : 0 ≤ m := by dsimp [m]; linarith [hp.2, (hF.2 _ hp₂).2]
    have hmono := hF.1 hp.2
    have hmark : 1 - F (1 - δ) ≤ 8 * δ + 4 * (Real.sqrt m - Real.sqrt q) ^ 2 := by
      have hh : m ≤ 2 * q + 2 * (Real.sqrt m - Real.sqrt q) ^ 2 := by
        nlinarith [Real.sq_sqrt hm, Real.sq_sqrt hq, sq_nonneg (Real.sqrt m - 2 * Real.sqrt q)]
      dsimp [m, q] at hh ⊢
      linarith [hp.1]
    have h8 : 0 ≤ 8 * δ := by positivity
    simpa [g, m, q, ENNReal.ofReal_add h8 (by positivity : 0 ≤ 4 * (Real.sqrt m - Real.sqrt q) ^ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)] using ENNReal.ofReal_le_ofReal hmark
  change c * _ ≤ c * _ + 4 * _
  refine (mul_le_mul_left' hint c).trans ?_
  rw [mul_add, mul_left_comm c 4]
  exact add_le_add_left (mul_le_mul_left' (stripe_midpoint_remote_loss hF S) 4) _

#print axioms stripe_global_of_midpoint
#print axioms stripe_remote_endpoint_of_midpoint

open LEANJ4A (preliminaryRadius coarseRadius)

/-- At the S9 scales the Hellinger budget pays for both coercivity
bounds. In the remote estimate one may bound the band mass by one
on the right-hand side. -/
theorem eventual_stripe_fitting_scales {B K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop,
      let d := coarseRadius n
      let δ := 64 * d ^ 3
      let q := (n : ℝ) ^ (-(1 / 2) : ℝ)
      0 < d ∧ 0 < δ ∧ δ < 1 / 2 ∧ (7 / 4 * δ) ^ (1 / 3 : ℝ) ≤ 1 / 16 ∧
        δ ≤ q ∧ 24 * preliminaryRadius B n ^ 2 < d ^ 3 / 8 ∧
        8 * δ + 4 * preliminaryRadius B n ^ 2 < K * (q * δ ^ (1 / 30 : ℝ)) := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow (a : ℝ) (ha : a < 0) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp hnat
  have hlog (a : ℝ) (ha : a < 0) :
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    (GW.LeanHalv.power_log_vanishes ha (1 / 3)).comp hnat
  have hd := (hpow (-(3 / 5)) (by norm_num)).const_mul 64
  have hrel := (hpow (-(1 / 10)) (by norm_num)).const_mul 64
  have hc := (hlog (-(1 / 15)) (by norm_num)).const_mul (24 * B ^ 2)
  have hr := ((hpow (-(2 / 25)) (by norm_num)).const_mul 512).add
    ((hlog (-(11 / 75)) (by norm_num)).const_mul (4 * B ^ 2))
  simp only [mul_zero, add_zero] at hd hrel hc hr
  filter_upwards [hnat.eventually_gt_atTop (1 : ℝ),
    hd.eventually_lt_const (show 0 < min (1 / 2 : ℝ) ((1 / 16) ^ 3 / (7 / 4)) by positivity),
    hrel.eventually_lt_const zero_lt_one,
    hc.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8),
    hr.eventually_lt_const (show 0 < K * 64 ^ (1 / 30 : ℝ) by positivity)] with n hn hd hnq hnc hnr
  let N : ℝ := n
  let L := Real.log N
  let d := coarseRadius n
  let δ := 64 * d ^ 3
  let q := N ^ (-(1 / 2) : ℝ)
  have hN : 0 < N := zero_lt_one.trans hn
  have hL : 0 ≤ L := Real.log_nonneg hn.le
  have hd₀ : 0 < d := Real.rpow_pos_of_pos hN _
  have hδ₀ : 0 < δ := by positivity
  have hd3 : d ^ 3 = N ^ (-(3 / 5) : ℝ) := by
    rw [show d = N ^ (-(1 / 5) : ℝ) from rfl, ← Real.rpow_mul_natCast hN.le]
    norm_num
  have hδscale : δ = 64 * N ^ (-(3 / 5) : ℝ) := by rw [show δ = 64 * d ^ 3 from rfl, hd3]
  have hB : preliminaryRadius B n ^ 2 =
      B ^ 2 * (N ^ (-(2 / 3) : ℝ) * L ^ (1 / 3 : ℝ)) := by
    rw [preliminaryRadius, mul_pow, mul_pow, ← Real.rpow_mul_natCast hN.le,
      ← Real.rpow_mul_natCast hL]
    norm_num [N, L]
    ring
  rw [← hδscale] at hd
  have hband : (7 / 4 * δ) ^ (1 / 3 : ℝ) ≤ 1 / 16 := by
    have hcut := (lt_min_iff.mp hd).2
    have hh : 7 / 4 * δ ≤ (1 / 16 : ℝ) ^ 3 := by linarith
    calc
      _ ≤ ((1 / 16 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hh (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
        norm_num
  have hq : δ ≤ q := by
    have hh := mul_le_mul_of_nonneg_right hnq.le (Real.rpow_nonneg hN.le (-(1 / 2) : ℝ))
    change (64 * N ^ (-(1 / 10) : ℝ)) * N ^ (-(1 / 2) : ℝ) ≤ 1 * q at hh
    rw [mul_assoc, ← Real.rpow_add hN, one_mul] at hh
    norm_num at hh
    exact hδscale.le.trans hh
  have hcoarse : 24 * preliminaryRadius B n ^ 2 < d ^ 3 / 8 := by
    have hh := mul_lt_mul_of_pos_right hnc (pow_pos hd₀ 3)
    rw [hd3, show (1 / 8 : ℝ) * N ^ (-(3 / 5) : ℝ) = d ^ 3 / 8 by rw [hd3]; ring] at hh
    rw [hB]
    convert hh using 1
    change 24 * (B ^ 2 * (N ^ (-(2 / 3) : ℝ) * L ^ (1 / 3 : ℝ))) =
      (24 * B ^ 2 * (N ^ (-(1 / 15) : ℝ) * L ^ (1 / 3 : ℝ))) * N ^ (-(3 / 5) : ℝ)
    rw [show (-(2 / 3) : ℝ) = -(1 / 15) + -(3 / 5) by norm_num, Real.rpow_add hN]
    ring
  have hremote :
      8 * δ + 4 * preliminaryRadius B n ^ 2 < K * (q * δ ^ (1 / 30 : ℝ)) := by
    have hh := mul_lt_mul_of_pos_right hnr (Real.rpow_pos_of_pos hN (-(13 / 25) : ℝ))
    change (512 * N ^ (-(2 / 25) : ℝ) + 4 * B ^ 2 *
      (N ^ (-(11 / 75) : ℝ) * L ^ (1 / 3 : ℝ))) * N ^ (-(13 / 25) : ℝ) <
        (K * 64 ^ (1 / 30 : ℝ)) * N ^ (-(13 / 25) : ℝ) at hh
    rw [hδscale, hB, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) (Real.rpow_nonneg hN.le _),
      ← Real.rpow_mul hN.le]
    dsimp [q]
    convert hh using 1
    · rw [show (-(3 / 5) : ℝ) = -(2 / 25) + -(13 / 25) by norm_num,
        show (-(2 / 3) : ℝ) = -(11 / 75) + -(13 / 25) by norm_num,
        Real.rpow_add hN, Real.rpow_add hN, add_mul]
      ring
    · rw [show (-(13 / 25) : ℝ) = -(1 / 2) + (-(3 / 5)) * (1 / 30) by norm_num,
        Real.rpow_add hN]
      ring
  exact ⟨hd₀, hδ₀, (lt_min_iff.mp hd).1, hband, hq, hcoarse, hremote⟩

#print axioms eventual_stripe_fitting_scales

/-- The S9 coarse and remote bounds hold simultaneously for all maximizing
interpolations on the same measurable fitting event. -/
theorem eventual_stripe_fitting_event {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let d := coarseRadius n
      let δ := 64 * d ^ 3
      LEANG3.Except (LEANG1.sampleLaw stripeSchedule id n) (ENNReal.ofReal ε)
        (fun s => ∀ F ∈ LEANG1.fits s,
          (∀ t ∈ Ioo (0 : ℝ) 1, |F t - t| ≤ d) ∧
          ∀ u ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ u → |F u - u| ≤ (n : ℝ) ^ (-(1 / 2) : ℝ)) := by
  let m := 10 * ((7 / 4 : ℝ) ^ (1 / 30 : ℝ) - (3 / 2 : ℝ) ^ (1 / 30 : ℝ)) /
    (∫ t, LEANCEX.stripeWeight LEANCEX.localBump t)
  let K := (2 / 3 : ℝ) * m
  have hm : 0 < m := div_pos (mul_pos (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)))) LEANCEX2.stripe_normalizer_pos
  have hK : 0 < K := by positivity
  letI : IsProbabilityMeasure explicitStripe := LEANCEX.explicitStripe_probability
  obtain ⟨B, _hB, hball⟩ := eventual_stripe_midpoint_ball hε
  filter_upwards [hball, eventual_stripe_fitting_scales (B := B) hK] with n hn hsc
  obtain ⟨hd, hδ, hδ₂, hsmall, hδq, hcoarse, hremote⟩ := hsc
  let d := coarseRadius n
  let δ := 64 * d ^ 3
  let q := (n : ℝ) ^ (-(1 / 2) : ℝ)
  let S : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc (1 - 2 * δ) (1 - δ)
  let c := ENNReal.ofReal (2 / 3 : ℝ)
  have hmass : explicitStripe S ≤ 1 := prob_le_one
  have hmasslo : ENNReal.ofReal (m * δ ^ (1 / 30 : ℝ)) ≤ explicitStripe S :=
    LEANCEX2.stripe_remote_band_mass hδ hsmall
  have hc : c ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
  refine hn.mono le_rfl fun s hs F hF => ?_
  have hfront := hs F hF
  have hD : 0 ≤ midpointDistance stripeDesign F := Real.sqrt_nonneg _
  have hD₂ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hD hfront 2)
  refine ⟨stripe_global_of_midpoint hF.1 hd ?_, ?_⟩
  · refine (mul_le_mul_left' hD₂ (24 : ℝ≥0∞)).trans_lt ?_
    rw [← ENNReal.ofReal_ofNat (n := 24), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hcoarse
  have hcap : 1 - F (1 - δ) ≤ q := by
    apply le_of_not_gt
    intro h
    have hlow : ENNReal.ofReal (K * (q * δ ^ (1 / 30 : ℝ))) ≤
        c * (ENNReal.ofReal (1 - F (1 - δ)) * explicitStripe S) := by
      rw [show K * (q * δ ^ (1 / 30 : ℝ)) = (2 / 3 : ℝ) * (q * (m * δ ^ (1 / 30 : ℝ))) by
        dsimp [K]
        ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      exact mul_le_mul_left' (mul_le_mul' (ENNReal.ofReal_le_ofReal h.le) hmasslo) _
    have hu : c * (ENNReal.ofReal (8 * δ) * explicitStripe S) ≤ ENNReal.ofReal (8 * δ) := by
      calc
        _ ≤ 1 * (ENNReal.ofReal (8 * δ) * 1) :=
          mul_le_mul' hc (mul_le_mul_left' hmass _)
        _ = _ := by simp
    have hhi := (stripe_remote_endpoint_of_midpoint hF.1 hδ hδ₂).trans
      (add_le_add hu (mul_le_mul_left' hD₂ (4 : ℝ≥0∞)))
    have hb := hlow.trans hhi
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at hb
    have hthreshold : 0 < K * (q * δ ^ (1 / 30 : ℝ)) :=
      mul_pos hK (mul_pos (hδ.trans_le hδq) (Real.rpow_pos_of_pos hδ _))
    exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hthreshold).mpr hremote)) hb
  intro u hu hdu
  have hFu := hF.1.1 hdu
  have hF₁ := (hF.1.2 u hu).2
  exact abs_le.mpr ⟨by linarith [hu.2], by linarith⟩

#print axioms eventual_stripe_fitting_event

end GW.LEANFULLB
