import GW.LEANFULLA.OracleMoments

/-! Radial bounds for the retained reciprocal information in ESM Lemma S7. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANG1 (orderedTriangle)
open private reciprocal_integrable from GW.LEANFBALL2.Information

private abbrev U := Ioo (0 : ℝ) 1
private abbrev T := orderedTriangle 0 1
private abbrev V : Measure ℝ := volume.restrict U

private def lowerRetention (y b : ℝ) : Set (ℝ × ℝ) :=
  T ∩ {p : ℝ × ℝ | y+b ≤ p.2}

private def upperRetention (y b : ℝ) : Set (ℝ × ℝ) :=
  T ∩ {p : ℝ × ℝ | p.1 ≤ y-b}

/-- The retained reciprocal secants use the two genuine tail intensities. -/
def mixedOracleInformation (s₀ s₁ : ℝ → ℝ) (J : ℝ × ℝ → ℝ) (y b w t : ℝ) : ℝ :=
  s₀ t/w + s₁ t/(1-w) +
    (∫ v, (lowerRetention y b).indicator (fun p => J p/(p.2-w)) (t,v) ∂V) +
    ∫ v, (upperRetention y b).indicator (fun p => J p/(w-p.1)) (v,t) ∂V

/-- Translate the retained partner coordinates into radial distances.
The two tail terms stay outside these changes of variables. -/
theorem mixed_oracle_information_charts {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    {y b w t : ℝ} (hb : 0 < b) (hy₀ : b ≤ y) (hy₁ : b ≤ 1-y)
    (ht : |t-y| ≤ b/2) :
    mixedOracleInformation s₀ s₁ J y b w t =
      s₀ t/w + s₁ t/(1-w) +
        (∫ d in b..1-y, J (t,y+d)/(d+(y-w))) +
        ∫ d in b..y, J (y-d,t)/(d+(w-y)) := by
  classical
  have htU : t ∈ U := ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  let G (v : ℝ) := J (t,v)/(v-w)
  let H (v : ℝ) := J (v,t)/(w-v)
  have hcut₀ : Ici (y+b) ∩ U = Ico (y+b) 1 := by
    ext v
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico, U]
    exact ⟨fun hv => ⟨hv.1,hv.2.2⟩, fun hv => ⟨hv.1,by linarith [hv.1],hv.2⟩⟩
  have hcut₁ : Iic (y-b) ∩ U = Ioc 0 (y-b) := by
    ext v
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc, U]
    exact ⟨fun hv => ⟨hv.2.1,hv.1⟩, fun hv => ⟨hv.2,hv.1,by linarith [hv.2]⟩⟩
  have hL :
      (∫ v, (lowerRetention y b).indicator (fun p => J p/(p.2-w)) (t,v) ∂V) =
        ∫ d in b..1-y, J (t,y+d)/(d+(y-w)) := by
    calc
      _ = ∫ v, (Ici (y+b)).indicator G v ∂V := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
          with v hv
        by_cases hc : y+b ≤ v
        · have hp : (t,v) ∈ T := ⟨htU,hv,by linarith [(abs_le.mp ht).2]⟩
          simp [lowerRetention, hp, hc, G]
        · simp [lowerRetention, hc, G]
      _ = ∫ v in y+b..1, G v := by
        rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hcut₀,
          integral_Ico_eq_integral_Ioo, intervalIntegral.integral_of_le (by linarith),
          integral_Ioc_eq_integral_Ioo]
      _ = ∫ d in b..1-y, G (y+d) := by
        rw [intervalIntegral.integral_comp_add_left, add_sub_cancel]
      _ = _ := by simp only [G, show ∀ d : ℝ, y+d-w = d+(y-w) by intro; ring]
  have hR :
      (∫ v, (upperRetention y b).indicator (fun p => J p/(w-p.1)) (v,t) ∂V) =
        ∫ d in b..y, J (y-d,t)/(d+(w-y)) := by
    calc
      _ = ∫ v, (Iic (y-b)).indicator H v ∂V := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
          with v hv
        by_cases hc : v ≤ y-b
        · have hp : (v,t) ∈ T := ⟨hv,htU,by linarith [(abs_le.mp ht).1]⟩
          simp [upperRetention, hp, hc, H]
        · simp [upperRetention, hc, H]
      _ = ∫ v in (0 : ℝ)..(y-b), H v := by
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hcut₁,
          intervalIntegral.integral_of_le (by linarith)]
      _ = ∫ d in b..y, H (y-d) := by
        rw [intervalIntegral.integral_comp_sub_left, sub_self]
      _ = _ := by simp only [H, show ∀ d : ℝ, w-(y-d) = d+(w-y) by intro; ring]
  rw [mixedOracleInformation, hL, hR]

/-- The true gap in a retained mark is at most three times the trial gap.
Thus the raw second moment can use the same reciprocal integral as the
mean drift, with a fixed multiplier. -/
theorem mixed_oracle_square_budget {y b t w v : ℝ} (hb : 0 < b)
    (ht : |t-y| ≤ b/2) (hw : |w-y| ≤ b/2) (hv : b ≤ |v-y|) :
    |t-v| * (1/(w-v))^2 ≤ 3 / |w-v| := by
  have hsplit := abs_sub_le v w y
  rw [abs_sub_comm v w] at hsplit
  have hsplit' := abs_sub_le t y v
  rw [abs_sub_comm y v] at hsplit'
  have hden : 0 < |w-v| := by linarith
  have hnum : |t-v| ≤ 3*|w-v| := by linarith
  calc
    _ = |t-v| / (|w-v|^2) := by rw [sq_abs, one_div, inv_pow, div_eq_mul_inv]
    _ ≤ (3 * |w-v|) / (|w-v|^2) := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = _ := by
      rw [pow_two, ← div_div, mul_div_cancel_right₀ _ hden.ne']

#print axioms mixed_oracle_information_charts
#print axioms mixed_oracle_square_budget

open private partner_integrable from GW.LEANJ1.Drift

private theorem reciprocal_annulus_bounds {b B a M : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hM : 0 ≤ M) (hf₀ : ∀ d, 0 ≤ f d) (hfM : ∀ d, f d ≤ M)
    (hb : 0 < b) (hB : b ≤ B) (ha : |a| ≤ b/2) :
    0 ≤ (∫ d in b..B, f d/(d+a)) ∧
      (∫ d in b..B, f d/(d+a)) ≤ 2*M*Real.log (B/b) := by
  have hpos (d : ℝ) (hd : d ∈ Icc b B) : 0 < d+a := by linarith [hd.1, (abs_le.mp ha).1]
  refine ⟨intervalIntegral.integral_nonneg hB (fun d hd => div_nonneg (hf₀ d) (hpos d hd).le), ?_⟩
  have hi := partner_integrable hf (fun d => by simpa [abs_of_nonneg (hf₀ d)] using hfM d) hb hB ha
  have hupper := intervalIntegral.integral_mono_on hB hi ((reciprocal_integrable hb hB).const_mul (2*M))
    (fun d hd => show f d/(d+a) ≤ (2*M)*d⁻¹ from by
      have hhalf : d/2 ≤ d+a := by linarith [hd.1, (abs_le.mp ha).1]
      calc
        _ ≤ M/(d+a) := div_le_div_of_nonneg_right (hfM d) (hpos d hd).le
        _ ≤ M/(d/2) := div_le_div_of_nonneg_left hM (half_pos (hb.trans_le hd.1)) hhalf
        _ = _ := by ring)
  rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hB)] at hupper

private theorem reciprocal_annulus_lower {b B a M κ : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hM : ∀ d, |f d| ≤ M)
    (hb : 0 < b) (hB : b ≤ B) (ha : |a| ≤ b/2)
    (hκ : 0 ≤ κ) (hpos : ∀ d ∈ Icc b B, κ ≤ f d) :
    (2*κ/3)*Real.log (B/b) ≤ ∫ d in b..B, f d/(d+a) := by
  have h := intervalIntegral.integral_mono_on hB ((reciprocal_integrable hb hB).const_mul (2*κ/3))
    (partner_integrable hf hM hb hB ha)
    (fun d hd => show (2*κ/3)*d⁻¹ ≤ f d/(d+a) from by
      have hden : 0 < d+a := by linarith [hd.1, (abs_le.mp ha).1]
      have hden' : d+a ≤ 3*d/2 := by linarith [hd.1, (abs_le.mp ha).2]
      calc
        _ = κ/(3*d/2) := by ring
        _ ≤ κ/(d+a) := div_le_div_of_nonneg_left hκ hden hden'
        _ ≤ _ := div_le_div_of_nonneg_right (hpos d hd) hden.le)
  rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos hb (hb.trans_le hB)] at h

/-- One positive annulus gives the lower information bound. Both
annuli give the logarithmic upper bound, while the actual tail
contributions stay bounded on the interior. -/
theorem mixed_oracle_information_bounds {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) {M κ q y b D w t : ℝ}
    (hJ₀ : ∀ p, 0 ≤ J p) (hJM : ∀ p, J p ≤ M)
    (hs₀ : s₀ t ∈ Icc 0 M) (hs₁ : s₁ t ∈ Icc 0 M)
    (hκ : 0 ≤ κ) (hq : 0 < q) (hy₀ : q ≤ y) (hy₁ : q ≤ 1-y)
    (hb : 0 < b) (hbq : b ≤ q) (hD : b ≤ D) (hD₁ : D ≤ 1-y)
    (hw : |w-y| ≤ b/2) (ht : |t-y| ≤ b/2)
    (hpositive : ∀ d ∈ Icc b D, κ ≤ J (t,y+d)) :
    (2*κ/3)*Real.log (D/b) ≤ mixedOracleInformation s₀ s₁ J y b w t ∧
      mixedOracleInformation s₀ s₁ J y b w t ≤ 4*M/q + 4*M*Real.log (1/b) := by
  let fr (d : ℝ) := J (t,y+d)
  let fl (d : ℝ) := J (y-d,t)
  have hM : 0 ≤ M := hs₀.1.trans hs₀.2
  have hfr : Measurable fr := hJ.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hfl : Measurable fl := hJ.comp ((measurable_const.sub measurable_id).prodMk measurable_const)
  have hfrM (d : ℝ) : |fr d| ≤ M := by rw [abs_of_nonneg (hJ₀ _)]; exact hJM _
  have haw : |y-w| ≤ b/2 := by rwa [abs_sub_comm]
  have hR := reciprocal_annulus_bounds hfr hM (fun _ => hJ₀ _) (fun _ => hJM _) hb
    (hD.trans hD₁) haw
  have hL := reciprocal_annulus_bounds hfl hM (fun _ => hJ₀ _) (fun _ => hJM _) hb
    (hbq.trans hy₀) hw
  have hgain := reciprocal_annulus_lower hfr hfrM hb hD haw hκ hpositive
  have htail := (reciprocal_annulus_bounds hfr hM (fun _ => hJ₀ _) (fun _ => hJM _)
    (hb.trans_le hD) hD₁ (haw.trans (div_le_div_of_nonneg_right hD (by norm_num)))).1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (partner_integrable hfr hfrM hb hD haw)
    (partner_integrable hfr hfrM (hb.trans_le hD) hD₁
      (haw.trans (div_le_div_of_nonneg_right hD (by norm_num))))
  have hlog {z : ℝ} (hz : b ≤ z) (hz₁ : z ≤ 1) :
      2*M*Real.log (z/b) ≤ 2*M*Real.log (1/b) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hb.trans_le hz) hb)
      (div_le_div_of_nonneg_right hz₁ hb.le)) (by positivity)
  have htail_le {s u : ℝ} (hs : s ∈ Icc 0 M) (hu : q/2 ≤ u) :
      0 ≤ s/u ∧ s/u ≤ 2*M/q := by
    have hu₀ : 0 < u := (half_pos hq).trans_le hu
    refine ⟨div_nonneg hs.1 hu₀.le, ?_⟩
    calc
      _ ≤ M/u := div_le_div_of_nonneg_right hs.2 hu₀.le
      _ ≤ M/(q/2) := div_le_div_of_nonneg_left hM (half_pos hq) hu
      _ = _ := by ring
  have hleft := htail_le hs₀ (show q/2 ≤ w by linarith [(abs_le.mp hw).1])
  have hright := htail_le hs₁ (show q/2 ≤ 1-w by linarith [(abs_le.mp hw).2])
  have hr := hR.2.trans (hlog (hD.trans hD₁) (by linarith))
  have hl := hL.2.trans (hlog (hbq.trans hy₀) (by linarith))
  rw [mixed_oracle_information_charts hb (hbq.trans hy₀) (hbq.trans hy₁) ht]
  change _ ≤ s₀ t/w + s₁ t/(1-w) +
    (∫ d in b..1-y, fr d/(d+(y-w))) + (∫ d in b..y, fl d/(d+(w-y))) ∧ _
  exact ⟨by linarith only [hgain, htail, hsplit, hL.1, hleft.1, hright.1],
    by linarith only [hl, hr, hleft.2, hright.2, show 4*M/q = 2*M/q+2*M/q by ring]⟩

#print axioms mixed_oracle_information_bounds

end GW.LEANFULLA
