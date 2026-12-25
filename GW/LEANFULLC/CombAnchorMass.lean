import GW.LEANFULLC.CombAnchorCutoff
import GW.LEANANCH.Forcing

/-! The radial anchor has logarithmic mass. Both bounds keep the factor
from the two sides of the centre. -/

open MeasureTheory Set

namespace GW.LEANFULLC

open LEANANCH (cutoffForcing cutoff_forcing_derivative)

theorem comb_anchor_profile_bounds {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    {χ ω : ℝ → ℝ} (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ anchorProfile κ χ ω s r ∧ anchorProfile κ χ ω s r ≤ κ/s := by
  have hχr := hχ (r/s)
  have hωr := hω r
  constructor
  · unfold anchorProfile
    exact mul_nonneg (mul_nonneg (div_nonneg hκ hr) hχr.1) hωr.1
  · rcases le_or_gt r s with h | h
    · simp only [anchorProfile, hχ₀ _ ⟨div_nonneg hr hs.le, (div_le_one hs).mpr h⟩,
        mul_zero,zero_mul]
      positivity
    · calc
        _ ≤ κ/r * χ (r/s) := mul_le_of_le_one_right (mul_nonneg (div_nonneg hκ hr) hχr.1) hωr.2
        _ ≤ κ/r := mul_le_of_le_one_right (div_nonneg hκ hr) hχr.2
        _ ≤ κ/s := div_le_div_of_nonneg_left hκ hs h.le

theorem comb_anchor_profile_derivative {κ s U V : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hs₁ : s ≤ 1) {χ ω χ' ω' : ℝ → ℝ}
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0)
    (hdχ : ∀ r, HasDerivAt χ (χ' r) r) (hdω : ∀ r, HasDerivAt ω (ω' r) r)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hU : ∀ r, |χ' r| ≤ U) (hV : ∀ r, |ω' r| ≤ V) (y : ℝ) :
    ∃ dg : ℝ → ℝ, ContinuousOn dg (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun z => anchorProfile κ χ ω s |z-y|)
        (dg x) (Icc 0 1) x ∧ |dg x| ≤ (κ+κ*U+κ*V)*s⁻¹^2 := by
  obtain ⟨dg,hc,hd⟩ := cutoff_forcing_derivative (J := fun _ _ => κ) (J' := fun _ => 0)
    (y := y) (N := 0) hs hs₁ hχ hω hχ₀ hdχ hdω hcχ hcω hU hV
    (fun _ _ => le_of_eq (abs_of_nonneg hκ))
    (fun x _ _ => (hasDerivAt_const x κ).hasDerivWithinAt)
    (fun _ _ _ => continuousWithinAt_const)
    (fun _ _ _ => by simp)
  refine ⟨dg,hc,fun x hx => ⟨(hd x hx).1,?_⟩⟩
  simpa only [zero_add, div_eq_mul_inv, inv_pow] using (hd x hx).2

private theorem comb_anchor_radial_mass {κ s d : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hsd : 2*s ≤ d) {χ ω : ℝ → ℝ}
    (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (hc : ContinuousOn (anchorProfile κ χ ω s) (Icc 0 (2*d))) :
    κ*Real.log (d/(2*s)) ≤ (∫ r in (0:ℝ)..2*d, anchorProfile κ χ ω s r) ∧
      (∫ r in (0:ℝ)..2*d, anchorProfile κ χ ω s r) ≤ κ*Real.log (2*d/s) := by
  let g := anchorProfile κ χ ω s
  have hd : 0 < d := by linarith
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*d) : IntervalIntegrable g volume a b :=
    (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hg₀ (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r := (comb_anchor_profile_bounds hκ hs hχ hω hχ₀ hr).1
  have he (r : ℝ) (hr : r ∈ Icc (2*s) d) : g r = κ*r⁻¹ := by
    have hcut := hχ₁ (r/s) ((le_div_iff₀ hs).mpr (by linarith only [hr.1]))
    change κ/r * χ (r/s) * ω r = κ*r⁻¹
    rw [hcut,hω₁ _ hr.2,mul_one,mul_one,div_eq_mul_inv]
  have hs₀ : (∫ r in (0:ℝ)..s, g r) = 0 := by
    calc
      _ = ∫ _r in (0:ℝ)..s, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs.le]
        intro r hr
        simp [g,anchorProfile,hχ₀ (r/s) ⟨div_nonneg hr.1 hs.le,(div_le_one hs).mpr hr.2⟩]
      _ = 0 := by simp
  constructor
  · have heq : (∫ r in 2*s..d, g r) = κ * Real.log (d/(2*s)) := by
      rw [← integral_inv_of_pos (by positivity : 0 < 2*s) hd, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hsd]
      exact he
    rw [← heq]
    exact intervalIntegral.integral_mono_interval (by positivity) hsd (by linarith)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hg₀ r hr.1.le)
      (hi le_rfl (by positivity) le_rfl)
  · have hs₂ : s ≤ 2*d := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi le_rfl hs.le hs₂) (hi hs.le hs₂ le_rfl),hs₀,zero_add,
      ← integral_inv_of_pos hs (by positivity : 0 < 2*d), ← intervalIntegral.integral_const_mul]
    have hci : ContinuousOn (fun r : ℝ => κ*r⁻¹) (uIcc s (2*d)) := by
      rw [uIcc_of_le hs₂]
      exact continuousOn_const.mul (continuousOn_id.inv₀ (fun r hr => (hs.trans_le hr.1).ne'))
    apply intervalIntegral.integral_mono_on hs₂ (hi hs.le hs₂ le_rfl) hci.intervalIntegrable
    intro r hr
    have hχr := hχ (r/s)
    have hωr := hω r
    have hn : 0 ≤ κ/r := div_nonneg hκ (hs.le.trans hr.1)
    calc
      g r ≤ κ/r * χ (r/s) := mul_le_of_le_one_right (mul_nonneg hn hχr.1) hωr.2
      _ ≤ κ*r⁻¹ := by simpa only [div_eq_mul_inv] using mul_le_of_le_one_right hn hχr.2

theorem comb_anchor_profile_mass {κ s d y : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hsd : 2*s ≤ d) (hflat : Icc (y-2*d) (y+2*d) ⊆ combAnchorFlatCore)
    {χ ω : ℝ → ℝ} (hχ : ∀ r, χ r ∈ Icc 0 1) (hω : ∀ r, ω r ∈ Icc 0 1)
    (hχ₀ : ∀ r ∈ Icc (0:ℝ) 1, χ r = 0) (hχ₁ : ∀ r, 2 ≤ r → χ r = 1)
    (hω₀ : ∀ r, 2*d ≤ r → ω r = 0) (hω₁ : ∀ r, r ≤ d → ω r = 1)
    (hc : ContinuousOn (anchorProfile κ χ ω s) (Icc 0 (2*d))) :
    let m := ∫ x, |anchorProfile κ χ ω s (|x-y|)| ∂combCoreLaw 1
    2*κ*Real.log (d/(2*s)) ≤ m ∧ m ≤ 2*κ*Real.log (2*d/s) := by
  let g := anchorProfile κ χ ω s
  have hd : 0 < d := by linarith
  let a := y-2*d
  let b := y+2*d
  have hay : a ≤ y := by dsimp [a]; linarith
  have hyb : y ≤ b := by dsimp [b]; linarith
  have hca : ContinuousOn (fun x : ℝ => g |x-y|) (Icc a b) :=
    hc.comp (continuous_id.sub continuous_const).abs.continuousOn (fun x hx => by
      change y-2*d ≤ x ∧ x ≤ y+2*d at hx
      exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩⟩)
  have hrestrict : (∫ x, |g (|x-y|)| ∂combCoreLaw 1) = ∫ x in Icc a b, g |x-y| := by
    rw [show (fun x : ℝ => |g (|x-y|)|) = fun x => g |x-y| from
      funext fun x => abs_of_nonneg (comb_anchor_profile_bounds hκ hs hχ hω hχ₀ (abs_nonneg (x-y))).1]
    apply setIntegral_eq_of_subset_of_ae_diff_eq_zero measurableSet_Icc.nullMeasurableSet
      (hflat.trans comb_anchor_flat_subset)
    apply ae_of_all
    intro x hx
    have hdist : 2*d ≤ |x-y| := by
      by_contra h
      obtain ⟨hl,hr⟩ := abs_le.mp (le_of_not_ge h)
      exact hx.2 ⟨by linarith only [hl],by linarith only [hr]⟩
    simp [g,anchorProfile,hω₀ _ hdist]
  have hleft : (∫ x in a..y, g |x-y|) = ∫ r in (0:ℝ)..2*d, g r := by
    calc
      _ = ∫ x in a..y, g (y-x) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hay]
        intro x hx
        change g |x-y| = g (y-x)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left,sub_self,show y-a = 2*d by dsimp [a]; ring]
  have hright : (∫ x in y..b, g |x-y|) = ∫ r in (0:ℝ)..2*d, g r := by
    calc
      _ = ∫ x in y..b, g (x-y) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hyb]
        intro x hx
        change g |x-y| = g (x-y)
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      _ = _ := by rw [intervalIntegral.integral_comp_sub_right,sub_self,show b-y = 2*d by dsimp [b]; ring]
  have he : (∫ x, |g (|x-y|)| ∂combCoreLaw 1) = 2 * ∫ r in (0:ℝ)..2*d, g r := by
    rw [hrestrict,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hay.trans hyb),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hca.mono (Icc_subset_Icc_right hyb)).intervalIntegrable_of_Icc hay)
        ((hca.mono (Icc_subset_Icc_left hay)).intervalIntegrable_of_Icc hyb),hleft,hright]
    ring
  obtain ⟨hl,hu⟩ := comb_anchor_radial_mass hκ hs hsd hχ hω hχ₀ hχ₁ hω₁ hc
  dsimp only
  rw [he]
  constructor <;> linarith only [hl,hu]

#print axioms comb_anchor_profile_bounds
#print axioms comb_anchor_profile_derivative
#print axioms comb_anchor_profile_mass

end GW.LEANFULLC
