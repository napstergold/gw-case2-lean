import GW.LEANANCH.Witness

open Set Filter
open scoped Topology

namespace GW.LEANANCH

/-- The rescaled cutoff cancels the diagonal kink before the reciprocal is
differentiated. The two half-row derivatives may have different diagonal
limits. -/
theorem cutoff_forcing_derivative
    {J : ℝ → ℝ → ℝ} {χ ω χ' ω' J' : ℝ → ℝ} {y s M N U V : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hχ : ∀ d, χ d ∈ I) (hω : ∀ d, ω d ∈ I)
    (hχ0 : ∀ d ∈ I, χ d = 0)
    (hχ' : ∀ d, HasDerivAt χ (χ' d) d) (hω' : ∀ d, HasDerivAt ω (ω' d) d)
    (hcχ : Continuous χ') (hcω : Continuous ω')
    (hU : ∀ d, |χ' d| ≤ U) (hV : ∀ d, |ω' d| ≤ V)
    (hJ : ∀ x ∈ I, |J y x| ≤ M)
    (hJ' : ∀ x ∈ I, x ≠ y → HasDerivWithinAt (J y) (J' x) I x)
    (hcJ' : ∀ x ∈ I, x ≠ y → ContinuousWithinAt J' I x)
    (hN : ∀ x ∈ I, x ≠ y → |J' x| ≤ N) :
    ∃ g' : ℝ → ℝ, ContinuousOn g' I ∧
      ∀ x ∈ I, HasDerivWithinAt (cutoffForcing J χ ω y s) (g' x) I x ∧
        |g' x| ≤ (N + M + M * U + M * V) / s ^ 2 := by
  let d (x : ℝ) := |x - y|
  let sign (x : ℝ) : ℝ := (SignType.sign (x - y) : ℝ)
  let formula (x : ℝ) :=
    ((J' x * d x - J y x * sign x) / d x ^ 2 * χ (d x / s) +
      (J y x / d x) * (χ' (d x / s) * (sign x / s))) * ω (d x) +
      ((J y x / d x) * χ (d x / s)) * (ω' (d x) * sign x)
  let g' (x : ℝ) := if x = y then 0 else formula x
  have hd : Continuous d := (continuous_id.sub continuous_const).abs
  have hzero (x : ℝ) (hx : d x < s) : cutoffForcing J χ ω y s x = 0 := by
    have h := hχ0 (d x / s) ⟨by positivity, (div_le_iff₀ hs).mpr (by simpa using hx.le)⟩
    unfold cutoffForcing
    change J y x / d x * χ (d x / s) * ω (d x) = 0
    rw [h, mul_zero, zero_mul]
  have hχzero (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : χ' t = 0 := by
    have he : χ =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht₀ ht₁] with z hz
      exact hχ0 z ⟨hz.1.le, hz.2.le⟩
    exact (hχ' t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
  have hgzero (x : ℝ) (hx : d x < s) : g' x = 0 := by
    by_cases he : x = y
    · simp [g', he]
    have hpos : 0 < d x := abs_pos.mpr (sub_ne_zero.mpr he)
    have hlt : d x / s < 1 := (div_lt_iff₀ hs).mpr (by simpa using hx)
    have hcut := hχ0 (d x / s) ⟨(div_pos hpos hs).le, hlt.le⟩
    simp [g', he, formula, hcut, hχzero _ (div_pos hpos hs) hlt]
  have hder (x : ℝ) (hx : x ∈ I) (hne : x ≠ y) :
      HasDerivWithinAt (cutoffForcing J χ ω y s) (formula x) I x := by
    have hd' : HasDerivAt d (sign x) x := by
      simpa [d, sign] using GW.LEANANC.hasDerivAt_distance hne
    have hj := (hJ' x hx hne).div hd'.hasDerivWithinAt (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
    have hc := (hχ' (d x / s)).comp x (hd'.div_const s)
    have hw := (hω' (d x)).comp x hd'
    exact (hj.mul hc.hasDerivWithinAt).mul hw.hasDerivWithinAt
  have hM : 0 ≤ M := (abs_nonneg _).trans (hJ 0 (by simp [I]))
  have hU₀ : 0 ≤ U := (abs_nonneg _).trans (hU 0)
  have hV₀ : 0 ≤ V := (abs_nonneg _).trans (hV 0)
  have hN₀ : 0 ≤ N := by
    by_cases he : (0 : ℝ) = y
    · exact (abs_nonneg _).trans (hN 1 (by simp [I]) (by rw [← he]; norm_num))
    · exact (abs_nonneg _).trans (hN 0 (by simp [I]) he)
  refine ⟨g', ?_, ?_⟩
  · intro x hx
    by_cases hne : x = y
    · have hdlt : d x < s := by simpa [d, hne] using hs
      have he : g' =ᶠ[𝓝[I] x] (fun _ => (0 : ℝ)) :=
        ((hd.continuousAt.eventually (Iio_mem_nhds hdlt)).filter_mono nhdsWithin_le_nhds).mono hgzero
      exact (show ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) I x from
        continuousWithinAt_const).congr_of_eventuallyEq he (hgzero x hdlt)
    · have hd₀ : d x ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hne)).ne'
      have hsign : ContinuousWithinAt sign I x :=
        (GW.LEANANC.continuousAt_distance_sign hne).continuousWithinAt
      have hJc := (hJ' x hx hne).continuousWithinAt
      have hdc := hd.continuousWithinAt (s := I) (x := x)
      have hχd : ContinuousWithinAt (fun z => χ (d z / s)) I x :=
        (hχ' (d x / s)).continuousAt.comp_continuousWithinAt (f := fun z => d z / s) (hdc.div_const s)
      have hωd : ContinuousWithinAt (fun z => ω (d z)) I x :=
        (hω' (d x)).continuousAt.comp_continuousWithinAt hdc
      have hcd : ContinuousWithinAt (fun z => χ' (d z / s)) I x :=
        hcχ.continuousAt.comp_continuousWithinAt (hdc.div_const s)
      have hwd : ContinuousWithinAt (fun z => ω' (d z)) I x :=
        hcω.continuousAt.comp_continuousWithinAt hdc
      have hc : ContinuousWithinAt formula I x :=
        ((((hcJ' x hx hne).mul hdc |>.sub (hJc.mul hsign)).div (hdc.pow 2) (pow_ne_zero _ hd₀)
          |>.mul hχd).add ((hJc.div hdc hd₀).mul (hcd.mul (hsign.div_const s))) |>.mul hωd).add
          (((hJc.div hdc hd₀).mul hχd).mul (hwd.mul hsign))
      have hev : ∀ᶠ z in 𝓝[I] x, z ≠ y :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)
      have he : g' =ᶠ[𝓝[I] x] formula := hev.mono fun _ hz => if_neg hz
      exact hc.congr_of_eventuallyEq he (if_neg hne)
  · intro x hx
    by_cases hsmall : d x < s
    · have he : cutoffForcing J χ ω y s =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
        (hd.continuousAt.eventually (Iio_mem_nhds hsmall)).mono hzero
      rw [hgzero x hsmall]
      exact ⟨((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he).hasDerivWithinAt, by simp only [abs_zero]; positivity⟩
    have hsx : s ≤ d x := le_of_not_gt hsmall
    have hd₀ := hs.trans_le hsx
    have hne : x ≠ y := by rintro rfl; simp [d] at hd₀
    rw [show g' x = formula x from if_neg hne]
    refine ⟨hder x hx hne, ?_⟩
    have hb₁ : |J y x / d x| ≤ M / s := by
      rw [abs_div, abs_of_pos hd₀]
      exact div_le_div₀ hM (hJ x hx) hs hsx
    have hsign := GW.LEANANC.abs_sign_le_one (x - y)
    have hb₂ : |(J' x * d x - J y x * sign x) / d x ^ 2| ≤ N / s + M / s ^ 2 := by
      rw [abs_div, abs_of_pos (pow_pos hd₀ 2)]
      calc
        _ ≤ (|J' x| * d x + |J y x| * |sign x|) / d x ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa [abs_mul, abs_of_pos hd₀, sub_eq_add_neg, abs_neg] using
            (abs_add_le (J' x * d x) (-(J y x * sign x)))
        _ = |J' x| / d x + (|J y x| * |sign x|) / d x ^ 2 := by
          field_simp [hd₀.ne']; ring
        _ ≤ _ := add_le_add (div_le_div₀ hN₀ (hN x hx hne) hs hsx)
          (div_le_div₀ hM ((mul_le_of_le_one_right (abs_nonneg _) hsign).trans (hJ x hx))
            (pow_pos hs 2) (pow_le_pow_left₀ hs.le hsx 2))
    have hsdiv : |sign x / s| ≤ 1 / s := by
      rw [abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right hsign hs.le
    let a := (J' x * d x - J y x * sign x) / d x ^ 2
    let z := J y x / d x
    have hleft : |a * χ (d x / s) + z * (χ' (d x / s) * (sign x / s))| ≤
        (N / s + M / s ^ 2) + (M / s) * (U * (1 / s)) := by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_of_nonneg (hχ _).1]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hχ _).2).trans hb₂)
        (mul_le_mul hb₁ (mul_le_mul (hU _) hsdiv (abs_nonneg _) hU₀) (by positivity) (by positivity))
    have hright : |(z * χ (d x / s)) * (ω' (d x) * sign x)| ≤ (M / s) * V := by
      simp only [abs_mul, abs_of_nonneg (hχ _).1]
      exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hχ _).2).trans hb₁)
        ((mul_le_of_le_one_right (abs_nonneg _) hsign).trans (hV _)) (by positivity) (by positivity)
    change |(a * χ (d x / s) + z * (χ' (d x / s) * (sign x / s))) * ω (d x) +
      (z * χ (d x / s)) * (ω' (d x) * sign x)| ≤ _
    have hleft' : |(a * χ (d x / s) + z * (χ' (d x / s) * (sign x / s))) * ω (d x)| ≤
        (N / s + M / s ^ 2) + (M / s) * (U * (1 / s)) := by
      rw [abs_mul, abs_of_nonneg (hω _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hω _).2).trans hleft
    refine (abs_add_le _ _).trans ((add_le_add hleft' hright).trans ?_)
    apply (le_div_iff₀ (pow_pos hs 2)).mpr
    have he : ((N / s + M / s ^ 2) + (M / s) * (U * (1 / s)) + (M / s) * V) * s ^ 2 =
        N * s + M + M * U + (M * V) * s := by field_simp [hs.ne']; ring
    rw [he]
    exact add_le_add
      (add_le_add_right (add_le_add_right (mul_le_of_le_one_right hN₀ hs1) M) (M * U))
      (mul_le_of_le_one_right (mul_nonneg hM hV₀) hs1)

#print axioms cutoff_forcing_derivative

end GW.LEANANCH
