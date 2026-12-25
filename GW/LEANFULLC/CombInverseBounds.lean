import GW.LEANFULLC.CombRowBounds

/-! The mass and minimum estimates in (S10.6) in the row form of the
regularized core operator. -/

open MeasureTheory Set

namespace GW.LEANFULLC

/-- The symmetric difference part of the regularized inverse equation
has zero integral against the constant test. -/
theorem comb_integral_difference_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {C : Set ℝ} (hC : MeasurableSet C)
    (hae : ∀ᵐ x ∂μ, x ∈ C) (hsym : ∀ x ∈ C, ∀ y ∈ C, K x y = K y x)
    (hint : Integrable (fun z : ℝ × ℝ => K z.1 z.2 * (v z.1-v z.2)) (μ.prod μ)) :
    (∫ x, ∫ y, K x y * (v x-v y) ∂μ ∂μ) = 0 := by
  let f := fun z : ℝ × ℝ => K z.1 z.2 * (v z.1-v z.2)
  have hpair : ∀ᵐ z ∂μ.prod μ, z ∈ C ×ˢ C :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hC.prod hC)).2
      (hae.mono fun _ hx => hae.mono fun _ hy => ⟨hx,hy⟩)
  have hanti : (fun z : ℝ × ℝ => f z.swap) =ᵐ[μ.prod μ] fun z => -f z := by
    filter_upwards [hpair] with z hz
    change K z.2 z.1 * (v z.2-v z.1) = -(K z.1 z.2 * (v z.1-v z.2))
    rw [hsym z.1 hz.1 z.2 hz.2]
    ring
  have hzero : (∫ z, f z ∂μ.prod μ) = 0 := by
    have h := (integral_prod_swap f).symm.trans (integral_congr_ae hanti)
    rw [integral_neg] at h
    linarith only [h]
  rw [← integral_prod _ hint]
  exact hzero

/-- The signed comparison uses only the row margin and positivity.
Adding a constant to a candidate changes only its multiplication term. -/
theorem comb_inverse_maximum {μ : Measure ℝ} {C : Set ℝ}
    (hC : IsCompact C) (hn : C.Nonempty) (hae : ∀ᵐ x ∂μ, x ∈ C)
    {β g v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hβ : ∀ x ∈ C, c ≤ β x)
    (hg : ∀ x ∈ C, |g x| ≤ A) (hv : ContinuousOn v C)
    (hK : ∀ x ∈ C, ∀ y ∈ C, 0 ≤ K x y)
    (heq : ∀ x ∈ C, g x = β x*v x + ∫ y, K x y*(v x-v y) ∂μ) :
    ∀ x ∈ C, |v x| ≤ A/c := by
  obtain ⟨lo,hlo,hmin⟩ := hC.exists_isMinOn hn hv
  obtain ⟨hi,hhi,hmax⟩ := hC.exists_isMaxOn hn hv
  have hupper : v hi ≤ A/c := by
    by_contra! hneg
    have hv₀ : 0 ≤ v hi := (div_nonneg hA hc.le).trans hneg.le
    have hb : A < c*v hi := by simpa only [mul_comm] using (div_lt_iff₀ hc).1 hneg
    have hm := mul_le_mul_of_nonneg_right (hβ hi hhi) hv₀
    have hsum : 0 ≤ ∫ y, K hi y*(v hi-v y) ∂μ :=
      integral_nonneg_of_ae (hae.mono fun y hy => mul_nonneg (hK hi hhi y hy) (sub_nonneg.mpr (hmax hy)))
    linarith only [heq hi hhi,hb,hm,hsum,(le_abs_self (g hi)).trans (hg hi hhi)]
  have hlower : -(A/c) ≤ v lo := by
    by_contra hfail
    have hneg : v lo < -(A/c) := lt_of_not_ge hfail
    have hv₀ : v lo ≤ 0 := hneg.le.trans (neg_nonpos.mpr (div_nonneg hA hc.le))
    have hb : c*v lo < -A := by
      rw [← neg_div] at hneg
      exact (mul_comm _ _).le.trans_lt ((lt_div_iff₀ hc).1 hneg)
    have hm := mul_le_mul_of_nonpos_right (hβ lo hlo) hv₀
    have hsum : (∫ y, K lo y*(v lo-v y) ∂μ) ≤ 0 :=
      integral_nonpos_of_ae (hae.mono fun y hy =>
        mul_nonpos_of_nonneg_of_nonpos (hK lo hlo y hy) (sub_nonpos.mpr (hmin hy)))
    linarith only [heq lo hlo,hb,hm,hsum,(neg_le_abs (g lo)).trans (hg lo hlo)]
  exact fun x hx => abs_le.mpr ⟨hlower.trans (hmin hx),(hmax hx).trans hupper⟩

/-- A nonnegative forcing yields a nonnegative solution, and the
solution mass and minimum are bounded by its forcing mass. The
displayed constants depend only on the multiplication and kernel
bounds and on the core length. -/
theorem comb_inverse_mass_minimum {μ : Measure ℝ} [IsFiniteMeasure μ] {C : Set ℝ}
    (hC : IsCompact C) (hn : C.Nonempty) (hae : ∀ᵐ x ∂μ, x ∈ C)
    {β g v : ℝ → ℝ} {K : ℝ → ℝ → ℝ} {c R d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hβ : ∀ x ∈ C, β x ∈ Icc c R)
    (hg : ∀ x ∈ C, 0 ≤ g x) (hv : ContinuousOn v C)
    (hvi : Integrable v μ) (hβvi : Integrable (fun x => β x * v x) μ)
    (hK : ∀ x ∈ C, ∀ y ∈ C, d ≤ K x y)
    (hsym : ∀ x ∈ C, ∀ y ∈ C, K x y = K y x)
    (hint : Integrable (fun z : ℝ × ℝ => K z.1 z.2 * (v z.1-v z.2)) (μ.prod μ))
    (hrow : ∀ x ∈ C, Integrable (fun y => K x y*(v x-v y)) μ)
    (heq : ∀ x ∈ C, g x = β x * v x + ∫ y, K x y * (v x-v y) ∂μ) :
    (∀ x ∈ C, 0 ≤ v x) ∧
    (∫ x, v x ∂μ) ≤ (∫ x, g x ∂μ)/c ∧
    ∀ x ∈ C, (d/(R*(R+d*μ.real univ))) * (∫ x, g x ∂μ) ≤ v x := by
  obtain ⟨z,hz,hmin⟩ := hC.exists_isMinOn hn hv
  have hterm : (∫ y, K z y * (v z-v y) ∂μ) ≤ 0 := integral_nonpos_of_ae
    (hae.mono fun y hy => mul_nonpos_of_nonneg_of_nonpos (hd.le.trans (hK z hz y hy))
      (sub_nonpos.mpr (hmin hy)))
  have hmin₀ : 0 ≤ v z := by
    by_contra! hneg
    have hval := mul_neg_of_pos_of_neg (hc.trans_le (hβ z hz).1) hneg
    linarith only [heq z hz,hg z hz,hval,hterm]
  have hv₀ (x : ℝ) (hx : x ∈ C) : 0 ≤ v x := hmin₀.trans (hmin hx)
  have hmass : (∫ x, g x ∂μ) = ∫ x, β x * v x ∂μ := by
    calc
      _ = ∫ x, β x*v x + (∫ y, K x y*(v x-v y) ∂μ) ∂μ :=
        integral_congr_ae (hae.mono heq)
      _ = _ := by
        rw [integral_add hβvi hint.integral_prod_left,
          comb_integral_difference_zero hC.isClosed.measurableSet hae hsym hint,add_zero]
  have hlo := integral_mono_ae (hvi.const_mul c) hβvi
    (hae.mono fun x hx => mul_le_mul_of_nonneg_right (hβ x hx).1 (hv₀ x hx))
  have hhi := integral_mono_ae hβvi (hvi.const_mul R)
    (hae.mono fun x hx => mul_le_mul_of_nonneg_right (hβ x hx).2 (hv₀ x hx))
  rw [integral_const_mul,← hmass] at hlo hhi
  refine ⟨hv₀,(le_div_iff₀ hc).2 (by linarith only [hlo]),fun x hx => ?_⟩
  have hcomp : (∫ y, K z y*(v z-v y) ∂μ) ≤ ∫ y, d*(v z-v y) ∂μ :=
    integral_mono_ae (hrow z hz) (((integrable_const (v z)).sub hvi).const_mul d)
      (hae.mono fun y hy => mul_le_mul_of_nonpos_right (hK z hz y hy) (sub_nonpos.mpr (hmin hy)))
  rw [integral_const_mul,integral_sub (integrable_const (v z)) hvi,integral_const,smul_eq_mul] at hcomp
  have hb : β z*v z ≤ R*v z := mul_le_mul_of_nonneg_right (hβ z hz).2 hmin₀
  have hminBound : d*(∫ y, v y ∂μ) ≤ (R+d*μ.real univ)*v z := by
    nlinarith only [hcomp,hb,heq z hz,hg z hz]
  have hR : 0 < R := hc.trans_le ((hβ z hz).1.trans (hβ z hz).2)
  have hden : 0 < R*(R+d*μ.real univ) :=
    mul_pos hR (add_pos_of_pos_of_nonneg hR (mul_nonneg hd.le ENNReal.toReal_nonneg))
  apply le_trans _ (hmin hx)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  calc
    _ ≤ d*(R*(∫ y, v y ∂μ)) := mul_le_mul_of_nonneg_left hhi hd.le
    _ = R*(d*(∫ y, v y ∂μ)) := by ring
    _ ≤ R*((R+d*μ.real univ)*v z) := mul_le_mul_of_nonneg_left hminBound hR.le
    _ = _ := by ring

#print axioms comb_integral_difference_zero
#print axioms comb_inverse_mass_minimum
#print axioms comb_inverse_maximum

end GW.LEANFULLC
