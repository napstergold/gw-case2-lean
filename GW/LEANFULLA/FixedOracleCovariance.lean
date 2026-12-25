import GW.LEANFULLA.FixedOracleSecond
import GW.LEANFULLA.FixedOracleDrift
import GW.LEANFULLA.RetainedWeighted

/-! A subject contributes to at most one increment in a fixed window. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANI1 (cutoff eventually_cutoff_geometry)
open private scale_pos from GW.LEANJ2.SecondMoment

/-- Restricting the parent score to a subinterval uses the same
informative coordinate, including when a visit lies at a cut. -/
theorem mixed_retained_subinterval_restrict {P S : Set ℝ} {y b : ℝ}
    (hP : P ⊆ Iio (y+b)) (hS : S ⊆ P) (w : ℝ → ℝ) (c : Cell) :
    mixedMovingOracle y b S w c =
      S.indicator (fun _ => mixedMovingOracle y b P w c) (mixedRetainedCoordinate y b P c) := by
  classical
  calc
    _ = mixedMovingOracle y b (P ∩ S) w c := by rw [inter_eq_right.mpr hS]
    _ = _ := by rw [mixed_retained_mark_restrict hP w c,indicator_apply]

/-- Disjoint subintervals in the same window have zero uncentered
product for each cell, including the two tail marks. -/
theorem mixed_retained_disjoint_product {P S T : Set ℝ} {y b : ℝ}
    (hP : P ⊆ Iio (y+b)) (hS : S ⊆ P) (hT : T ⊆ P) (hST : Disjoint S T)
    (w : ℝ → ℝ) (c : Cell) :
    mixedMovingOracle y b S w c * mixedMovingOracle y b T w c = 0 := by
  classical
  rw [mixed_retained_subinterval_restrict hP hS, mixed_retained_subinterval_restrict hP hT]
  by_cases hs : mixedRetainedCoordinate y b P c ∈ S
  · have ht := Set.disjoint_left.mp hST hs
    rw [indicator_of_not_mem ht, mul_zero]
  · rw [indicator_of_not_mem hs, zero_mul]

/-- A single scaled increment in the oracle process. -/
def mixedOracleIncrement (y α z s t : ℝ) (n : ℕ) (c : Cell) : ℝ :=
  LEANI1.scale n * mixedMovingOracle y (cutoff α n) (Ioc (y+LEANI1.scale n*s) (y+LEANI1.scale n*t))
    (fun _ => y+LEANI1.scale n*z) c

theorem measurable_mixedOracleIncrement (y α z s t : ℝ) (n : ℕ) :
    Measurable (mixedOracleIncrement y α z s t n) :=
  measurable_const.mul (measurable_mixedMovingOracle measurableSet_Ioc measurable_const _ _)

/-- For disjoint increments the centering correction, multiplied by the
sample size, tends to zero. The fixed-interval mean limit suffices. -/
theorem tendsto_mixed_retained_oracle_cross_covariance {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    {α : ℝ} (hα : 1/3 < α) (hα' : α < 1) {s t u v : ℝ}
    (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v) (z : ℝ) :
    let A := mixedOracleIncrement y α z s t
    let B := mixedOracleIncrement y α z u v
    Tendsto (fun n : ℕ => (n:ℝ)*
      ((∫ c, A n c * B n c ∂cellLaw μ) -
        (∫ c, A n c ∂cellLaw μ)*(∫ c, B n c ∂cellLaw μ))) atTop (𝓝 0) := by
  intro A B
  have hmean {a b : ℝ} (hab : a ≤ b) :
      Tendsto (fun n : ℕ => (n:ℝ)*∫ c, mixedOracleIncrement y α z a b n c ∂cellLaw μ)
        atTop (𝓝 ((2*J (y,y)/3)/2*((b-z)^2-(a-z)^2))) := by
    simpa only [mixedOracleIncrement, integral_const_mul, mul_assoc] using
      tendsto_mixed_retained_oracle_mean hμ hy hα hα' hab z
  have hl : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (((hmean hst).mul (hmean huv)).mul hl).neg
  rw [mul_zero, neg_zero] at hlim
  refine hlim.congr' ?_
  let R := |t|+|v|+1
  have hα₀ : 0 < α := by linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    eventually_cutoff_geometry (z := z) (R := R) hy.1 hy.2 hα₀]
    with n hn ⟨hb,_,_,_,hR⟩
  let l := LEANI1.scale n
  let b := cutoff α n
  let P := Iio (y+b)
  let S := Ioc (y+l*s) (y+l*t)
  let T := Ioc (y+l*u) (y+l*v)
  have hl₀ : 0 ≤ l := (scale_pos hn).le
  have hP₀ : t ≤ |R| := (le_abs_self t).trans
    ((show |t| ≤ R by dsimp [R]; linarith [abs_nonneg v]).trans (le_abs_self R))
  have hP₁ : v ≤ |R| := (le_abs_self v).trans
    ((show |v| ≤ R by dsimp [R]; linarith [abs_nonneg t]).trans (le_abs_self R))
  have hS : S ⊆ P := fun _ h => by
    exact (h.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hP₀ hl₀) _)).trans_lt
      (by linarith only [hR,hb])
  have hT : T ⊆ P := fun _ h => by
    exact (h.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left hP₁ hl₀) _)).trans_lt
      (by linarith only [hR,hb])
  have hST : Disjoint S T := Set.disjoint_left.mpr fun _ hs ht =>
    (not_lt_of_ge (hs.2.trans (add_le_add_left (mul_le_mul_of_nonneg_left htu hl₀) _))) ht.1
  have hprod (c : Cell) : A n c * B n c = 0 := by
    change (l*mixedMovingOracle y b S (fun _ => y+l*z) c) *
      (l*mixedMovingOracle y b T (fun _ => y+l*z) c) = _
    rw [mul_mul_mul_comm, mixed_retained_disjoint_product (P := P) Subset.rfl hS hT hST, mul_zero]
  have hint : (∫ c, A n c * B n c ∂cellLaw μ) = 0 := by simp [hprod]
  dsimp only [Pi.mul_apply, Pi.neg_apply, A, B] at *
  rw [hint]
  have hn₀ : (n:ℝ) ≠ 0 := (zero_lt_one.trans hn).ne'
  field_simp
  ring

#print axioms mixed_retained_subinterval_restrict
#print axioms mixed_retained_disjoint_product
#print axioms tendsto_mixed_retained_oracle_cross_covariance

end GW.LEANFULLA
