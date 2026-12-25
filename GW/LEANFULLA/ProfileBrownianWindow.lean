import GW.LEANFULLA.ProfileWholeStatistics
import GW.LEANFULLA.MixedLimit

/-! Brownian coercivity and the spatial limit of the three statistics. -/

open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GW.LEANFULLA

local instance profileBrownianWindowMeasurableSpace (R : ℕ) : MeasurableSpace C(LEANG4.Window (R : ℝ), ℝ) := borel _
local instance profileBrownianWindowBorelSpace (R : ℕ) : BorelSpace C(LEANG4.Window (R : ℝ), ℝ) := ⟨rfl⟩

open LEANG5 LEANH3

def profileBrownianScore (c : ℝ) : LEANI1.BrownianPair → ℝ → ℝ :=
  oracleScore (B := continuousDyadic) (Real.sqrt c) 0

def profileBrownianWindow (R : ℕ) (c : ℝ) :
    LEANI1.BrownianPair → C(LEANG4.Window (R : ℝ), ℝ) :=
  (LEANI1.measurable_brownian_window R (Real.sqrt c) 0).choose

theorem measurable_profileBrownianWindow (R : ℕ) (c : ℝ) :
    Measurable (profileBrownianWindow R c) :=
  (LEANI1.measurable_brownian_window R (Real.sqrt c) 0).choose_spec.1

theorem profileBrownianWindow_apply (R : ℕ) (c : ℝ) (ω : LEANI1.BrownianPair)
    (p : LEANG4.Window (R : ℝ)) :
    profileBrownianWindow R c ω p = profileBrownianScore c ω p -
      profileBrownianScore c ω (-(R : ℝ)) :=
  (LEANI1.measurable_brownian_window R (Real.sqrt c) 0).choose_spec.2 ω p

def profileBrownianCompactStatistics (R : ℕ) (K c : ℝ) :
    LEANI1.BrownianPair → ℝ × ℝ × ℝ :=
  profileCompactStatistics (R := (R : ℝ)) K c ∘ profileBrownianWindow R c

theorem measurable_profileBrownianCompactStatistics (R : ℕ) {K : ℝ} (hK : 0 ≤ K) (c : ℝ) :
    Measurable (profileBrownianCompactStatistics R K c) :=
  (profile_compact_statistics_continuous (Nat.cast_nonneg R) hK c).measurable.comp
    (measurable_profileBrownianWindow R c)

/-- Countably many endpoint tilts suffice for coercivity at every real level. -/
theorem ae_profile_brownian_coercive {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair),
      Continuous (profileBrownianScore c ω) ∧
      ∀ z : ℝ, Tendsto (fun x => profileBrownianScore c ω x-z*(c*x)) (cocompact ℝ) atTop := by
  let σ := Real.sqrt c
  let J := 3*c/2
  have hσ : 0 < σ := Real.sqrt_pos.2 hc
  have hσ₂ : σ^2 = c := Real.sq_sqrt hc.le
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hvar : σ^2 = 2*J/3 := by rw [hσ₂]; dsimp only [J]; ring
  have hpaths (k : ℤ) := oracle_paths measurable_continuousDyadic
    continuousDyadic_finiteIndependentIncrements (fun _ _ => continuousDyadic_increment_law)
    ae_continuous_continuousDyadic hJ hσ hvar (k : ℝ)
  have hall : ∀ᵐ ω ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair),
      ∀ k : ℤ, Continuous (oracleScore (B := continuousDyadic) σ k ω) ∧
        Tendsto (oracleScore (B := continuousDyadic) σ k ω) (cocompact ℝ) atTop :=
    ae_all_iff.mpr fun k => (hpaths k).mono fun _ h => ⟨h.1,h.2.1⟩
  filter_upwards [hall] with ω hω
  have htilt (k : ℤ) :
      Tendsto (fun x => profileBrownianScore c ω x-(k : ℝ)*(c*x)) (cocompact ℝ) atTop := by
    have ht := tendsto_atTop_add_const_right _ (- (c/2*(k : ℝ)^2)) (hω k).2
    convert ht using 1
    funext x
    change σ * _ + σ^2 / 2 * (x-0)^2 - (k : ℝ)*(c*x) =
      σ * _ + σ^2 / 2 * (x-k)^2 + -(c/2*(k : ℝ)^2)
    rw [hσ₂]
    ring
  refine ⟨by simpa only [Int.cast_zero,σ,profileBrownianScore] using (hω 0).1,
    fun z => tendsto_atTop.2 (fun b => ?_)⟩
  obtain ⟨k,hk⟩ := exists_nat_ge |z|
  have hneg : -((k : ℤ) : ℝ) ≤ z := by
    push_cast
    linarith only [hk, (abs_le.mp (le_refl |z|)).1]
  have hpos : z ≤ ((k : ℤ) : ℝ) := by
    exact (le_abs_self z).trans (by simpa using hk)
  have hbot := (tendsto_atTop.1 (htilt (-(k : ℤ))) b)
  have htop := (tendsto_atTop.1 (htilt (k : ℤ)) b)
  filter_upwards [hbot,htop] with x hl hu
  rw [Int.cast_neg] at hl
  by_cases hx : 0 ≤ x
  · have hn := mul_nonneg (sub_nonneg.mpr hpos) (mul_nonneg hc.le hx)
    nlinarith only [hu,hn]
  · have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hneg)
      (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_ge hx))
    nlinarith only [hl,hn]

/-- Spatial truncation eventually agrees with all three whole-window statistics
on almost every coupled Brownian path. -/
theorem ae_eventual_profile_brownian_spatial {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∀ᵐ ω ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair), ∀ᶠ R : ℕ in atTop,
      profileBrownianCompactStatistics R K c ω =
        profileWholeStatistics (profileBrownianScore c ω) K c := by
  filter_upwards [ae_profile_brownian_coercive hc] with ω hω
  exact (eventual_profile_compact_statistics_eq_whole hω.1 hc.le hK
    (hω.2 (-K)) (hω.2 K)).mono fun R h =>
      h (profileBrownianWindow R c ω) (profileBrownianWindow_apply R c ω)

theorem aemeasurable_profile_brownian_band {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    AEMeasurable (fun ω => profileWholeStatistics (profileBrownianScore c ω) K c)
      (LEANI1.brownianProbability : Measure LEANI1.BrownianPair) := by
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun R => profileBrownianCompactStatistics R K c)
    (fun R => (measurable_profileBrownianCompactStatistics R hK c).aemeasurable)
  filter_upwards [ae_eventual_profile_brownian_spatial hc hK] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)

#print axioms ae_profile_brownian_coercive
#print axioms ae_eventual_profile_brownian_spatial
#print axioms aemeasurable_profile_brownian_band

end GW.LEANFULLA
