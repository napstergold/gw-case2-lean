import GW.LEANFULLB.RemainingVariance
import GW.LEANFULLB.MixedBand

/-! The two prefix bounds hold at a common window with probability
tending to one. The complementary variance is spent only at the
first successful tilted trial. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GW.LEANFULLB

open LEANMIX
open GW.KMONL_5B (Configuration intensityPoisson)
open private measurable_retainedCellEndpoint from GW.LEANFULLB.MixedTrial
open private mixed_density_caps from GW.LEANFULLB.MixedBand

noncomputable section

def mixedRemainingFailure (ρ : Measure Cell) (a h D R : ℝ) : Set (Configuration Cell) :=
  {w | ∃ t ∈ Icc (a-2*h) (a+2*h),
    R < |weightedPrefix ρ (retainedCellEndpoint a h) (remainingCellWeight a h D) (a-2*h) t w|}

def mixedSelectedFailure (ρ : Measure Cell) {ι : Type*}
    (a : ι → ℝ) (h b D A R : ℝ) : Set (Configuration Cell) :=
  ⋂ j, mixedWindowFailure ρ (a j) h b D A ∪ mixedRemainingFailure ρ (a j) h D R

theorem measurableSet_mixedSelectedFailure (ρ : Measure Cell) [IsFiniteMeasure ρ]
    {ι : Type*} [Fintype ι] (a : ι → ℝ) {h b D d A R : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hhb : 2*h ≤ b) (hD : 0 < D) (hd : 0 < d)
    (hl : ∀ j, d ≤ a j-2*h) (hu : ∀ j, a j+2*h ≤ 1-d)
    (hsep : Pairwise fun i j => D+4*h < |a i-a j|) :
    MeasurableSet (mixedSelectedFailure ρ a h b D A R) := by
  have hf := (mixed_window_failures_independent ρ a hh hb hhb hsep A).1
  refine MeasurableSet.iInter fun j => (hf j).union ?_
  exact measurableSet_weightedPrefix_failure ρ (measurable_retainedCellEndpoint _ _)
    (measurable_remainingCellWeight _ _ _) ((one_div_pos.mpr hd).le.trans (le_max_left _ _))
    (abs_remainingCellWeight_le hD hd (hl j) (hu j)) (by linarith) R

/-- If a tilted trial succeeds, the least such index can be used to
bound the probability that no index passes both prefix cutoffs. -/
theorem mixed_selected_failure_le (ρ : Measure Cell) [IsFiniteMeasure ρ]
    {ι : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    (a : ι → ℝ) {h b D d A : ℝ}
    (hh : 0 ≤ h) (hb : 0 < b) (hhb : 2*h ≤ b) (hD : 0 < D) (hd : 0 < d)
    (hl : ∀ j, d ≤ a j-2*h) (hu : ∀ j, a j+2*h ≤ 1-d)
    (hsep : Pairwise fun i j => D+4*h < |a i-a j|)
    {r : ℝ≥0} (hr : r ≠ 0) (V : ℝ)
    (hV : ∀ j, (∫ x in retainedCellEndpoint (a j) h ⁻¹' Icc (a j-2*h) (a j+2*h),
      remainingCellWeight (a j) h D x ^ 2 ∂ρ) ≤ V) :
    intensityPoisson ρ (mixedSelectedFailure ρ a h b D A r) ≤
      intensityPoisson ρ (⋂ j, mixedWindowFailure ρ (a j) h b D A) +
        ENNReal.ofReal V / (r : ℝ≥0∞)^2 := by
  let failed := fun j => mixedWindowFailure ρ (a j) h b D A
  let other := fun j => mixedRemainingFailure ρ (a j) h D r
  let B := {w | ∃ j, w ∉ failed j ∧ (∀ i < j, w ∈ failed i) ∧ w ∈ other j}
  have hB : intensityPoisson ρ B ≤ ENNReal.ofReal V / (r : ℝ≥0∞)^2 :=
    mixed_first_success_remaining_prefix ρ a hh hb hhb hD hd hl hu hsep hr V hV
  have hsub : mixedSelectedFailure ρ a h b D A r ⊆ (⋂ j, failed j) ∪ B := by
    intro w hw
    by_cases hall : w ∈ ⋂ j, failed j
    · exact Or.inl hall
    · have hnon : {j | w ∉ failed j}.Nonempty := by
        simpa only [mem_iInter, not_forall] using hall
      obtain ⟨j, hj, hmin⟩ := WellFounded.has_min wellFounded_lt _ hnon
      have hearlier : ∀ i < j, w ∈ failed i := by
        intro i hi
        exact not_not.mp (fun hbad => hmin i hbad hi)
      exact Or.inr ⟨j, hj, hearlier, (mem_iInter.mp hw j).resolve_left hj⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_left hB _))

/-- On the S8 scales, the common variance divided by the squared
remaining-prefix budget tends to zero. -/
theorem tendsto_remaining_prefix_budget {ε κ d C : ℝ}
    (hε : 0 < ε) (hκ : 0 < κ) (hd : 0 < d) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ =>
      let h := ε * cubeRate n
      let L := Real.log n
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      ENNReal.ofReal (n * (8*h*(C/d) + 8*C*h*Real.log (1/D))) /
        ENNReal.ofReal (κ*n*h^2*L)^2) atTop (𝓝 0) := by
  let K := (8*(C/d) + (8/12)*C)/(κ^2*ε^3)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hlim := (tendsto_inv_atTop_zero.comp hL).const_mul K
  have hlim' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simp only [mul_zero, ENNReal.ofReal_zero, Function.comp_apply] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [hNat.eventually_gt_atTop 1, hL.eventually_ge_atTop 1] with n hn hlarge
  let h := ε * cubeRate n
  let L := Real.log n
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hLp : 0 < L := Real.log_pos hn
  have hcut : 0 < κ*n*h^2*L := by positivity
  have hlog : Real.log (1/D) = L/12 := by
    dsimp only [D, L]
    rw [one_div, Real.log_inv, Real.log_rpow hn₀]
    ring
  change ENNReal.ofReal (n * (8*h*(C/d) + 8*C*h*Real.log (1/D))) /
    ENNReal.ofReal (κ*n*h^2*L)^2 ≤ ENNReal.ofReal (K*L⁻¹)
  rw [← ENNReal.ofReal_pow hcut.le, ← ENNReal.ofReal_div_of_pos (pow_pos hcut 2), hlog]
  apply ENNReal.ofReal_le_ofReal
  have hV : (n : ℝ) * (8*h*(C/d) + 8*C*h*(L/12)) ≤
      (8*(C/d) + (8/12)*C) * ((n : ℝ)*h*L) := by
    have hlarge' : 1 ≤ L := hlarge
    have h := mul_le_mul_of_nonneg_left hlarge' (show 0 ≤ (n : ℝ)*h*(8*(C/d)) by positivity)
    nlinarith only [h]
  refine (div_le_div_of_nonneg_right hV (sq_nonneg _)).trans_eq ?_
  have heq : (n : ℝ)*h^3 = ε^3 := window_cube_normalization (Nat.cast_pos.mp hn₀)
  change (8*(C/d) + (8/12)*C) * ((n : ℝ)*h*L) / (κ*n*h^2*L)^2 = K * L⁻¹
  dsimp only [K]
  have hnorm : (κ*n*h^2*L)^2 = (κ^2*ε^3*L)*((n : ℝ)*h*L) := by
    rw [← heq]
    ring
  rw [hnorm, mul_div_mul_right _ _ (by positivity : ((n : ℝ)*h*L) ≠ 0)]
  rw [← div_div, div_eq_mul_inv _ L]

/-- The retained scales and the two tail denominators are uniformly
positive on a grid whose centers lie in a fixed interior interval. -/
theorem eventually_interior_window_cutoffs {l u ε : ℝ}
    (hl : 0 < l) (hlu : l < u) (hu : u < 1) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      let h := ε * cubeRate n
      let b := h * Real.log n ^ (1/4 : ℝ)
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      let a := fun j : Fin (windowCount l u n) => windowCenter l n j
      0 < h ∧ 4*h < b ∧ b ≤ D ∧ D ≤ 1 ∧
        (∀ j, d ≤ a j-2*h) ∧ (∀ j, a j+2*h ≤ 1-d) ∧
        Pairwise fun i j => D+4*h < |a i-a j| := by
  let d := min (l/2) ((1-u)/2)
  have hd : 0 < d := lt_min (half_pos hl) (half_pos (sub_pos.mpr hu))
  refine ⟨d, hd, ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp hNat
  have hh₀ : Tendsto (fun n : ℕ => ε * cubeRate n) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/3 : ℝ))).comp hNat).const_mul ε
    simpa only [cubeRate, Function.comp_apply, mul_zero] using H
  have hbLarge := ((tendsto_rpow_atTop (by norm_num : 0 < (1/4 : ℝ))).comp hL).eventually_gt_atTop 4
  have hgap := (tendsto_window_gap_log hε).eventually_const_lt (by norm_num : (0 : ℝ) < 1/4)
  filter_upwards [eventually_window_geometry (ε := ε) hlu, hNat.eventually_gt_atTop 1,
    hh₀.eventually_lt_const (half_pos hd), hbLarge, hgap] with n hg hn hhsmall hbLarge hgap
  dsimp only [Function.comp_apply] at hn hbLarge
  let h := ε * cubeRate n
  let b := h * Real.log n ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hh : 0 < h := mul_pos hε (Real.rpow_pos_of_pos hn₀ _)
  have hL₀ : 0 < Real.log n := Real.log_pos hn
  have hb : 0 < b := mul_pos hh (Real.rpow_pos_of_pos hL₀ _)
  have hD : 0 < D := Real.rpow_pos_of_pos hn₀ _
  have h4 : 4*h < b := by simpa only [b, mul_comm 4 h] using mul_lt_mul_of_pos_left hbLarge hh
  have hlog : 0 < Real.log (D/b) := (div_pos_iff_of_pos_right hL₀).mp hgap
  have hbD : b ≤ D := (by
    have hr := (Real.log_pos_iff (div_nonneg hD.le hb.le)).mp hlog
    simpa using ((lt_div_iff₀ hb).mp hr).le)
  change h < d/2 at hhsmall
  refine ⟨hh, h4, hbD, Real.rpow_le_one_of_one_le_of_nonpos hn.le (by norm_num),
    ?_, ?_, hg.2.2⟩
  · intro j
    have hj := (hg.2.1 j).1
    change d ≤ windowCenter l n j - 2*h
    change l ≤ windowCenter l n j at hj
    linarith [min_le_left (l/2) ((1-u)/2), hhsmall]
  · intro j
    have hj := (hg.2.1 j).2
    change windowCenter l n j + 2*h ≤ 1-d
    change windowCenter l n j ≤ u at hj
    linarith [min_le_right (l/2) ((1-u)/2), hhsmall]

set_option maxHeartbeats 1000000 in
/-- The Poissonized mixed experiment has a window satisfying the tilted
and remaining prefix cutoffs with probability tending to one. -/
theorem mixed_selected_window_occurrence {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {l u κ : ℝ} (hl : 0 < l) (hlu : l < u)
    (hu : u < 1) (hκ : 0 < κ) :
    ∃ ε > 0, Tendsto (fun n : ℕ =>
      let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
      let ρ := (n : ℝ≥0∞) • P
      let h := ε * cubeRate n
      let L := Real.log n
      let b := h * L ^ (1/4 : ℝ)
      let D := (n : ℝ) ^ (-(1/12) : ℝ)
      let a := fun j : Fin (windowCount l u n) => windowCenter l n j
      intensityPoisson ρ (mixedSelectedFailure ρ a h b D (κ*n*h^2*L) (κ*n*h^2*L))) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hocc⟩ := mixed_window_occurrence hμ hlu hκ
  obtain ⟨d, hd, hgeom⟩ := eventually_interior_window_cutoffs hl hlu hu hε
  obtain ⟨C, hC, hC₀, hC₁, hCJ⟩ := mixed_density_caps hμ
  refine ⟨ε, hε, ?_⟩
  let P := (cellBase μ).withDensity (fun c => ENNReal.ofReal (cellMass id c))
  let ρ (n : ℕ) := (n : ℝ≥0∞) • P
  letI : IsProbabilityMeasure P := ⟨(reduced_mass_univ μ validCDF_id).trans hμ.1⟩
  letI (n : ℕ) : IsFiniteMeasure (ρ n) := P.smul_finite (by simp [ρ])
  have hsum := hocc.add (tendsto_remaining_prefix_budget hε hκ hd hC)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le _) ?_
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hgeom, hNat.eventually_gt_atTop 1] with n hg hn
  rcases hg with ⟨hh, h4, hbD, hD₁, hlo, hhi, hsep⟩
  let h := ε * cubeRate n
  let L := Real.log n
  let b := h * L ^ (1/4 : ℝ)
  let D := (n : ℝ) ^ (-(1/12) : ℝ)
  let a := fun j : Fin (windowCount l u n) => windowCenter l n j
  let A := κ*n*h^2*L
  let V := (n : ℝ)*(8*h*(C/d) + 8*C*h*Real.log (1/D))
  change 0 < h at hh
  change 4*h < b at h4
  have hhb : 2*h ≤ b := by linarith
  have hb : 0 < b := by linarith
  have hD : 0 < D := hb.trans_le hbD
  have hL : 0 < L := Real.log_pos hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hA : 0 < A := by dsimp only [A]; positivity
  let r := A.toNNReal
  have hrc : (r : ℝ) = A := Real.coe_toNNReal _ hA.le
  have hr : r ≠ 0 := by
    intro he
    simp [he] at hrc
    linarith
  have hp := mixed_selected_failure_le (ρ n) a hh.le hb hhb hD hd hlo hhi hsep (A := A) hr V
    (fun j => mixed_remaining_variance hμ hh.le hD hD₁ hd (hlo j) (hhi j) hC hC₀ hC₁ hCJ n)
  have hrc' : (r : ℝ≥0∞) = ENNReal.ofReal A := by
    rw [← hrc, ENNReal.ofReal_coe_nnreal]
  rw [hrc, hrc'] at hp
  exact hp

#print axioms measurableSet_mixedSelectedFailure
#print axioms mixed_selected_failure_le
#print axioms tendsto_remaining_prefix_budget
#print axioms eventually_interior_window_cutoffs
#print axioms mixed_selected_window_occurrence

end
end GW.LEANFULLB
