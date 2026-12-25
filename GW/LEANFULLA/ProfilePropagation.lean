import GW.LEANFULLA.ProfileAnnularBand
import GW.LEANFULLA.ProfileAnchor
import GW.LEANFULLA.PropagationRate

/-! Apply the annular comparison on the actual radial integral, then
integrate over the last band down to the retained radius. -/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace GW.LEANFULLA

open LEANTILT (annularAverage foldedError foldedRow radialTilt sharp_radial_transport foldedRow_replacement)
open private intervalIntegrable_quotient continuousOn_clampedTilt continuousOn_annularAverage
  from GW.LEANTILT.Population

private theorem annularAverage_le_half {φ e : ℝ → ℝ} {D u U : ℝ}
    (hφ : LEANANN.RadialBump φ) (hu : 0 < u) (hD : 2*u ≤ D)
    (hU : ∀ d ∈ Icc u (2*u), |e d| ≤ U) :
    |annularAverage φ e D u| ≤ U/2 := by
  have hu2 : u ≤ 2*u := by linarith
  have hD' : 0 ≤ D := by linarith
  have hcut : (∫ d in (0 : ℝ)..D, e d * φ (d/u)) =
      ∫ d in u..2*u, e d * φ (d/u) := by
    rw [intervalIntegral.integral_of_le hD', intervalIntegral.integral_of_le hu2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc (Icc_subset_Icc hu.le hD)
    intro d hd
    have harg : d/u ≤ 1 ∨ 2 ≤ d/u := by
      by_contra! h
      exact hd.2 ⟨by simpa only [one_mul] using ((lt_div_iff₀ hu).1 h.1).le,
        ((div_lt_iff₀ hu).1 h.2).le⟩
    rw [hφ.zero_off_band _ harg, mul_zero]
  have hmass : (∫ d in u..2*u, φ (d/u)) = u/2 := by
    rw [intervalIntegral.integral_comp_div φ hu.ne', div_self hu.ne',
      mul_div_cancel_right₀ _ hu.ne', hφ.mass, smul_eq_mul]
    ring
  have hc : Continuous (fun d => U*φ (d/u)) :=
    continuous_const.mul (hφ.continuous.comp (continuous_id.div_const u))
  have hnorm : |∫ d in u..2*u, e d*φ (d/u)| ≤ ∫ d in u..2*u, U*φ (d/u) := by
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hu2, intervalIntegral.integral_of_le hu2]
    have hi : IntegrableOn (fun d => U*φ (d/u)) (Icc u (2*u)) :=
      hc.continuousOn.integrableOn_Icc
    apply norm_integral_le_of_norm_le (hi.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg _)]
    exact mul_le_mul_of_nonneg_right (hU v ⟨hv.1.le,hv.2⟩) (hφ.nonneg _)
  rw [annularAverage, hcut, abs_div, abs_of_pos hu]
  apply (div_le_iff₀ hu).2
  refine hnorm.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, hmass]
  ring

private theorem pinned_sharp_tilt_at_log_radius {φ e q : ℝ → ℝ}
    {a t D M N U K J₀ B d : ℝ}
    (ha : 0 < a) (hat : a ≤ t)
    (hSD : 2 * Real.exp (-a) ≤ D)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (heloc : ∀ d ∈ Icc (Real.exp (-t)) (2 * Real.exp (-a)), |e d| ≤ U)
    (hrow : ∀ d ∈ Icc (Real.exp (-t)) (Real.exp (-a)),
      |q d - J₀ * e d| ≤ K * U * d)
    (hanchor : |radialTilt q D (Real.exp (-a))| ≤ B)
    (hscore : ∀ u ∈ Icc (Real.exp (-t)) (Real.exp (-a)), ¬(u ≤ d ∧ d ≤ 2*u) →
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - radialTilt q D u| ≤ B) :
    |radialTilt q D (Real.exp (-t))| ≤
      (B + (K * U * Real.exp (-a) + |J₀| * (3 * U * Real.log 2))) * (2 * t / a - 1) := by
  let S := Real.exp (-a)
  let T := Real.exp (-t)
  let R := K * U * S + |J₀| * (2 * U * Real.log 2)
  let A := fun u => radialTilt q D (max T (min u D))
  have hS : 0 < S := Real.exp_pos _
  have hT : 0 < T := Real.exp_pos _
  have htS : T ≤ S := Real.exp_le_exp.mpr (neg_le_neg hat)
  have hSD' : S ≤ D := (show S ≤ 2 * S by linarith only [hS]).trans hSD
  have hR : 0 ≤ R := add_nonneg (mul_nonneg (mul_nonneg hK hU) hS.le)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hU)
      (Real.log_nonneg (by norm_num))))
  have hA : ContinuousOn A (Ioi 0) := continuousOn_clampedTilt hT (htS.trans hSD') hq hN
  have hE := continuousOn_annularAverage (hS.le.trans hSD') hφ he hM
  have hAeq (u : ℝ) (hu : u ∈ Icc T D) : A u = radialTilt q D u := by
    change radialTilt q D (max T (min u D)) = radialTilt q D u
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have hAS := hAeq S ⟨htS, hSD'⟩
  have hAT := hAeq T ⟨le_rfl, htS.trans hSD'⟩
  have hlog : 0 ≤ Real.log 2 := by positivity
  have hbudget : |A S| + R + (|J₀| * U)*Real.log 2 ≤ B+R+(|J₀| * U)*Real.log 2 := by
    rw [hAS]
    exact add_le_add_right (add_le_add_right hanchor _) _
  have hSD₀ : 2*S ≤ D := hSD
  have hbound (u : ℝ) (hu : u ∈ Icc T S) : |2 * J₀ * annularAverage φ e D u| ≤ |J₀| * U := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb := annularAverage_le_half (D := D) hφ (hT.trans_le hu.1) (by linarith [hu.2])
      (fun v hv => heloc v ⟨hu.1.trans hv.1, by linarith [hv.2,hu.2]⟩)
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  have hScoreA (u : ℝ) (hu : u ∈ Icc T S) (hn : ¬(u ≤ d ∧ d ≤ 2*u)) :
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - A u| ≤ B := by
    rw [hAeq u ⟨hu.1, hu.2.trans hSD'⟩]
    exact hscore u hu hn
  have hTransportA (u : ℝ) (hu : u ∈ Icc T S) :
      |A u - A S - 2 * J₀ * (∫ v in u..S, annularAverage φ e D v / v)| ≤ R := by
    rw [hAeq u ⟨hu.1, hu.2.trans hSD'⟩, hAS]
    have h := sharp_radial_transport (J₀ := J₀) (Δ := U)
      (hT.trans_le hu.1) hu.2 hSD hφ he hq hM hN hU hK
      (fun d hd => heloc d ⟨hu.1.trans hd.1, hd.2⟩)
      (fun d hd => hrow d ⟨hu.1.trans hd.1, hd.2⟩)
    exact h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_self S (hT.trans_le hu.1).le) (mul_nonneg hK hU)) _)
  have hc : B ≤ B+R+(|J₀| * U)*Real.log 2 :=
    (le_add_of_nonneg_right hR).trans (le_add_of_nonneg_right (by positivity))
  have h := pinned_annular_propagation_in_radius (d := d) (J := J₀)
    ha hat hB (mul_nonneg (abs_nonneg _) hU) hA hE hbudget hc hbound hScoreA hTransportA
      t ⟨hat, le_rfl⟩
  change |A T| ≤ _ at h
  rw [hAT] at h
  refine h.trans_eq ?_
  congr 1
  dsimp only [R,S]
  ring


/-- The signed population bound with the radii that can cross the pin omitted from the score test. -/
theorem pinned_signed_population_tilt {φ e q : ℝ → ℝ}
    {θ L b D M N Δ U K J₀ Kq B d₀ : ℝ}
    (hθ : 0 < θ) (hL : 1 ≤ L) (hΔ : 0 < Δ) (hK : 0 ≤ K) (hKq : 0 ≤ Kq)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hb : Δ / L ≤ b) (hbt : b ≤ Δ * L ^ 6)
    (htS : Δ * L ^ 6 ≤ Real.exp (-(θ * L)))
    (hSD : 2 * Real.exp (-(θ * L)) ≤ D)
    (hclock : -Real.log (Δ * L ^ 6) ≤ L)
    (hφ : LEANANN.RadialBump φ) (he : Measurable e) (hq : Measurable q)
    (hM : ∀ d ∈ Icc (0 : ℝ) D, |e d| ≤ M)
    (hN : ∀ d ∈ Icc (0 : ℝ) D, |q d| ≤ N)
    (heloc : ∀ d ∈ Icc (Δ * L ^ 6) (2 * Real.exp (-(θ * L))), |e d| ≤ U)
    (hrow : ∀ d ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))),
      |q d - J₀ * e d| ≤ K * U * d)
    (hshort : ∀ d ∈ Icc b (Δ * L ^ 6), |q d| ≤ Kq * Δ)
    (hanchor : |radialTilt q D (Real.exp (-(θ * L)))| ≤ B)
    (hscore : ∀ u ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))), ¬(u ≤ d₀ ∧ d₀ ≤ 2*u) →
      |2 * J₀ * Real.log (1 / u) * annularAverage φ e D u - radialTilt q D u| ≤ B) :
    |radialTilt q D b| ≤ 2 * (B + K * U * Real.exp (-(θ * L)) +
      |J₀| * (3 * U * Real.log 2)) / θ + 7 * (Kq * Δ) * Real.log L := by
  let a := θ * L
  let S := Real.exp (-a)
  let T := Δ * L ^ 6
  let t := -Real.log T
  let R := K * U * S + |J₀| * (3 * U * Real.log 2)
  have hLpos := zero_lt_one.trans_le hL
  have ha : 0 < a := mul_pos hθ hLpos
  have hS : 0 < S := Real.exp_pos _
  have hT : 0 < T := mul_pos hΔ (pow_pos hLpos _)
  have hbpos : 0 < b := (div_pos hΔ hLpos).trans_le hb
  have hD : S ≤ D := (show S ≤ 2 * S by linarith only [hS]).trans hSD
  have htexp : Real.exp (-t) = T := by simp [t, Real.exp_log hT]
  have hat : a ≤ t := by
    have h : Real.exp (-t) ≤ Real.exp (-a) := by rwa [htexp]
    exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h)
  have hR : 0 ≤ R := add_nonneg (mul_nonneg (mul_nonneg hK hU) hS.le)
    (mul_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hU)
      (Real.log_nonneg (by norm_num))))
  have hprop := pinned_sharp_tilt_at_log_radius ha hat hSD hφ he hq hM hN hB hU hK
    (fun d hd => heloc d ⟨by simpa only [htexp] using hd.1, hd.2⟩)
    (fun d hd => hrow d ⟨by simpa only [htexp] using hd.1, hd.2⟩) hanchor
    (fun u hu hn => hscore u ⟨by simpa only [htexp] using hu.1, hu.2⟩ hn)
  rw [htexp] at hprop
  have hterminal : |radialTilt q D T| ≤ 2 * (B + R) / θ :=
    hprop.trans (LEANANN.uniform_clock_bound (add_nonneg hB hR) hθ hLpos hclock)
  have hsplit : radialTilt q D b =
      (∫ d in b..T, q d / d) + radialTilt q D T := by
    unfold radialTilt
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_quotient hq hN hbpos hbt (htS.trans hD))
      (intervalIntegrable_quotient hq hN hT (htS.trans hD) le_rfl)).symm
  rw [hsplit]
  have hshort' := LEANANN.retained_radius_extension hΔ hL hb hbt
    (mul_nonneg hKq hΔ.le) hshort
  calc
    _ ≤ |∫ d in b..T, q d / d| + |radialTilt q D T| := abs_add_le _ _
    _ ≤ 7 * (Kq * Δ) * Real.log L + 2 * (B + R) / θ := add_le_add hshort' hterminal
    _ = _ := by rw [add_comm]; dsimp only [R, S, a]; rw [add_assoc]


/-- Specialize the skipped-radii comparison to the folded likelihood row. -/
theorem pinned_fitted_population_tilt {F φ : ℝ → ℝ} {J : ℝ → ℝ → ℝ}
    {y θ L b D Δ M K Kq B d₀ : ℝ}
    (hF : Measurable F) (hJ : Measurable (J y))
    (hθ : 0 < θ) (hL : 1 ≤ L) (hΔ : 0 < Δ) (hK : 0 ≤ K) (hKq : 0 ≤ Kq)
    (hB : 0 ≤ B) (hb : Δ / L ≤ b) (hbt : b ≤ Δ * L ^ 6)
    (htS : Δ * L ^ 6 ≤ Real.exp (-(θ * L)))
    (hSD : 2 * Real.exp (-(θ * L)) ≤ D)
    (hclock : -Real.log (Δ * L ^ 6) ≤ L)
    (hφ : LEANANN.RadialBump φ)
    (hM : ∀ v, |v - y| ≤ D → |F v - v| ≤ M)
    (hJbound : ∀ v, |v - y| ≤ D → |J y v| ≤ Kq)
    (hlocal : ∀ v, |v - y| ≤ 2 * Real.exp (-(θ * L)) → |F v - v| ≤ Δ)
    (hrow : ∀ v, |v - y| ≤ D → |J y v - J y y| ≤ K * |v - y|)
    (hanchor : |radialTilt (foldedRow J F y) D (Real.exp (-(θ * L)))| ≤ B)
    (hscore : ∀ u ∈ Icc (Δ * L ^ 6) (Real.exp (-(θ * L))), ¬(u ≤ d₀ ∧ d₀ ≤ 2*u) →
      |2 * J y y * Real.log (1 / u) * annularAverage φ (foldedError F y) D u -
        radialTilt (foldedRow J F y) D u| ≤ B) :
    |radialTilt (foldedRow J F y) D b| ≤
      2 * (B + K * (2 * Δ) * Real.exp (-(θ * L)) +
        |J y y| * (3 * (2 * Δ) * Real.log 2)) / θ + 7 * ((2 * Kq) * Δ) * Real.log L := by
  have hm₁ : Measurable (fun d => y + d) := measurable_const.add measurable_id
  have hm₂ : Measurable (fun d => y - d) := measurable_const.sub measurable_id
  have he₁ := (hF.comp hm₁).sub hm₁
  have he₂ := (hF.comp hm₂).sub hm₂
  have he : Measurable (foldedError F y) := he₁.add he₂
  have hq : Measurable (foldedRow J F y) :=
    ((hJ.comp hm₁).mul he₁).add ((hJ.comp hm₂).mul he₂)
  have hdist₁ (d : ℝ) (hd : 0 ≤ d) : |(y + d) - y| = d := by
    rw [show (y + d) - y = d by ring, abs_of_nonneg hd]
  have hdist₂ (d : ℝ) (hd : 0 ≤ d) : |(y - d) - y| = d := by
    rw [show (y - d) - y = -d by ring, abs_neg, abs_of_nonneg hd]
  have hD : 0 ≤ D := (by positivity : 0 ≤ 2 * Real.exp (-(θ * L))).trans hSD
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y (by simpa using hD))
  have hsum {d m : ℝ} (h₁ : |F (y + d) - (y + d)| ≤ m)
      (h₂ : |F (y - d) - (y - d)| ≤ m) : |foldedError F y d| ≤ 2 * m :=
    (abs_add_le _ _).trans (by linarith)
  have hsumJ {d m : ℝ} (hd : d ∈ Icc (0 : ℝ) D) (hm : 0 ≤ m)
      (h₁ : |F (y + d) - (y + d)| ≤ m)
      (h₂ : |F (y - d) - (y - d)| ≤ m) : |foldedRow J F y d| ≤ 2 * Kq * m := by
    unfold foldedRow
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h₁' := mul_le_mul (hJbound _ ((hdist₁ d hd.1).trans_le hd.2)) h₁ (abs_nonneg _) hKq
    have h₂' := mul_le_mul (hJbound _ ((hdist₂ d hd.1).trans_le hd.2)) h₂ (abs_nonneg _) hKq
    linarith only [h₁', h₂', show Kq * m + Kq * m = 2 * Kq * m by ring]
  have ht₀ : 0 ≤ Δ * L ^ 6 := mul_nonneg hΔ.le (pow_nonneg (zero_le_one.trans hL) _)
  have hS₀ := Real.exp_pos (-(θ * L))
  have hS2 : Real.exp (-(θ * L)) ≤ 2 * Real.exp (-(θ * L)) := by linarith
  apply pinned_signed_population_tilt hθ hL hΔ hK (show 0 ≤ 2 * Kq by positivity)
    hB (show 0 ≤ 2 * Δ by positivity) hb hbt htS hSD hclock hφ he hq
    (M := 2 * M) (N := 2 * Kq * M) _ _ _ _ _ hanchor hscore
  · intro d hd
    exact hsum (hM _ ((hdist₁ d hd.1).trans_le hd.2))
      (hM _ ((hdist₂ d hd.1).trans_le hd.2))
  · intro d hd
    exact hsumJ hd hM₀ (hM _ ((hdist₁ d hd.1).trans_le hd.2))
      (hM _ ((hdist₂ d hd.1).trans_le hd.2))
  · intro d hd
    exact hsum (hlocal _ ((hdist₁ d (ht₀.trans hd.1)).trans_le hd.2))
      (hlocal _ ((hdist₂ d (ht₀.trans hd.1)).trans_le hd.2))
  · intro d hd
    have h₁ := hdist₁ d (ht₀.trans hd.1)
    have h₂ := hdist₂ d (ht₀.trans hd.1)
    have hJ₁ := hrow _ (h₁.trans_le (hd.2.trans (hS2.trans hSD)))
    have hJ₂ := hrow _ (h₂.trans_le (hd.2.trans (hS2.trans hSD)))
    rw [h₁] at hJ₁
    rw [h₂] at hJ₂
    have h := foldedRow_replacement hK (ht₀.trans hd.1)
      (hlocal _ (h₁.trans_le (hd.2.trans hS2)))
      (hlocal _ (h₂.trans_le (hd.2.trans hS2))) hJ₁ hJ₂
    convert h using 1
    ring
  · intro d hd
    have hd₀ : 0 ≤ d := (div_nonneg hΔ.le (zero_le_one.trans hL)).trans (hb.trans hd.1)
    have hd₂ := hd.2.trans (htS.trans hS2)
    exact hsumJ ⟨hd₀, hd₂.trans hSD⟩ hΔ.le
      (hlocal _ ((hdist₁ d hd₀).trans_le hd₂)) (hlocal _ ((hdist₂ d hd₀).trans_le hd₂))


#print axioms pinned_signed_population_tilt
#print axioms pinned_fitted_population_tilt

open LEANMIX (cellBase reducedLikelihood)
open LEANQR (symmetricRow)
open LEANFBALL (weightedError)
open LEANJ4A (coarseRadius preliminaryRadius)
open LEANANCH (anchorScale fitScale)

open private supportedPair supportedPair_row_eq supportedRow_measurable symmetricRow_comm
  from GW.LEANFULLA.AnchorGeometry
open private supported_tilt_eq from GW.LEANFULLA.AnnularUniform
open private orderedPair_mem from GW.LEANFULLA.VisitDensity

open private pinned_truth_superlevel from GW.LEANFULLA.ProfileAnchor

private abbrev I := Icc (0 : ℝ) 1


set_option maxHeartbeats 900000 in
/-- Apply the pinned propagation bound on the common fitting ball. -/
theorem mixed_pinned_signed_propagation {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v)
    (b₀ : ℝ) :
    let μ := transformDesign η hH hI
    ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F, IsCDF F → F y₀ = y₀ →
      (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood row G ≤ reducedLikelihood row F) →
      weightedError μ F ≤ preliminaryRadius b₀ n →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ r ∈ Icc (Δ/L) (Δ*L^6),
          |radialTilt (foldedRow (symmetricRow J) F y) D r| ≤
            C*(Δ+weightedError μ F) + C*Δ*Real.log L := by
  let μ := transformDesign η hH hI
  let P := supportedPair J
  let S := symmetricRow P
  let θ : ℝ := 1/1200
  have hθ : 0 < θ := by norm_num [θ]
  obtain ⟨φ, hφ, C₁, hC₁, hannular⟩ :=
    pinned_annular_equation_uniform hm hH hI hd hD hκ hc hlo hhi hpositive
  obtain ⟨K, hK, R, hR, hanchor⟩ := mixed_pinned_anchor_of_fitting hm hH hI hd hD hκ hlo hhi hpositive b₀
  obtain ⟨_, M, A, _, hM, hA, _⟩ := mixed_row_regular_of_contDiffOn hd.2.2.1
  let C := C₁+4*K+Real.sqrt (4*K)/D+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCC : C₁ ≤ C := by
    dsimp only [C]
    linarith only [hK, show 0 ≤ Real.sqrt (4*K)/D by positivity]
  let Q := 2*(C+2*A+6*M*Real.log 2)/θ
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let B := Q+14*M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hre := hnat.eventually (hR.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hannular, hanchor, hre, mixed_eventual_propagation_scales hc hD]
    with n hann hanc hre hscale
  dsimp only at hscale
  intro y hy row hlegal hrect F hF hpin hmax hfit
  dsimp only
  intro Δ hΔ hlocal hcoarse r hr
  let L := Real.log n
  let b := c/L
  let s := anchorScale n
  let E := weightedError μ F
  let T (u : ℝ) := radialTilt (foldedRow (symmetricRow J) F y) D u
  let T' (u : ℝ) := radialTilt (foldedRow S F y) D u
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  obtain ⟨hn, hL, hs₀, hsb, hbD, hsc⟩ := hscale
  obtain ⟨hΔ₀, hsep, hclock⟩ := hsc Δ hΔ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hsD : s ≤ D := by linarith
  have h2sD : 2*s ≤ D := by linarith
  have h2sb : 2*s ≤ b := by linarith
  have hs₁ : s ≤ 1 := by linarith only [hsD, hD, hlo, hhi]
  have hy₀ : 0 < y-D := by linarith [(abs_le.mp hy).1]
  have hy₁ : y+D < 1 := by linarith [(abs_le.mp hy).2]
  have hy₀I : y₀ ∈ I := ⟨by linarith, by linarith⟩
  have hsup := pinned_truth_superlevel hy₀I hF hlegal hmax
  have hyI : y ∈ I := ⟨by linarith, by linarith⟩
  have hvI (v : ℝ) (hv : |v-y| ≤ D) : v ∈ I :=
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  have htie {u : ℝ} (hu : 0 ≤ u) (huD : u ≤ D) : T' u = T u := by
    dsimp only [T']
    rw [LEANUNIF.folded_tilt_eq_annular P F hu huD]
    exact supported_tilt_eq F hu huD hy₀ hy₁
  have hdiag : S y y = J (y,y) := by
    change symmetricRow P y y = J (y,y)
    rw [supportedPair_row_eq J hyI hyI]
    simp only [symmetricRow, min_self, max_self]
  have hmeas : Measurable (S y) :=
    (supportedRow_measurable hd.2.2.1.continuousOn).comp (measurable_const.prodMk measurable_id)
  have hM' (v : ℝ) (hv : |v-y| ≤ D) : |S y v| ≤ M := by
    change |symmetricRow P y v| ≤ _
    rw [supportedPair_row_eq J hyI (hvI v hv)]
    exact hM _ (orderedPair_mem hyI (hvI v hv))
  have hrow (v : ℝ) (hv : |v-y| ≤ D) : |S y v-S y y| ≤ (A : ℝ)*|v-y| := by
    change |symmetricRow P y v-symmetricRow P y y| ≤ _
    rw [supportedPair_row_eq J hyI (hvI v hv), supportedPair_row_eq J hyI hyI, symmetricRow_comm J y v]
    simpa only [Real.dist_eq] using (hA y hyI).dist_le_mul v (hvI v hv) y hyI
  have hRΔ : R n ≤ Δ :=
    ((div_le_iff₀ (show 0 < fitScale n from Real.rpow_pos_of_pos hn _)).mp hre).trans
      (by simpa only [one_mul] using hΔ.1)
  have hanchor' : |T' s| ≤ C*(Δ+E) := by
    rw [htie hs₀.le hsD]
    have hh := hanc y hy row hlegal hrect F hF hpin hmax hfit Δ hΔ₀.le
      (fun x _ hx => hlocal x (hx.trans h2sb))
    refine hh.trans ?_
    have h₁ := mul_nonneg (show 0 ≤ Real.sqrt (4*K)/D by positivity) hΔ₀.le
    have h₂ := mul_nonneg (show 0 ≤ 4*K by positivity) hE
    have h₃ := mul_nonneg hC₁ (add_nonneg hΔ₀.le hE)
    dsimp only [C]
    nlinarith only [h₁, h₂, h₃, hE, hRΔ]
  have hscore (u : ℝ) (hu : u ∈ Icc (Δ*L^6) s) (hnp : ¬(u ≤ |y₀-y| ∧ |y₀-y| ≤ 2*u)) :
      |2*S y y*Real.log (1/u)*LEANTILT.annularAverage φ (LEANTILT.foldedError F y) D u -
        T' u| ≤ C*(Δ+E) := by
    have hu₀ := (mul_pos hΔ₀ (pow_pos hL₀ _)).le.trans hu.1
    rw [hdiag, htie hu₀ (hu.2.trans hsD)]
    exact (hann y hy row hlegal hrect F hF hpin hmax hsup Δ hΔ hlocal hcoarse u hu hnp).trans
      (mul_le_mul_of_nonneg_right hCC (add_nonneg hΔ₀.le hE))
  have hfitD (t : ℝ) (ht : |t-y| ≤ D) : |F t-t| ≤ max Δ (coarseRadius n) := by
    by_cases hb : |t-y| ≤ b
    · exact (hlocal t hb).trans (le_max_left _ _)
    · exact (hcoarse t ⟨lt_of_not_ge hb, ht⟩).trans (le_max_right _ _)
  have hsexp : Real.exp (-(θ*L)) = s := by
    dsimp only [s]
    rw [anchorScale, Real.rpow_def_of_pos hn]
    congr 1
    dsimp [θ, L]
    ring
  have hlocal' (v : ℝ) (hv : |v-y| ≤ 2*s) : |F v-v| ≤ Δ :=
    hlocal v (hv.trans h2sb)
  have hprop :
      |T' r| ≤ 2*(C*(Δ+E)+(A : ℝ)*(2*Δ)*s+|S y y| *(3*(2*Δ)*Real.log 2))/θ +
        7*(2*(M : ℝ)*Δ)*Real.log L := by
    have hsep' : Δ*L^6 ≤ Real.exp (-(θ*L)) := by
      rw [hsexp]
      exact hsep
    rw [← hsexp] at h2sD hlocal' hanchor' hscore ⊢
    exact pinned_fitted_population_tilt hF.1.measurable hmeas hθ hL hΔ₀ A.coe_nonneg M.coe_nonneg
      (mul_nonneg hC (add_nonneg hΔ₀.le hE)) hr.1 hr.2 hsep' h2sD hclock hφ hfitD
      hM' hlocal' hrow hanchor' hscore
  change |T r| ≤ B*(Δ+E)+B*Δ*Real.log L
  rw [← htie (show 0 ≤ r from (div_nonneg hΔ₀.le hL₀.le).trans hr.1)
    (hr.2.trans (hsep.trans hsD))]
  refine hprop.trans ?_
  have ha : (A : ℝ)*(2*Δ)*s ≤ (2*A)*(Δ+E) :=
    (mul_le_of_le_one_right (by positivity) hs₁).trans (by
      ring_nf
      linarith only [mul_nonneg A.coe_nonneg hE])
  have hlog₂ : 0 ≤ Real.log 2 := by positivity
  have hyy := hM' y (by simpa using hD.le)
  have hj : |S y y| *(3*(2*Δ)*Real.log 2) ≤ (6*M*Real.log 2)*(Δ+E) := calc
    _ ≤ (M : ℝ)*(3*(2*Δ)*Real.log 2) :=
      mul_le_mul_of_nonneg_right hyy (by positivity)
    _ = (6*M*Real.log 2)*Δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) (by positivity)
  have hfirst :
      2*(C*(Δ+E)+(A : ℝ)*(2*Δ)*s+|S y y| *(3*(2*Δ)*Real.log 2))/θ ≤ Q*(Δ+E) := by
    calc
      _ ≤ 2*(C*(Δ+E)+(2*A)*(Δ+E)+(6*M*Real.log 2)*(Δ+E))/θ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add_left ha _) hj) (by norm_num)) hθ.le
      _ = _ := by dsimp only [Q]; ring
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  exact add_le_add
    (hfirst.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (add_nonneg hΔ₀.le hE))) (by
    calc
      _ = 14*(M : ℝ)*Δ*Real.log L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) hΔ₀.le) hlog)


/-- The retained radial tilt is smaller than the one-sided score margin. -/
theorem mixed_pinned_signed_propagation_small {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v)
    {B : ℝ} (hB : 0 ≤ B) :
    let μ := transformDesign η hH hI
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F, IsCDF F → F y₀ = y₀ →
      (∀ G, IsCDF G → G y₀ = y₀ → reducedLikelihood row G ≤ reducedLikelihood row F) →
      weightedError μ F ≤ preliminaryRadius B n →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ r ∈ Icc (Δ/L) (Δ*L^6),
          |radialTilt (foldedRow (symmetricRow J) F y) D r| ≤ ε*(Δ*L) := by
  obtain ⟨C, hC, hprop⟩ := mixed_pinned_signed_propagation hm hH hI hd hD hκ hc hlo hhi hpositive B
  dsimp only
  intro ε hε
  filter_upwards [hprop, mixed_propagation_rate hB hC ε hε] with n hn hr
  intro y hy row hlegal hrect F hF hpin hmax hfit Δ hΔ hlocal hcoarse r hret
  exact (hn y hy row hlegal hrect F hF hpin hmax hfit Δ hΔ hlocal hcoarse r hret).trans
    (hr Δ hΔ.1 _ hfit)


#print axioms mixed_pinned_signed_propagation
#print axioms mixed_pinned_signed_propagation_small

end GW.LEANFULLA
