import GW.LEANI2.Geometry
import GW.LEANINT2.Experiment

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace GW.LEANI2

open LEANMIX LEANG1 LEANG2 LEANINT2

/-- The Chernoff-scale window radius used by the compact switch. -/
noncomputable def radius (n : ℕ) : ℝ :=
  (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ))⁻¹

private theorem eventually_radius_pos : ∀ᶠ n in atTop, 0 < radius n := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.log_pos hn')) _)

private theorem eventually_cube_identity :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * radius n ^ 3 = (Real.log n)⁻¹ := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn'
  have h : (((n : ℝ) * Real.log n) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) * Real.log n := by
    rw [← Real.rpow_mul_natCast (mul_nonneg hn0.le hl.le) (1 / 3) 3]
    norm_num
  rw [radius, inv_pow, h]
  field_simp

private theorem radius_tendsto_zero : Tendsto radius atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h := hn.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hn)
  exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp h)

private theorem sample_mul_radius_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * radius n) atTop atTop := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  apply tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hn)
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn'
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog := Real.log_le_sub_one_of_pos hn0
  have hpow := Real.rpow_le_rpow (mul_nonneg hn0.le (Real.log_nonneg hn1.le))
    (mul_le_mul_of_nonneg_left (show Real.log n ≤ n by linarith) hn0.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow hn0.le hn0.le] at hpow
  rw [radius, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos
    (mul_pos hn0 (Real.log_pos hn1)) _)]
  calc
    _ ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) * (((n : ℝ) ^ (1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn0.le _)
    _ = _ := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num

private theorem except_pullback {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {f : Ω → S} (hf : Measurable f) (he : P.map f = μ)
    {b : ℝ≥0∞} {g : S → Prop} (h : LEANG3.Except μ b g) :
    LEANG3.Except P b (fun ω => g (f ω)) := by
  obtain ⟨bad, hm, hgood, hprob⟩ := h
  refine ⟨f ⁻¹' bad, hf hm, fun ω hω => hgood _ hω, ?_⟩
  rwa [← Measure.map_apply hf hm, he]

/-- A locally continuous positive design density supplies an arbitrarily small
geometry exception at each fixed window and each fixed positive tolerance. -/
theorem eventual_geometry (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousAt j (y, y))
    (hjp : 0 < j (y, y)) (z R δ : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    {b : ℝ} (hbudget : 0 < b) :
    ∀ᶠ n : ℕ in atTop, LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal b)
      (fun w => y - radius n * R ∈ Ioo (0 : ℝ) 1 ∧ y + radius n * R ∈ Ioo (0 : ℝ) 1 ∧
        GoodWindow (observations w) ∅ (LEANINT.testLevel y z n) y (radius n) R δ) := by
  let m := j (y, y) / 2
  let M := j (y, y) + m
  have hm : 0 < m := half_pos hjp
  have hM : 0 ≤ M := add_nonneg hjp.le hm.le
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hcj m hm
  let s := min η (min y (1-y)) / 4
  have hs : 0 < s := div_pos (lt_min hη (lt_min hy.1 (sub_pos.mpr hy.2))) (by norm_num)
  have hsη : 2 * s < η := by
    dsimp [s]
    linarith [min_le_left η (min y (1-y))]
  have hsy : 2 * s < y := by
    dsimp [s]
    linarith [min_le_right η (min y (1-y)), min_le_left y (1-y), hy.1]
  have hs1 : 2 * s < 1-y := by
    dsimp [s]
    linarith [min_le_right η (min y (1-y)), min_le_right y (1-y), hy.2]
  have hbounds (p : ℝ × ℝ) (h1 : |p.1-y| < η) (h2 : |p.2-y| < η) :
      m ≤ j p ∧ j p ≤ M := by
    have hd : dist p (y, y) < η := by
      change max (dist p.1 y) (dist p.2 y) < η
      simpa only [Real.dist_eq, max_lt_iff] using And.intro h1 h2
    have hh := abs_lt.mp (by simpa only [Real.dist_eq] using hnear hd)
    dsimp [m, M] at *
    constructor <;> linarith
  have hrad : Tendsto (fun n => radius n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using radius_tendsto_zero.mul_const R
  have htest : Tendsto (LEANINT.testLevel y z) atTop (𝓝 y) := by
    simpa only [LEANINT.testLevel, radius, zero_mul, add_zero] using
      (radius_tendsto_zero.mul_const z).const_add y
  have hlevel : ∀ᶠ n in atTop, LEANINT.testLevel y z n ∈ Ioo (0 : ℝ) 1 :=
    htest (Ioo_mem_nhds hy.1 hy.2)
  let C := m * (y/2) * δ * s
  have hC : 0 < C := mul_pos (mul_pos (mul_pos hm (half_pos hy.1)) hδ) hs
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(C * ((n : ℝ) * radius n)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (sample_mul_radius_tendsto.const_mul_atTop hC))
  have hcube : Tendsto (fun n : ℕ => (n : ℝ) * radius n ^ 3) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
      (eventually_cube_identity.mono fun _ h => h.symm)
  have hsum : Tendsto (fun n : ℕ => M * (2 * R)^3 * ((n : ℝ) * radius n ^ 3) +
      (Real.exp (-(C * ((n : ℝ) * radius n))) + Real.exp (-(C * ((n : ℝ) * radius n)))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hcube.const_mul (M * (2 * R)^3)).add (hexp.add hexp)
  filter_upwards [eventually_radius_pos, (tendsto_order.1 hrad).2 s hs, hlevel,
    (tendsto_order.1 hsum).2 b hbudget] with n hr hrR hx hbudget'
  have hrδ : radius n * δ < s := (mul_lt_mul_of_pos_left hδR hr).trans hrR
  have hpR : 0 < radius n * R := mul_pos hr (hδ.trans hδR)
  have hpδ : 0 < radius n * δ := mul_pos hr hδ
  have hleft : y/2 ≤ y - radius n * δ := by linarith
  have hfit := geometry_exception μ hj hμ n hr hδ hδR hx
    (show y - radius n * R ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith [hy.2]⟩)
    (show y + radius n * R ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [hy.1], by linarith⟩)
    (show y + radius n * δ ≤ y + s by linarith)
    (show y + 2 * s ≤ 1 by linarith) (show y + s ≤ y + 2 * s by linarith)
    hm.le hM
    (fun p hp => (hbounds p (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).1)
    (fun p hp => (hbounds p (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)).2)
  let A := M * (2 * R)^3 * ((n : ℝ) * radius n ^ 3)
  let B := Real.exp (-(C * ((n : ℝ) * radius n)))
  refine hfit.mono (le_trans (b := ENNReal.ofReal A + (ENNReal.ofReal B + ENNReal.ofReal B))
    (add_le_add ?_ (add_le_add ?_ ?_)) ?_) (fun _ h => h)
  · apply ENNReal.ofReal_le_ofReal
    have hw : (y + radius n * R) - (y - radius n * R) = radius n * (2 * R) := by ring
    rw [hw]
    exact le_of_eq (by dsimp [A]; ring)
  · apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    apply Real.exp_le_exp.mpr
    let K := m * δ * s * ((n : ℝ) * radius n)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ = -(K * (y - radius n * δ)) := by dsimp [K]; ring
      _ ≤ -(K * (y/2)) := neg_le_neg (mul_le_mul_of_nonneg_left hleft hK)
      _ = _ := by dsimp [K, C]; ring
  · apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    apply Real.exp_le_exp.mpr
    let K := m * δ * s * ((n : ℝ) * radius n)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    calc
      _ = -(K * y) := by dsimp [K]; ring
      _ ≤ -(K * (y/2)) := neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hK)
      _ = _ := by dsimp [K, C]; ring
  · have hA : 0 ≤ A :=
      mul_nonneg (mul_nonneg hM (pow_nonneg (by linarith [hδ.trans hδR]) _))
        (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr.le _))
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
      ← ENNReal.ofReal_add hA (add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hbudget'.le

/-- On the marked sampling law the cutoff oracle equals the raw score with
true exterior with arbitrarily high probability, for each fixed window. -/
theorem eventual_cutoff_oracle (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hcj : ContinuousAt j (y, y)) (z R α : ℝ) (hR : 0 ≤ R)
    (hα : 0 < α) (hα' : α < 1/2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ε)
      (fun w => ∀ s, oracleScore (observations w) id (LEANINT.testLevel y z n) y (radius n)
        R (radius n * (Real.log n)^α) s =
        sampleScore (observations w) id (LEANINT.testLevel y z n) y (radius n) R s) := by
  let b : ℕ → ℝ := fun n => radius n * (Real.log n)^α
  let M := max 0 (j (y, y) + 1)
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨η, hη, hnear⟩ := Metric.continuousAt_iff.mp hcj 1 zero_lt_one
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwidth : ∀ᶠ n : ℕ in atTop, R ≤ (Real.log n)^α :=
    ((tendsto_rpow_atTop hα).comp hlog).eventually_ge_atTop R
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (LeanHalv.power_log_vanishes (by norm_num : -(1 / 3 : ℝ) < 0)
      (α - 1/3)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hl := Real.log_pos hn'
    dsimp [b, radius]
    rw [Real.mul_rpow hn0.le hl.le, mul_inv, ← Real.rpow_neg hn0.le,
      ← Real.rpow_neg hl.le, mul_assoc, ← Real.rpow_add hl]
    ring_nf
  have hbudget : Tendsto (fun n : ℕ => 16 * (n : ℝ) * M * (radius n * R) * b n ^ 2)
      atTop (𝓝 0) := by
    have h := ((LeanHalv.log_power_vanishes (show 2 * α - 1 < 0 by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (16 * M * R)
    have h' : Tendsto (fun n : ℕ => 16 * M * R * (Real.log n)^(2*α-1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using h
    apply h'.congr'
    filter_upwards [eventually_cube_identity, eventually_gt_atTop (1 : ℕ)] with n hcube hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_pos hn'
    change 16 * M * R * (Real.log n)^(2*α-1) = 16 * (n : ℝ) * M * (radius n * R) * b n^2
    calc
      _ = 16 * M * R * ((Real.log n)⁻¹ * ((Real.log n)^α)^2) := by
        congr 1
        rw [← Real.rpow_mul_natCast hl.le α 2, ← Real.rpow_neg_one,
          ← Real.rpow_add hl]
        ring_nf
      _ = _ := by rw [← hcube]; dsimp [b]; ring
  filter_upwards [hwidth, eventually_radius_pos, (tendsto_order.1 hb).2 η hη,
    (tendsto_order.1 hbudget).2 ε hε] with n hw hr hsmall he
  have hle : radius n * R ≤ b n := mul_le_mul_of_nonneg_left hw hr.le
  have hupper : ∀ p ∈ Ioo (y - b n) (y + b n) ×ˢ Ioo (y - b n) (y + b n), j p ≤ M := by
    intro p hp
    have hdist : dist p (y, y) < η := by
      change max (dist p.1 y) (dist p.2 y) < η
      rw [max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hnear hdist)).2
    exact (show j p ≤ j (y,y) + 1 by linarith).trans (le_max_right _ _)
  exact (cutoff_exception μ hj hμ n (mul_nonneg hr.le hR) hle hM hupper).mono
    (ENNReal.ofReal_le_ofReal he.le) (fun _ hremote => (cutoff_oracle_on_good hle hremote).2)

/-- Sorting the two coordinates extends the continuous triangular density
across the diagonal without changing the law on the open ordered triangle. -/
theorem compact_design_density_version
    {a b t : ℝ} (ht : t ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfpos : ∀ x ∈ Icc a b, 0 < f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ)
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t, t)) :
    let y := cdf ν t
    let μ := compactScheduleLaw a b k (cdf ν)
    y ∈ Ioo (0 : ℝ) 1 ∧
      ∃ j : ℝ × ℝ → ℝ, Measurable j ∧ ContinuousAt j (y, y) ∧
        0 < j (y, y) ∧ μ.map visitPair = originalDesign 0 1 j := by
  intro y μ
  have hab := ht.1.trans ht.2
  obtain ⟨hc, ha, hb, hd⟩ := compact_event_cdf hab hf (fun x hx => (hfpos x hx).le) ν hν
  have hder (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (cdf ν) (f x) x ∧ 0 < f x :=
    ⟨hd x hx, hfpos x (Ioo_subset_Icc_self hx)⟩
  obtain ⟨Q, hQc, hQ, hQmono, hQinv, hQleft⟩ := compact_inverse hab hc ha hb hder
  have hy : y ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨u, hu, rfl⟩ := hQ.surjOn ht
    simpa only [y, hQinv u hu] using hu
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let J : ℝ × ℝ → ℝ := fun p => quantileDensity Q f k (min p.1 p.2, max p.1 p.2)
  classical
  let j := U.piecewise J (fun _ => 0)
  have hmapsL : MapsTo (fun p : ℝ × ℝ => Q (min p.1 p.2)) U (Icc a b) := by
    intro p hp
    exact Ioo_subset_Icc_self (hQ.mapsTo ⟨lt_min hp.1.1 hp.2.1, (min_le_left _ _).trans_lt hp.1.2⟩)
  have hmapsR : MapsTo (fun p : ℝ × ℝ => Q (max p.1 p.2)) U (Icc a b) := by
    intro p hp
    exact Ioo_subset_Icc_self (hQ.mapsTo ⟨hp.1.1.trans_le (le_max_left _ _), max_lt hp.1.2 hp.2.2⟩)
  have hL : Continuous (fun p : ℝ × ℝ => Q (min p.1 p.2)) :=
    hQc.comp (continuous_fst.min continuous_snd)
  have hR : Continuous (fun p : ℝ × ℝ => Q (max p.1 p.2)) :=
    hQc.comp (continuous_fst.max continuous_snd)
  have hJ : ContinuousOn J U := by
    apply ContinuousOn.div
    · refine hk.comp (hL.prodMk hR).continuousOn ?_
      intro p hp
      exact ⟨hmapsL hp, hmapsR hp, hQmono.monotoneOn
        ⟨lt_min hp.1.1 hp.2.1, (min_le_left _ _).trans_lt hp.1.2⟩
        ⟨hp.1.1.trans_le (le_max_left _ _), max_lt hp.1.2 hp.2.2⟩
        ((min_le_left _ _).trans (le_max_left _ _))⟩
    · exact (hf.comp hL.continuousOn hmapsL).mul (hf.comp hR.continuousOn hmapsR)
    · exact fun p hp => mul_ne_zero (hfpos _ (hmapsL hp)).ne' (hfpos _ (hmapsR hp)).ne'
  have hopen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hjEq : j =ᶠ[𝓝 (y, y)] J := by
    filter_upwards [hopen.mem_nhds (show (y, y) ∈ U from ⟨hy, hy⟩)] with p hp
    exact piecewise_eq_of_mem _ _ _ hp
  have hmodel := compactScheduleLaw_pair (k := k) (monotone_cdf ν).measurable hQ hQmono hQinv
    (fun _ _ => hQc.continuousAt) (fun _ hu => hder _ (hQ.mapsTo hu))
  refine ⟨hy, j, hJ.measurable_piecewise continuous_zero.continuousOn hopen.measurableSet,
    ((hJ _ ⟨hy, hy⟩).continuousAt (hopen.mem_nhds ⟨hy, hy⟩)).congr hjEq.symm, ?_, ?_⟩
  · rw [show j (y, y) = J (y, y) from piecewise_eq_of_mem _ _ _ ⟨hy, hy⟩]
    have hdj : quantileDensity Q f k (y, y) = k (t, t) / f t ^ 2 :=
      diagonal_density k (hQleft t ht)
    simpa only [J, min_self, max_self, hdj] using
      div_pos hkpos (pow_pos (hfpos t (Ioo_subset_Icc_self ht)) 2)
  · change (compactScheduleLaw a b k (cdf ν)).map visitPair = _
    rw [hmodel]
    apply LEANH1.design_eq_of_eqOn_triangle
    intro p hp
    simp [j, U, J, piecewise_eq_of_mem _ _ _ (show p ∈ U from ⟨hp.1, hp.2.1⟩),
      min_eq_left hp.2.2.le, max_eq_right hp.2.2.le]

/-- Probability bounds from fitting, strict boundaries and the exterior
score comparison. All fit-dependent conclusions range over the likelihood fiber. -/
def AnalyticBudgets (P : ℕ → ProbabilityMeasure Outcomes) (y : ℝ)
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) : Prop :=
  ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n : ℕ in atTop,
        ∃ (onBalls : Outcomes → Prop) (bFit bScore : ℝ≥0∞) (eRight eLeft : ℝ),
        0 ≤ eRight ∧ 0 ≤ eLeft ∧
        bFit + (ENNReal.ofReal (eRight + eLeft) + bScore) ≤ ENNReal.ofReal ε ∧
        LEANG3.Except (P n : Measure Outcomes) bFit onBalls ∧
        LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal eRight)
          (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
            LEANINT.testLevel y z n < F (y + radius n * R)) ∧
        LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal eLeft)
          (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
            1 - LEANINT.testLevel y z n < 1 - F (y - radius n * R)) ∧
        LEANG3.Except (P n : Measure Outcomes) bScore
          (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls ω},
            ∀ s ∈ Icc (-(R : ℝ)) R,
              |sampleScore (observations (samplePrefix n ω)) F (LEANINT.testLevel y z n)
                y (radius n) R s - oracle z R n ω s| ≤ ξ)

/-- The sampling law discharges the geometry input to the common switch
exception. The three remaining inputs are fitting, boundary and score budgets
for the entire maximizing fiber. -/
theorem switch_exception_of_analytic_budgets
    (d : LEANG1.Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hcj : ContinuousAt j (y, y)) (hjp : 0 < j (y, y))
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) :
    let P := rowProbability d μ hprob
    AnalyticBudgets P y oracle →
    ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
        LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
          (fun ω => SwitchReady (samplePrefix n ω) y z R δ ξ (oracle z R n ω)) := by
  intro P hrest z ε hε
  letI := hprob
  have hhalf : 0 < ε / 2 := half_pos hε
  filter_upwards [hrest z (ε / 2) hhalf] with R hR
  intro δ ξ hδ hδR hξ
  filter_upwards [hR δ ξ hδ hδR hξ,
    eventual_geometry μ hj hμ hy hcj hjp z R δ hδ hδR hhalf] with n hn hgeometry
  obtain ⟨onBalls, bFit, bScore, eRight, eLeft, heRight, heLeft, hb, hfit, hRight,
    hLeft, hScore⟩ := hn
  have hg := except_pullback (measurable_prefix n) (rowProbability_prefix d μ hprob n) hgeometry
  refine (switchReady_except_of_window_budgets (samplePrefix n) onBalls (oracle z R n)
    heRight heLeft hξ.le hfit hRight hLeft hg hScore).mono ?_ (fun _ h => h)
  calc
    _ = (bFit + (ENNReal.ofReal (eRight + eLeft) + bScore)) + ENNReal.ofReal (ε / 2) := by ac_rfl
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add_right hb _
    _ = _ := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

/-- The geometry reduction on exactly the padded rows of the original
compact-design experiment, with continuity assumed only on the closed triangle. -/
theorem compact_switch_exception_of_analytic_budgets
    {a b t : ℝ} (ht : t ∈ Ioo a b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfpos : ∀ x ∈ Icc a b, 0 < f x)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Icc a b)).withDensity (ENNReal.ofReal ∘ f))
    (k : ℝ × ℝ → ℝ)
    (hk : ContinuousOn k {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2})
    (hkpos : 0 < k (t, t)) (d : LEANG1.Observation)
    (oracle : ℝ → ℕ → ℕ → Outcomes → ℝ → ℝ) :
    let y := cdf ν t
    let μ := compactScheduleLaw a b k (cdf ν)
    ∀ hμ : IsProbabilityMeasure μ,
      let P := rowProbability d μ hμ
      AnalyticBudgets P y oracle →
      ∀ z ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
        ∀ δ ξ : ℝ, 0 < δ → δ < (R : ℝ) → 0 < ξ → ∀ᶠ n in atTop,
          LEANG3.Except (P n : Measure Outcomes) (ENNReal.ofReal ε)
            (fun ω => SwitchReady (samplePrefix n ω) y z R δ ξ (oracle z R n ω)) := by
  obtain ⟨hy, j, hj, hcj, hjpos, hdesign⟩ :=
    compact_design_density_version ht hf hfpos ν hν k hk hkpos
  intro y μ hμ
  exact switch_exception_of_analytic_budgets d μ hμ hj hdesign hy hcj hjpos oracle

#print axioms compact_design_density_version
#print axioms eventual_geometry
#print axioms eventual_cutoff_oracle
#print axioms switch_exception_of_analytic_budgets
#print axioms compact_switch_exception_of_analytic_budgets

end GW.LEANI2
