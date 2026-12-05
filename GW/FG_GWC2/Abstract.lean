import GW.LEANM1.Masked

/-! One sub-gamma chain for a decoded monotone profile under a moving slab.

The class is `1_{E ∩ {s < τ ≤ t}} · D(x, f(σ x))`, with `f` ranging over all
monotone maps into `[0,1]` and `(s,t]` over all slabs of a parent of length `ℓ`.
The decoder `D` is increasing and `w₀`-Lipschitz in the profile value and
bounded by one half on the eligible rows `E`.  Two marginal dominations of the
eligible law (local coordinate `τ`, normalized partner coordinate `σ`) give one
exceptional event of probability `6 exp (-z)` for the whole class. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GW.FG_GWC2

open GW.LEANEMP (centeredCount)
open GW.LEANPRE (bernsteinSq entropyMajorant)

noncomputable section

/-- The Bernstein integrand is increasing on the nonnegative half line. -/
theorem expm1_sub_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp s - 1 - s ≤ Real.exp t - 1 - t := by
  have h1 : (t - s) + 1 ≤ Real.exp (t - s) := Real.add_one_le_exp _
  have h2 : Real.exp t = Real.exp s * Real.exp (t - s) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
  have h5 := mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr hst)
  rw [h2]
  nlinarith

/-- Clipping to the normalized score range. -/
def clip (x : ℝ) : ℝ := max (-(1/2)) (min (1/2) x)

theorem clip_measurable : Measurable clip :=
  measurable_const.max (measurable_const.min measurable_id)

theorem clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_range (x : ℝ) : -(1/2) ≤ clip x ∧ clip x ≤ 1/2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_of_abs_le {x : ℝ} (h : |x| ≤ 1/2) : clip x = x := by
  unfold clip
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clip_sub_le {a b : ℝ} (h : a ≤ b) : clip b - clip a ≤ b - a := by
  unfold clip
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem abs_clip_sub_le (a b : ℝ) : |clip b - clip a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact clip_sub_le h
  · rw [abs_of_nonpos (sub_nonpos.mpr (clip_mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
    have := clip_sub_le h
    linarith

/-- Clipping both ends of a bracket does not increase its Bernstein width. -/
theorem bernsteinSq_clip_le {X : Type*} [MeasurableSpace X] (P : Measure X)
    (lo hi : X → ℝ) :
    bernsteinSq P ((fun x => clip (hi x)) - fun x => clip (lo x)) ≤
      bernsteinSq P (hi - lo) := by
  unfold bernsteinSq
  refine mul_le_mul_left' (lintegral_mono fun x => ?_) _
  apply ENNReal.ofReal_le_ofReal
  simp only [Pi.sub_apply]
  exact expm1_sub_mono (abs_nonneg _) (abs_clip_sub_le (lo x) (hi x))

/-- A fourth power is dominated by an exponential of four times the base. -/
theorem pow_four_le_exp {y : ℝ} (hy : 0 ≤ y) :
    (y * y) * (y * y) ≤ Real.exp (4 * y) := by
  have h1 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h4 : Real.exp (4 * y) = Real.exp y * Real.exp y * (Real.exp y * Real.exp y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : y * y ≤ Real.exp y * Real.exp y := mul_le_mul h1 h1 hy (Real.exp_pos y).le
  rw [h4]
  exact mul_le_mul h2 h2 (mul_nonneg hy hy)
    (mul_nonneg (Real.exp_pos y).le (Real.exp_pos y).le)

/-- The square of the cut count costs a square-root entropy. -/
theorem sq_le_exp_four_sqrt {A : ℝ} (hA : 0 ≤ A) :
    A * A ≤ Real.exp (4 * Real.sqrt A) := by
  have h := pow_four_le_exp (Real.sqrt_nonneg A)
  rwa [Real.mul_self_sqrt hA] at h

/-- Domination of the normalized partner marginal of the eligible law gives the
weighted squared-width budget required by `decoded_monotone_entropy`. -/
theorem weight_of_domination {X : Type*} [MeasurableSpace X] (P : Measure X)
    {E : Set X} (hE : MeasurableSet E) {σ : X → ℝ} (hσ : Measurable σ)
    {M w₀ : ℝ}
    (hσdom : (P.restrict E).map σ ≤
      ENNReal.ofReal M • (volume.restrict (Icc (0 : ℝ) 1)))
    (l u : ℝ → ℝ) (hl : Measurable l) (hu : Measurable u) [DecidablePred (· ∈ E)] :
    2 * (∫⁻ x, ENNReal.ofReal
        (((if x ∈ E then w₀ else 0) * (u (σ x) - l (σ x)))^2) ∂P) ≤
      ENNReal.ofReal (2 * w₀^2 * M) *
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t)^2) := by
  let h : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((u t - l t)^2)
  have hh : Measurable h := ((hu.sub hl).pow_const 2).ennreal_ofReal
  have hpoint : ∀ x, ENNReal.ofReal
      (((if x ∈ E then w₀ else 0) * (u (σ x) - l (σ x)))^2) =
      E.indicator (fun x => ENNReal.ofReal (w₀^2) * h (σ x)) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, if_pos hx, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    · rw [indicator_of_not_mem hx, if_neg hx]
      simp
  simp_rw [hpoint]
  rw [lintegral_indicator hE,
    lintegral_const_mul _ (show Measurable (fun x => h (σ x)) from hh.comp hσ)]
  have hmap : (∫⁻ x in E, h (σ x) ∂P) = ∫⁻ t, h t ∂((P.restrict E).map σ) :=
    (lintegral_map hh hσ).symm
  have hle : (∫⁻ t, h t ∂((P.restrict E).map σ)) ≤
      ENNReal.ofReal M * ∫⁻ t in Icc (0 : ℝ) 1, h t := by
    refine (lintegral_mono' hσdom le_rfl).trans_eq ?_
    rw [lintegral_smul_measure, smul_eq_mul]
  rw [hmap]
  calc 2 * (ENNReal.ofReal (w₀^2) * ∫⁻ t, h t ∂((P.restrict E).map σ))
      ≤ 2 * (ENNReal.ofReal (w₀^2) *
          (ENNReal.ofReal M * ∫⁻ t in Icc (0 : ℝ) 1, h t)) :=
        mul_le_mul_left' (mul_le_mul_left' hle _) _
    _ = ENNReal.ofReal (2 * w₀^2 * M) * ∫⁻ t in Icc (0 : ℝ) 1, h t := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * w₀^2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ring

/-- **Masked decoded chain.**  One exceptional event of probability at most
`6 exp (-z)` controls the centered sums of every decoded monotone profile on
every slab of the parent.  `M` dominates the eligible mass: the local marginal
has density at most `M/ℓ`, the normalized partner marginal density at most `M`
on the unit interval. -/
theorem masked_decoded_chain {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {n : ℕ} {sample : Fin n → Ω → X}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    {E : Set X} (hE : MeasurableSet E)
    {τ σ : X → ℝ} (hτ : Measurable τ) (hσ : Measurable σ)
    {M ℓ w₀ a₀ : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hw₀ : 1/2 ≤ w₀)
    (hτdom : (P.restrict E).map τ ≤ ENNReal.ofReal (M / ℓ) • volume)
    (hσdom : (P.restrict E).map σ ≤
      ENNReal.ofReal M • (volume.restrict (Icc (0 : ℝ) 1)))
    (D : X → ℝ → ℝ) (hD : Measurable (fun p : X × ℝ => D p.1 p.2))
    (hLip : ∀ x ∈ E, ∀ a b, a ≤ b → 0 ≤ D x b - D x a ∧
      D x b - D x a ≤ w₀ * (b - a))
    (hBound : ∀ x ∈ E, ∀ a, |D x a| ≤ 1/2)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i))
    (hf01 : ∀ i t, f i t ∈ Icc (0 : ℝ) 1)
    (s t : ι → ℝ) (hcuts : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + ℓ)
    {z : ℝ} (hz : 0 < z) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ ω ∉ bad, ∀ i,
        |centeredCount P (fun j => sample j ω)
            ((E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun x => D x (f i (σ x))))| ≤
          45 * Real.sqrt (n * (M/2) * (z + 9 * (360 * w₀ + 18) + 1)) +
            4 * (z + (360 * w₀ + 18)) := by
  classical
  let D' : X → ℝ → ℝ := fun x a => if x ∈ E then D x a else 0
  let w : X → ℝ := fun x => if x ∈ E then w₀ else 0
  have hD' : Measurable (fun p : X × ℝ => D' p.1 p.2) :=
    Measurable.ite (measurable_fst hE) hD measurable_const
  have hLip' : ∀ x a b, a ≤ b → 0 ≤ D' x b - D' x a ∧
      D' x b - D' x a ≤ w x * (b - a) := by
    intro x a b hab
    by_cases hx : x ∈ E
    · simpa only [D', w, if_pos hx] using hLip x hx a b hab
    · simp only [D', w, if_neg hx, sub_self, zero_mul, le_refl, and_self]
  have hBound' : ∀ x a, |D' x a| ≤ 1/2 := by
    intro x a
    by_cases hx : x ∈ E
    · simpa only [D', if_pos hx] using hBound x hx a
    · simp only [D', if_neg hx, abs_zero]; norm_num
  have hM2 : (0 : ℝ) < M/2 := by positivity
  obtain ⟨R, hR, hR2⟩ : ∃ R : ℝ, 0 < R ∧ R^2 = M/2 :=
    ⟨Real.sqrt (M/2), Real.sqrt_pos.mpr hM2, Real.sq_sqrt hM2.le⟩
  have hw₀' : 0 < w₀ := by linarith
  let K : ℝ := 2 * w₀ * R
  have hK : 0 < K := mul_pos (mul_pos two_pos hw₀') hR
  have hK2 : K^2 = 2 * w₀^2 * M := by
    have : K^2 = 4 * w₀^2 * R^2 := by simp only [K]; ring
    rw [this, hR2]; ring
  have hweight : ∀ l u : ℝ → ℝ, Measurable l → Measurable u →
      2 * (∫⁻ x, ENNReal.ofReal ((w x * (u (σ x) - l (σ x)))^2) ∂P) ≤
        ENNReal.ofReal (K^2) *
          ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t)^2) := by
    intro l u hl hu
    rw [hK2]
    exact weight_of_domination P hE hσ hσdom l u hl hu
  have hent₀ := GW.LEANL1.decoded_monotone_entropy P σ hσ w D' hD' hLip' hBound'
    f hf hf01 hK hweight
  let g₀ : ι → X → ℝ := fun i x => D' x (f i (σ x))
  let g : ι → X → ℝ := fun i => (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (g₀ i)
  let H : ℝ → ℝ := fun u =>
    90 * max 1 (K / (u/2)) + 4 * Real.sqrt (8 * M / u^2 + 3)
  have hent : entropyMajorant P g H := by
    intro u hu
    obtain ⟨m, hm, lo, hi, hbr, hcov⟩ := hent₀ (u/2) (by positivity)
    obtain ⟨N, Δ, hΔ, hNΔ, hmesh, hNcount⟩ :=
      GW.LEANM1.moving_cut_mesh (L := ℓ) (C := M/ℓ) (δ := u) hℓ (by positivity) hu
    have hcuts' : ∀ i, a₀ ≤ s i ∧ s i ≤ t i ∧ t i ≤ a₀ + N * Δ := by
      intro i; rw [hNΔ]; exact hcuts i
    obtain ⟨lo', hi', hbr', hcov'⟩ :=
      GW.LEANM1.moving_slab_cover P hE hτ hτdom hΔ hcuts' (g := g₀)
        (fun j x => clip (lo j x)) (fun j x => clip (hi j x))
        (b := ENNReal.ofReal ((u/2)^2))
        (fun j => ⟨clip_measurable.comp (hbr j).1, clip_measurable.comp (hbr j).2.1,
          fun x => ⟨(clip_range _).1, (clip_range _).2⟩,
          (bernsteinSq_clip_le P (lo j) (hi j)).trans (hbr j).2.2⟩)
        (fun i => by
          obtain ⟨j, hl, hh⟩ := hcov i
          refine ⟨j, fun x => ?_, fun x => ?_⟩
          · have h := clip_mono (hl x)
            rwa [clip_of_abs_le (hBound' x _)] at h
          · have h := clip_mono (hh x)
            rwa [clip_of_abs_le (hBound' x _)] at h)
    refine ⟨m * ((N+1)*(N+1)), ?_, lo', hi',
      fun j => ⟨(hbr' j).1, (hbr' j).2.1, (hbr' j).2.2.trans ?_⟩, hcov'⟩
    · have hA : (0 : ℝ) ≤ 8 * M / u^2 + 3 := by positivity
      have hN : (N : ℝ) + 1 ≤ 8 * M / u^2 + 3 := by
        have he : 8 * (M/ℓ) * ℓ / u^2 = 8 * M / u^2 := by
          field_simp
        rw [he] at hNcount
        exact hNcount
      have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      have hsq : ((N : ℝ) + 1) * ((N : ℝ) + 1) ≤ Real.exp (4 * Real.sqrt (8 * M / u^2 + 3)) :=
        (mul_le_mul hN hN hN0 hA).trans (sq_le_exp_four_sqrt hA)
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      simp only [H]
      rw [Real.exp_add]
      push_cast
      exact mul_le_mul hm hsq (mul_nonneg hN0 hN0) (Real.exp_pos _).le
    · have hx : (0 : ℝ) ≤ M/ℓ * Δ := by positivity
      have hML : (0 : ℝ) ≤ M/ℓ := by positivity
      rw [← ENNReal.ofReal_mul hML, ← ENNReal.ofReal_add hx hx,
        ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg u]
  have hH : ∀ j : ℕ, 0 ≤ H (R*(1/2)^j) ∧ H (R*(1/2)^j) ≤ (360 * w₀ + 18) * 3^j := by
    intro j
    have hp3 : (2 : ℝ)^j ≤ 3^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have hp1 : (1 : ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hhalf : (1/2 : ℝ)^j = ((2 : ℝ)^j)⁻¹ := by rw [one_div, inv_pow]
    generalize (2 : ℝ)^j = p at hp3 hp1 hhalf
    have hp0 : 0 < p := by linarith
    have h1 : K / (R * (1/2)^j / 2) = 4 * w₀ * p := by
      rw [hhalf]; simp only [K]; field_simp; ring
    have h2 : 8 * M / (R * (1/2)^j)^2 + 3 = 16 * p^2 + 3 := by
      rw [hhalf, mul_pow, hR2]; field_simp; ring
    have hmax : max 1 (4 * w₀ * p) = 4 * w₀ * p := max_eq_right (by nlinarith)
    have hsqrt : Real.sqrt (16 * p^2 + 3) ≤ (9/2) * p := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hsqrt0 := Real.sqrt_nonneg (16 * p^2 + 3)
    simp only [H]
    rw [h1, h2, hmax]
    constructor
    · nlinarith
    · calc 90 * (4 * w₀ * p) + 4 * Real.sqrt (16 * p^2 + 3)
          ≤ (360 * w₀ + 18) * p := by nlinarith
        _ ≤ (360 * w₀ + 18) * 3^j :=
          mul_le_mul_of_nonneg_left hp3 (by linarith)
  have hPE : P E ≤ ENNReal.ofReal M := by
    have h := hσdom Set.univ
    rw [Measure.map_apply hσ MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ] at h
    refine h.trans_eq ?_
    simp [Measure.smul_apply, Real.volume_Icc]
  have hgmeas : ∀ i, Measurable (g i) := fun i =>
    (hD'.comp (measurable_id.prodMk ((hf i).measurable.comp hσ))).indicator
      (hE.inter (hτ measurableSet_Ioc))
  have hgb : ∀ i x, |g i x| ≤ 1/2 := by
    intro i x
    by_cases hx : x ∈ E ∩ τ ⁻¹' Ioc (s i) (t i)
    · simp only [g, indicator_of_mem hx]; exact hBound' x _
    · simp only [g, indicator_of_not_mem hx, abs_zero]; norm_num
  have hball : ∀ i, Measurable (g i) ∧ Integrable (g i) P ∧
      bernsteinSq P (g i) ≤ ENNReal.ofReal (R^2) := by
    intro i
    refine ⟨hgmeas i, ?_, ?_⟩
    · exact (integrable_const (1/2 : ℝ)).mono' (hgmeas i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          simpa only [Real.norm_eq_abs] using hgb i x)
    · refine (GW.LEANL1.bernsteinSq_le_half_mass P hE (g i) (hgb i) ?_).trans ?_
      · intro x hx
        exact indicator_of_not_mem (fun h => hx h.1) _
      · rw [hR2]
        calc ENNReal.ofReal (1/2) * P E
            ≤ ENNReal.ofReal (1/2) * ENNReal.ofReal M := mul_le_mul_left' hPE _
          _ = ENNReal.ofReal (M/2) := by
            rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]; congr 1; ring
  obtain ⟨bad, hbad, hQ, hgood⟩ := GW.LEANL1.centered_brackets Q P hs hind hlaw hn g H hR
    (by linarith : (0 : ℝ) ≤ 360 * w₀ + 18) hz hH hball hent
  refine ⟨bad, hbad, hQ, fun ω hω i => ?_⟩
  have hgi : (E ∩ τ ⁻¹' Ioc (s i) (t i)).indicator (fun x => D x (f i (σ x))) = g i := by
    ext x
    by_cases hx : x ∈ E ∩ τ ⁻¹' Ioc (s i) (t i)
    · simp only [g, g₀, D', indicator_of_mem hx, if_pos hx.1]
    · simp only [g, indicator_of_not_mem hx]
  rw [hgi, ← hR2]
  exact hgood ω hω i

#print axioms masked_decoded_chain

end
end GW.FG_GWC2
