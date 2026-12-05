import GW.LEANG5.LocalOscillation
import GW.LEANINT.Main

/-! The compact oracle has a unique optimizer under the half-line Brownian inputs. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ENNReal

namespace GW.LEANG5

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Extend a tilted score constantly beyond a rational compact window.
For gaps inside the window, the exterior evaluations of the extension
are functions of exterior evaluations of the original Brownian path. -/
theorem window_unique {W : ℝ → Ω → ℝ}
    (hm : ∀ t, Measurable (W t)) (hi : LEANBM2.IndependentIncrements W P)
    (hl : ∀ a b : ℝ, a ≤ b →
      P.map (fun ω => W b ω - W a ω) = gaussianReal 0 (Real.toNNReal (b - a)))
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) {A C : ℚ} (hAC : A ≤ C)
    {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ᵐ ω ∂P, ∃! x, x ∈ Icc (A : ℝ) (C : ℝ) ∧
      ∀ t ∈ Icc (A : ℝ) (C : ℝ), c * W t ω + g t ≤ c * W x ω + g x := by
  classical
  let clip (t : ℝ) := min (max t (A : ℝ)) (C : ℝ)
  let clipQ (q : ℚ) := min (max q A) C
  have hcast (q : ℚ) : (clipQ q : ℝ) = clip q := by simp [clipQ, clip, Rat.cast_min, Rat.cast_max]
  have clip_mem (t : ℝ) : clip t ∈ Icc (A : ℝ) (C : ℝ) :=
    ⟨le_min (le_max_right _ _) (by exact_mod_cast hAC), min_le_right _ _⟩
  have clip_eq {t : ℝ} (ht : t ∈ Icc (A : ℝ) (C : ℝ)) : clip t = t := by
    dsimp [clip]
    rw [max_eq_left ht.1, min_eq_left ht.2]
  let drift (t : ℝ) := g (clip t) + t ^ 2
  let V (t : ℝ) (ω : Ω) := (c * W (clip t) ω + g (clip t)) + t ^ 2
  have hVm (t : ℝ) : Measurable (V t) := (((hm (clip t)).const_mul c).add_const (g (clip t))).add_const _
  have hgap : ∀ᵐ ω ∂P, ∀ a b : ℚ, A ≤ a → a < b → b ≤ C →
      LEANBM.leftHeight V a ω - LEANBM.rightHeight V b ω ≠ V b ω - V a ω := by
    simp only [ae_all_iff]
    intro a b ha hab hb
    have ha' : clip a = (a : ℝ) := clip_eq ⟨by exact_mod_cast ha,
      by exact_mod_cast hab.le.trans hb⟩
    have hb' : clip b = (b : ℝ) := clip_eq ⟨by exact_mod_cast ha.trans hab.le,
      by exact_mod_cast hb⟩
    let L (ω : Ω) := LEANBM.leftHeight V a ω - LEANBM.rightHeight V b ω
    let D (ω : Ω) := W b ω - W a ω
    have hmL : Measurable L :=
      ((LEANBM.measurable_rationalSup (fun q => ((hVm q).sub_const _).sub (hVm a)) _).ereal_toReal).sub
        ((LEANBM.measurable_rationalSup (fun q => ((hVm q).sub_const _).sub (hVm b)) _).ereal_toReal)
    have heq (ω : Ω) : V b ω - V a ω = c * D ω + (drift b - drift a) := by
      simp only [V, D, drift, ha', hb']
      ring
    have hInd : IndepFun L D P := by
      have hFin (s : Finset ℚ) : IndepFun
          (fun ω (q : s) => LEANBM.exteriorIncrement V a b ω q) D P := by
        let S := s.image clipQ
        let coord (q : s) : S := ⟨clipQ q.val, Finset.mem_image_of_mem _ q.property⟩
        let extra (q : ℚ) : ℝ :=
          if q ≤ a then drift q - drift a else if b ≤ q then drift q - drift b else 0
        have hmap : Measurable (fun (v : S → ℝ) (q : s) => c * v (coord q) + extra q) :=
          measurable_pi_lambda _ fun _ => ((measurable_pi_apply _).const_mul _).add_const _
        have hsub (ω : Ω) (q : s) :
            LEANBM.exteriorIncrement V a b ω q =
              c * LEANBM.exteriorIncrement W a b ω (clipQ q.val) + extra q := by
          have left : clipQ q.val ≤ a ↔ q.val ≤ a := by
            simp only [clipQ, min_le_iff, max_le_iff]
            exact ⟨fun h => h.elim And.left (fun hC => (not_le_of_gt (hab.trans_le hb) hC).elim),
              fun h => Or.inl ⟨h, ha⟩⟩
          have right : b ≤ clipQ q.val ↔ b ≤ q.val := by
            simp only [clipQ, le_min_iff, le_max_iff]
            exact ⟨fun h => h.1.elim id (fun hA => (not_le_of_gt (ha.trans_lt hab) hA).elim),
              fun h => ⟨Or.inl h, hb⟩⟩
          by_cases hq : q.val ≤ a
          · simp only [LEANBM.exteriorIncrement, extra, if_pos hq, if_pos (left.2 hq),
              V, drift, ha', ← hcast]
            ring
          · by_cases hqb : b ≤ q.val
            · simp only [LEANBM.exteriorIncrement, extra, if_neg hq, if_neg (left.not.2 hq),
                if_pos hqb, if_pos (right.2 hqb), V, drift, hb', ← hcast]
              ring
            · simp [LEANBM.exteriorIncrement, extra, hq, hqb, left, right]
        have h := LEANBM2.indepFun_exterior_gap (W := W) (fun q => hm q)
          (fun t ht => hi (fun n => (t n : ℝ)) (fun i j hij => by
            change (t i : ℝ) ≤ (t j : ℝ)
            exact_mod_cast ht hij)) hab S
        have hcompose := h.comp hmap measurable_id
        convert hcompose using 1
        funext ω q
        exact hsub ω q
      have hd : Measurable (fun y : ℝ => c * y + (drift b - drift a)) := by fun_prop
      have hfin' (s : Finset ℚ) : IndepFun
          (fun ω (q : s) => LEANBM.exteriorIncrement V a b ω q)
          (fun ω => V b ω - V a ω) P := by
        simpa only [Function.comp_def, id_eq, ← heq] using (hFin s).comp measurable_id hd
      have h := LEANBM.indepFun_height_gap_of_finset (fun q => hVm q) hab hfin'
      have hr : Measurable (fun y : ℝ => (y - (drift b - drift a)) / c) := by fun_prop
      have hD (ω : Ω) : (V b ω - V a ω - (drift b - drift a)) / c = D ω := by
        rw [heq, add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hc]
      simpa only [Function.comp_def, id_eq, hD] using h.comp measurable_id hr
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hmTie : Measurable (fun ω => (L ω - (drift b - drift a)) / c) :=
      (hmL.sub_const _).div_const _
    have hne := LEANBM.ae_ne_of_indepFun_gaussian hmTie ((hm _).sub (hm _))
      (hInd.comp (show Measurable (fun y : ℝ => (y - (drift b - drift a)) / c) by fun_prop)
        measurable_id)
      (hl _ _ hab'.le) (Real.toNNReal_pos.2 (sub_pos.mpr hab')).ne'
    filter_upwards [hne] with ω hω he
    apply hω
    change L ω = V b ω - V a ω at he
    rw [he, heq, add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hc]
  filter_upwards [hcont, hgap] with ω hW hgaps
  let score (t : ℝ) := c * W t ω + g t
  have hscore : Continuous score := (continuous_const.mul hW).add hg
  have hV : Continuous (V · ω) := by
    have hclip : Continuous clip := (continuous_id.max continuous_const).min continuous_const
    exact ((hscore.comp hclip).add (continuous_id.pow 2))
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨clip 0, clip_mem 0⟩ hscore.continuousOn
  have sep (x y : ℝ) (hx : x ∈ Icc (A : ℝ) (C : ℝ)) (hy : y ∈ Icc (A : ℝ) (C : ℝ))
      (hxy : x < y) (hxm : ∀ t ∈ Icc (A : ℝ) (C : ℝ), score t ≤ score x)
      (hym : ∀ t ∈ Icc (A : ℝ) (C : ℝ), score t ≤ score y) : False := by
    obtain ⟨a, hxa, hay⟩ := exists_rat_btwn hxy
    obtain ⟨b, hab, hby⟩ := exists_rat_btwn hay
    apply hgaps a b (by exact_mod_cast hx.1.trans hxa.le)
      (by exact_mod_cast hab) (by exact_mod_cast hby.le.trans hy.2)
    have hobj (t : ℝ) : LEANBM.objective V ω t = score (clip t) := by
      simp [LEANBM.objective, V, score]
    apply LEANBM.gap_eq_of_two_maxima hV hxa.le hby.le
    · intro t
      rw [hobj, hobj, clip_eq hx]
      exact hxm _ (clip_mem t)
    · intro t
      rw [hobj, hobj, clip_eq hy]
      exact hym _ (clip_mem t)
  refine ⟨x, ⟨hx, fun t ht => hmax ht⟩, ?_⟩
  rintro y ⟨hy, hymax⟩
  rcases lt_trichotomy y x with h | h | h
  · exact (sep y x hy hx h hymax (fun t ht => hmax ht)).elim
  · exact h
  · exact (sep x y hx hy h (fun t ht => hmax ht) hymax).elim

/-- The score used in the GW oracle limit, on the product of the two half-lines. -/
noncomputable def oracleScore {B : ℝ≥0 → Ω → ℝ} (σ z : ℝ) (ω : Ω × Ω) (t : ℝ) : ℝ :=
  σ * LEANBM.twoSided B t ω + σ ^ 2 / 2 * (t - z) ^ 2

theorem oracleScore_measurable {B : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (B t))
    (σ z t : ℝ) : Measurable (fun ω => oracleScore (B := B) σ z ω t) :=
  ((LEANBM.measurable_twoSided hm t).const_mul σ).add_const _

theorem oracle_window_unique {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {σ : ℝ} (hσ : 0 < σ) (z : ℝ) (R : ℕ) :
    ∀ᵐ ω ∂(P.prod P), ∀ x,
      (x ∈ Icc (-(R : ℝ)) (R : ℝ) ∧ ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
        oracleScore (B := B) σ z ω x ≤ oracleScore (B := B) σ z ω t) ↔
      x = LEANINT.windowMin R (oracleScore (B := B) σ z ω) := by
  have hu := window_unique (LEANBM.measurable_twoSided hm)
    (LEANBM2.independentIncrements_twoSided hm hi)
    (fun _ _ hab => LEANBM2.map_twoSided_sub hm hl hab)
    (LEANBM.ae_continuous_twoSided hcont) (A := -(R : ℚ)) (C := R) (by simp)
    (c := -σ) (neg_ne_zero.mpr hσ.ne') (g := fun t => -(σ ^ 2 / 2 * (t - z) ^ 2))
    (by fun_prop)
  filter_upwards [hu, LEANBM.ae_continuous_twoSided hcont] with ω hω hw
  have hs : Continuous (oracleScore (B := B) σ z ω) := by
    unfold oracleScore
    fun_prop
  have hmin := LEANINT.windowMin_spec hs R
  intro x
  constructor
  · intro hx
    apply hω.unique
    · simpa only [oracleScore, Rat.cast_neg, Rat.cast_natCast, neg_mul, ← neg_add,
        neg_le_neg_iff] using hx
    · simpa only [oracleScore, Rat.cast_neg, Rat.cast_natCast, neg_mul, ← neg_add,
        neg_le_neg_iff] using hmin
  · rintro rfl
    exact hmin

/-- On any positive oracle window, the minimizer almost surely avoids the
reflecting threshold at zero. -/
theorem oracle_window_nonzero {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {σ : ℝ} (hσ : 0 < σ) (z : ℝ) {R : ℕ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂(P.prod P), LEANINT.windowMin R (oracleScore (B := B) σ z ω) ≠ 0 := by
  let W := LEANBM.twoSided B
  let V (t : ℝ) (ω : Ω × Ω) := -W t ω
  have hv (t : ℝ) : Measurable (V t) := (LEANBM.measurable_twoSided hm t).neg
  have hVI : LEANBM2.IndependentIncrements V (P.prod P) := by
    intro t ht
    convert (LEANBM2.independentIncrements_twoSided hm hi t ht).comp (fun _ (y : ℝ) => -y)
      (fun _ => measurable_neg) using 1
    funext n ω
    simp only [V, W, Function.comp_def]
    ring
  have hVL (a b : ℝ) (hab : a ≤ b) :
      (P.prod P).map (fun ω => V b ω - V a ω) =
        gaussianReal 0 (Real.toNNReal (b - a)) := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := Real.toNNReal (b - a)) (-1)
    have hmul : Measurable (fun x : ℝ => -1 * x) := measurable_id.const_mul _
    rw [← LEANBM2.map_twoSided_sub hm hl hab,
      Measure.map_map hmul ((LEANBM.measurable_twoSided hm b).sub
        (LEANBM.measurable_twoSided hm a))] at h
    have hone : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num
    have hg (ω : Ω × Ω) : V b ω - V a ω = -(W b ω - W a ω) := by
      dsimp [V]
      ring
    simpa only [hg, W, Function.comp_def, neg_one_mul, mul_zero, hone, one_mul] using h
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hlocal := quadratic_not_max_at hv hVI hVL (u := -(R : ℝ)) (x := 0)
    (a := -(σ ^ 2 / 2)) (b := σ ^ 2 * z) (c := σ) (neg_lt_zero.mpr hR') hσ
  filter_upwards [hlocal, LEANBM.ae_continuous_twoSided hcont] with ω ⟨y, hy, hlt⟩ hw
  have hs : Continuous (oracleScore (B := B) σ z ω) := by
    unfold oracleScore
    fun_prop
  intro hzero
  have hy' : y ∈ Icc (-(R : ℝ)) (R : ℝ) := ⟨hy.1.le, hy.2.le.trans hR'.le⟩
  have hmin := (LEANINT.windowMin_spec hs R).2 y hy'
  rw [hzero] at hmin
  simp only [oracleScore, V, W, mul_neg] at hlt hmin
  linarith [show σ ^ 2 / 2 * (y - z) ^ 2 =
    σ ^ 2 / 2 * y ^ 2 - σ ^ 2 * z * y + σ ^ 2 / 2 * z ^ 2 by ring,
    show σ ^ 2 / 2 * (0 - z) ^ 2 = σ ^ 2 / 2 * z ^ 2 by ring]

private theorem canonical_coercive {B : ℝ≥0 → Ω → ℝ} {V : ℝ → Ω × Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hV : LEANGAUSS.HasGaussianKernel (P.prod P) V LEANGAUSS.brownianCov)
    (hcont : ∀ᵐ ω ∂(P.prod P), Continuous (V · ω)) :
    ∀ᵐ ω ∂(P.prod P), Tendsto (LEANBM.objective V ω) (cocompact ℝ) atBot := by
  have hW := LEANGAUSS.twoSided_gaussian_kernel_of_increments hm hi hl
  have hlaw := LEANGAUSS.gaussian_process_law hV hW
  apply LEANBM.ae_coercive_of_shell_bound
  apply ne_top_of_le_ne_top LEANBM2.summable_shellBound
  apply ENNReal.tsum_le_tsum
  intro n
  apply LEANBM.measure_shellFailure_le_of_finset hcont
  intro s
  classical
  let T := s.filter (fun q : ℚ => |(q : ℝ)| < (n : ℝ) + 2)
  let E : Set (ℝ → ℝ) := ⋃ q : T, {f | (n : ℝ) ^ 2 / 2 < f (q.val : ℝ)}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (measurable_pi_apply _)
  have hset (F : ℝ → Ω × Ω → ℝ) : (fun ω t => F t ω) ⁻¹' E =
      {ω | ∃ q ∈ s, |(q : ℝ)| < (n : ℝ) + 2 ∧ (n : ℝ) ^ 2 / 2 < F q ω} := by
    ext ω
    simp [E, T, and_assoc]
  have he := congrArg (fun m : Measure (ℝ → ℝ) => m E) hlaw
  change ((P.prod P).map (fun ω t => V t ω)) E =
    ((P.prod P).map (fun ω t => LEANBM.twoSided B t ω)) E at he
  rw [Measure.map_apply (measurable_pi_lambda _ hV.1) hE,
    Measure.map_apply (measurable_pi_lambda _ hW.1) hE, hset, hset] at he
  exact he.trans_le (LEANBM2.measure_twoSided_grid hm hi hl n s)

/-- Entire-path properties in the form consumed by `LEANINT.compact_design`. -/
theorem oracle_paths {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    ∀ᵐ ω ∂(P.prod P), Continuous (oracleScore (B := B) σ z ω) ∧
      Tendsto (oracleScore (B := B) σ z ω) (cocompact ℝ) atTop ∧
      ∀ x y, (∀ t, oracleScore (B := B) σ z ω x ≤ oracleScore (B := B) σ z ω t) →
        (∀ t, oracleScore (B := B) σ z ω y ≤ oracleScore (B := B) σ z ω t) → x = y := by
  let W := LEANBM.twoSided B
  let c := LEANGAUSS.chernoffScale J
  let a := Real.sqrt c
  let V (t : ℝ) (ω : Ω × Ω) := (-a⁻¹) * (W (z + c * t) ω - W z ω)
  have hc : 0 < c := LEANGAUSS.chernoffScale_pos hJ
  have ha : 0 < a := Real.sqrt_pos.2 hc
  have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
  have hb : (-a⁻¹) ^ 2 * c = 1 := by rw [← ha2]; field_simp
  have hV := LEANGAUSS.brownian_scaled_kernel
    (LEANGAUSS.twoSided_gaussian_kernel_of_increments hm hi hl) z hc.le hb
  have hWc := LEANBM.ae_continuous_twoSided hcont
  have hVc : ∀ᵐ ω ∂(P.prod P), Continuous (V · ω) := by
    filter_upwards [hWc] with ω hw
    exact continuous_const.mul
      ((hw.comp (show Continuous (fun t : ℝ => z + c * t) by fun_prop)).sub continuous_const)
  have hu : ∀ᵐ ω ∂(P.prod P), ∀ R : ℕ, ∀ x,
      (x ∈ Icc (-(R : ℝ)) (R : ℝ) ∧ ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
        oracleScore (B := B) σ z ω x ≤ oracleScore (B := B) σ z ω t) ↔
      x = LEANINT.windowMin R (oracleScore (B := B) σ z ω) :=
    ae_all_iff.2 (fun R => oracle_window_unique hm hi hl hcont hσ z R)
  filter_upwards [canonical_coercive hm hi hl hV hVc, hWc, hu] with ω hvg hw hωu
  refine ⟨by unfold oracleScore; fun_prop, ?_, ?_⟩
  · have ht : Tendsto (fun s : ℝ => (s - z) / c) (cocompact ℝ) (cocompact ℝ) := by
      have h := (tendsto_cocompact_mul_left₀ (inv_ne_zero hc.ne')).comp
        (Homeomorph.addLeft (-z)).isClosedEmbedding.tendsto_cocompact
      change Tendsto (fun s : ℝ => c⁻¹ * (-z + s)) (cocompact ℝ) (cocompact ℝ) at h
      simpa only [div_eq_inv_mul, sub_eq_add_neg, add_comm] using h
    have hbal : σ * c ^ 2 / 2 = a := LEANGAUSS.chernoffScale_balance hJ hσ hvar
    have hn (s : ℝ) : -(LEANBM.objective V ω ((s - z) / c)) =
        (σ * a)⁻¹ * oracleScore (B := B) σ z ω s - a⁻¹ * W z ω := by
      have hclock : z + c * ((s - z) / c) = s := by field_simp
      have hweight : (σ * a)⁻¹ * σ = a⁻¹ := by field_simp
      have hquad : (σ * a)⁻¹ * (σ ^ 2 / 2) = (c ^ 2)⁻¹ := by
        field_simp
        linear_combination 2 * σ * hbal
      change -((-a⁻¹) * (W (z + c * ((s - z) / c)) ω - W z ω) - ((s - z) / c) ^ 2) =
        (σ * a)⁻¹ * (σ * W s ω + σ ^ 2 / 2 * (s - z) ^ 2) - a⁻¹ * W z ω
      rw [hclock, mul_add, ← mul_assoc _ σ, hweight, ← mul_assoc, hquad, div_pow, div_eq_mul_inv]
      ring
    change Tendsto (LEANBM.objective V ω) (cocompact ℝ) atBot at hvg
    have h := tendsto_neg_atBot_atTop.comp (hvg.comp ht)
    simp only [Function.comp_def, hn] at h
    simp only [sub_eq_add_neg] at h
    exact (tendsto_const_mul_atTop_of_pos (inv_pos.mpr (mul_pos hσ ha))).1
      (h.atTop_of_add_const (-(a⁻¹ * W z ω)))
  · intro x y hx hy
    obtain ⟨R, hR⟩ := exists_nat_ge (max |x| |y|)
    exact ((hωu R x).1 ⟨abs_le.mp ((le_max_left _ _).trans hR), fun t _ => hx t⟩).trans
      (((hωu R y).1 ⟨abs_le.mp ((le_max_right _ _).trans hR), fun t _ => hy t⟩).symm)

theorem oracle_whole_law {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hi : LEANBM2.FiniteIndependentIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) {J σ : ℝ}
    (hJ : 0 < J) (hσ : 0 < σ) (hvar : σ ^ 2 = 2 * J / 3) (z : ℝ) :
    (P.prod P).map (fun ω => LEANINT.wholeMin (oracleScore (B := B) σ z ω)) =
      ((P.prod P).map (LEANBM.chernoff (LEANBM.twoSided B))).map
        (fun x => z - (2 / σ) ^ (2 / 3 : ℝ) * x) := by
  simp only [LEANBP.chernoff_scale hσ hJ hvar]
  exact oracle_reflected_law hm hi hl hcont hJ hσ hvar z

#print axioms window_unique
#print axioms oracleScore_measurable
#print axioms oracle_window_unique
#print axioms oracle_window_nonzero
#print axioms oracle_paths
#print axioms oracle_whole_law

end GW.LEANG5
