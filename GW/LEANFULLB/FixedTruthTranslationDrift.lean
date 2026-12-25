import GW.LEANFULLB.FixedTruthTranslationWeights
import GW.LEANFULLB.Statement
import GW.LEANWHIT.Extension

/-! Uniform density square-root estimates along the translations in S15.4. -/

open Filter Function Metric Set
open scoped ContDiff Topology

namespace GW.LEANFULLB

private theorem timeDeriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ × E → ℝ} (hG : Differentiable ℝ G) (t : ℝ) (x : E) :
    deriv (fun s : ℝ => G (s,x)) t = fderiv ℝ G (t,x) (1,0) := by
  have hp : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hG (t,x)).hasFDerivAt.comp_hasDerivAt t hp).deriv

/-- A jointly smooth family on a compact space of starting points has a
uniform square-root bound when the paths are nonnegative and stop moving
outside a fixed time interval. -/
theorem fixed_truth_translation_path_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {G : ℝ × E → ℝ} (hG : ContDiff ℝ 2 G)
    (hn : ∀ x ∈ S, ∀ t, 0 ≤ G (t,x)) {T : ℝ}
    (hstop : ∀ x ∈ S, ∀ t, T < |t| → G (t,x) = G (0,x)) :
    ∃ L > 0, ∀ x ∈ S, ∀ t : ℝ, |√(G (t,x)) - √(G (0,x))| ≤ L * |t| := by
  let G₁ (p : ℝ × E) := fderiv ℝ G p (1,0)
  have hG₁ : ContDiff ℝ 1 G₁ := (hG.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hG₂ : Continuous (fun p : ℝ × E => fderiv ℝ G₁ p (1,0)) :=
    (hG₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcompact : IsCompact (Icc (-T) T ×ˢ S) := isCompact_Icc.prod hS
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hG₂.continuousOn
  let B : ℝ := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨√B, Real.sqrt_pos.2 hB, fun x hx t => ?_⟩
  have hline : ContDiff ℝ 2 (fun t : ℝ => G (t,x)) :=
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hfirst : deriv (fun t : ℝ => G (t,x)) = fun t : ℝ => G₁ (t,x) :=
    funext fun t => timeDeriv_eq (hG.differentiable (by norm_num)) t x
  have hline' : ContDiff ℝ 1 (fun t : ℝ => G₁ (t,x)) :=
    hG₁.comp (contDiff_id.prodMk contDiff_const)
  have hbound (s : ℝ) : |deriv (deriv (fun t : ℝ => G (t,x))) s| ≤ B := by
    by_cases hs : |s| ≤ T
    · rw [hfirst, timeDeriv_eq (hG₁.differentiable (by norm_num))]
      have h := hM (s,x) ⟨abs_le.mp hs, hx⟩
      exact (Real.norm_eq_abs _ ▸ h).trans (le_max_right ..)
    · have hopen : IsOpen {t : ℝ | T < |t|} := isOpen_lt continuous_const continuous_abs
      have he : (fun t : ℝ => G (t,x)) =ᶠ[𝓝 s] (fun _ => G (0,x)) :=
        (hopen.eventually_mem (lt_of_not_ge hs)).mono fun t ht => hstop x hx t ht
      rw [he.deriv.deriv_eq]
      simp [hB.le]
  have h := fixed_truth_translation_density_root_of_second (hn x hx)
    (hline.differentiable (by norm_num))
    (hfirst ▸ hline'.differentiable (by norm_num)) hB hbound 0 t
  simpa only [sub_zero] using h

private theorem bounded_smooth_time {d : ℝ} (hd : 0 < d) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 2 η ∧ (∀ t, |η t| ≤ d) ∧
      (∀ t, |t| ≤ d / 2 → η t = t) ∧ (∀ t, d < |t| → η t = 0) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨d / 2, d, by positivity, by linarith⟩
  have hχ : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  refine ⟨fun t => t * χ t, contDiff_id.mul hχ, ?_, ?_, ?_⟩
  · intro t
    rw [abs_mul, abs_of_nonneg (χ.nonneg' t)]
    by_cases ht : |t| ≤ d
    · simpa using mul_le_mul ht χ.le_one (χ.nonneg' t) hd.le
    · rw [χ.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using (lt_of_not_ge ht).le),
        mul_zero]
      exact hd.le
  · intro t ht
    change t * χ t = t
    rw [χ.one_of_mem_closedBall (by simpa [χ, Real.dist_eq] using ht), mul_one]
  · intro t ht
    change t * χ t = 0
    rw [χ.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using ht.le), mul_zero]

/-- Reparameterize affine paths in a compact carrier by a smooth time
cutoff. The smooth extension only needs to be nonnegative on the carrier. -/
theorem fixed_truth_translation_affine_root {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsCompact S)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hn : ∀ x ∈ S, 0 ≤ g x)
    {v : E → E} (hv : ContDiff ℝ 2 v) {d : ℝ} (hd : 0 < d)
    (hmem : ∀ x ∈ S, ∀ t : ℝ, |t| ≤ d → x + t • v x ∈ S) :
    ∃ L > 0, ∀ x ∈ S, ∀ t : ℝ, |t| ≤ d / 2 →
      |√(g (x + t • v x)) - √(g x)| ≤ L * |t| := by
  obtain ⟨η, hη, hbound, hid, hstop⟩ := bounded_smooth_time hd
  let G (p : ℝ × E) := g (p.2 + η p.1 • v p.2)
  have hG : ContDiff ℝ 2 G :=
    hg.comp (contDiff_snd.add ((hη.comp contDiff_fst).smul (hv.comp contDiff_snd)))
  have hη₀ : η 0 = 0 := hid 0 (by rw [abs_zero]; positivity)
  obtain ⟨L, hL, hroot⟩ := fixed_truth_translation_path_root hS hG (T := d)
    (fun x hx t => hn _ (hmem x hx _ (hbound t)))
    (fun x _ t ht => by simp [G, hη₀, hstop t ht])
  exact ⟨L, hL, fun x hx t ht => by simpa [G, hη₀, hid t ht] using hroot x hx t⟩

private theorem tailCarrier_maps {y R D d : ℝ} {χ : ℝ → ℝ}
    (hχ : ∀ x, χ x ∈ Icc 0 1) (hout : ∀ x, R ≤ dist x y → χ x = 0)
    (hmargin : d ≤ D - R) :
    ∀ x ∈ Icc (y - D) (y + D), ∀ t : ℝ, |t| ≤ d →
      x + t • χ x ∈ Icc (y - D) (y + D) := by
  intro x hx t ht
  by_cases h : R ≤ dist x y
  · simpa [hout x h] using hx
  · have hx' := abs_lt.mp (show |x - y| < R by simpa [Real.dist_eq] using lt_of_not_ge h)
    have hb : |t * χ x| ≤ d := by
      rw [abs_mul, abs_of_nonneg (hχ x).1]
      simpa using mul_le_mul ht (hχ x).2 (hχ x).1 ((abs_nonneg t).trans ht)
    change x + t * χ x ∈ Icc (y - D) (y + D)
    exact ⟨by linarith [(abs_le.mp hb).1, hx'.1], by linarith [(abs_le.mp hb).2, hx'.2]⟩

private theorem tail_root {y R D d : ℝ} {χ f : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hrange : ∀ x, χ x ∈ Icc 0 1)
    (hout : ∀ x, R ≤ dist x y → χ x = 0)
    (hd : 0 < d) (hmargin : d ≤ D - R) (hR : 0 < R)
    (hcarrier : Icc (y - D) (y + D) ⊆ Icc 0 1)
    (hf : ContDiffOn ℝ 2 f (Icc (y - D) (y + D))) (hn : ∀ x ∈ Icc 0 1, 0 ≤ f x) :
    ∃ L > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ d / 2 →
      |√(f (x + t * χ x)) - √(f x)| ≤ L * |t| := by
  have hab : y - D < y + D := by linarith
  obtain ⟨g, hg, he⟩ := LEANWHIT.contDiff_extension_Icc hab hf
  have hmem := tailCarrier_maps hrange hout hmargin
  obtain ⟨L, hL, hroot⟩ := fixed_truth_translation_affine_root isCompact_Icc hg
    (fun x hx => he hx ▸ hn x (hcarrier hx)) hχ hd hmem
  refine ⟨L, hL, fun x _ t ht => ?_⟩
  by_cases h : R ≤ dist x y
  · simpa [hout x h] using mul_nonneg hL.le (abs_nonneg t)
  · have hh := abs_lt.mp (show |x - y| < R by simpa [Real.dist_eq] using lt_of_not_ge h)
    have hx : x ∈ Icc (y - D) (y + D) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hm : x + t * χ x ∈ Icc (y - D) (y + D) :=
      hmem x hx t (ht.trans (by linarith))
    simpa only [smul_eq_mul, he hx, he hm] using hroot x hx t ht

private theorem translation_triangle_compact : IsCompact (closedTriangle (0 : ℝ) 1) := by
  have he : closedTriangle 0 1 =
      (Icc 0 1 ×ˢ Icc 0 1) ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
    ext p
    simp only [closedTriangle, mem_setOf_eq, mem_inter_iff, mem_prod, and_assoc]
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

/-- Derive all three uniform square-root drift bounds from the smooth
mixed design of Theorem 3. The same coordinate map serves every mark. -/
theorem fixed_truth_translation_density_drifts {μ : LEANMIX.Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ r > 0, ∃ R > r, 0 < y - R ∧ y + R < 1 ∧
    ∃ ε > 0, ∃ B > 0, ∃ L > 0, ∀ σ : ℝ, |σ| ≤ ε →
      ∃ ψ : ℝ ≃o ℝ, ContDiff ℝ ∞ (ψ : ℝ → ℝ) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
        (∀ x, dist x y ≤ r → ψ x = x + σ) ∧
        (∀ x, R ≤ dist x y → ψ x = x) ∧
        (∀ x, |ψ x - x| ≤ |σ|) ∧
        (∀ x, |deriv ψ x - 1| ≤ B * |σ|) ∧ B * |σ| ≤ 1 / 2 ∧
        (∀ t u, |(ψ u - ψ t) - (u - t)| ≤ B * |σ| * |u - t|) ∧
        (∀ x ∈ Icc 0 1, |√(s₀ (ψ x)) - √(s₀ x)| ≤ L * |σ|) ∧
        (∀ x ∈ Icc 0 1, |√(s₁ (ψ x)) - √(s₁ x)| ≤ L * |σ|) ∧
        (∀ p ∈ closedTriangle 0 1, |√(J (ψ p.1, ψ p.2)) - √(J p)| ≤ L * |σ|) := by
  obtain ⟨U₀, hU₀, hlocal₀⟩ := h₀.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₁, hU₁, hlocal₁⟩ := h₁.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU₀ hU₁)
  let D := min (ρ / 2) (min (y / 2) ((1 - y) / 2))
  have hD : 0 < D := lt_min (by positivity) (lt_min (half_pos hy.1) (half_pos (sub_pos.mpr hy.2)))
  have hDρ : D ≤ ρ / 2 := min_le_left ..
  have hDy : D ≤ y / 2 := (min_le_right ..).trans (min_le_left ..)
  have hD₁y : D ≤ (1 - y) / 2 := (min_le_right ..).trans (min_le_right ..)
  have hsub : Icc (y - D) (y + D) ⊆ U₀ ∩ U₁ := by
    rw [← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball (by linarith)).trans hρsub
  have hcarrier : Icc (y - D) (y + D) ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  let R := D / 2
  let r := R / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  have hleft : 0 < y - R := by dsimp [R]; linarith [hy.1]
  have hright : y + R < 1 := by dsimp [R]; linarith [hy.2]
  obtain ⟨B, hB, χ, hχ, hχrange, hψ⟩ :=
    fixed_truth_translation_exists hr hrR hleft hright
  have hn₀ := hμ.2.2.2.1
  have hn₁ := hμ.2.2.2.2.1
  have hJ := hμ.2.2.2.2.2.1
  have hnJ := hμ.2.2.2.2.2.2.1
  let d := min (D - R) (1 / (2 * B))
  have hd : 0 < d := lt_min (by dsimp [R]; linarith) (by positivity)
  have hmargin : d ≤ D - R := min_le_left ..
  have htimes {t : ℝ} (ht : |t| ≤ d) : |t| * B ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right (ht.trans (min_le_right (D - R) _)) hB.le
    convert h using 1
    field_simp
  have hout (x : ℝ) (hx : R ≤ dist x y) : χ x = 0 := by
    let t := d / 2
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨ψ, hψeq, _, _, _, _, hstay, _⟩ :=
      hψ t (htimes (by rw [abs_of_pos ht]; dsimp [t]; linarith))
    have he := (hψeq x).symm.trans (hstay x hx)
    exact (mul_eq_zero.mp (add_eq_left.mp he)).resolve_left ht.ne'
  have hχ' : ContDiff ℝ 2 χ := contDiff_infty.mp hχ 2
  obtain ⟨L₀, hL₀, hroot₀⟩ :=
    tail_root hχ' hχrange hout hd hmargin hR hcarrier (hlocal₀.mono (hsub.trans inter_subset_left)) hn₀
  obtain ⟨L₁, hL₁, hroot₁⟩ :=
    tail_root hχ' hχrange hout hd hmargin hR hcarrier (hlocal₁.mono (hsub.trans inter_subset_right)) hn₁
  obtain ⟨G, hG, he⟩ := LEANWHIT.contDiff_extension_triangle zero_lt_one hJ
  let v (p : ℝ × ℝ) := (χ p.1, χ p.2)
  have hv : ContDiff ℝ 2 v := (hχ'.comp contDiff_fst).prodMk (hχ'.comp contDiff_snd)
  have hmem (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) (t : ℝ) (ht : |t| ≤ d) :
      p + t • v p ∈ closedTriangle 0 1 := by
    obtain ⟨ψ, hψeq, _, hzero, hone, _⟩ := hψ t (htimes ht)
    have hψunit {x : ℝ} (hx : x ∈ Icc 0 1) : ψ x ∈ Icc 0 1 :=
      ⟨hzero ▸ ψ.monotone hx.1, hone ▸ ψ.monotone hx.2⟩
    have hp' : (ψ p.1, ψ p.2) ∈ closedTriangle 0 1 :=
      ⟨hψunit hp.1, hψunit hp.2.1, ψ.monotone hp.2.2⟩
    rw [hψeq, hψeq] at hp'
    exact hp'
  obtain ⟨LJ, hLJ, hrootJ⟩ := fixed_truth_translation_affine_root translation_triangle_compact hG
    (fun p hp => (he hp).symm ▸ hnJ p hp) hv hd hmem
  let L := max (max L₀ L₁) LJ
  have hL₀' : L₀ ≤ L := (le_max_left ..).trans (le_max_left ..)
  have hL₁' : L₁ ≤ L := (le_max_right ..).trans (le_max_left ..)
  refine ⟨r, hr, R, hrR, hleft, hright, d / 2, by positivity, B, hB, L, hL₀.trans_le hL₀', ?_⟩
  intro σ hσ
  have hσd : |σ| ≤ d := hσ.trans (by linarith)
  obtain ⟨ψ, hψeq, hψsmooth, hzero, hone, hlin, hstay, hdisp, hderiv, hgap⟩ :=
    hψ σ (htimes hσd)
  refine ⟨ψ, hψsmooth, hzero, hone, hlin, hstay, hdisp, hderiv, ?_, hgap, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact htimes hσd
  · intro x hx
    rw [hψeq]
    exact (hroot₀ x hx σ hσ).trans (mul_le_mul_of_nonneg_right hL₀' (abs_nonneg σ))
  · intro x hx
    rw [hψeq]
    exact (hroot₁ x hx σ hσ).trans (mul_le_mul_of_nonneg_right hL₁' (abs_nonneg σ))
  · intro p hp
    have hpψ : (ψ p.1, ψ p.2) = p + σ • v p := by rw [hψeq, hψeq]; rfl
    have hb := hrootJ p hp σ hσ
    rw [he (hmem p hp σ hσd), he hp] at hb
    rw [hpψ]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg σ))

/-- Pointwise comparison of the three marked square-root densities,
including the Jacobian factors of the forward change of coordinates. -/
theorem fixed_truth_translation_marked_drifts {μ : LEANMIX.Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (h₀ : ContDiffAt ℝ 2 s₀ y) (h₁ : ContDiffAt ℝ 2 s₁ y) :
    ∃ r > 0, ∃ ε > 0, ∃ C > 0, ∀ σ : ℝ, |σ| ≤ ε →
      ∃ ψ : ℝ ≃o ℝ, ContDiff ℝ ∞ (ψ : ℝ → ℝ) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
        (∀ x, dist x y ≤ r → ψ x = x + σ) ∧ (∀ x, 0 < deriv ψ x) ∧
        (∀ x ∈ Icc 0 1,
          |√(s₀ (ψ x) * (ψ x * deriv ψ x)) - √(s₀ x * x)| ≤ C * |σ|) ∧
        (∀ x ∈ Icc 0 1,
          |√(s₁ (ψ x) * ((1 - ψ x) * deriv ψ x)) - √(s₁ x * (1 - x))| ≤ C * |σ|) ∧
        (∀ p ∈ closedTriangle 0 1,
          |√(J (ψ p.1, ψ p.2) * ((ψ p.2 - ψ p.1) * (deriv ψ p.1 * deriv ψ p.2))) -
            √(J p * (p.2 - p.1))| ≤ C * |σ|) := by
  obtain ⟨r, hr, R, _, hleft, hright, ε, hε, B, hB, L, hL, hψ⟩ :=
    fixed_truth_translation_density_drifts hμ hy h₀ h₁
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.1.continuousOn
  obtain ⟨K₁, hK₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ.2.2.1.continuousOn
  obtain ⟨KJ, hKJ⟩ :=
    translation_triangle_compact.exists_bound_of_continuousOn hμ.2.2.2.2.2.1.continuousOn
  let K := max (max K₀ K₁) KJ
  have hK₀' : K₀ ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hK₁' : K₁ ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hb₀ x (hx : x ∈ Icc 0 1) : s₀ x ∈ Icc 0 K :=
    ⟨hμ.2.2.2.1 x hx, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK₀ x hx).trans hK₀')⟩
  have hb₁ x (hx : x ∈ Icc 0 1) : s₁ x ∈ Icc 0 K :=
    ⟨hμ.2.2.2.2.1 x hx, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hK₁ x hx).trans hK₁')⟩
  have hbJ (p : ℝ × ℝ) (hp : p ∈ closedTriangle 0 1) : J p ∈ Icc 0 K :=
    ⟨hμ.2.2.2.2.2.2.1 p hp,
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hKJ p hp).trans (le_max_right ..))⟩
  let m := min (y - R) (1 - (y + R))
  have hm : 0 < m := lt_min hleft (sub_pos.mpr hright)
  let A := max B m⁻¹
  have hA : 0 ≤ A := hB.le.trans (le_max_left ..)
  let C := 4 * L + √K * (4 * A + 3 * B)
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  refine ⟨r, hr, ε, hε, C, hC, fun σ hσ => ?_⟩
  obtain ⟨ψ, hsmooth, hzero, hone, hlin, hstay, hdisp, hderiv, hsmall, hgap,
    hroot₀, hroot₁, hrootJ⟩ := hψ σ hσ
  have hpositive x : 0 < deriv ψ x := by
    have h := (abs_le.mp ((hderiv x).trans hsmall)).1
    linarith
  have htails x (hx : x ∈ Icc 0 1) :
      |ψ x - x| ≤ A * |σ| * x ∧ |(1 - ψ x) - (1 - x)| ≤ A * |σ| * (1 - x) := by
    have h := fixed_truth_translation_tail_factors hm (min_le_left ..)
      (by dsimp [m]; linarith [min_le_right (y - R) (1 - (y + R))])
      (abs_nonneg σ) hstay hdisp hx
    have hscale : |σ| / m ≤ A * |σ| := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg σ)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hscale hx.1),
      h.2.trans (mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr hx.2))⟩
  have hgap' t u : |(ψ u - ψ t) - (u - t)| ≤ A * |σ| * |u - t| :=
    (hgap t u).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg σ)) (abs_nonneg _))
  obtain ⟨H₀, H₁, HJ⟩ := fixed_truth_translation_three_mark_roots hzero hone
    (abs_nonneg σ) hA hB.le (hsmall.trans (by norm_num)) hderiv hgap' htails
    hb₀ hb₁ (fun t ht u hu htu => hbJ (t,u) ⟨ht,hu,htu⟩)
    hroot₀ hroot₁ (fun t ht u hu htu => hrootJ (t,u) ⟨ht,hu,htu⟩)
  exact ⟨ψ, hsmooth, hzero, hone, hlin, hpositive, H₀, H₁, fun p hp => HJ p.1 hp.1 p.2 hp.2.1 hp.2.2⟩

#print axioms fixed_truth_translation_path_root
#print axioms fixed_truth_translation_affine_root
#print axioms fixed_truth_translation_density_drifts
#print axioms fixed_truth_translation_marked_drifts

end GW.LEANFULLB
