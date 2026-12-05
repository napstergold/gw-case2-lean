import GW.LEANPEEL2.Population
import GW.LEANHALV2.Exterior
import GW.LEANUNIF.Energy

/-! Freeze the population correction on each of the two halving annuli. -/

open Filter MeasureTheory Set
open scoped BigOperators

namespace GW.LEANHALV2

open LEANG1 LEANMIX LEANBRK LEANFBALL LEANFBALL2 LEANPEEL LEANPEEL2 FG_GWC4 LEANQR LEANTERM

noncomputable section

private theorem visit_ne_endpoint (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 J) (upper : Bool) (x : ℝ) :
    ∀ᵐ o ∂observationLaw μ id, (visits upper o).1 ≠ x := by
  cases upper
  · simpa only [visits_false] using observation_no_endpoint μ hμ 0 x
  · simpa only [visits_true] using observation_no_endpoint μ hμ 1 x

private def clippedLevel (y Δ t : ℝ) : ℝ :=
  min (y+2*Δ) (max (y-2*Δ) (comparisonLevel y Δ t))

private theorem clippedLevel_eq {y Δ t : ℝ} (ht : t ∈ comparisonWindow y Δ) :
    clippedLevel y Δ t = comparisonLevel y Δ t := by
  change y-Δ/8 ≤ t ∧ t < y+3*Δ at ht
  unfold clippedLevel comparisonLevel
  rw [max_eq_right (by linarith [ht.1,ht.2]), min_eq_right (by linarith [ht.1,ht.2])]

private theorem cell_mean_cut (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 J)
    {y Δ c : ℝ} (hc : c ≤ y+3*Δ)
    (upper : Bool) (F : ℝ → ℝ) (V : Set ℝ) :
    (∫ o, cellScore upper (preliminaryPrefix y Δ c) V F (comparisonLevel y Δ) o
      ∂observationLaw μ id) =
    ∫ o, cellScore upper (Ioc (y-Δ/8) c) V F (clippedLevel y Δ) o
      ∂observationLaw μ id := by
  apply integral_congr_ae
  filter_upwards [visit_ne_endpoint μ hμ upper (y-Δ/8),
    visit_ne_endpoint μ hμ upper (y+3*Δ)] with o hleft hright
  let t := (visits upper o).1
  have hcut : t ∈ preliminaryPrefix y Δ c ↔ t ∈ Ioc (y-Δ/8) c := by
    change (y-Δ/8 ≤ t ∧ t < y+3*Δ) ∧ t ≤ c ↔ y-Δ/8 < t ∧ t ≤ c
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm hleft),h.2⟩,
      fun h => ⟨⟨h.1.le, lt_of_le_of_ne (h.2.trans hc) hright⟩,h.2⟩⟩
  have he : o ∈ eligible upper (preliminaryPrefix y Δ c) V ↔
      o ∈ eligible upper (Ioc (y-Δ/8) c) V := by
    dsimp only [t] at hcut
    simp only [eligible, mem_setOf_eq, mem_prod, hcut]
  unfold cellScore
  by_cases ho : o ∈ eligible upper (preliminaryPrefix y Δ c) V
  · rw [indicator_of_mem ho, indicator_of_mem (he.mp ho), clippedLevel_eq ho.2.1.1]
  · rw [indicator_of_not_mem ho, indicator_of_not_mem (mt he.mpr ho)]

/-- The signed means of one clipped dyadic zone equal the signed radial tilt
times the true cut length, up to the predecessor's linearization bound.
The actual preliminary prefix includes its left endpoint, whose population
mass vanishes. The sample prefix itself is never changed. -/
theorem preliminary_band_population_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ L*dist p q)
    {y Δ c a B m : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (ha : 0 < a) (haB : a ≤ B) (hm : 0 ≤ m) (hbuf : 8*(3*Δ+m) ≤ a)
    (hy₀ : 0 < y-B) (hy₁ : y+B < 1) (N : ℕ) (hN : B ≤ FG_GWC2.dyad a N)
    {F : ℝ → ℝ} (hF : Measurable F)
    (hball : ∀ v, |v-y| ≤ B → |F v-v| ≤ m) :
    let P := observationLaw μ id
    let means (upper : Bool) := ∑ k : Fin N, ∫ o,
      cellScore upper (preliminaryPrefix y Δ c) (partnerBand upper y a B k)
        F (comparisonLevel y Δ) o ∂P
    let len := c-(y-Δ/8)
    |means false + means true -
        len * LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) B a| ≤
      2*(12*m*(3*Δ+m)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*m/a) := by
  intro P means len
  have hlev (t : ℝ) : |clippedLevel y Δ t-y| ≤ 3*Δ := by
    unfold clippedLevel
    have hlo := le_min (show y-2*Δ ≤ y+2*Δ by linarith)
      (le_max_left (y-2*Δ) (comparisonLevel y Δ t))
    have hhi := min_le_left (y+2*Δ) (max (y-2*Δ) (comparisonLevel y Δ t))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw : Measurable (clippedLevel y Δ) := by
    unfold clippedLevel comparisonLevel
    exact measurable_const.min (measurable_const.max ((measurable_id.add measurable_const).div_const _))
  dsimp only [means, len, P]
  simp_rw [cell_mean_cut μ hμ hc.2]
  exact clipped_middle_tilt μ hJ hμ hM hL hJ₀ hJM hreg (l := y-Δ/8) (t := c)
      (by linarith [hc.1]) (show y-3*Δ ≤ y-Δ/8 by linarith) hc.2 ha haB hm hbuf
      hy₀ hy₁ N hN hF hw hlev (fun v hv => hball v hv.2)

/-- Transfer the buffered far-partner envelope to the actual cut. Only the
marked-law weighted error on the far cell enters this lower bound. -/
theorem preliminary_remote_lower (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : ValidCDF F)
    {y Δ c D m U ℓ : ℝ} (hΔ : 0 < Δ) (hD : 0 < D)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (hm : 0 ≤ m) (hbuf : 8*(2*Δ+m) ≤ D)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U) (upper : Bool)
    (herr : (∫ o in eligible upper (preliminaryPrefix y Δ c) (LEANPEEL2.exterior upper y D),
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id) ≤ ℓ) :
    -(((7*D/8)^2)⁻¹*(2*Real.sqrt (U*(n*ℓ))+5*U+n*ℓ)) ≤
      ∑ i, cellScore upper (preliminaryPrefix y Δ c) (LEANPEEL2.exterior upper y D)
        F (comparisonLevel y Δ) (row i) := by
  let P := observationLaw μ id
  letI := observationLaw_probability μ validCDF_id
  let S := preliminaryPrefix y Δ c
  let V := LEANPEEL2.exterior upper y D
  let w := clippedLevel y Δ
  let lo := if upper then 0 else y+D-m
  let hi := if upper then y-D+m else 1
  have hS : S.OrdConnected := ordConnected_Ico.inter ordConnected_Iic
  have hV : V.OrdConnected := by
    cases upper
    · exact ordConnected_Ico
    · exact ordConnected_Ioc
  have hw : Monotone w := fun t v h =>
    min_le_min le_rfl (max_le_max le_rfl (by unfold comparisonLevel; linarith))
  have hlev (t : ℝ) : y-2*Δ ≤ w t ∧ w t ≤ y+2*Δ :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hband : ∀ v ∈ V, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi := by
    have hplus := hball (y+D) (by rw [add_sub_cancel_left, abs_of_pos hD])
    have hminus := hball (y-D) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hD])
    cases upper
    · intro v hv
      change y+D ≤ v ∧ v < 1 at hv
      exact remote_hull_above hF hplus hv (by linarith [hv.1])
    · intro v hv
      change 0 < v ∧ v ≤ y-D at hv
      exact remote_hull_below hF hminus hv (by linarith [hv.2])
  have hgap : ∀ t v, v ∈ Icc lo hi → 7*D/8 ≤ |w t-v| := by
    intro t v hv
    have h := hlev t
    cases upper
    · change y+D-m ≤ v ∧ v ≤ 1 at hv
      rw [abs_sub_comm]
      exact (show 7*D/8 ≤ v-w t by linarith [h.2,hv.1]).trans (le_abs_self _)
    · change 0 ≤ v ∧ v ≤ y-D+m at hv
      exact (show 7*D/8 ≤ w t-v by linarith [h.1,hv.2]).trans (le_abs_self _)
  have hlohi : lo ≤ hi := by cases upper <;> dsimp [lo,hi] <;> linarith
  have hlen : hi-lo ≤ 1 := by cases upper <;> dsimp [lo,hi] <;> linarith
  have hg : 0 < 7*D/8 := by positivity
  have hs := centered_remote P row hU hrect upper hS hV hF.1 hw hg hlohi hlen hgap hband
  have hmean := remote_mean_le P n upper hS.measurableSet hV.measurableSet hF.1.measurable
    hw.measurable hg hgap hband
  have hb := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) n)
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hU)
  have hx : cellScore upper S V F (comparisonLevel y Δ) = cellScore upper S V F w := by
    funext o
    unfold cellScore
    by_cases ho : o ∈ eligible upper S V
    · have heq : w (visits upper o).1 = comparisonLevel y Δ (visits upper o).1 :=
        clippedLevel_eq ho.2.1.1
      rw [indicator_of_mem ho, indicator_of_mem ho, heq]
    · rw [indicator_of_not_mem ho, indicator_of_not_mem ho]
  change _ ≤ ∑ i, cellScore upper S V F (comparisonLevel y Δ) (row i)
  rw [hx]
  unfold LEANEMP.centeredCount at hs
  have h₁ := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2*((7*D/8)^2)⁻¹ by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ ((7*D/8)^2)⁻¹ by positivity)
  linarith only [neg_le_of_abs_le hs, neg_le_of_abs_le hmean, h₁, h₂]

/-- The coarse-buffer far-cell error is controlled by the compact
visit-weighted fitting ball. Enlarge the active prefix only in the
nonnegative population integral, leaving the actual signed sum intact. -/
theorem preliminary_remote_energy (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {A : ℝ} (hA : 0 < A) (hJM : ∀ p ∈ LEANUNIF.closedTriangle, J p ≤ A)
    (hLip : ∀ p ∈ LEANUNIF.closedTriangle, ∀ q ∈ LEANUNIF.closedTriangle,
      |J p-J q| ≤ A*dist p q)
    {F : ℝ → ℝ} (hF : ValidCDF F) {E : ℝ}
    (hE : weightedError (LEANJ4A.twoVisitDesign μ) F ≤ E)
    {y Δ c D : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ)) (upper : Bool) :
    (∫ o in eligible upper (preliminaryPrefix y Δ c) (LEANPEEL2.exterior upper y D),
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id) ≤
      Real.sqrt (4*A)*(13*Δ/4)*E := by
  let P := observationLaw μ id
  letI := observationLaw_probability μ validCDF_id
  let V := LEANPEEL2.exterior upper y D
  let f (o : Observation) := |F (visits upper o).2 - (visits upper o).2|
  have hf : Integrable f P := by
    apply (integrable_const (1:ℝ)).mono'
      (((hF.1.measurable.comp (measurable_visits upper).snd).sub
        (measurable_visits upper).snd).abs.aestronglyMeasurable)
    apply ae_of_all
    intro o
    let v := (visits upper o).2
    have hv : v ∈ Ioo (0:ℝ) 1 := by
      cases upper
      · exact (visitPair_mem_Ioo o.1).2
      · exact (visitPair_mem_Ioo o.1).1
    rw [Real.norm_eq_abs, abs_abs]
    change |F v-v| ≤ (1:ℝ)
    exact abs_le.mpr ⟨by linarith [hv.2,(hF.2 v hv).1],by linarith [hv.1,(hF.2 v hv).2]⟩
  have hV : MeasurableSet V := by
    cases upper
    · exact measurableSet_Ico
    · exact measurableSet_Ioc
  obtain ⟨hLp,hNorm⟩ := LEANUNIF.remote_energy_of_weighted_ball μ hJ hμ hA.le hJM hF hE
  have hE₀ : 0 ≤ E := (Real.sqrt_nonneg _).trans hNorm
  have h := marked_remote_error_of_energy μ hJ hμ upper
    (l := y-Δ/4) (t := c) (by linarith [hc.1]) (Real.sqrt_nonneg (4*A))
    hV hF (fun _ hp => LEANUNIF.row_domination hJ hA hJM hLip upper hp) hLp hNorm
  refine (setIntegral_mono_set hf.integrableOn (ae_of_all _ fun o => abs_nonneg _) ?_).trans
    (h.trans ?_)
  · apply ae_of_all
    intro o ho
    exact ⟨ho.1,⟨by linarith [ho.2.1.1.1],ho.2.1.2⟩,ho.2.2⟩
  · have hlen : c-(y-Δ/4) ≤ 13*Δ/4 := by linarith [hc.2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlen (Real.sqrt_nonneg _)) hE₀

private theorem tilt_integrable {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {M : ℝ}
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M) {F : ℝ → ℝ} (hF : ValidCDF F)
    {y a B : ℝ} (ha : 0 < a) (haB : a ≤ B) (hy₀ : 0 < y-B) (hy₁ : y+B < 1) :
    IntervalIntegrable (fun v => LEANTILT.foldedRow (symmetricRow J) F y v/v) volume a B := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le haB]
  let x (v : ℝ) := y+v
  let z (v : ℝ) := y-v
  have hx : Measurable x := measurable_const.add measurable_id
  have hz : Measurable z := measurable_const.sub measurable_id
  have hrow (f : ℝ → ℝ) (hf : Measurable f) : Measurable (fun v => symmetricRow J y (f v)) :=
    hJ.comp ((measurable_const.min hf).prodMk (measurable_const.max hf))
  have hmeas : Measurable (fun v => LEANTILT.foldedRow (symmetricRow J) F y v/v) :=
    (((hrow x hx).mul ((hF.1.measurable.comp hx).sub hx)).add
      ((hrow z hz).mul ((hF.1.measurable.comp hz).sub hz))).div measurable_id
  apply (integrable_const (2*M/a)).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := a) (b := B))]
    with v hv
  have hv₀ := ha.trans_le hv.1
  have hy : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hxv : x v ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [x]; linarith [hv.2],by dsimp [x]; linarith [hv.2]⟩
  have hzv : z v ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [z]; linarith [hv.2],by dsimp [z]; linarith [hv.2]⟩
  have h₁ := hJM (y,x v) ⟨hy,hxv,by dsimp [x]; linarith⟩
  have h₂ := hJM (z v,y) ⟨hzv,hy,by dsimp [z]; linarith⟩
  have hf (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : |F t-t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ht.2,(hF.2 t ht).1],by linarith [ht.1,(hF.2 t ht).2]⟩
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hv₀]
  change |symmetricRow J y (x v)*(F (x v)-x v) + symmetricRow J y (z v)*(F (z v)-z v)|/v ≤ _
  unfold symmetricRow
  rw [min_eq_left (show y ≤ x v by dsimp [x]; linarith), max_eq_right (show y ≤ x v by dsimp [x]; linarith),
    min_eq_right (show z v ≤ y by dsimp [z]; linarith), max_eq_left (show z v ≤ y by dsimp [z]; linarith)]
  have hnum : |J (y,x v)*(F (x v)-x v)+J (z v,y)*(F (z v)-z v)| ≤ 2*M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hx' := mul_le_mul h₁ (hf _ hxv) (abs_nonneg _) ((abs_nonneg _).trans h₁)
    have hz' := mul_le_mul h₂ (hf _ hzv) (abs_nonneg _) ((abs_nonneg _).trans h₂)
    linarith only [hx',hz']
  exact (div_le_div_of_nonneg_right hnum hv₀.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum) ha hv.1)

/-- The two fitted zones consume a single signed annular budget at the
retained radius. Their respective nonlinear errors are paid separately. -/
theorem preliminary_two_annuli_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ L*dist p q)
    {y Δ c b d D m : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D) (hm : 0 ≤ m)
    (hbuf : 32*Δ ≤ b) (hbuf' : 8*(3*Δ+m) ≤ d)
    (hy₀ : 0 < y-D) (hy₁ : y+D < 1)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    {F : ℝ → ℝ} (hF : ValidCDF F)
    (hlocal : ∀ v, |v-y| ≤ d → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ m) :
    let P := observationLaw μ id
    let S := preliminaryPrefix y Δ c
    let w := comparisonLevel y Δ
    let mean (upper : Bool) :=
      (∑ j : Fin K, ∫ o, cellScore upper S (partnerBand upper y b d j) F w o ∂P) +
        (∑ j : Fin H, ∫ o, cellScore upper S (partnerBand upper y d D j) F w o ∂P)
    let len := c-(y-Δ/8)
    let cost a e := 2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((L+M)*(3*Δ)*e/a)
    |mean false + mean true -
      len*LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b| ≤ cost b Δ + cost d m := by
  intro P S w mean len cost
  have hd := hb.trans_le hbd
  have h₁ := preliminary_band_population_tilt μ hJ hμ hM hL hJ₀ hJM hreg hΔ hc
    hb hbd hΔ.le (by linarith) (by linarith) (by linarith) K hK hF.1.measurable hlocal
  have h₂ := preliminary_band_population_tilt μ hJ hμ hM hL hJ₀ hJM hreg hΔ hc
    hd hdD hm hbuf' hy₀ hy₁ H hH hF.1.measurable hcoarse
  have hTilt :
      LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) d b +
        LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D d =
        LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b :=
    intervalIntegral.integral_add_adjacent_intervals
      (tilt_integrable hJ hJM hF hb hbd (by linarith) (by linarith))
      (tilt_integrable hJ hJM hF hd hdD hy₀ hy₁)
  rw [← hTilt]
  dsimp only [mean,cost,P,S,w,len]
  dsimp only at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩

/-- The full exterior score follows from one signed tilt bound and the
explicit sum of the centered, frozen-population and far-cell costs. -/
theorem fittedExterior_of_sharp_tilt (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM : 0 < M) (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ LEANUNIF.closedTriangle, J p ≤ M)
    (hLip : ∀ p ∈ LEANUNIF.closedTriangle, ∀ q ∈ LEANUNIF.closedTriangle, |J p-J q| ≤ M*dist p q)
    {n : ℕ} {row : Sample n} {F : ℝ → ℝ} (hF : ValidCDF F)
    {y Δ c b d D m U E τ budget : ℝ} (hΔ : 0 < Δ) (hc : c ∈ Icc y (y+3*Δ))
    (hb : 32*Δ ≤ b) (hbd : b ≤ d) (hdD : d ≤ D) (hm : 0 ≤ m)
    (hbuf : 8*(3*Δ+m) ≤ d) (hyl : 0 < y-D) (hyu : y+D < 1)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    (hU : 0 ≤ U) (hrect : RectangleCounts (observationLaw μ id) row U)
    (hlocal : ∀ v, |v-y| ≤ d → |F v-v| ≤ Δ)
    (hcoarse : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hE : weightedError (LEANJ4A.twoVisitDesign μ) F ≤ E)
    (hTilt : |LEANTILT.radialTilt (LEANTILT.foldedRow (symmetricRow J) F y) D b| ≤ τ) :
    let len := c-(y-Δ/8)
    let pop a e := 2*(12*e*(3*Δ+e)*(3*M*len)/a)+2*len*((M+M)*(3*Δ)*e/a)
    let ℓ := Real.sqrt (4*M)*(13*Δ/4)*E
    let far := ((7*D/8)^2)⁻¹*(2*Real.sqrt (U*(n*ℓ))+5*U+n*ℓ)
    let centered a e := 11*Real.sqrt (U*e*n*(10*M*Δ)/a)+18*U/a
    n*(len*τ+pop b Δ+pop d m)+2*far+2*centered b Δ+2*centered d m ≤ budget →
    -budget ≤ fittedExterior row F y Δ b c := by
  intro len pop ℓ far centered hbudget
  have hsub : orderedTriangle 0 1 ⊆ LEANUNIF.closedTriangle := fun _ hp =>
    ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2.1,hp.2.2.le⟩
  have hcut : 0 < b := by linarith
  have houter := (hcut.trans_le hbd).trans_le hdD
  have hfit := fittedExterior_lower_of_dyadic_budgets μ hJ hμ hM.le
    (fun p hp => hJM p (hsub hp)) hF.1 (c := c) hU hrect hΔ hm
    (show 24*Δ ≤ b by linarith) hbd hdD (show 8*(2*Δ+m) ≤ d by linarith)
    hlocal hcoarse K H hK hH (Pop := n*(len*τ+pop b Δ+pop d m)) (Far := 2*far)
  refine (neg_le_neg hbudget).trans (hfit ?_ ?_)
  · have h := preliminary_two_annuli_tilt μ hJ hμ hM.le hM.le hJ₀
      (fun p hp => by rw [abs_of_nonneg (hJ₀ p hp)]; exact hJM p (hsub hp))
      (fun p hp q hq => hLip p (hsub hp) q (hsub hq)) hΔ hc
      hcut hbd hdD hm hb hbuf hyl hyu K H hK hH hF hlocal hcoarse
    dsimp only at h ⊢
    have hlen : 0 ≤ len := by dsimp [len]; linarith [hc.1]
    have hτ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hTilt) hlen
    have h₁ := (abs_le.mp h).1
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
    have h₃ := mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [len,pop] at h₃ ⊢
    nlinarith only [h₂,h₃]
  · have hrect' : EligibleCounts (observationLaw μ id) row U := fun upper X Y hX hY =>
      eligible_count_of_rectangles (observationLaw μ id) row hrect upper hX hY
    have h (upper : Bool) := preliminary_remote_lower μ hF hΔ houter hyl hyu hm
      (show 8*(2*Δ+m) ≤ D by linarith) hcoarse hU hrect' upper
      (preliminary_remote_energy μ hJ hμ hM hJM hLip hF hE hΔ hc upper)
    have h₀ := h false
    have h₁ := h true
    change -far ≤ _ at h₀ h₁
    dsimp only
    linarith only [h₀,h₁]

#print axioms preliminary_band_population_tilt
#print axioms preliminary_remote_lower
#print axioms preliminary_remote_energy
#print axioms preliminary_two_annuli_tilt
#print axioms fittedExterior_of_sharp_tilt

end
end GW.LEANHALV2
