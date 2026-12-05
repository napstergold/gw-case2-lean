import GW.LEANJ4B.Boundary
import GW.LEANJ4C.Transfer
import GW.LEANL6.Cost

/-! Mean of the data-only dyadic count majorant for the quadratic remainder. -/

open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace GW.LEANJ4C

open LEANMIX LEANG1 LEANJ4B

/-- A parent and a remote band have length product at most `(u-l)*d`.
The middle-mark likelihood supplies another factor at most `3*d`. -/
theorem partner_band_count_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n : ℕ) {l u a b y d M : ℝ} (hlu : l ≤ u) (hd : 0 ≤ d)
    (hM : 0 ≤ M) (hwidth : b-a ≤ d)
    (hlocal : ∀ t ∈ Ioo l u, |t-y| ≤ d)
    (hband : ∀ v ∈ Icc a b, |v-y| ≤ 2*d)
    (hjM : ∀ p, j p ≤ M) :
    (∫⁻ w, shortCount (Ioo l u) (Icc a b) w ∂sampleLaw μ id n) ≤
      ENNReal.ofReal (6 * (n : ℝ) * M * (u-l) * d^2) := by
  let W := Ioo l u
  let B := Icc a b
  let A := (W ×ˢ B) ∪ (B ×ˢ W)
  let C := LEANH1.marked 1 A
  have hA : MeasurableSet A :=
    (measurableSet_Ioo.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Ioo)
  have hC : MeasurableSet C := LEANH1.measurableSet_marked hA
  have hvol : volume A ≤ 2 * (ENNReal.ofReal (u-l) * ENNReal.ofReal d) := by
    calc
      _ ≤ volume (W ×ˢ B) + volume (B ×ˢ W) := measure_union_le _ _
      _ = 2 * (ENNReal.ofReal (u-l) * ENNReal.ofReal (b-a)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
          show volume W = ENNReal.ofReal (u-l) from Real.volume_Ioo,
          show volume B = ENNReal.ofReal (b-a) from Real.volume_Icc]
        rw [mul_comm (ENNReal.ofReal (b-a)), two_mul]
      _ ≤ _ := by gcongr
  have hmass : observationLaw μ id C ≤
      (ENNReal.ofReal M * ENNReal.ofReal (3*d)) * (2 * (ENNReal.ofReal (u-l) * ENNReal.ofReal d)) := by
    change observationLaw μ id (LEANH1.marked 1 A) ≤ _
    rw [LEANH1.compact_marked_probability μ hj hμ 1 hA]
    simp only [one_ne_zero, if_false, if_true]
    calc
      _ ≤ ∫⁻ _ in A ∩ orderedTriangle 0 1, ENNReal.ofReal M * ENNReal.ofReal (3*d) := by
        apply setLIntegral_mono measurable_const
        rintro p ⟨hp,_⟩
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hjM p)) (ENNReal.ofReal_le_ofReal ?_)
        change p.2 - p.1 ≤ _
        rcases hp with hp | hp
        · linarith [(abs_le.mp (hlocal _ hp.1)).1, (abs_le.mp (hband _ hp.2)).2]
        · linarith [(abs_le.mp (hband _ hp.1)).1, (abs_le.mp (hlocal _ hp.2)).2]
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_left' ((measure_mono inter_subset_left).trans hvol) _
  let g : LEANG1.Observation → ℝ≥0∞ := C.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hC
  change (∫⁻ w, ∑ i, g (w i) ∂sampleLaw μ id n) ≤ _
  rw [lintegral_finset_sum (f := fun i (w : Sample n) => g (w i))
    Finset.univ (fun i _ => hg.comp (measurable_pi_apply i))]
  have hEach (i : Fin n) :
      (∫⁻ w, g (w i) ∂sampleLaw μ id n) = observationLaw μ id C := by
    rw [← lintegral_map hg (measurable_pi_apply i), (LEANH1.sample_iid μ n).2 i]
    simp [g, lintegral_indicator hC]
  simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_left' hmass _).trans_eq ?_
  have he : 6 * (n : ℝ) * M * (u-l) * d^2 =
      (n : ℝ) * ((M * (3*d)) * (2 * ((u-l) * d))) := by ring
  rw [he]
  simp only [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by positivity : 0 ≤ M*(3*d)), ENNReal.ofReal_mul hM,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (sub_nonneg.mpr hlu), ENNReal.ofReal_ofNat]

/-- The expected weighted count of the two bands at each retained distance
is `O(n * (u-l) * m * M / b)`, uniformly in the number of bands. -/
theorem dyadic_quadratic_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n K : ℕ) {l u y b m M J : ℝ} (hlu : l ≤ u) (hb : 0 < b)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (hlocal : ∀ t ∈ Ioo l u, |t-y| ≤ b) (hjJ : ∀ p, j p ≤ J) :
    let d (k : ℕ) := b * (2:ℝ)^k
    (∫⁻ w, ∑ k ∈ range K, ENNReal.ofReal (6*m*M / d k^3) *
      (shortCount (Ioo l u) (Icc (y+d k) (y+2*d k)) w +
       shortCount (Ioo l u) (Icc (y-2*d k) (y-d k)) w) ∂sampleLaw μ id n) ≤
      ENNReal.ofReal (144 * (n : ℝ) * J * (u-l) * m * M / b) := by
  dsimp only
  let d (k : ℕ) := b * (2:ℝ)^k
  let P (k : ℕ) := Icc (y+d k) (y+2*d k)
  let N (k : ℕ) := Icc (y-2*d k) (y-d k)
  let A := Ioo l u
  let c (k : ℕ) := ENNReal.ofReal (6*m*M / d k^3)
  have hd k : 0 < d k := by dsimp [d]; positivity
  have hbd k : b ≤ d k := by
    dsimp [d]
    exact le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
  have hwidth₀ := sub_nonneg.mpr hlu
  have hmeas (S : Set ℝ) (hS : MeasurableSet S) : Measurable (shortCount (n := n) A S) := by
    have hA : MeasurableSet A := measurableSet_Ioo
    have hmark := LEANH1.measurableSet_marked (i := 1) ((hA.prod hS).union (hS.prod hA))
    exact Finset.measurable_sum _ (fun i _ =>
      (measurable_const.indicator hmark).comp (measurable_pi_apply i))
  have hpM (k : ℕ) := hmeas (P k) measurableSet_Icc
  have hnM (k : ℕ) := hmeas (N k) measurableSet_Icc
  have hbound (k : ℕ) :
      (∫⁻ w, c k * (shortCount A (P k) w + shortCount A (N k) w) ∂sampleLaw μ id n) ≤
        ENNReal.ofReal ((72 * (n:ℝ) * J * (u-l) * m * M) * (1/d k)) := by
    have hp := partner_band_count_mean μ hj hμ n hlu
      (a := y+d k) (b := y+2*d k) (d := d k) (M := J)
      (hd k).le hJ (by linarith)
      (fun t ht => (hlocal t ht).trans (hbd k))
      (fun v hv => abs_le.mpr ⟨by linarith [hv.1, hd k], by linarith [hv.2]⟩) hjJ
    have hn := partner_band_count_mean μ hj hμ n hlu
      (a := y-2*d k) (b := y-d k) (d := d k) (M := J)
      (hd k).le hJ (by linarith)
      (fun t ht => (hlocal t ht).trans (hbd k))
      (fun v hv => abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2, hd k]⟩) hjJ
    rw [lintegral_const_mul _ ((hpM k).add (hnM k)), lintegral_add_left (hpM k)]
    refine (mul_le_mul_left' (add_le_add hp hn) _).trans_eq ?_
    have hd₀ := (hd k).le
    have hcost : 0 ≤ 6*m*M / d k^3 := by positivity
    have hmass : 0 ≤ 6 * (n : ℝ) * J * (u-l) * d k^2 := by positivity
    change ENNReal.ofReal (6*m*M / d k^3) * (_ + _) = _
    rw [← ENNReal.ofReal_add hmass hmass, ← ENNReal.ofReal_mul hcost]
    congr 1
    field_simp [(hd k).ne']
    ring
  change (∫⁻ w, ∑ k ∈ range K, c k * (shortCount A (P k) w + shortCount A (N k) w)
    ∂sampleLaw μ id n) ≤ _
  rw [lintegral_finset_sum _ (fun k _ => measurable_const.mul ((hpM k).add (hnM k)))]
  refine (sum_le_sum fun k _ => hbound k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    by have := (hd k).le; positivity), ← mul_sum]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left (LEANL6.dyadic_inverse_sum b hb K) (by positivity)).trans_eq (by ring)

private theorem mapped_partner_sum (data : List LEANSW.Observation) (W : Set ℝ) (t : ℝ)
    (f : ℝ → ℝ) :
    ((data.filterMap (cutPartner W t)).map f).sum =
      (data.map fun o => ((cutPartner W t o).map f).getD 0).sum := by
  induction data with
  | nil => simp
  | cons o rest ih => cases h : cutPartner W t o <;> simp [List.filterMap_cons,h,ih]

private theorem marked_of_cutPartner (O : LEANG1.Observation) {W B : Set ℝ} {t v : ℝ}
    (hv : v ∈ B)
    (h : v ∈ cutPartner W t ((LEANG2.observations (fun _ : Fin 1 => O))[0]'(by
      simp [LEANG2.observations]))) :
    O ∈ LEANH1.marked 1 ((W ×ˢ B) ∪ (B ×ˢ W)) := by
  classical
  obtain ⟨visits, mark⟩ := O
  simp only [LEANG2.observations, List.getElem_ofFn] at h
  fin_cases mark
  · change v ∈ cutPartner W t (.left (visits.val 0)) at h
    simp [cutPartner] at h
  · erw [show occupied visits (1 : Fin 3) = .inr (.inl (visits.val 0,visits.val 1)) from
      occupied_middle visits (0 : Fin 1)] at h
    change v ∈ cutPartner W t (.middle (visits.val 0) (visits.val 1)) at h
    by_cases ha : visits.val 0 ∈ W
    · by_cases hc : visits.val 0 ≤ t
      · have he : visits.val 1 = v := by simpa [cutPartner,ha,hc,eq_comm] using h
        exact ⟨rfl, Or.inl ⟨ha, by change visits.val _ ∈ B; rw [he]; exact hv⟩⟩
      · simp [cutPartner,ha,hc] at h
    · by_cases hb : visits.val 1 ∈ W ∧ visits.val 1 ≤ t
      · have he : visits.val 0 = v := by simpa [cutPartner,ha,hb,eq_comm] using h
        exact ⟨rfl, Or.inr ⟨by change visits.val _ ∈ B; rw [he]; exact hv,hb.1⟩⟩
      · simp [cutPartner,ha,hb] at h
  · erw [show occupied visits (2 : Fin 3) = .inr (.inr (visits.val 1)) from occupied_last visits] at h
    change v ∈ cutPartner W t (.right (visits.val 1)) at h
    simp [cutPartner] at h

/-- Every selected partner weight is charged to a dyadic parent count on
the same row. The cover may use overlapping band endpoints. -/
theorem quadratic_weights_le_counts {n : ℕ} (row : Sample n) (W : Set ℝ) (y t : ℝ)
    (K : ℕ) {b m M : ℝ} (hb : 0 < b) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hcover : ∀ v ∈ (LEANG2.observations row).filterMap (cutPartner W t),
      ∃ k ∈ range K, b * (2:ℝ)^k ≤ |v-y| ∧ |v-y| ≤ 2*(b * (2:ℝ)^k)) :
    let d (k : ℕ) := b * (2:ℝ)^k
    ENNReal.ofReal (((LEANG2.observations row).filterMap (cutPartner W t)).map
      (fun v => 6*m*M / |v-y|^3)).sum ≤
      ∑ k ∈ range K, ENNReal.ofReal (6*m*M / d k^3) *
        (shortCount W (Icc (y+d k) (y+2*d k)) row +
         shortCount W (Icc (y-2*d k) (y-d k)) row) := by
  classical
  let d (k : ℕ) := b * (2:ℝ)^k
  let P (k : ℕ) := Icc (y+d k) (y+2*d k)
  let N (k : ℕ) := Icc (y-2*d k) (y-d k)
  let A (k : ℕ) (i : Fin n) :=
    (LEANH1.marked 1 ((W ×ˢ P k) ∪ (P k ×ˢ W))).indicator (fun _ => (1 : ℝ≥0∞)) (row i)
  let B (k : ℕ) (i : Fin n) :=
    (LEANH1.marked 1 ((W ×ˢ N k) ∪ (N k ×ˢ W))).indicator (fun _ => (1 : ℝ≥0∞)) (row i)
  let g (i : Fin n) := cutPartner W t ((LEANG2.observations (fun _ : Fin 1 => row i))[0]'(by
    simp [LEANG2.observations]))
  let f (v : ℝ) := 6*m*M / |v-y|^3
  have hf (i : Fin n) : 0 ≤ ((g i).map f).getD 0 := by
    cases h : g i with
    | none => simp [h]
    | some v => simpa [h,f] using (show 0 ≤ 6*m*M / |v-y|^3 by positivity)
  dsimp only
  rw [mapped_partner_sum, LEANG2.observations, List.map_ofFn, List.sum_ofFn]
  change ENNReal.ofReal (∑ i, ((g i).map f).getD 0) ≤
    ∑ k ∈ range K, ENNReal.ofReal (6*m*M / d k^3) * (∑ i, A k i + ∑ i, B k i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
  simp_rw [← sum_add_distrib, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  cases hg : g i with
  | none => simp [hg]
  | some v =>
    have hmem : v ∈ (LEANG2.observations row).filterMap (cutPartner W t) := by
      refine List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, ?_⟩
      exact hg
    obtain ⟨k,hk,hlo,hhi⟩ := hcover v hmem
    change d k ≤ |v-y| at hlo
    change |v-y| ≤ 2*d k at hhi
    have hd : 0 < d k := by dsimp [d]; positivity
    have hA : 1 ≤ A k i + B k i := by
      rcases le_total y v with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        have hp : v ∈ P k := ⟨by linarith, by linarith⟩
        have hmark := marked_of_cutPartner (row i) hp (by change v ∈ g i; simp [hg])
        dsimp only [A]
        rw [indicator_of_mem hmark]
        exact le_self_add
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlo hhi
        have hn : v ∈ N k := ⟨by linarith, by linarith⟩
        have hmark := marked_of_cutPartner (row i) hn (by change v ∈ g i; simp [hg])
        dsimp only [B]
        rw [indicator_of_mem hmark]
        exact le_add_self
    calc
      _ = ENNReal.ofReal (f v) := by simp [hg]
      _ ≤ ENNReal.ofReal (6*m*M / d k^3) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
          (pow_pos hd _) (pow_le_pow_left₀ hd.le hlo _))
      _ ≤ ENNReal.ofReal (6*m*M / d k^3) * (A k i + B k i) := le_mul_of_one_le_right' hA
      _ ≤ _ := single_le_sum
        (f := fun j => ENNReal.ofReal (6*m*M / d j^3) * (A j i + B j i))
        (fun _ _ => zero_le _) hk

/-- The raw score on a buffered near band is a signed prefix up to the
same data-only quadratic counts whose mean is checked above. -/
theorem raw_score_quadratic_envelope {n : ℕ} (row : Sample n) (F : ℝ → ℝ)
    (x y r R s : ℝ) (K : ℕ) {b m M : ℝ}
    (hr : 0 ≤ r) (hb : 0 < b) (hm : 0 ≤ m) (hM : 0 ≤ M) (hw : |x-y| + m ≤ M)
    (hpartner : ∀ o ∈ LEANG2.observations row,
      ∀ v ∈ cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s) o,
      0 < |v-y| ∧ 4*M ≤ |v-y| ∧ |F v-v| ≤ m ∧
      ((v < x ∧ F v < x) ∨ (x < v ∧ x < F v)))
    (hcover : ∀ v ∈ (LEANG2.observations row).filterMap
      (cutPartner (Ioo (y-r*R) (y+r*R)) (y+r*s)),
      ∃ k ∈ range K, b * (2:ℝ)^k ≤ |v-y| ∧ |v-y| ≤ 2*(b * (2:ℝ)^k)) :
    let d (k : ℕ) := b * (2:ℝ)^k
    let W := Ioo (y-r*R) (y+r*R)
    let data := LEANG2.observations row
    let partners := data.filterMap (cutPartner W (y+r*s))
    ENNReal.ofReal |LEANG2.sampleScore data F x y r R s -
      LEANG2.sampleScore data id x y r R s -
      r * (partners.map (fun v => (F v-v) / |v-y|^2)).sum| ≤
      ENNReal.ofReal r * ∑ k ∈ range K, ENNReal.ofReal (6*m*M / d k^3) *
        (shortCount W (Icc (y+d k) (y+2*d k)) row +
         shortCount W (Icc (y-2*d k) (y-d k)) row) := by
  dsimp only
  have h := ENNReal.ofReal_le_ofReal
    (raw_score_linearization (LEANG2.observations row) F x y r R s hr hm hw hpartner)
  rw [ENNReal.ofReal_mul hr] at h
  exact h.trans (mul_le_mul_left' (quadratic_weights_le_counts row _ y _ K hb hm hM hcover) _)

#print axioms partner_band_count_mean
#print axioms dyadic_quadratic_mean
#print axioms quadratic_weights_le_counts
#print axioms raw_score_quadratic_envelope

end GW.LEANJ4C
