import GW.LEANANN2.Population
import GW.LEANANN2.Parents

open Set MeasureTheory
open GW.LEANG1

namespace GW.LEANANN3

/-- Every active middle term outside the two partner charts has either two
near endpoints or one local endpoint and one far endpoint. The cuts at
`8*s` and `D` stay in the same cells as in the empirical partition. -/
theorem complementary_middle_geometry {y s D : ℝ}
    (hs : 0 < s) {x v : ℝ}
    (hord : x < v)
    (hR : (x,v) ∉ (Icc (y-3*s) (y+3*s) ×ˢ Ioc (y+8*s) (y+D)) ∪
      (Ico (y-D) (y-8*s) ×ˢ Icc (y-3*s) (y+3*s))) :
    (x ∈ Icc (y-8*s) (y+8*s) ∧ v ∈ Icc (y-8*s) (y+8*s)) ∨
      (x ∈ Icc (y-3*s) (y+3*s) ∧ y+D < v) ∨
      (x < y-D ∧ v ∈ Icc (y-3*s) (y+3*s)) ∨
      (x ∉ Icc (y-3*s) (y+3*s) ∧ v ∉ Icc (y-3*s) (y+3*s)) := by
  by_cases hx : x ∈ Icc (y-3*s) (y+3*s)
  · by_cases hn : v ≤ y+8*s
    · exact Or.inl ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hx.1], hn⟩⟩
    · exact Or.inr (Or.inl ⟨hx, lt_of_not_ge fun h =>
        hR (Or.inl ⟨hx, lt_of_not_ge hn, h⟩)⟩)
  · by_cases hv : v ∈ Icc (y-3*s) (y+3*s)
    · by_cases hn : y-8*s ≤ x
      · exact Or.inl ⟨⟨hn, by linarith [hv.2]⟩,
          ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge fun h =>
          hR (Or.inr ⟨⟨h, lt_of_not_ge hn⟩, hv⟩), hv⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hx,hv⟩))

private theorem indicator_nonnegative {A : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ A.indicator f x := by
  by_cases h : x ∈ A <;> simp [h, hf]

/-- Bound an integral by a positive majorant on its domain and integrate
the majorant on the ambient product. The integrand can have either sign. -/
private theorem abs_setIntegral_le_majorant {T : Set (ℝ × ℝ)}
    (hT : MeasurableSet T) {f g : ℝ × ℝ → ℝ} (hg : Integrable g)
    (hn : ∀ p, 0 ≤ g p) (hfg : ∀ p ∈ T, |f p| ≤ g p) :
    |∫ p in T, f p| ≤ ∫ p, g p := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg.integrableOn
    ((ae_restrict_mem hT).mono fun p hp => by simpa [Real.norm_eq_abs] using hfg p hp)).trans
    (setIntegral_le_integral hg (Filter.Eventually.of_forall hn))

private theorem interval_indicator_int (a b : ℝ) (h : a ≤ b) :
    (∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x) = b-a := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
  simp [measureReal_def, Real.volume_Icc, sub_nonneg.mpr h]

/-- Instantiate the near, far and tail population estimates jointly.
The majorants are supported on literal products, so summing them needs
neither a sign assumption on the score nor any boundary exclusions. -/
theorem complementary_population_bound
    {y s D Δ E C K B M : ℝ} (hs : 0 < s)
    (hΔ : 0 ≤ Δ) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {J : ℝ × ℝ → ℝ} {F ψ ω : ℝ → ℝ}
    (hω : ∀ x, 0 ≤ ω x) (hωi : IntegrableOn ω (Icc 0 1))
    (hωE : (∫ x in Icc 0 1, ω x) ≤ E)
    (hJ : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ C)
    (hJwL : ∀ p ∈ orderedTriangle 0 1, |J p * (F p.1 - p.1)| ≤ K * ω p.1)
    (hJwR : ∀ p ∈ orderedTriangle 0 1, |J p * (F p.2 - p.2)| ≤ K * ω p.2)
    (he : ∀ t ∈ Icc (y-8*s) (y+8*s), |F t-t| ≤ Δ)
    (hnear : ∀ x v, |LEANTILT2.score ψ (F x) (F v)| ≤ M/s)
    (hl0 : ∀ t ∉ Icc (y-3*s) (y+3*s), LEANTILT2.score ψ 0 (F t) = 0)
    (hr0 : ∀ t ∉ Icc (y-3*s) (y+3*s), LEANTILT2.score ψ (F t) 1 = 0)
    (hm0 : ∀ t v, t ∉ Icc (y-3*s) (y+3*s) → v ∉ Icc (y-3*s) (y+3*s) →
      LEANTILT2.score ψ (F t) (F v) = 0)
    (hl : ∀ t ∈ Icc (y-3*s) (y+3*s), |LEANTILT2.score ψ 0 (F t)| ≤ B)
    (hr : ∀ t ∈ Icc (y-3*s) (y+3*s), |LEANTILT2.score ψ (F t) 1| ≤ B)
    (hfar : ∀ p ∈ orderedTriangle 0 1,
      (p.1 ∈ Icc (y-3*s) (y+3*s) ∧ y+D < p.2) ∨
      (p.1 < y-D ∧ p.2 ∈ Icc (y-3*s) (y+3*s)) →
      |LEANTILT2.score ψ (F p.1) (F p.2)| ≤ B) :
    let W := Icc (y-3*s) (y+3*s)
    let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
    let T := orderedTriangle 0 1
    let e := fun t => F t - t
    |((∫ p in T, J p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))) -
      (∫ p in T, J p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)) +
      (∫ p in T \ R, J p * (e p.2 - e p.1) * LEANTILT2.score ψ (F p.1) (F p.2))) / s| ≤
      512 * C * M * Δ + 24 * B * C * Δ + 12 * B * K * E := by
  dsimp only
  let W := Icc (y-3*s) (y+3*s)
  let N := Icc (y-8*s) (y+8*s)
  let I := Icc (0 : ℝ) 1
  let T := orderedTriangle 0 1
  let R := (W ×ˢ Ioc (y+8*s) (y+D)) ∪ (Ico (y-D) (y-8*s) ×ˢ W)
  let e (t : ℝ) := F t-t
  let w := W.indicator (fun _ => (1 : ℝ))
  let q := N.indicator (fun _ => (1 : ℝ))
  let i := I.indicator (fun _ => (1 : ℝ))
  let z := I.indicator (fun t => C*Δ + K*ω t)
  have hT : MeasurableSet T := (measurable_fst measurableSet_Ioo).inter
    ((measurable_snd measurableSet_Ioo).inter (measurableSet_lt measurable_fst measurable_snd))
  have hR : MeasurableSet R := (measurableSet_Icc.prod measurableSet_Ioc).union
    (measurableSet_Ico.prod measurableSet_Icc)
  have hw : Integrable w := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have hq : Integrable q := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have hi : Integrable i := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top))
  have hz : Integrable z := (integrable_indicator_iff measurableSet_Icc).2
    ((integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top)).add (hωi.const_mul K))
  have hwn : ∀ t, 0 ≤ w t := indicator_nonnegative fun _ => zero_le_one
  have hqn : ∀ t, 0 ≤ q t := indicator_nonnegative fun _ => zero_le_one
  have hin : ∀ t, 0 ≤ i t := indicator_nonnegative fun _ => zero_le_one
  have hzn : ∀ t, 0 ≤ z t := indicator_nonnegative fun t => add_nonneg (mul_nonneg hC hΔ) (mul_nonneg hK (hω t))
  have hwI : ∫ t, w t = 6*s := (interval_indicator_int _ _ (by linarith)).trans (by ring)
  have hqI : ∫ t, q t = 16*s := (interval_indicator_int _ _ (by linarith)).trans (by ring)
  have hiI : ∫ t, i t = 1 := by simp [i,I]
  have hzI : ∫ t, z t ≤ C*Δ + K*E := by
    rw [integral_indicator measurableSet_Icc,
      integral_add (integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top)) (hωi.const_mul K),
      setIntegral_const, smul_eq_mul, integral_const_mul]
    have hvol : volume.real I = 1 := by simp [I, measureReal_def, Real.volume_Icc]
    rw [hvol, one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hωE hK) _
  have hWn : W ⊆ N := fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have hprod (p : ℝ × ℝ) (hp : p ∈ T) : p.1 ∈ I ∧ p.2 ∈ I :=
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2.1⟩
  let left (p : ℝ × ℝ) := J p * (e p.1 * LEANTILT2.score ψ 0 (F p.1))
  let right (p : ℝ × ℝ) := J p * (e p.2 * LEANTILT2.score ψ (F p.2) 1)
  let mid (p : ℝ × ℝ) := J p * (e p.2-e p.1) * LEANTILT2.score ψ (F p.1) (F p.2)
  have hleft : |∫ p in T, left p| ≤ (6*s)*(B*C*Δ) := by
    have h := abs_setIntegral_le_majorant hT ((hw.mul_prod hi).const_mul (B*C*Δ))
      (fun p => mul_nonneg (by positivity) (mul_nonneg (hwn p.1) (hin p.2))) (f := left) ?_
    · rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, hwI, hiI, mul_one] at h
      exact h.trans_eq (mul_comm _ _)
    · intro p hp
      by_cases ht : p.1 ∈ W
      · simp only [left, abs_mul, w, i, indicator_of_mem ht, indicator_of_mem (hprod p hp).2,
          one_mul]
        have h := mul_le_mul (hJ p hp)
          (mul_le_mul (he _ (hWn ht)) (hl _ ht) (abs_nonneg _) hΔ)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC
        simpa only [e, mul_comm B C, mul_right_comm C B Δ, mul_assoc, mul_one] using h
      · simpa [left, hl0 _ ht] using mul_nonneg (show 0 ≤ B*C*Δ by positivity)
          (mul_nonneg (hwn p.1) (hin p.2))
  have hright : |∫ p in T, right p| ≤ (6*s)*(B*C*Δ) := by
    have h := abs_setIntegral_le_majorant hT ((hi.mul_prod hw).const_mul (B*C*Δ))
      (fun p => mul_nonneg (by positivity) (mul_nonneg (hin p.1) (hwn p.2))) (f := right) ?_
    · rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, hiI, hwI, one_mul] at h
      exact h.trans_eq (mul_comm _ _)
    · intro p hp
      by_cases ht : p.2 ∈ W
      · simp only [right, abs_mul, w, i, indicator_of_mem ht, indicator_of_mem (hprod p hp).1,
          one_mul]
        have h := mul_le_mul (hJ p hp)
          (mul_le_mul (he _ (hWn ht)) (hr _ ht) (abs_nonneg _) hΔ)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC
        simpa only [e, mul_comm B C, mul_right_comm C B Δ, mul_assoc, mul_one] using h
      · simpa [right, hr0 _ ht] using mul_nonneg (show 0 ≤ B*C*Δ by positivity)
          (mul_nonneg (hin p.1) (hwn p.2))
  let a := C*(2*Δ)*(M/s)
  let Q (p : ℝ × ℝ) := a*(q p.1*q p.2) + B*(w p.1*z p.2) + B*(z p.1*w p.2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hQ : Integrable Q := (((hq.mul_prod hq).const_mul a).add
    ((hw.mul_prod hz).const_mul B)).add ((hz.mul_prod hw).const_mul B)
  have hQn (p) : 0 ≤ Q p := by
    dsimp [Q]
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg (hqn _) (hqn _)))
      (mul_nonneg hB (mul_nonneg (hwn _) (hzn _)))) (mul_nonneg hB (mul_nonneg (hzn _) (hwn _)))
  have hmid : |∫ p in T \ R, mid p| ≤ a*(16*s*(16*s)) + 2*B*(6*s)*(C*Δ+K*E) := by
    refine (abs_setIntegral_le_majorant (hT.diff hR) hQ hQn ?_).trans ?_
    · intro p hp
      obtain ⟨hpT, hpR⟩ := hp
      rcases complementary_middle_geometry hs hpT.2.2 hpR with h | h | h | h
      · have hdiff : |e p.2-e p.1| ≤ 2*Δ := by
          linarith only [abs_sub (e p.2) (e p.1), he _ h.1, he _ h.2]
        have hbd : |mid p| ≤ a := by
          simp only [mid, abs_mul, a]
          exact mul_le_mul (mul_le_mul (hJ p hpT) hdiff (abs_nonneg _) hC)
            (hnear _ _) (abs_nonneg _) (by positivity)
        apply hbd.trans
        dsimp [Q]
        rw [show q p.1 = 1 from indicator_of_mem h.1 _, show q p.2 = 1 from indicator_of_mem h.2 _, mul_one, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg hB (mul_nonneg (hzn _) (hwn _))) |>.trans'
          (le_add_of_nonneg_right (mul_nonneg hB (mul_nonneg (hwn _) (hzn _))))
      · have hj : |J p * e p.1| ≤ C*Δ := by
          rw [abs_mul]
          exact mul_le_mul (hJ p hpT) (he _ (hWn h.1)) (abs_nonneg _) hC
        have hbd : |mid p| ≤ B*(w p.1*z p.2) := by
          rw [show w p.1 = 1 from indicator_of_mem h.1 _,
            show z p.2 = C*Δ+K*ω p.2 from indicator_of_mem (hprod p hpT).2 _, one_mul]
          simp only [mid, mul_sub, abs_mul]
          exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hJwR p hpT) hj))
            (hfar p hpT (Or.inl h)) (abs_nonneg _)
            (add_nonneg (mul_nonneg hK (hω _)) (mul_nonneg hC hΔ))).trans_eq (by ring)
        exact hbd.trans ((le_add_of_nonneg_left (mul_nonneg ha (mul_nonneg (hqn _) (hqn _)))).trans
          (le_add_of_nonneg_right (mul_nonneg hB (mul_nonneg (hzn _) (hwn _)))))
      · have hj : |J p * e p.2| ≤ C*Δ := by
          rw [abs_mul]
          exact mul_le_mul (hJ p hpT) (he _ (hWn h.2)) (abs_nonneg _) hC
        have hbd : |mid p| ≤ B*(z p.1*w p.2) := by
          rw [show w p.2 = 1 from indicator_of_mem h.2 _,
            show z p.1 = C*Δ+K*ω p.1 from indicator_of_mem (hprod p hpT).1 _, mul_one]
          simp only [mid, mul_sub, abs_mul]
          exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hj (hJwL p hpT)))
            (hfar p hpT (Or.inr h)) (abs_nonneg _)
            (add_nonneg (mul_nonneg hC hΔ) (mul_nonneg hK (hω _)))).trans_eq (by ring)
        exact hbd.trans (le_add_of_nonneg_left (add_nonneg
          (mul_nonneg ha (mul_nonneg (hqn _) (hqn _))) (mul_nonneg hB (mul_nonneg (hwn _) (hzn _)))))
      · simpa [mid, hm0 _ _ h.1 h.2] using hQn p
    · rw [Measure.volume_eq_prod]
      have haI := (hq.mul_prod hq).const_mul a
      have hwzI := (hw.mul_prod hz).const_mul B
      have hzwI := (hz.mul_prod hw).const_mul B
      have heq : (∫ p, Q p ∂(volume.prod volume)) =
          a*((∫ t, q t)*(∫ t, q t)) + B*((∫ t, w t)*(∫ t, z t)) +
          B*((∫ t, z t)*(∫ t, w t)) := by
        calc
          _ = ((∫ p : ℝ × ℝ, a*(q p.1*q p.2) ∂(volume.prod volume)) +
              (∫ p : ℝ × ℝ, B*(w p.1*z p.2) ∂(volume.prod volume))) +
              (∫ p : ℝ × ℝ, B*(z p.1*w p.2) ∂(volume.prod volume)) :=
            (integral_add (haI.add hwzI) hzwI).trans
              (congrArg (fun x => x + ∫ p : ℝ × ℝ, B*(z p.1*w p.2) ∂(volume.prod volume))
                (integral_add haI hwzI))
          _ = _ := by simp only [integral_const_mul, integral_prod_mul]
      rw [heq, hwI, hqI]
      have h₁ := mul_le_mul_of_nonneg_left hzI (show 0 ≤ B*(6*s) by positivity)
      linarith only [h₁]
  change |((∫ p in T, left p) - (∫ p in T, right p) + (∫ p in T \ R, mid p))/s| ≤ _
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc
    _ ≤ (|∫ p in T, left p| + |∫ p in T, right p|) + |∫ p in T \ R, mid p| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ 2*((6*s)*(B*C*Δ)) + (a*(16*s*(16*s)) + 2*B*(6*s)*(C*Δ+K*E)) := by
      linarith only [hleft,hright,hmid]
    _ = _ := by dsimp [a]; field_simp; ring

#print axioms complementary_middle_geometry
#print axioms complementary_population_bound

end GW.LEANANN3
