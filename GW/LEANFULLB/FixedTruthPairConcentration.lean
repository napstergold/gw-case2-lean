import GW.LEANFULLB.FixedTruthScorePairs
import GW.LEANEMP.Bernstein
import GW.BT3L_GAUSS.Gaussian
import Mathlib.Data.Finset.Sum

/-! Independent paired scores and the concentration estimate used in S15.4. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace GW.LEANFULLB

noncomputable section

/-- Freeze the subset choices outside the separated coordinates, then
apply the finite interval bound in each of the resulting sections. -/
theorem fixed_truth_paired_section_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ × ℝ) (G : Finset ι)
    (hG : ∀ i ∈ G, 1 < (z i).1 - (z i).2)
    (a d : ℝ) (hd : 0 ≤ d) :
    (((Finset.univ : Finset (Finset ι)).filter
      (fun s => (∑ i, if i ∈ s then (z i).1 else (z i).2) ∈ Icc a (a+d))).card : ℝ)
      ≤ 2 ^ Fintype.card ι * ((d+1) / Real.sqrt ((G.card : ℝ)+1)) := by
  classical
  let L := { i // i ∈ G }
  let R := { i // i ∉ G }
  let e : L ⊕ R ≃ ι := Equiv.sumCompl (· ∈ G)
  let f : Finset L × Finset R ≃ Finset ι :=
    Finset.sumEquiv.toEquiv.symm.trans e.finsetCongr
  let w (i : ι) := (z i).1 - (z i).2
  let b (s : Finset R) := (∑ i, (z i).2) + ∑ i ∈ s, w i.val
  let score (s : Finset ι) : ℝ := ∑ i, if i ∈ s then (z i).1 else (z i).2
  have hscore (s : Finset ι) : score s = (∑ i, (z i).2) + ∑ i ∈ s, w i := by
    have hrow (i : ι) :
        (if i ∈ s then (z i).1 else (z i).2) =
          (z i).2 + (if i ∈ s then w i else 0) := by
      dsimp [w]
      split_ifs <;> ring
    simp only [score, hrow, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun i => i ∈ s) = s by ext i; simp]
  have hsplit (s : Finset L) (t : Finset R) :
      score (f (s,t)) = b t + ∑ i ∈ s, w i.val := by
    rw [hscore]
    change (∑ i, (z i).2) + ∑ i ∈ e.finsetCongr (s.disjSum t), w i = _
    have hu : s.disjSum t = s.map Function.Embedding.inl ∪ t.map Function.Embedding.inr := by
      ext x
      cases x <;> simp
    have hd : Disjoint (s.map Function.Embedding.inl) (t.map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]
      intro x hx ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      simp at ht
    rw [Equiv.finsetCongr_apply, Finset.sum_map, hu, Finset.sum_union hd,
      Finset.sum_map, Finset.sum_map]
    change (∑ i, (z i).2) + ((∑ i ∈ s, w i.val) + ∑ i ∈ t, w i.val) = _
    dsimp [b]
    ring
  let indicator (s : Finset ι) : ℝ := if score s ∈ Icc a (a+d) then 1 else 0
  have hcount : (((Finset.univ : Finset (Finset ι)).filter
      (fun s => score s ∈ Icc a (a+d))).card : ℝ) = ∑ s, indicator s := by
    simp [indicator, ← Finset.sum_filter]
  change _ ≤ _
  rw [hcount, ← f.sum_comp, Fintype.sum_prod_type_right]
  have hL : Fintype.card L = G.card := Fintype.card_coe G
  have hsize : Fintype.card L + Fintype.card R = Fintype.card ι := by
    rw [← Fintype.card_sum, Fintype.card_congr e]
  calc
    _ ≤ ∑ _t : Finset R, 2 ^ Fintype.card L *
        ((d+1) / Real.sqrt ((G.card : ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro t _
      have hs := fixed_truth_interval_subset_fraction (fun i : L => w i.val)
        (fun i => hG i.val i.property) a (b t) d hd
      have hp : (0 : ℝ) < 2 ^ Fintype.card L := by positivity
      have hb := (div_le_iff₀ hp).mp hs
      rw [mul_comm] at hb
      have hroot : Real.sqrt ((Fintype.card L : ℝ)+1) =
          Real.sqrt ((G.card : ℝ)+1) := by rw [hL]
      rw [hroot] at hb
      simp only [indicator, hsplit]
      rw [← Finset.sum_filter]
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hb
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, ← pow_add, add_comm (Fintype.card R), hsize]

/-- In a finite independent product, fewer than half the guaranteed
number of successes has exponentially small probability. The coordinate
laws may differ. -/
theorem fixed_truth_product_count_lower {ι α : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace α] (P : ι → Measure α) [∀ i, IsProbabilityMeasure (P i)]
    {A : Set α} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hP : ∀ i, q ≤ (P i).real A) :
    (Measure.pi P).real {z | ((Finset.univ.filter (fun i => z i ∈ A)).card : ℝ) <
      q * Fintype.card ι / 2} ≤ Real.exp (-(q^2 * Fintype.card ι / 20)) := by
  classical
  let Q := Measure.pi P
  let p (i : ι) := (P i).real A
  let Y (i : ι) (z : ι → α) : ℝ := A.indicator (fun _ => 1) (z i)
  let X (i : ι) (z : ι → α) := p i - Y i z
  have hf : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  have hY (i : ι) : Measurable (Y i) := hf.comp (measurable_pi_apply i)
  have hX (i : ι) : Measurable (X i) := (hY i).const_sub _
  have hi : iIndepFun X Q :=
    (GW.BT3L_GAUSS.iIndepFun_eval_pi P).comp
      (fun i x => p i - A.indicator (fun _ => (1 : ℝ)) x) (fun i => hf.const_sub (p i))
  have hpre (i : ι) : Y i = ((fun z : ι → α => z i) ⁻¹' A).indicator (fun _ => (1 : ℝ)) :=
    funext fun _ => (Set.indicator_comp_right (fun z : ι → α => z i)).symm
  have hI (i : ι) : Integrable (Y i) Q := by
    rw [hpre]
    exact (integrable_const _).indicator (measurable_pi_apply i hA)
  have hEY (i : ι) : (∫ z, Y i z ∂Q) = p i := by
    have he : Measurable (fun z : ι → α => z i) := measurable_pi_apply i
    calc
      _ = Q.real ((fun z : ι → α => z i) ⁻¹' A) := by
        rw [hpre]
        exact integral_indicator_one (he hA)
      _ = _ := by
        rw [Measure.real, ← Measure.map_apply he hA, GW.BT3L_GAUSS.map_eval_pi P i]
        rfl
  have hb (i : ι) (z : ι → α) : |X i z| ≤ 1 := by
    have hp₀ : 0 ≤ p i := (le_of_lt hq).trans (hP i)
    have hp₁ : p i ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq measureReal_univ_eq_one
    by_cases h : z i ∈ A <;> simp [X, Y, h, abs_le] <;> constructor <;> linarith
  have hc (i : ι) : (∫ z, X i z ∂Q) = 0 := by
    dsimp [X]
    rw [integral_sub (integrable_const _) (hI i), hEY i]
    simp
  have hv (i : ι) : (∫ z, X i z ^ 2 ∂Q) ≤ 1 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg (X i z))
      (integrable_const (1 : ℝ)) (ae_of_all _ fun z => ?_)).trans_eq (by simp)
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb i z) 2
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Fintype.card_pos (α := ι)
  have ht : 0 < q*m/2 := by positivity
  have hsum : q*m ≤ ∑ i, p i := by
    simpa [m, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hP i)
  have hsub :
      {z : ι → α | ((Finset.univ.filter (fun i => z i ∈ A)).card : ℝ) < q*m/2} ⊆
        {z | q*m/2 ≤ ∑ i, X i z} := by
    intro z hz
    change ((Finset.univ.filter (fun i => z i ∈ A)).card : ℝ) < q*m/2 at hz
    change q*m/2 ≤ ∑ i, X i z
    simp only [X, Finset.sum_sub_distrib]
    have heq : (∑ i, Y i z) = ((Finset.univ.filter (fun i => z i ∈ A)).card : ℝ) := by
      simp [Y, Set.indicator_apply, ← Finset.sum_filter]
    rw [heq]
    linarith
  have hbern := GW.LEANEMP.bernstein_upper Finset.univ hX hi (by norm_num : (0 : ℝ) < 1)
    ht (fun _ => 1) (fun _ _ => zero_le_one) (fun i _ => ae_of_all _ (hb i))
    (fun i _ => hc i) (fun i _ => hv i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_mul] at hbern
  have hD : 0 < 2 * (2*m+q*m/2) := by positivity
  have hDle : 2 * (2*m+q*m/2) ≤ 5*m := by nlinarith [mul_le_mul_of_nonneg_right hq₁ hm.le]
  calc
    _ ≤ Q.real {z | q*m/2 ≤ ∑ i, X i z} := measureReal_mono hsub
    _ ≤ Real.exp (-(q*m/2)^2 / (2*(2*m+q*m/2))) := hbern
    _ ≤ Real.exp (-(q^2*m/20)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ -(q*m/2)^2 / (5*m) := by
          rw [neg_div, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) hD hDle)
        _ = _ := by field_simp [hm.ne']; ring


/-- Anti-concentration for an independent sum when each coordinate law
has mass at least `π` in each of the two separated half-lines. -/
theorem fixed_truth_paired_interval_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    {π : ℝ≥0∞} (hπ : 0 < π)
    (hplus : ∀ i, π ≤ P i (Ici 1)) (hminus : ∀ i, π ≤ P i (Iic (-1)))
    (a d : ℝ) (hd : 0 ≤ d) :
    (Measure.pi P).real {x | (∑ i, x i) ∈ Icc a (a+d)} ≤
      (20 / π.toReal^4 + Real.sqrt (2 / π.toReal^2)) *
        (d+1) / Real.sqrt (Fintype.card ι) := by
  classical
  let Q₀ (i : ι) := (P i).prod (P i)
  let Q := Measure.pi Q₀
  let A : Set (ℝ × ℝ) := {z | 2 ≤ z.1-z.2}
  let G (z : ι → ℝ × ℝ) := Finset.univ.filter (fun i => z i ∈ A)
  let m : ℝ := Fintype.card ι
  let q := π.toReal^2
  let N : ℝ := 2^Fintype.card ι
  let bad : Set (ι → ℝ × ℝ) := {z | ((G z).card : ℝ) < q*m/2}
  let E : Set (ι → ℝ) := {x | (∑ i, x i) ∈ Icc a (a+d)}
  let F (s : Finset ι) (z : ι → ℝ × ℝ) (i : ι) :=
    if i ∈ s then (z i).1 else (z i).2
  let Z (s : Finset ι) (z : ι → ℝ × ℝ) : ℝ :=
    (F s ⁻¹' E).indicator (fun _ => 1) z
  let b := (d+1) / Real.sqrt (q*m/2+1)
  have hA : MeasurableSet A := measurableSet_le measurable_const
    (measurable_fst.sub measurable_snd)
  have hE : MeasurableSet E :=
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurableSet_Icc
  have hF (s : Finset ι) : MeasurePreserving (F s) Q (Measure.pi P) :=
    fixed_truth_paired_score_selection P s
  have hZ (s : Finset ι) : Integrable (Z s) Q :=
    (integrable_const _).indicator ((hF s).measurable hE)
  have haverage : (∫ z, ∑ s, Z s z ∂Q) = N * (Measure.pi P).real E := by
    rw [integral_finset_sum _ (fun s _ => hZ s)]
    have hterm (s : Finset ι) : (∫ z, Z s z ∂Q) = (Measure.pi P).real E := by
      calc
        _ = Q.real (F s ⁻¹' E) := integral_indicator_one ((hF s).measurable hE)
        _ = _ := by
          rw [Measure.real, Measure.real, ← Measure.map_apply (hF s).measurable hE,
            (hF s).map_eq]
    simp only [hterm, N, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hcount (z : ι → ℝ × ℝ) : (∑ i, A.indicator (fun _ => (1 : ℝ)) (z i)) =
      ((G z).card : ℝ) := by
    simp [G, Set.indicator_apply, ← Finset.sum_filter]
  have hbad : MeasurableSet bad := by
    have hmeas : Measurable (fun z : ι → ℝ × ℝ => ((G z).card : ℝ)) := by
      simp_rw [← hcount]
      exact Finset.measurable_sum _ (fun i _ =>
        (measurable_const.indicator hA).comp (measurable_pi_apply i))
    exact measurableSet_lt hmeas measurable_const
  have hπ₁ : π ≤ 1 :=
    (hplus (Classical.arbitrary ι)).trans ((measure_mono (subset_univ _)).trans_eq (measure_univ))
  have hπR : 0 < π.toReal :=
    ENNReal.toReal_pos hπ.ne' (hπ₁.trans_lt ENNReal.one_lt_top).ne
  have hq : 0 < q := by unfold q; positivity
  have hq₁ : q ≤ 1 := by
    have hp := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hπ₁
    simpa [q] using pow_le_pow_left₀ hπR.le (show π.toReal ≤ 1 by simpa using hp) 2
  have hQ (i : ι) : q ≤ (Q₀ i).real A := by
    simpa [q, Measure.real, ENNReal.toReal_pow] using
      ENNReal.toReal_mono (measure_ne_top (Q₀ i) A)
        (fixed_truth_paired_score_gap (P i) (hplus i) (hminus i))
  have hprob : Q.real bad ≤ Real.exp (-(q^2*m/20)) :=
    fixed_truth_product_count_lower Q₀ hA hq hq₁ hQ
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Fintype.card_pos (α := ι)
  have hN : 0 < N := by unfold N; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  let B : (ι → ℝ × ℝ) → ℝ := bad.indicator (fun _ => 1)
  have hB : Integrable B Q := (integrable_const _).indicator hbad
  have hdom (z : ι → ℝ × ℝ) : (∑ s, Z s z) ≤ N * (B z+b) := by
    by_cases hz : z ∈ bad
    · calc
        _ ≤ ∑ _s : Finset ι, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s _
          by_cases hs : z ∈ F s ⁻¹' E <;> simp [Z, hs]
        _ = N := by simp [N]
        _ ≤ _ := by
          rw [show B z = 1 by simp [B, hz]]
          nlinarith [mul_nonneg hN.le hb]
    · have hgood : q*m/2 ≤ ((G z).card : ℝ) := le_of_not_gt hz
      have hsection := fixed_truth_paired_section_count z (G z) (fun i hi => by
        have hi' : 2 ≤ (z i).1-(z i).2 := (Finset.mem_filter.mp hi).2
        linarith) a d hd
      have heq : (∑ s, Z s z) =
          (((Finset.univ : Finset (Finset ι)).filter (fun s => F s z ∈ E)).card : ℝ) := by
        simp only [Z, Set.indicator_apply, mem_preimage]
        rw [← Finset.sum_filter]
        simp
      calc
        _ ≤ N * ((d+1) / Real.sqrt (((G z).card : ℝ)+1)) := by
          rw [heq]
          exact hsection
        _ ≤ N * (B z+b) := by
          rw [show B z = 0 by simp [B, hz], zero_add]
          apply mul_le_mul_of_nonneg_left _ hN.le
          exact div_le_div_of_nonneg_left (by positivity)
            (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith))
  have hint := integral_mono (integrable_finset_sum _ (fun s _ => hZ s))
    ((hB.add (integrable_const _)).const_mul N) hdom
  have hBint : (∫ z, B z ∂Q) = Q.real bad := integral_indicator_one hbad
  rw [haverage, integral_const_mul] at hint
  change N * (Measure.pi P).real E ≤ N * (∫ z, B z + b ∂Q) at hint
  rw [integral_add hB (integrable_const b), hBint, integral_const,
    measureReal_univ_eq_one, one_smul] at hint
  have hmain := (le_of_mul_le_mul_left hint hN).trans (add_le_add_right hprob b)
  have hm₁ : 1 ≤ m := by
    dsimp [m]
    exact_mod_cast Fintype.card_pos (α := ι)
  have hs₀ : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsm : Real.sqrt m ≤ m := (Real.sqrt_le_left hm.le).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hm₁ hm.le])
  have htail : Real.exp (-(q^2*m/20)) ≤ ((20/q^2)*(d+1)) / Real.sqrt m := by
    rw [Real.exp_neg, ← one_div]
    have harg : 0 < q^2*m/20 := by positivity
    calc
      _ ≤ 1 / (q^2*m/20) :=
        div_le_div_of_nonneg_left zero_le_one harg (by linarith [Real.add_one_le_exp (q^2*m/20)])
      _ = (20/q^2) / m := by field_simp [hq.ne', hm.ne']
      _ ≤ (20/q^2) / Real.sqrt m := div_le_div_of_nonneg_left (by positivity) hs₀ hsm
      _ ≤ _ := div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith)) hs₀.le
  have hgood : b ≤ Real.sqrt (2/q)*(d+1) / Real.sqrt m := by
    have hden : 0 < Real.sqrt (q*m/2) := Real.sqrt_pos.mpr (by positivity)
    calc
      _ ≤ (d+1) / Real.sqrt (q*m/2) :=
        div_le_div_of_nonneg_left (by positivity) hden (Real.sqrt_le_sqrt (by linarith))
      _ = _ := by
        rw [show q*m/2 = m / (2/q) by field_simp [hq.ne']; ring,
          Real.sqrt_div hm.le]
        rw [div_div_eq_mul_div, mul_comm (d+1)]
  refine hmain.trans ((add_le_add htail hgood).trans_eq ?_)
  rw [← add_div, ← add_mul]
  simp only [q, ← pow_mul]
  norm_num [m]

end

end GW.LEANFULLB
