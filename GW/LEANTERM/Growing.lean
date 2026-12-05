import GW.LEANTERM.Terminal

/-! Terminal damping on a concrete lattice of clipped slices and dyadic
partner bands. The bound is an expectation of the actual fit-free penalty. -/

open Filter Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANJ4C LEANPEEL2 LEANJ6 LEANBRK FG_GWC4
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private retained_charge tailCharge hit from GW.LEANJ6.Boundary
open private rowGap_floor rowGap_middle partner_mem_unit from GW.LEANTERM.Terminal

noncomputable section

theorem measurable_rowEnvelope (y b D q : ℝ) (j : Fin 2) :
    Measurable (fun o : Observation => rowEnvelope y b D q o (o.1.val j)) := by
  have hv (i : Fin 2) : Measurable (fun o : Observation => o.1.val i) :=
    (measurable_visit i).comp measurable_fst
  have hrad : Measurable (fun o : Observation =>
      max |o.1.val 0-y| |o.1.val 1-y|) :=
    ((hv 0).sub_const y).abs.max ((hv 1).sub_const y).abs
  apply Measurable.inv
  apply Measurable.pow_const
  exact (measurable_const.mul (measurable_const.max hrad)).ite
    (measurableSet_eq_fun measurable_snd measurable_const) measurable_const

/-- A uniform bound over both visit slots, including rows discarded by the
comparison. This supplies the integrability premise of the crossing. -/
theorem rowEnvelope_weight_bounds {y b D q x r : ℝ}
    (hb : 0 < b) (hD : 0 < D) (hq : 0 < q) (hr : 0 < r) (o : Observation) (j : Fin 2) :
    let w (t : ℝ) := (x+t)/2
    let B := r^2 * (min q (D/2*b)^2)⁻¹ * Real.exp (x/(2*r))
    0 ≤ r^2 * rowEnvelope y b D q o (o.1.val j) * Real.exp (-(w (o.1.val j)-x)/r) ∧
      r^2 * rowEnvelope y b D q o (o.1.val j) * Real.exp (-(w (o.1.val j)-x)/r) ≤ B := by
  dsimp only
  have hf : 0 < min q (D/2*b) := lt_min hq (by positivity)
  have hg := rowGap_floor (y := y) (q := q) (b := b) hD.le o
  have henv : rowEnvelope y b D q o (o.1.val j) ≤ (min q (D/2*b)^2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hf) (pow_le_pow_left₀ hf.le hg 2)
  have he : -((x+o.1.val j)/2-x)/r = (x-o.1.val j)/(2*r) := by ring
  rw [he]
  exact ⟨by unfold rowEnvelope; positivity,
    mul_le_mul (mul_le_mul_of_nonneg_left henv (sq_nonneg r))
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [(o.1.property.2 j).1])
        (by positivity))) (Real.exp_pos _).le (by positivity)⟩

/-- Midpoint damping of the retained rows is bounded by the existing
weighted count sum. The fit-free row gap can be evaluated with the identity
fit in this calculation. -/
theorem row_damping_le {n m K : ℕ} (s : Sample n) {W : Set ℝ}
    {l x r y b D q : ℝ} (a u : ℕ → ℝ) (hr : 0 < r) (hb : 0 < b) (hD : 0 < D)
    (hy : y ∈ Icc (0 : ℝ) 1) (hW : W ⊆ Ioo (y-b) (y+b))
    (hK : 1 < b*(2:ℝ)^K)
    (hslice : ∀ t ∈ W, ∃ j ∈ range m, t ∈ Ioo (a j) (u j) ∧ l+j*r ≤ t) :
    (∑ i, ENNReal.ofReal (retainedPayoff W (Ioo (y-b) (y+b))
      (fun o t => r^2 * rowEnvelope y b D q o t * Real.exp (-(t-x)/(2*r))) (s i))) ≤
      dampedEnergy m K a u l x r y b (q^2)⁻¹ ((D/2)^2)⁻¹ s := by
  let B := Ioo (y-b) (y+b)
  have hs (i : Fin n) :
      ENNReal.ofReal (retainedPayoff W B
        (fun o t => r^2 * rowEnvelope y b D q o t * Real.exp (-(t-x)/(2*r))) (s i)) =
      ((boundaryMark id W B (reduce (s i))).map fun (t,_) =>
        ENNReal.ofReal (r^2 * (rowGap y b D q (s i)^2)⁻¹ * Real.exp (-(t-x)/(2*r)))).getD 0 := by
    unfold retainedPayoff
    cases boundaryMark id W B (reduce (s i)) <;> simp [rowEnvelope]
  simp_rw [show Ioo (y-b) (y+b) = B from rfl, hs]
  apply retained_damping_le s id W B m K a u hr hb (fun i _ => rowGap y b D q (s i))
  · intro _ _ _ h
    exact hslice _ (boundaryMark_mem h)
  · intro v hv hout
    have hlo : b ≤ |v-y| := le_of_not_gt fun h => hout
      ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
    have hhi : |v-y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.2,hv.1], by linarith [hy.1,hv.2]⟩
    exact finite_partner_cover hlo K (hhi.trans_lt hK)
  · intro i t mark h hm
    have ht := hW (boundaryMark_mem h)
    rcases retained_charge (s i) h ht with ⟨_,hc⟩ | ⟨v,hv,_,_,_⟩
    · have htag : (s i).2 ≠ 1 := by
        intro ho
        simp [tailCharge, hit, LEANH1.marked, indicator_apply, ho] at hc
      simp [rowGap, htag]
    · rcases hv with rfl | rfl <;> simp at hm
  · intro i t mark v h hm hv
    have ht := hW (boundaryMark_mem h)
    rcases retained_charge (s i) h ht with ⟨hc,_⟩ | ⟨v',hc,hout,htag,hpair⟩
    · rcases hc with rfl | rfl <;> simp at hm
    · have heq : v = v' := by
        rcases hc with rfl | rfl <;> simpa [eq_comm] using hm
      subst v'
      rw [rowGap_middle q ht hv htag hpair, mul_pow, mul_inv_rev, div_eq_mul_inv, mul_comm]
      exact le_of_eq (by simp [div_eq_mul_inv])
  · positivity

/-- Expectation of the scaled terminal penalty consumed by the growing
right-crossing theorem. The geometric series bounds all slices, including
the final clipped slice, by a window of effective width (O(r)). -/
theorem growing_terminal_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n m K : ℕ) {l u x r y b D q M η : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hD : 0 < D) (hq : 0 < q) (hη : 0 ≤ η)
    (hM : 0 ≤ M) (hJM : ∀ p, J p ≤ M) (hy : y ∈ Icc (0 : ℝ) 1)
    (hlu : l ≤ u) (hlo : y-b < l) (hhi : u ≤ y+b)
    (hm : u ≤ l+m*r) (hK : 1 < b*(2:ℝ)^K) :
    let H := rowEnvelope y b D q
    let w (t : ℝ) := (x+t)/2
    (∫ s : Sample n, r * boundaryPenalty s id w (Ico l u) (Ioo (y-b) (y+b))
      (fun i => H (s i)) x r η ∂sampleLaw μ id n) ≤
      (4*(q^2)⁻¹ + 24*(K:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
        η * (4*n*M*(u-l)*b^2) := by
  intro H w
  let W := Ico l u
  let B := Ioo (y-b) (y+b)
  let a (j : ℕ) := max (y-b) (l+((j:ℝ)-1)*r)
  let c (j : ℕ) := max (a j) (min (y+b) (l+((j:ℝ)+1)*r))
  let P := sampleLaw μ id n
  let penalty (s : Sample n) := r * boundaryPenalty s id w W B
    (fun i => H (s i)) x r η
  let short (s : Sample n) := ∑ i, shortRow W B u (s i)
  let cost (s : Sample n) := penalty s - η * short s
  let G (o : Observation) (t : ℝ) := r^2 * H o t * Real.exp (-(t-x)/(2*r))
  have hW : W ⊆ B := fun _ ht => ⟨hlo.trans_le ht.1,ht.2.trans_le hhi⟩
  have hs (t : ℝ) (ht : t ∈ W) : ∃ j ∈ range m, t ∈ Ioo (a j) (c j) ∧ l+j*r ≤ t := by
    obtain ⟨j,hj,hmem,hstart⟩ := local_slice_cover hr m hm ht
    have hlocal := hW ht
    exact ⟨j,hj,⟨max_lt hlocal.1 hmem.1,
      (lt_min hlocal.2 hmem.2).trans_le (le_max_right _ _)⟩,hstart⟩
  have hc (j : ℕ) : a j ≤ c j := le_max_left _ _
  have hwid (j : ℕ) : c j-a j ≤ 2*r := by
    have hj : l+((j:ℝ)-1)*r ≤ a j := le_max_right _ _
    have hk : c j ≤ a j + 2*r := max_le (by linarith) ((min_le_right _ _).trans (by linarith))
    linarith
  have hlocal (j : ℕ) (t : ℝ) (ht : t ∈ Ioo (a j) (c j)) : |t-y| ≤ b := by
    have hl := (le_max_left (y-b) (l+((j:ℝ)-1)*r)).trans ht.1.le
    have hu' : t ≤ y+b := ((lt_max_iff.mp ht.2).resolve_left (not_lt_of_ge ht.1.le)).le.trans
      (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcut : W ⊆ Iic u := fun _ ht => ht.2.le
  have hpen := terminal_penalty_integrable μ (n := n) (W := W) (B := B)
    measurableSet_Ico measurableSet_Ioo w (by dsimp [w]; fun_prop)
    hr hη (show 0 ≤ r^2 * (min q (D/2*b)^2)⁻¹ * Real.exp (x/(2*r)) by positivity)
    (measurable_rowEnvelope y b D q) (rowEnvelope_weight_bounds hb hD hq hr) hcut
  change Measurable penalty ∧ Integrable penalty P ∧ _ at hpen
  let E := eligible false (W ∩ Iic u) B
  have hE : MeasurableSet E :=
    measurable_eligible false (measurableSet_Ico.inter measurableSet_Iic) measurableSet_Ioo
  have hshort : Integrable short P := by
    unfold short
    simp_rw [shortRow_eq_indicator]
    exact FG_GWC4.integrable_rowCount μ n hE
  have hcost : Integrable cost P := hpen.2.1.sub (hshort.const_mul η)
  have hcost_eq (s : Sample n) : cost s = ∑ i, retainedPayoff W B G (s i) := by
    unfold cost penalty short
    rw [scaled_terminal_penalty_eq s H w hr hcut, sum_add_distrib, ← mul_sum,
      add_sub_cancel_right]
    have hweight (t : ℝ) : -(w t-x)/r = -(t-x)/(2*r) := by dsimp [w]; ring
    simp only [hweight, G]
  have hPay (o : Observation) : 0 ≤ retainedPayoff W B G o := by
    unfold retainedPayoff
    cases boundaryMark id W B (reduce o) with
    | none => exact le_rfl
    | some tm =>
      obtain ⟨t,mark⟩ := tm
      change 0 ≤ r^2 * (rowGap y b D q o ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r))
      exact mul_nonneg (mul_nonneg (sq_nonneg r) (inv_nonneg.mpr (sq_nonneg _)))
        (Real.exp_pos _).le
  have hnonneg (s : Sample n) : 0 ≤ cost s := by
    rw [hcost_eq]
    exact sum_nonneg (fun i _ => hPay (s i))
  have hcostle : (∫ s, cost s ∂P) ≤
      (4*(q^2)⁻¹ + 24*(K:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) := by
    let C := (4*(q^2)⁻¹ + 24*(K:ℝ)*((D/2)^2)⁻¹) * n * M * r^3 *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ)))
    have hC : 0 ≤ C := by
      have hden : 0 < 1-Real.exp (-(1/2 : ℝ)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      dsimp [C]
      positivity
    change _ ≤ C
    have hlin : (∫⁻ s, ENNReal.ofReal (cost s) ∂P) ≤ ENNReal.ofReal C := by
      refine (lintegral_mono (g := dampedEnergy m K a c l x r y b (q^2)⁻¹ ((D/2)^2)⁻¹) ?_).trans
        (damped_energy_mean μ hJ hμ n m K a c hr hb (by positivity) (by positivity)
          hM (fun j _ => hc j) (fun j _ => hwid j) (fun j _ => hlocal j) hJM)
      intro s
      change ENNReal.ofReal (cost s) ≤ _
      rw [hcost_eq, ENNReal.ofReal_sum_of_nonneg]
      · exact row_damping_le s a c hr hb hD hy hW hK hs
      · exact fun i _ => hPay (s i)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg) hcost.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hC)
  have hshortle := terminal_short_count_mean μ hJ hμ hM (fun p _ => hJM p)
    n hlu hb.le hlo.le hhi
  have heq : penalty = fun s => cost s + η*short s := by
    funext s
    dsimp only [cost]
    ring
  change (∫ s, penalty s ∂P) ≤ _
  rw [heq, integral_add hcost (hshort.const_mul η), integral_const_mul]
  exact add_le_add hcostle (mul_le_mul_of_nonneg_left hshortle hη)

#print axioms measurable_rowEnvelope
#print axioms rowEnvelope_weight_bounds
#print axioms row_damping_le
#print axioms growing_terminal_mean

end
end GW.LEANTERM
