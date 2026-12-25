import GW.LEANFULLB.FixedTruthTrueMiddle

/-! From marked rectangle counts to true middle-score discrepancy in S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)

private theorem shell_upper_rectangle (P : TaggedRectangle 3) {t u : ℝ}
    (ht : t ≤ P.b) (hu : u ≤ P.d) :
    ∃ R : TaggedRectangle 3, R.tag = P.tag ∧ R.region ⊆ P.region ∧
      R.event = {p | t ≤ p.2.1 ∧ u ≤ p.2.2} ∩ P.event := by
  let R : TaggedRectangle 3 :=
    { P with
      a := max P.a t
      c := max P.c u
      ha := ⟨P.ha.1.trans (le_max_left _ _), max_le P.ha.2 (ht.trans P.hb.2)⟩
      hc := ⟨P.hc.1.trans (le_max_left _ _), max_le P.hc.2 (hu.trans P.hd.2)⟩
      region := {p | t ≤ p.1 ∧ u ≤ p.2} ∩ P.region
      measurable_region := ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)).inter P.measurable_region
      inner := fun _ hp => ⟨⟨((le_max_right _ _).trans_lt hp.1.1).le,
        ((le_max_right _ _).trans_lt hp.2.1).le⟩,
        P.inner ⟨⟨(le_max_left _ _).trans_lt hp.1.1, hp.1.2⟩,
          ⟨(le_max_left _ _).trans_lt hp.2.1, hp.2.2⟩⟩⟩
      outer := fun _ hp => ⟨⟨max_le (P.outer hp.2).1.1 hp.1.1, (P.outer hp.2).1.2⟩,
        ⟨max_le (P.outer hp.2).2.1 hp.1.2, (P.outer hp.2).2.2⟩⟩ }
  refine ⟨R, rfl, inter_subset_right, ?_⟩
  ext p
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

/-- Center the signed true middle score on a shell at its population
integral. Every threshold inherits the mass bound of the parent shell,
including thresholds that leave only a face or the empty set. -/
theorem fixed_truth_true_middle_shell {μ : Design} {s₀ s₁ : ℝ → ℝ}
    {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K ρ ℓ D : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ)
    (hD : 0 < D) (hℓD : ℓ ≤ D)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (P : TaggedRectangle 3) (htag : P.tag = 1) (upper : Bool)
    (hab : P.a ≤ P.b) (hcd : P.c ≤ P.d) (hsep : D ≤ P.c-P.b)
    (hsizes : if upper then P.b-P.a ≤ D ∧ P.d-P.c ≤ ℓ else P.b-P.a ≤ ℓ ∧ P.d-P.c ≤ D)
    (hanchor : ∀ p ∈ P.region ∩ orderedTriangle 0 1, |(if upper then p.2 else p.1)-y| ≤ ρ)
    (hgap : ∀ p ∈ P.region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*D) :
    let u := 20*Real.log ((n : ℝ)+1)
    let w := fun p : Fin 3 × (ℝ × ℝ) => if upper then 1/(p.2.2-p.2.1) else 1/(p.2.1-p.2.2)
    |(∑ i, P.event.indicator w (taggedCell (row i))) -
      (n : ℝ)*(∫ p in P.event, w p ∂(cellLaw μ).map taggedCell)| ≤
      (12/D)*(2*Real.sqrt (n*(3*K*ℓ*D^2*(ρ+3*D))*u)+5*u) := by
  let X := fun p : Fin 3 × (ℝ × ℝ) => (projIcc P.a P.b hab p.2.1 : ℝ)
  let Y := fun p : Fin 3 × (ℝ × ℝ) => (projIcc P.c P.d hcd p.2.2 : ℝ)
  let z := taggedCell ∘ row
  let M := (cellLaw μ).map taggedCell
  let N := (n : ℝ≥0∞) • M
  let u := 20*Real.log ((n : ℝ)+1)
  let A := 2*Real.sqrt (n*(3*K*ℓ*D^2*(ρ+3*D))*u)+5*u
  let w := fun p : Fin 3 × (ℝ × ℝ) => 1/(p.2.1-p.2.2)
  let W := fun p => 1/(X p-Y p)
  let S : Measure (Fin 3 × (ℝ × ℝ)) := ∑ i, Measure.dirac (z i)
  letI : IsFiniteMeasure S := by unfold S; infer_instance
  have hsum (g : Fin 3 × (ℝ × ℝ) → ℝ) : (∫ p, g p ∂S) = ∑ i, g (z i) := by
    rw [show S = ∑ i, Measure.dirac (z i) from rfl, integral_finset_sum_measure]
    · simp
    · intro i _
      exact integrable_dirac
  have hcount (Q : Set (Fin 3 × (ℝ × ℝ))) (hQ : MeasurableSet Q) :
      S.real Q = ∑ i, Q.indicator (fun _ => (1 : ℝ)) (z i) := by
    rw [← hsum, integral_indicator hQ, setIntegral_const, smul_eq_mul, mul_one]
  letI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure N := M.smul_finite (by simp)
  have hmP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  have hX : Measurable X := measurable_const.max (measurable_const.min
    (measurable_fst.comp measurable_snd))
  have hY : Measurable Y := measurable_const.max (measurable_const.min
    (measurable_snd.comp measurable_snd))
  have hrX (p) : X p ∈ Icc P.a P.b := (projIcc P.a P.b hab p.2.1).2
  have hrY (p) : Y p ∈ Icc P.c P.d := (projIcc P.c P.d hcd p.2.2).2
  have hcoord (p) (hp : p ∈ P.event) : X p = p.2.1 ∧ Y p = p.2.2 := by
    have h := P.outer hp.2
    exact ⟨congrArg Subtype.val (projIcc_of_mem hab h.1),
      congrArg Subtype.val (projIcc_of_mem hcd h.2)⟩
  have hu : 0 ≤ u :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpair (t v : ℝ) :
      |(S.restrict P.event).real {p | t ≤ X p ∧ v ≤ Y p} -
        (N.restrict P.event).real {p | t ≤ X p ∧ v ≤ Y p}| ≤ A := by
    let Q := {p | t ≤ X p ∧ v ≤ Y p}
    change |(S.restrict P.event).real Q - (N.restrict P.event).real Q| ≤ A
    have hQ : MeasurableSet Q :=
      (measurableSet_le measurable_const hX).inter (measurableSet_le measurable_const hY)
    rw [measureReal_restrict_apply hQ, measureReal_restrict_apply hQ]
    by_cases ht : t ≤ P.b
    · by_cases hv : v ≤ P.d
      · obtain ⟨R, htagR, hsub, hR⟩ := shell_upper_rectangle P ht hv
        have heq : Q ∩ P.event = R.event := by
          rw [hR]
          ext p
          exact ⟨fun h => ⟨by simpa only [Q, mem_setOf_eq, (hcoord p h.2).1,
              (hcoord p h.2).2] using h.1, h.2⟩,
            fun h => ⟨by simpa only [Q, mem_setOf_eq, (hcoord p h.2).1,
              (hcoord p h.2).2] using h.1, h.2⟩⟩
        have hmR : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
        rw [heq, hcount _ hmR]
        have hscale : N.real R.event = n*M.real R.event := by
          simp [N, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
        rw [hscale]
        have hmass : M.real R.event ≤ 3*K*ℓ*D^2*(ρ+3*D) := by
          change M.real ({R.tag} ×ˢ R.region) ≤ _
          rw [htagR, htag]
          exact fixed_truth_shell_mass hμ hK hρ hℓ hD.le hdensity R.measurable_region
            (hsub.trans P.outer) upper hsizes (fun p hp => hanchor p ⟨hsub hp.1, hp.2⟩)
            (fun p hp => hgap p ⟨hsub hp.1, hp.2⟩)
        exact (hrect R).trans (add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)) hu)) (by norm_num)) _)
      · have hemp : Q ∩ P.event = ∅ :=
          eq_empty_iff_forall_not_mem.mpr (fun p hp => hv (hp.1.2.trans (hrY p).2))
        simpa [hemp] using hA
    · have hemp : Q ∩ P.event = ∅ :=
        eq_empty_iff_forall_not_mem.mpr (fun p hp => ht (hp.1.1.trans (hrX p).2))
      simpa [hemp] using hA
  have hwidth : P.b-P.a ≤ D ∧ P.d-P.c ≤ D := by
    cases upper
    · exact ⟨hsizes.1.trans hℓD, hsizes.2⟩
    · exact ⟨hsizes.1, hsizes.2.trans hℓD⟩
  have hsep' (x) (hx : x ∈ Icc P.a P.b) (v) (hv : v ∈ Icc P.c P.d) : D ≤ |v-x| :=
    (show D ≤ v-x by linarith [hx.2, hv.1]).trans (le_abs_self _)
  have h0 : |(S.restrict P.event).real univ - (N.restrict P.event).real univ| ≤ A := by
    simpa only [show {p | P.a ≤ X p ∧ P.c ≤ Y p} = univ by
      ext p; simp [(hrX p).1, (hrY p).1]] using hpair P.a P.c
  have hx (t : ℝ) : |(S.restrict P.event).real {p | t ≤ X p} -
      (N.restrict P.event).real {p | t ≤ X p}| ≤ A := by
    simpa only [show {p | t ≤ X p ∧ P.c ≤ Y p} = {p | t ≤ X p} by
      ext p; simp [(hrY p).1]] using hpair t P.c
  have hy (t : ℝ) : |(S.restrict P.event).real {p | t ≤ Y p} -
      (N.restrict P.event).real {p | t ≤ Y p}| ≤ A := by
    simpa only [show {p | P.a ≤ X p ∧ t ≤ Y p} = {p | t ≤ Y p} by
      ext p; simp [(hrX p).1]] using hpair P.a t
  have hw := fixed_truth_true_middle_reciprocal (S.restrict P.event) (N.restrict P.event)
    hD hab hcd hwidth.1 hwidth.2 hA hsep' hX hY hrX hrY h0 hx hy (fun t => hpair t.1 t.2)
  have hW (κ : Measure (Fin 3 × (ℝ × ℝ))) :
      (∫ p in P.event, W p ∂κ) = ∫ p in P.event, w p ∂κ :=
    setIntegral_congr_fun hmP fun p hp => by simp only [W, w, (hcoord p hp).1, (hcoord p hp).2]
  change |(∫ p in P.event, W p ∂S) - (∫ p in P.event, W p ∂N)| ≤ (12/D)*A at hw
  rw [hW, hW] at hw
  cases upper
  · rw [← integral_indicator hmP, hsum, show N = (n : ℝ≥0∞) • M from rfl,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hw
    exact hw
  · have hneg (p : Fin 3 × (ℝ × ℝ)) : 1/(p.2.2-p.2.1) = -w p := by
      rw [show p.2.2-p.2.1 = -(p.2.1-p.2.2) by ring, div_neg]
    change |(∑ i, P.event.indicator (fun p => 1/(p.2.2-p.2.1)) (z i)) -
      n*(∫ p in P.event, 1/(p.2.2-p.2.1) ∂M)| ≤ (12/D)*A
    have hi (p : Fin 3 × (ℝ × ℝ)) :
        P.event.indicator (fun x => 1/(x.2.2-x.2.1)) p = -(P.event.indicator w p) := by
      by_cases hp : p ∈ P.event
      · rw [indicator_of_mem hp, indicator_of_mem hp, hneg]
      · rw [indicator_of_not_mem hp, indicator_of_not_mem hp, neg_zero]
    simp_rw [hi, Finset.sum_neg_distrib, hneg, integral_neg, mul_neg, neg_sub_neg]
    rw [abs_sub_comm]
    rw [← integral_indicator hmP, hsum, show N = (n : ℝ≥0∞) • M from rfl,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hw
    exact hw

#print axioms fixed_truth_true_middle_shell

end GW.LEANFULLB
