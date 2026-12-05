import GW.LEANI2.SwitchException
import GW.LEANINT3.Main

/-! Identify the actual switch score with the triangular-array oracle on
the cutoff and endpoint events. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace GW.LEANJ4B

open LEANMIX LEANG1 LEANG2 LEANINT2 LEANI2

private noncomputable def cutScore (W : Set ℝ) (F : ℝ → ℝ) (x c : ℝ)
    (o : LEANSW.Observation) : ℝ := by
  classical
  exact match o.localize W F with
  | none => 0
  | some (t, m) => if t ≤ c then m.score x else 0

private theorem sum_localized (data : List LEANSW.Observation) (W : Set ℝ)
    (F : ℝ → ℝ) (x c : ℝ) :
    ((data.filterMap (LEANSW.Observation.localize W F)).map
      (fun tm => if tm.1 ≤ c then tm.2.score x else 0)).sum =
      (data.map (cutScore W F x c)).sum := by
  induction data with
  | nil => rfl
  | cons o data ih =>
    cases h : o.localize W F with
    | none => simp [cutScore, h, List.filterMap_cons, ih]
    | some tm => simp [cutScore, h, List.filterMap_cons, ih]

private theorem score_upper (x v : ℝ) :
    (LEANSW.Mark.upperPartner v).score x = (x - v)⁻¹ := by
  simp only [LEANSW.Mark.score, LEANSW.Mark.sign, LEANSW.Mark.gap, neg_div,
    one_div]
  rw [show x - v = -(v - x) by ring, inv_neg]

private theorem score_right (x : ℝ) : LEANSW.Mark.rightTail.score x = (x - 1)⁻¹ := by
  simp only [LEANSW.Mark.score, LEANSW.Mark.sign, LEANSW.Mark.gap, neg_div,
    one_div]
  rw [show x - 1 = -(1 - x) by ring, inv_neg]

/-- At every cut in the closed switch window, the raw truth score and the
cutoff array agree if there is no short partner or visit at the right endpoint. -/
theorem raw_score_eq_oracle {n : ℕ} (w : Sample n) {y r R x b s : ℝ}
    (hr : 0 ≤ r) (hs : s ≤ R) (hb : r * R ≤ b)
    (hend : ∀ i q, (w i).1.val q ≠ y + r * R)
    (hremote : ∀ u v, LEANSW.Observation.middle u v ∈ observations w →
      (u ∈ Ioo (y - r * R) (y + r * R) → v ∉ Ioo (y - b) (y + b)) ∧
      (v ∈ Ioo (y - r * R) (y + r * R) → u ∉ Ioo (y - b) (y + b))) :
    sampleScore (observations w) id x y r R s = LEANH2.oracle y b r x R w s := by
  classical
  let W := Ioo (y - r * R) (y + r * R)
  let c := y + r * s
  have hcut : c ≤ y + r * R := add_le_add_left (mul_le_mul_of_nonneg_left hs hr) _
  have hmem (t : ℝ) (ht : t ≠ y + r * R) :
      t ∈ Ioc (y - r * R) c ↔ t ∈ W ∧ t ≤ c := by
    exact ⟨fun h => ⟨⟨h.1, lt_of_le_of_ne (h.2.trans hcut) ht⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  unfold sampleScore LEANH2.oracle
  rw [sum_localized, observations, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let V := (w i).1
  let u := V.val 0
  let v := V.val 1
  have huv : u < v := V.property.1 (by decide : (0 : Fin 2) < 1)
  have hu := hmem u (hend i 0)
  have hv := hmem v (hend i 1)
  rcases hw : w i with ⟨visits, mark⟩
  have hV : V = visits := congrArg Prod.fst hw
  simp only [Function.comp_apply, hw, Prod.fst, Prod.snd]
  rw [← hV]
  change r * cutScore W id x c _ = LEANH2.retained y b r x (y-r*R) c (u,v) mark
  fin_cases mark
  · change r * cutScore W id x c (.left u) = _
    by_cases h : u ∈ W <;> simp [cutScore, LEANSW.Observation.localize,
      LEANH2.retained, hu, h, LEANSW.Mark.score, LEANSW.Mark.sign, LEANSW.Mark.gap,
      div_eq_mul_inv, mul_ite]
  · have hm : occupied V (1 : Fin 3) = .inr (.inl (u,v)) := occupied_middle V (0 : Fin 1)
    have ho : LEANSW.Observation.middle u v ∈ observations w := by
      rw [observations]
      apply List.mem_ofFn.mpr
      refine ⟨i, ?_⟩
      rw [hw]
      rw [← hV]
      erw [hm]
      rfl
    erw [hm]
    change r * cutScore W id x c (.middle u v) = _
    by_cases hU : u ∈ W
    · have hr' := (hremote u v ho).1 hU
      have hB : y + b ≤ v := by
        exact le_of_not_gt fun hh => hr' ⟨by linarith [hU.1], hh⟩
      by_cases hc : u ≤ c
      · simp [cutScore, LEANSW.Observation.localize, hU, hc,
          LEANH2.retained, hu, hB, score_upper, div_eq_mul_inv]
      · have hn : ¬v ≤ c := not_le_of_gt ((lt_of_not_ge hc).trans huv)
        simp [cutScore, LEANSW.Observation.localize, hU, hc,
          LEANH2.retained, hu, hv, hn]
    · by_cases hV' : v ∈ W
      · have hl' := (hremote u v ho).2 hV'
        have hB : u ≤ y - b := by
          exact le_of_not_gt fun hh => hl' ⟨hh, by linarith [hV'.2]⟩
        simp [cutScore, LEANSW.Observation.localize, hU, hV',
          LEANH2.retained, hu, hv, hB, LEANSW.Mark.score, LEANSW.Mark.sign,
          LEANSW.Mark.gap, div_eq_mul_inv, mul_ite]
      · simp [cutScore, LEANSW.Observation.localize, hU, hV', LEANH2.retained, hu, hv]
  · have hm : occupied V (2 : Fin 3) = .inr (.inr v) := occupied_last V
    erw [hm]
    change r * cutScore W id x c (.right v) = _
    by_cases h : v ∈ W <;> simp [cutScore, LEANSW.Observation.localize,
      LEANH2.retained, hv, h, score_right, div_eq_mul_inv, mul_ite]

/-- A deterministic endpoint has no visits, including those in unoccupied
coordinates, on the actual finite marked sample. -/
theorem ae_no_endpoint (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hμ : μ.map visitPair = originalDesign 0 1 j) (n : ℕ) (t : ℝ) :
    ∀ᵐ w ∂sampleLaw μ id n, ∀ i : Fin n, ∀ q : Fin 2, (w i).1.val q ≠ t := by
  have marginal (p : ℝ × ℝ → ℝ) (hp : Measurable p)
      (hv : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), p z ≠ t) :
      ∀ᵐ v ∂μ, p (visitPair v) ≠ t := by
    apply (ae_map_iff visitPair_embedding.measurable.aemeasurable
      (measurableSet_eq_fun hp measurable_const).compl).mp
    rw [hμ, originalDesign]
    exact ((withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous).ae_le hv
  have hvol : ∀ᵐ x : ℝ ∂volume, x ≠ t := by rw [ae_iff]; simp
  have hfst : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ t := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ × ℝ => p.1 ≠ t)
      (measurableSet_eq_fun measurable_fst measurable_const).compl]
    exact hvol.mono fun _ h => Eventually.of_forall fun _ => h
  have hsnd : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ t := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae
      (p := fun p : ℝ × ℝ => p.2 ≠ t)
      (measurableSet_eq_fun measurable_snd measurable_const).compl]
    exact Eventually.of_forall fun _ => hvol
  simp only [ae_all_iff]
  intro i q
  have hq : ∀ᵐ v ∂μ, v.val q ≠ t := by
    fin_cases q
    · exact marginal Prod.fst measurable_fst hfst
    · exact marginal Prod.snd measurable_snd hsnd
  have hm : MeasurableSet {o : LEANG1.Observation | o.1.val q ≠ t} :=
    (measurableSet_eq_fun ((measurable_pi_apply q).comp
      (measurable_subtype_coe.comp measurable_fst)) measurable_const).compl
  have hi : Measurable (fun w : Sample n => w i) := measurable_pi_apply i
  apply (ae_map_iff hi.aemeasurable (p := fun o => o.1.val q ≠ t) hm).mp
  rw [(LEANH1.sample_iid μ n).2 i]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ o : LEANG1.Observation ∂observationBase μ, o.1.val q ≠ t
  rw [observationBase, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro mark
  exact (ae_map_iff ((measurable_id.prodMk measurable_const :
    Measurable (fun v : Schedule 1 => (v, mark))).aemeasurable) hm).mpr hq

/-- The probability cost of identifying the raw and retained scores on
the full fixed window is precisely the available short-partner budget. -/
theorem raw_oracle_exception (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n : ℕ) {y r R x b M : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hb : r * R ≤ b)
    (hM : 0 ≤ M)
    (hupper : ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), j p ≤ M) :
    LEANG3.Except (sampleLaw μ id n)
      (ENNReal.ofReal (16 * (n : ℝ) * M * (r * R) * b^2))
      (fun w => ∀ s ∈ Icc (-R) R,
        sampleScore (observations w) id x y r R s = LEANH2.oracle y b r x R w s) := by
  have hshort := cutoff_exception μ hj hμ n (mul_nonneg hr hR) hb hM hupper
  have hnull : LEANG3.Except (sampleLaw μ id n) 0
      (fun w => ∀ i : Fin n, ∀ q : Fin 2, (w i).1.val q ≠ y + r * R) :=
    LEANG3.Except.of_outer (le_of_eq (ae_iff.mp (ae_no_endpoint μ hμ n (y + r * R))))
  exact (hshort.union hnull).mono (by rw [add_zero]) fun w h s hs =>
    raw_score_eq_oracle w hr hs.2 hb h.2 h.1

/-- Turn an exterior envelope for the raw truth score into the exact
fitted-to-retained exception used by AnalyticBudgets. The envelope and
its mean are evaluated on the finite sample before padding. -/
theorem retained_transfer_of_envelopes
    (d : LEANG1.Observation) (μ : Measure (Schedule 1)) (hprob : IsProbabilityMeasure μ)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) (hμ : μ.map visitPair = originalDesign 0 1 j)
    (n R : ℕ) (y α z : ℝ)
    (hr : 0 ≤ radius n) (hb : radius n * R ≤ radius n * Real.log n ^ α)
    {M : ℝ} (hM : 0 ≤ M)
    (hupper : let b := radius n * Real.log n ^ α
      ∀ p ∈ Ioo (y-b) (y+b) ×ˢ Ioo (y-b) (y+b), j p ≤ M)
    (onBalls : Sample n → Prop) (envelope : Sample n → ℝ≥0∞)
    (hmeas : Measurable envelope) (budget : ℝ≥0∞)
    (hmean : (∫⁻ w, envelope w ∂sampleLaw μ id n) ≤ budget)
    (hscore : ∀ w F, F ∈ fits w → onBalls w → ∀ s ∈ Icc (-(R : ℝ)) R,
      ENNReal.ofReal |sampleScore (observations w) F (LEANINT.testLevel y z n) y (radius n) R s -
        sampleScore (observations w) id (LEANINT.testLevel y z n) y (radius n) R s| ≤ envelope w)
    {ξ : ℝ} (hξ : 0 < ξ) :
    LEANG3.Except (rowProbability d μ hprob n : Measure Outcomes)
      (budget / ENNReal.ofReal ξ +
        ENNReal.ofReal (16 * (n : ℝ) * M * (radius n * R) * (radius n * Real.log n ^ α)^2))
      (fun ω => ∀ F ∈ {F ∈ fits (samplePrefix n ω) | onBalls (samplePrefix n ω)},
        ∀ s ∈ Icc (-(R : ℝ)) R,
          |sampleScore (observations (samplePrefix n ω)) F (LEANINT.testLevel y z n)
            y (radius n) R s - LEANINT3.retainedOracle y α z R n ω s| ≤ ξ) := by
  letI := hprob
  let x := LEANINT.testLevel y z n
  let r := radius n
  have hraw := raw_oracle_exception μ hj hμ n (x := x) hr (Nat.cast_nonneg R) hb hM hupper
  have henv := LEANG3.exterior_exception (μ := sampleLaw μ id n)
    (fun w => {F ∈ fits w | onBalls w}) (Icc (-(R : ℝ)) R)
    (fun w F => sampleScore (observations w) F x y r R)
    (fun w => sampleScore (observations w) id x y r R)
    envelope hmeas hmean (fun w F hF s hs => hscore w F hF.1 hF.2 s hs) hξ
  obtain ⟨bad, hm, hg, hp⟩ := henv.union hraw
  refine ⟨samplePrefix n ⁻¹' bad, measurable_prefix n hm, ?_, ?_⟩
  · intro ω hω F hF s hs
    have hgood := hg (samplePrefix n ω) hω
    have hcut := hgood.2 s hs
    change |sampleScore (observations (samplePrefix n ω)) F x y r R s -
      LEANH2.oracle y (r * Real.log n ^ α) r x R (samplePrefix n ω) s| ≤ ξ
    rw [← hcut]
    exact hgood.1 F hF s hs
  · rwa [← Measure.map_apply (measurable_prefix n) hm, rowProbability_prefix]

#print axioms raw_score_eq_oracle
#print axioms ae_no_endpoint
#print axioms raw_oracle_exception
#print axioms retained_transfer_of_envelopes

end GW.LEANJ4B
