import GW.LEANFULLB.FixedTruthRemoteShell
import GW.LEANFULLB.FixedTruthRemoteWeight
import GW.LEANANN.Localized

/-! Weighted discrepancy on a marked remote shell in ESM S15.3. -/

open MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)
open private countingSample countingSample_integral countingSample_real from GW.LEANANN.Localized

private def remotePartner (upper : Bool) (p : Fin 3 × (ℝ × ℝ)) : ℝ :=
  if upper then p.2.1 else p.2.2

private theorem measurable_remotePartner (upper : Bool) : Measurable (remotePartner upper) := by
  cases upper
  · exact measurable_snd.comp measurable_snd
  · exact measurable_fst.comp measurable_snd

private theorem shell_suffix_rectangle (P : TaggedRectangle 3) (upper closed : Bool)
    {t : ℝ} (ht : t ∈ Icc (if upper then P.a else P.c) (if upper then P.b else P.d)) :
    ∃ R : TaggedRectangle 3, R.tag = P.tag ∧ R.region ⊆ P.region ∧
      R.event = (remotePartner upper ⁻¹' (if closed then Ici t else Ioi t)) ∩ P.event := by
  let S := if closed then Ici t else Ioi t
  have hm : MeasurableSet S := by cases closed <;> simp [S, measurableSet_Ici, measurableSet_Ioi]
  have hIoi : Ioi t ⊆ S := by
    cases closed
    · exact Subset.rfl
    · exact Ioi_subset_Ici_self
  have hIci : S ⊆ Ici t := by
    cases closed
    · exact Ioi_subset_Ici_self
    · exact Subset.rfl
  cases upper
  · have ht' : t ∈ Icc P.c P.d := ht
    let R : TaggedRectangle 3 :=
      { P with
        c := t
        hc := ⟨P.hc.1.trans ht'.1, ht'.2.trans P.hd.2⟩
        region := P.region ∩ (Prod.snd ⁻¹' S)
        measurable_region := P.measurable_region.inter (measurable_snd hm)
        inner := fun _ hp => ⟨P.inner ⟨hp.1, ht'.1.trans_lt hp.2.1, hp.2.2⟩, hIoi hp.2.1⟩
        outer := fun _ hp => ⟨(P.outer hp.1).1, hIci hp.2, (P.outer hp.1).2.2⟩ }
    refine ⟨R, rfl, inter_subset_left, ?_⟩
    ext p
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  · have ht' : t ∈ Icc P.a P.b := ht
    let R : TaggedRectangle 3 :=
      { P with
        a := t
        ha := ⟨P.ha.1.trans ht'.1, ht'.2.trans P.hb.2⟩
        region := P.region ∩ (Prod.fst ⁻¹' S)
        measurable_region := P.measurable_region.inter (measurable_fst hm)
        inner := fun _ hp => ⟨P.inner ⟨⟨ht'.1.trans_lt hp.1.1, hp.1.2⟩, hp.2⟩, hIoi hp.1.1⟩
        outer := fun _ hp => ⟨⟨hIci hp.2, (P.outer hp.1).1.2⟩, (P.outer hp.1).2⟩ }
    refine ⟨R, rfl, inter_subset_left, ?_⟩
    ext p
    exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩

/-- Center the sum of the actual remote weights against the marked
population law, then bound the discrepancy by the rectangle event. -/
theorem fixed_truth_remote_shell_weighted_discrepancy {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K ρ ℓ D c E : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hD : 0 < D)
    (hremote : ρ ≤ 5*D)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (P : TaggedRectangle 3) (htag : P.tag = 1) (upper : Bool)
    (hsizes : if upper then P.b-P.a ≤ D ∧ P.d-P.c ≤ ℓ else P.b-P.a ≤ ℓ ∧ P.d-P.c ≤ D)
    (hanchor : ∀ p ∈ P.region ∩ orderedTriangle 0 1, |(if upper then p.2 else p.1)-y| ≤ ρ)
    (hgap : ∀ p ∈ P.region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*D)
    {F : ℝ → ℝ} (hF : Monotone F) (hED : E ≤ D)
    (hlr : (if upper then P.a else P.c) ≤ (if upper then P.b else P.d))
    (hsep : ∀ v ∈ Icc (if upper then P.a else P.c) (if upper then P.b else P.d),
      D ≤ if upper then c-v else v-c)
    (herr : ∀ v ∈ Icc 0 1, |F v-v| ≤ E) :
    let u := 20*Real.log ((n : ℝ)+1)
    let w := fun p : Fin 3 × (ℝ × ℝ) =>
      let v := if upper then p.2.1 else p.2.2
      2*|F v-v|/(if upper then c-v else v-c)^2
    |(∑ i, P.event.indicator w (taggedCell (row i))) -
      (n : ℝ) * (∫ p in P.event, w p ∂(cellLaw μ).map taggedCell)| ≤
      (12/D)*(2*Real.sqrt (n*(24*K*ℓ*D^3)*u)+5*u) := by
  let l := if upper then P.a else P.c
  let r := if upper then P.b else P.d
  let v := remotePartner upper
  let x := fun p => (projIcc l r hlr (v p) : ℝ)
  let z := taggedCell ∘ row
  let M := (cellLaw μ).map taggedCell
  let A := 2*Real.sqrt (n*(24*K*ℓ*D^3)*(20*Real.log ((n : ℝ)+1)))+5*(20*Real.log ((n : ℝ)+1))
  let w := fun v : ℝ => 2*|F v-v|/(if upper then c-v else v-c)^2
  change |(∑ i, P.event.indicator (w ∘ v) (z i)) - n*(∫ p in P.event, w (v p) ∂M)| ≤ (12/D)*A
  letI : IsFiniteMeasure (countingSample z) := by unfold countingSample; infer_instance
  letI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ((n : ℝ≥0∞) • M) := M.smul_finite (by simp)
  have hmP : MeasurableSet P.event := (measurableSet_singleton _).prod P.measurable_region
  have hv : Measurable v := measurable_remotePartner upper
  have hx : Measurable x := by
    change Measurable (fun p => max l (min r (v p)))
    exact measurable_const.max (measurable_const.min hv)
  have hxp (p : Fin 3 × (ℝ × ℝ)) (hp : p ∈ P.event) : x p = v p := by
    have hp' := P.outer hp.2
    have hmem : v p ∈ Icc l r := by
      cases upper
      · exact hp'.2
      · exact hp'.1
    change (projIcc l r hlr (v p) : ℝ) = v p
    rw [projIcc_of_mem hlr hmem]
  have hl : 0 ≤ l := by
    cases upper
    · exact P.hc.1
    · exact P.ha.1
  have hr : r ≤ 1 := by
    cases upper
    · exact P.hd.2
    · exact P.hb.2
  have hwidth : r-l ≤ D := by
    cases upper
    · exact hsizes.2
    · exact hsizes.1
  have hlog : 0 ≤ Real.log ((n : ℝ)+1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have htail (closed : Bool) (t : ℝ) (ht : t ∈ Icc l r) :
      let S := if closed then Ici t else Ioi t
      |((countingSample z).restrict P.event).real (x ⁻¹' S) -
        (((n : ℝ≥0∞) • M).restrict P.event).real (x ⁻¹' S)| ≤ A := by
    let S := if closed then Ici t else Ioi t
    change |((countingSample z).restrict P.event).real (x ⁻¹' S) -
      (((n : ℝ≥0∞) • M).restrict P.event).real (x ⁻¹' S)| ≤ A
    obtain ⟨R, hRtag, hRsub, hRevent⟩ := shell_suffix_rectangle P upper closed ht
    have hRm : MeasurableSet R.event := (measurableSet_singleton _).prod R.measurable_region
    have hS : MeasurableSet S := by cases closed <;> simp [S, measurableSet_Ici, measurableSet_Ioi]
    have heq : (x ⁻¹' S) ∩ P.event = R.event := by
      rw [hRevent]
      ext p
      exact ⟨fun h => ⟨by simpa only [mem_preimage, hxp p h.2] using h.1, h.2⟩,
        fun h => ⟨by simpa only [mem_preimage, hxp p h.2] using h.1, h.2⟩⟩
    rw [measureReal_restrict_apply (hx hS), measureReal_restrict_apply (hx hS), heq,
      countingSample_real z hRm]
    have hscale : (((n : ℝ≥0∞) • M) : Measure _).real R.event = n * M.real R.event := by
      simp [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rw [hscale]
    exact (fixed_truth_remote_shell_prefix_discrepancy hμ hrect hK hρ hℓ hD.le hremote hdensity
      P R hRsub (hRtag.trans htag) upper hsizes hanchor hgap).2
  have hbound := fixed_truth_remote_weight_integral_discrepancy
    ((countingSample z).restrict P.event) (((n : ℝ≥0∞) • M).restrict P.event)
    hF hlr hD hED hwidth upper hsep (fun v hv => herr v ⟨hl.trans hv.1, hv.2.trans hr⟩)
    hx (fun p => (projIcc l r hlr (v p)).2) hA
    (fun t ht => ⟨htail true t ht, htail false t ht⟩)
  have heq (σ : Measure (Fin 3 × (ℝ × ℝ))) :
      (∫ p in P.event, w (x p) ∂σ) = ∫ p in P.event, w (v p) ∂σ :=
    setIntegral_congr_fun hmP (fun p hp => congrArg w (hxp p hp))
  change |(∫ p in P.event, w (x p) ∂countingSample z) -
    (∫ p in P.event, w (x p) ∂((n : ℝ≥0∞) • M))| ≤ (12/D)*A at hbound
  rw [heq, heq, ← integral_indicator hmP, countingSample_integral,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul] at hbound
  exact hbound

#print axioms fixed_truth_remote_shell_weighted_discrepancy

end GW.LEANFULLB
