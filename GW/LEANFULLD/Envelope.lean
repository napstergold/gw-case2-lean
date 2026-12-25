import GW.LEANFULLD.Design
import GW.LEANFULLD.Necessity
import GW.LEANEXIST.Existence

/-! The upper-envelope events on the original marked law. -/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace GW.LEANFULLD

open LEANG1 LEANH4 LEANMIX LEANFULLC LEANINT10
open private measurable_reflectSample reflect_involutive from GW.LEANH4.Reflection
open private liftSample measurable_liftSample originalRow_liftSample from GW.LEANEXIST.Existence

private theorem reflectSample_twice {n : ℕ} (s : Sample n) :
    reflectSample (reflectSample s) = s := by
  funext i
  apply Prod.ext
  · apply Subtype.ext
    funext k
    change 1-(1-(s i).1.val k.rev.rev) = (s i).1.val k
    rw [Fin.rev_rev,sub_sub_cancel]
  · exact Fin.rev_rev _

theorem measurableSet_some_fit_above {t z : ℝ} (ht : t ∈ Ioo 0 1) (n : ℕ) :
    MeasurableSet {s : Sample n | ∃ F ∈ fits s, z < F t} := by
  have ht' : 1-t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  let A (q : ℚ) := {s : Sample n | z < (q : ℝ) ∧
    ∃ G ∈ fits (reflectSample s), G (1-t) - (1-(q : ℝ)) ≤ 0}
  have hm (q : ℚ) : MeasurableSet (A q) :=
    (MeasurableSet.const (z < (q : ℝ))).inter
      (measurableSet_someBelow_comp measurable_reflectSample ht' (1-(q : ℝ)))
  convert MeasurableSet.iUnion hm using 1
  ext s
  rw [mem_iUnion]
  constructor
  · rintro ⟨F,hF,hFz⟩
    obtain ⟨q,hzq,hqF⟩ := exists_rat_btwn hFz
    refine ⟨q,hzq,reflectFit F,reflect_mem_fits hF,?_⟩
    unfold reflectFit
    rw [sub_sub_cancel]
    linarith
  · rintro ⟨q,hzq,G,hG,hGq⟩
    have hf := reflect_mem_fits hG
    change reflectFit G ∈ fits (reflectSample (reflectSample s)) at hf
    rw [reflectSample_twice] at hf
    exact ⟨reflectFit G,hf,by unfold reflectFit; linarith⟩

private theorem original_rows_in_triangle {D : CombDesign} (hD : D.allowed)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = volume.restrict (Icc 0 1)) (n : ℕ) :
    ∀ᵐ s ∂originalSampleLaw ν D.visitLaw n, ∀ i, (s i).1 ∈ orderedTriangle 0 1 := by
  let e := OrderIso.refl ℝ
  rw [← comb_original_sample_transport hD ν hν n]
  have hm : MeasurableSet {s : OriginalSample n | ∀ i, (s i).1 ∈ orderedTriangle 0 1} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_fst.comp (measurable_pi_apply i))
      ((measurable_fst measurableSet_Ioo).inter ((measurable_snd measurableSet_Ioo).inter
        (measurableSet_lt measurable_fst measurable_snd)))
  rw [ae_map_iff (measurable_originalRow e).aemeasurable hm]
  exact Eventually.of_forall fun s i => ⟨(s i).1.2.2 0,(s i).1.2.2 1,
    (s i).1.2.1 (by decide : (0 : Fin 2) < 1)⟩

set_option maxHeartbeats 650000 in
theorem nullMeasurableSet_upper_envelope_le {D : CombDesign} (hD : D.allowed)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν = volume.restrict (Icc 0 1)) (n : ℕ) (z : ℝ) :
    NullMeasurableSet {s | highestScaledFit t s ≤ z} (originalSampleLaw ν D.visitLaw n) := by
  let e := OrderIso.refl ℝ
  let a := ((n : ℝ)*Real.log n)^(1/3 : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let A := {s : OriginalSample n | if a = 0 then 0 ≤ z
    else ¬ ∃ G ∈ fits (liftSample e s), t+z/a < G t}
  have hm : MeasurableSet A := by
    by_cases h : a = 0
    · simpa only [A,h,if_true] using
        (MeasurableSet.const (0 ≤ z) : MeasurableSet {s : OriginalSample n | 0 ≤ z})
    · simpa only [A,h,if_false,mem_setOf_eq,mem_compl_iff] using
        (measurable_liftSample e (measurableSet_some_fit_above (z := t+z/a) ht n)).compl
  refine ⟨A,hm,?_⟩
  filter_upwards [original_rows_in_triangle hD ν hν n] with s hs
  have hrow := originalRow_liftSample (a := 0) (b := 1) e (by simp [e]) (by simp [e]) s hs
  have hfit (G : ℝ → ℝ) : G ∈ originalFits 0 1 s ↔ G ∈ fits (liftSample e s) := by
    have h := originalFits_transport (a := 0) (b := 1) e (by simp [e]) (by simp [e])
      (liftSample e s) G
    simpa only [hrow,e,OrderIso.symm_refl,OrderIso.coe_refl, comp_id] using h
  have hnonempty : (originalFits 0 1 s).Nonempty :=
    ⟨_, LEANEXIST.originalRepresentative_mem_originalFits (by norm_num) n s hs⟩
  have hsSup : highestScaledFit t s ≤ z ↔
      ∀ G ∈ originalFits 0 1 s, scaledError t n (G t) ≤ z := by
    constructor
    · exact fun h G hG => (scaled_fit_le_upper_envelope ht hG).trans h
    · intro h
      exact csSup_le (hnonempty.image _) (by rintro _ ⟨G,hG,rfl⟩; exact h G hG)
  change (highestScaledFit t s ≤ z) = (if a = 0 then 0 ≤ z
    else ¬ ∃ G ∈ fits (liftSample e s), t+z/a < G t)
  apply propext
  rw [hsSup]
  by_cases ha₀ : a = 0
  · have hzero (v : ℝ) : scaledError t n v = 0 := by
      change a*(v-t) = 0
      rw [ha₀, zero_mul]
    simp only [ha₀,if_true,hzero]
    exact ⟨fun h => let ⟨G,hG⟩ := hnonempty; h G hG,fun h _ _ => h⟩
  · have ha₁ := lt_of_le_of_ne ha (Ne.symm ha₀)
    simp only [ha₀,if_false,not_exists,not_and,not_lt,hfit]
    refine forall_congr' fun G => forall_congr' fun hG => ?_
    change a*(G t-t) ≤ z ↔ G t ≤ t+z/a
    rw [mul_comm,← le_div_iff₀ ha₁]
    constructor <;> intro h <;> linarith

#print axioms measurableSet_some_fit_above
#print axioms nullMeasurableSet_upper_envelope_le

end GW.LEANFULLD
