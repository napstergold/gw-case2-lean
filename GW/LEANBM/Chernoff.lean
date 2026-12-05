import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! A measurable whole-line argmax, with the leftmost maximizer used to break ties. -/

open Set Filter MeasureTheory
open scoped Topology

namespace GW.LEANBM

/-- Maximize a continuous coercive objective on a nonempty closed set. -/
theorem exists_max_on_closed {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : Tendsto f (cocompact ℝ) atBot) {s : Set ℝ} (hs : IsClosed s)
    (hne : s.Nonempty) : ∃ x ∈ s, IsMaxOn f s x := by
  obtain ⟨x, hx⟩ := hne
  refine hf.continuousOn.exists_isMaxOn' hs hx ?_
  exact (hcoer.eventually (eventually_le_atBot (f x))).filter_mono inf_le_left

/-- A coercive objective attains its global maximum, including a leftmost maximizer. -/
theorem exists_leftmost_max {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : Tendsto f (cocompact ℝ) atBot) :
    ∃ x, (∀ t, f t ≤ f x) ∧ ∀ y, f y = f x → x ≤ y := by
  obtain ⟨x, hx⟩ := hf.exists_forall_ge hcoer
  let s := {y | f y = f x}
  have hs : IsClosed s := isClosed_eq hf continuous_const
  obtain ⟨K, hK, hbound⟩ := hasBasis_cocompact.eventually_iff.mp
    (hcoer.eventually (eventually_lt_atBot (f x)))
  have hsub : s ⊆ K := by
    intro y hy
    by_contra hyK
    exact (ne_of_lt (hbound hyK)) hy
  obtain ⟨y, hy, hymin⟩ := (hK.of_isClosed_subset hs hsub).exists_isMinOn
    ⟨x, rfl⟩ continuous_id.continuousOn
  change f y = f x at hy
  refine ⟨y, fun t => by simpa only [hy] using hx t, fun z hz => hymin ?_⟩
  exact hz.trans hy

/-- Supremum from rational evaluations. Extended reals make this total on all paths. -/
noncomputable def rationalSup (f : ℝ → ℝ) (p : ℚ → Prop) : EReal := by
  classical
  exact ⨆ q : ℚ, if p q then (f q : EReal) else ⊥

theorem measurable_rationalSup {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ → ℝ} (hF : ∀ q : ℚ, Measurable (fun ω => F ω q)) (p : ℚ → Prop) :
    Measurable (fun ω => rationalSup (F ω) p) := by
  classical
  unfold rationalSup
  apply Measurable.iSup
  intro q
  by_cases h : p q
  · simpa [h] using (hF q).coe_real_ereal
  · simp [h]

/-- Evaluate the maximum on a half-line using only rational evaluations. -/
theorem rationalSup_le_eq {f : ℝ → ℝ} (hf : Continuous f) {a x : ℝ}
    (hx : x ≤ a) (hm : ∀ t ≤ a, f t ≤ f x) :
    rationalSup f (fun q => (q : ℝ) ≤ a) = (f x : EReal) := by
  classical
  unfold rationalSup
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hq : (q : ℝ) ≤ a
    · simpa only [if_pos hq, EReal.coe_le_coe_iff] using hm q hq
    · simp [hq]
  · obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto x
    apply le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hf.continuousAt.tendsto.comp hlim))
    apply Eventually.of_forall
    intro n
    have h := le_iSup (fun q : ℚ => if (q : ℝ) ≤ a then (f q : EReal) else ⊥) (u n)
    simpa [le_trans (hu n).le hx] using h

/-- Evaluate the maximum on a right half-line using only rational evaluations. -/
theorem rationalSup_ge_eq {f : ℝ → ℝ} (hf : Continuous f) {a x : ℝ}
    (hx : a ≤ x) (hm : ∀ t ≥ a, f t ≤ f x) :
    rationalSup f (fun q => a ≤ (q : ℝ)) = (f x : EReal) := by
  classical
  unfold rationalSup
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hq : a ≤ (q : ℝ)
    · simpa only [if_pos hq, EReal.coe_le_coe_iff] using hm q hq
    · simp [hq]
  · obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
    apply le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hf.continuousAt.tendsto.comp hlim))
    apply Eventually.of_forall
    intro n
    have h := le_iSup (fun q : ℚ => if a ≤ (q : ℝ) then (f q : EReal) else ⊥) (u n)
    simpa [le_trans hx (hu n).le] using h

theorem rationalSup_univ_eq {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hm : ∀ t, f t ≤ f x) : rationalSup f (fun _ => True) = (f x : EReal) := by
  classical
  apply le_antisymm
  · exact iSup_le fun q => by simpa only [if_true, EReal.coe_le_coe_iff] using hm q
  · obtain ⟨u, _, _, hlim⟩ := Real.exists_seq_rat_strictMono_tendsto x
    apply le_of_tendsto' (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hf.continuousAt.tendsto.comp hlim))
    intro n
    simpa only [Function.comp_apply, if_true, rationalSup] using
      le_iSup (fun q : ℚ => (f q : EReal)) (u n)

/-- The infimum of rational cutoffs at which the left-hand supremum reaches the global one. -/
noncomputable def argmax (f : ℝ → ℝ) : ℝ := by
  classical
  exact (⨅ q : ℚ, if rationalSup f (fun r => r ≤ q) = rationalSup f (fun _ => True)
    then ((q : ℝ) : EReal) else ⊤).toReal

theorem measurable_argmax {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℝ → ℝ}
    (hF : ∀ q : ℚ, Measurable (fun ω => F ω q)) :
    Measurable (fun ω => argmax (F ω)) := by
  classical
  unfold argmax
  apply Measurable.ereal_toReal
  apply Measurable.iInf
  intro q
  have hleft := measurable_rationalSup hF (fun r => r ≤ q)
  have hall := measurable_rationalSup hF (fun _ => True)
  have hEq : MeasurableSet
      {ω | rationalSup (F ω) (fun r => r ≤ q) = rationalSup (F ω) (fun _ => True)} := by
    simp_rw [le_antisymm_iff]
    exact (measurableSet_le hleft hall).inter (measurableSet_le hall hleft)
  exact Measurable.ite hEq measurable_const measurable_const

theorem argmax_eq_leftmost {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : Tendsto f (cocompact ℝ) atBot) {x : ℝ}
    (hm : ∀ t, f t ≤ f x) (hmin : ∀ y, f y = f x → x ≤ y) :
    argmax f = x := by
  classical
  have hcut (q : ℚ) :
      rationalSup f (fun r => r ≤ q) = rationalSup f (fun _ => True) ↔ x ≤ (q : ℝ) := by
    have hp : (fun r : ℚ => r ≤ q) = (fun r : ℚ => (r : ℝ) ≤ (q : ℝ)) := by
      funext r
      simp
    rw [hp, rationalSup_univ_eq hf hm]
    obtain ⟨y, hy, hym⟩ := exists_max_on_closed hf hcoer
      (s := Iic (q : ℝ)) isClosed_Iic ⟨(q : ℝ), mem_Iic.mpr le_rfl⟩
    rw [rationalSup_le_eq hf hy hym, EReal.coe_eq_coe_iff]
    exact ⟨fun h => (hmin y h).trans hy,
      fun h => (hm y).antisymm (hym h)⟩
  unfold argmax
  suffices (⨅ q : ℚ, if rationalSup f (fun r => r ≤ q) = rationalSup f (fun _ => True)
      then ((q : ℝ) : EReal) else ⊤) = (x : EReal) by rw [this, EReal.toReal_coe]
  simp_rw [hcut]
  apply le_antisymm
  · obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
    apply ge_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim)
    apply Eventually.of_forall
    intro n
    have h := iInf_le (fun q : ℚ => if x ≤ (q : ℝ) then ((q : ℝ) : EReal) else ⊤) (u n)
    simpa [(hu n).le] using h
  · apply le_iInf
    intro q
    by_cases hq : x ≤ (q : ℝ)
    · simp [hq]
    · simp [hq]

theorem argmax_spec {f : ℝ → ℝ} (hf : Continuous f)
    (hcoer : Tendsto f (cocompact ℝ) atBot) :
    (∀ t, f t ≤ f (argmax f)) ∧ ∀ y, f y = f (argmax f) → argmax f ≤ y := by
  obtain ⟨x, hm, hmin⟩ := exists_leftmost_max hf hcoer
  rw [argmax_eq_leftmost hf hcoer hm hmin]
  exact ⟨hm, hmin⟩

#print axioms measurable_argmax
#print axioms argmax_spec

end GW.LEANBM
