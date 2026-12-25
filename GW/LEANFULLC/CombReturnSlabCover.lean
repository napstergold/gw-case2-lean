import GW.LEANFULLC.CombReturnSlabEvent
import GW.LEANFULLC.CombReturnSlabCount

/-! The count and crossing event for both slabs in (S10.11). -/

open MeasureTheory Set Function
open scoped ENNReal BigOperators

namespace GW.LEANFULLC

open LEANG1 LEANMIX

noncomputable section

def combReturnSlabCount {n : ℕ} (a b : ℝ) (w : Sample n) : ℝ :=
  ∑ j : Fin n, (combReturnSlab a b).indicator (fun _ => (1 : ℝ)) (w j)

def combReturnSlabCut (backward : Bool) (u x : ℝ) : ℝ :=
  if backward then u+x/2 else u-x/2

def combReturnSlabLower (backward : Bool) (u x : ℝ) : ℝ :=
  if backward then u else u-x/2

def combReturnSlabUpper (backward : Bool) (u x : ℝ) : ℝ :=
  if backward then u+x/2 else u

def combReturnSlabLevel (D : CombDesign) (n : ℕ) (x : ℝ) : ℝ :=
  (11/100 : ℝ)*D.filler*(n : ℝ)*x

def combReturnSlabFailure {n : ℕ} (D : CombDesign) (backward : Bool) (u x : ℝ) :
    Set (Sample n) :=
  {w | combReturnSlabCount (combReturnSlabLower backward u x)
      (combReturnSlabUpper backward u x) w ≤ combReturnSlabLevel D n x} ∪
  combReturnSlabCrossing D backward (combReturnSlabCut backward u x) x
    ⌈combReturnSlabLevel D n x⌉₊

def combReturnBothSlabFailures {n : ℕ} (D : CombDesign) (u x : ℝ) : Set (Sample n) :=
  combReturnSlabFailure D true u x ∪ combReturnSlabFailure D false u x

private theorem measurable_slabCount {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {a b : Ω → ℝ} {w : Ω → Sample n}
    (ha : Measurable a) (hb : Measurable b) (hw : Measurable w) :
    Measurable (fun p => combReturnSlabCount (a p) (b p) (w p)) := by
  apply Finset.measurable_sum
  intro j _
  have hj := (measurable_pi_apply j).comp hw
  have ht := measurable_combReturnObserved.fst.comp hj
  have hm := measurable_snd.comp hj
  have hs : MeasurableSet {p | w p j ∈ combReturnSlab (a p) (b p)} :=
    ((measurableSet_lt ha ht).inter (measurableSet_le ht hb)).inter
      (hm (measurableSet_singleton 0)).compl
  exact Measurable.ite hs measurable_const measurable_const

theorem measurableSet_combReturnSlabFailure_preimage {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : CombDesign} (h : D.allowed) (backward : Bool)
    {u x : Ω → ℝ} {w : Ω → Sample n}
    (hu : Measurable u) (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet {p | w p ∈ combReturnSlabFailure D backward (u p) (x p)} := by
  have ha : Measurable fun p => combReturnSlabLower backward (u p) (x p) := by
    cases backward
    · exact hu.sub (hx.div_const 2)
    · exact hu
  have hb : Measurable fun p => combReturnSlabUpper backward (u p) (x p) := by
    cases backward
    · exact hu
    · exact hu.add (hx.div_const 2)
  have hc : Measurable fun p => combReturnSlabCut backward (u p) (x p) := by
    cases backward
    · exact ha
    · exact hb
  have hl : Measurable fun p => combReturnSlabLevel D n (x p) := measurable_const.mul hx
  have hceil : Measurable (Nat.ceil : ℝ → ℕ) := (Nat.ceil_mono : Monotone (Nat.ceil : ℝ → ℕ)).measurable
  exact (measurableSet_le (measurable_slabCount ha hb hw) hl).union
    (measurableSet_combReturnSlabCrossing_preimage h backward hc hx (hceil.comp hl) hw)

theorem measurableSet_combReturnBothSlabFailures_preimage {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {D : CombDesign} (h : D.allowed) {u x : Ω → ℝ} {w : Ω → Sample n}
    (hu : Measurable u) (hx : Measurable x) (hw : Measurable w) :
    MeasurableSet {p | w p ∈ combReturnBothSlabFailures D (u p) (x p)} :=
  (measurableSet_combReturnSlabFailure_preimage h true hu hx hw).union
    (measurableSet_combReturnSlabFailure_preimage h false hu hx hw)

theorem comb_return_slab_failure_probability {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n : ℕ} (hn : 0 < n) (backward : Bool) {u x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hb : Ioc (combReturnSlabLower backward u x) (combReturnSlabUpper backward u x)
      ⊆ combCheckpointBand) :
    sampleLaw μ id n (combReturnSlabFailure D backward u x) ≤
      ENNReal.ofReal (242*Real.exp (-((11/51840000 : ℝ)*D.filler*(n : ℝ)*x^3))) := by
  let a := combReturnSlabLower backward u x
  let b := combReturnSlabUpper backward u x
  let ℓ := combReturnSlabLevel D n x
  let H := ⌈ℓ⌉₊
  let s := (11/51840000 : ℝ)*D.filler*(n : ℝ)*x^3
  have hab : b-a = x/2 := by cases backward <;> dsimp [a, b, combReturnSlabLower, combReturnSlabUpper] <;> ring
  have hε := h.2.2.2.2.2.2.2.2.1
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hl : 0 < ℓ := by dsimp [ℓ, combReturnSlabLevel]; positivity
  have hH' : ℓ ≤ (H : ℝ) := Nat.le_ceil _
  have hH : 0 < H := Nat.cast_pos.1 (hl.trans_le hH')
  have hlo := comb_return_slab_low_count h μ hμ hn (show a < b by linarith) hb
  have heq : (22/100 : ℝ)*D.filler*(n : ℝ)*(b-a) = ℓ := by
    rw [hab]
    dsimp [ℓ, combReturnSlabLevel]
    ring
  rw [heq, hab] at hlo
  have hcount : sampleLaw μ id n {w | combReturnSlabCount a b w ≤ ℓ} ≤
      ENNReal.ofReal (2*Real.exp (-s)) := by
    refine hlo.trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 _) (by norm_num)
    have hx3 : x^3 ≤ x := by
      nlinarith [mul_nonneg hx.le (sub_nonneg.2 hx₁),
        mul_nonneg hx.le (mul_nonneg hx.le (sub_nonneg.2 hx₁))]
    have hcoef : 0 ≤ (11/51840000 : ℝ)*D.filler*(n : ℝ) := by positivity
    have hmon := mul_le_mul_of_nonneg_left hx3 hcoef
    have hprod : 0 ≤ D.filler*(n : ℝ)*x := by positivity
    dsimp [s]
    linarith only [hmon, hprod]
  have htail := comb_return_slab_crossing_probability h μ hμ (n := n) hH backward
    (combReturnSlabCut backward u x) hx
  have hscale : s ≤ (H : ℝ)*x^2/518400 := by
    calc
      s = ℓ*x^2/518400 := by dsimp [s, ℓ, combReturnSlabLevel]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hH' (sq_nonneg _)) (by norm_num)
  have hcross := htail.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hscale)) (by norm_num : (0 : ℝ) ≤ 240)))
  change sampleLaw μ id n (_ ∪ _) ≤ ENNReal.ofReal (242*Real.exp (-s))
  refine (measure_union_le _ _).trans ((add_le_add hcount hcross).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

theorem comb_return_both_slab_failures_probability {D : CombDesign} (h : D.allowed)
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ] (hμ : μ.map visitPair = D.visitLaw)
    {n : ℕ} (hn : 0 < n) {u x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hb : Ioc (u-x/2) (u+x/2) ⊆ combCheckpointBand) :
    sampleLaw μ id n (combReturnBothSlabFailures D u x) ≤
      ENNReal.ofReal (484*Real.exp (-((11/51840000 : ℝ)*D.filler*(n : ℝ)*x^3))) := by
  have hu : Ioc (combReturnSlabLower true u x) (combReturnSlabUpper true u x)
      ⊆ combCheckpointBand := fun _ hj => hb ⟨by
        have h := hj.1
        change u < _ at h
        linarith, hj.2⟩
  have hl : Ioc (combReturnSlabLower false u x) (combReturnSlabUpper false u x)
      ⊆ combCheckpointBand := fun _ hj => hb ⟨hj.1, by
        have h := hj.2
        change _ ≤ u at h
        linarith⟩
  refine (measure_union_le _ _).trans ((add_le_add
    (comb_return_slab_failure_probability h μ hμ hn true hx hx₁ hu)
    (comb_return_slab_failure_probability h μ hμ hn false hx hx₁ hl)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith

#print axioms measurableSet_combReturnSlabFailure_preimage
#print axioms measurableSet_combReturnBothSlabFailures_preimage
#print axioms comb_return_slab_failure_probability
#print axioms comb_return_both_slab_failures_probability

end

end GW.LEANFULLC
