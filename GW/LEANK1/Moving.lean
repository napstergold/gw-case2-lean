import GW.LEANJ5B.Dyadic
import GW.LEANJ1.Drift
import GW.LEANJ2.SecondMoment

/-! Reduce the moving-level oracle to constant-level oracle cells. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace GW.LEANK1

open LEANMIX LEANG1 LEANH2 LEANJ5B

noncomputable section

private theorem reciprocal_mono {y c r v w z : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hv : c ≤ |v-y|) (hw : |w-y| ≤ c/2) (hz : |z-y| ≤ c/2) (hwz : w ≤ z) :
    r / (z-v) ≤ r / (w-v) := by
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  rcases le_abs.mp hv with hv | hv
  · have h₁ : w-v < 0 := by linarith
    have h₂ : z-v < 0 := by linarith
    rw [← neg_div_neg_eq r (z-v), ← neg_div_neg_eq r (w-v),
      div_le_div_iff₀ (neg_pos.mpr h₂) (neg_pos.mpr h₁)]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hwz)]
  · have h₁ : 0 < w-v := by linarith
    have h₂ : 0 < z-v := by linarith
    rw [div_le_div_iff₀ h₂ h₁]
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hwz)]

private theorem reciprocal_abs_le {y c r v w : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hv : c ≤ |v-y|) (hw : |w-y| ≤ c/2) :
    |r / (w-v)| ≤ 2 * |r / (y-v)| := by
  have hd : |y-v| ≤ 2 * |w-v| := by
    have hb := abs_sub_comm v y
    have htri : |y-v| ≤ |y-w| + |w-v| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (y-w) (w-v)
    rw [abs_sub_comm y w] at htri
    linarith
  have hdy : 0 < |y-v| := by rw [abs_sub_comm]; exact hc.trans_le hv
  have hdw : 0 < |w-v| := by linarith
  rw [abs_div, abs_div, abs_of_nonneg hr, ← mul_div_assoc, div_le_div_iff₀ hdw hdy]
  nlinarith [mul_le_mul_of_nonneg_left hd hr]

/-- Every retained score is decreasing in the test level on the buffered
level interval. Retention itself is independent of the level. -/
theorem retained_antitone {y c r l b w z : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h₀ : c ≤ y) (h₁ : c ≤ 1-y) (hw : |w-y| ≤ c/2) (hz : |z-y| ≤ c/2)
    (hwz : w ≤ z) (p : ℝ × ℝ) (i : Fin 3) :
    retained y c r z l b p i ≤ retained y c r w l b p i := by
  have hm (v : ℝ) (hv : c ≤ |v-y|) := reciprocal_mono hc hr hv hw hz hwz
  unfold retained
  split_ifs with hi ht hi' hup hlo ht'
  · simpa only [sub_zero] using hm 0 (le_abs.mpr (Or.inr (by linarith)))
  · exact le_rfl
  · exact hm _ (le_abs.mpr (Or.inl (by linarith [hup.2])))
  · exact hm _ (le_abs.mpr (Or.inr (by linarith [hlo.2])))
  · exact le_rfl
  · exact hm 1 (le_abs.mpr (Or.inl h₁))
  · exact le_rfl

/-- Pointwise square domination by the same retained mark at the center. -/
theorem retained_sq_le {y c r l b w : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h₀ : c ≤ y) (h₁ : c ≤ 1-y) (hw : |w-y| ≤ c/2)
    (p : ℝ × ℝ) (i : Fin 3) :
    retained y c r w l b p i ^ 2 ≤ 4 * retained y c r y l b p i ^ 2 := by
  have hm (v : ℝ) (hv : c ≤ |v-y|) :
      (r / (w-v))^2 ≤ 4 * (r / (y-v))^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (reciprocal_abs_le hc hr hv hw) 2
    rwa [mul_pow, sq_abs, sq_abs, show (2 : ℝ)^2 = 4 by norm_num] at h
  unfold retained
  split_ifs with hi ht hi' hup hlo ht'
  · simpa only [sub_zero] using hm 0 (le_abs.mpr (Or.inr (by linarith)))
  · norm_num
  · exact hm _ (le_abs.mpr (Or.inl (by linarith [hup.2])))
  · exact hm _ (le_abs.mpr (Or.inr (by linarith [hlo.2])))
  · norm_num
  · exact hm 1 (le_abs.mpr (Or.inl h₁))
  · norm_num

private theorem measurable_growing {w : ℝ → ℝ} (hw : Measurable w)
    (y c r l b : ℝ) : Measurable (growingMark y c r l b w) := by
  have hp : Measurable (fun o : Observation => visitPair o.1) :=
    visitPair_embedding.measurable.comp measurable_fst
  have hmark (i : Fin 3) : MeasurableSet {o : Observation | o.2 = i} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have hupper : MeasurableSet {o : Observation | y+c ≤ (visitPair o.1).2} :=
    measurableSet_le measurable_const hp.snd
  have hlevel : Measurable (fun o => w (retainedVisit y c o)) :=
    hw.comp (hp.fst.ite ((hmark 0).union ((hmark 1).inter hupper)) hp.snd)
  unfold growingMark retained
  exact Measurable.ite (hmark 0)
    ((measurable_const.div hlevel).ite (hp.fst measurableSet_Ioc) measurable_const)
    ((Measurable.ite (hmark 1)
      ((measurable_const.div (hlevel.sub hp.snd)).ite
        ((hp.fst measurableSet_Ioc).inter hupper)
        ((measurable_const.div (hlevel.sub hp.fst)).ite
          ((hp.snd measurableSet_Ioc).inter (measurableSet_le hp.fst measurable_const))
          measurable_const))
      ((measurable_const.div (hlevel.sub measurable_const)).ite
        (hp.snd measurableSet_Ioc) measurable_const)))

private theorem growing_bound {y c r l b : ℝ} {w : ℝ → ℝ}
    (hr : 0 ≤ r) (hc : 0 < c) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hw : ∀ t, |w t-y| ≤ c/2) (o : Observation) :
    |growingMark y c r l b w o| ≤ 2*r/c :=
  retained_bound hr hc (hw _) h₀ h₁ _ _

private theorem integrable_growing_power (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {y c r l b : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (hr : 0 ≤ r) (hc : 0 < c) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hlevel : ∀ t, |w t-y| ≤ c/2) (k : ℕ) :
    Integrable (fun o => growingMark y c r l b w o ^ k) (observationLaw μ id) := by
  letI := observationLaw_probability μ validCDF_id
  refine ⟨((measurable_growing hw ..).pow_const k).aestronglyMeasurable,
    hasFiniteIntegral_of_bounded (C := (2*r/c)^k) (ae_of_all _ fun o => ?_)⟩
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (growing_bound hr hc h₀ h₁ hlevel o) k

/-- The row second-moment bound transfers with no loss in its dependence
on the parent length or on the cutoff. -/
theorem growing_second_moment_le (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {y c r l b : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (hr : 0 ≤ r) (hc : 0 < c) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hlevel : ∀ t, |w t-y| ≤ c/2) :
    (∫ o, growingMark y c r l b w o ^ 2 ∂observationLaw μ id) ≤
      4 * ∫ o : Observation, (retained y c r y l b (visitPair o.1) o.2) ^ 2 ∂observationLaw μ id := by
  have hcenter (t : ℝ) : |(fun _ : ℝ => y) t-y| ≤ c/2 := by simp; positivity
  rw [← integral_const_mul]
  refine integral_mono (integrable_growing_power μ hw hr hc h₀ h₁ hlevel 2)
    ((integrable_growing_power μ measurable_const hr hc h₀ h₁ hcenter 2).const_mul 4) ?_
  intro o
  exact retained_sq_le hc hr h₀ h₁ (hlevel _) _ _

/-- The moving score enters the existing dyadic concentration event as soon
as the center-level row moment is bounded on each parent. -/
theorem growing_dyadic_of_center (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {y c r l a κ C : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h₀ : c ≤ y) (h₁ : c ≤ 1-y) (ha : 1 ≤ a) (hκ : 0 < κ) (hC : 0 ≤ C)
    (w : ℝ → ℝ) (hw : Measurable w) (hlevel : ∀ t, |w t-y| ≤ c/2)
    (b : ℕ → ℝ) (hb : ∀ j, b j < y+c)
    (hcenter : ∀ j : ℕ,
      (n : ℝ) * (∫ o : Observation,
        retained y c r y l (b j) (visitPair o.1) o.2 ^ 2 ∂observationLaw μ id)
        ≤ C * (a * 2^j)) :
    let A := 96 * ((2*r/c)^2 * (4*C) + (4*C)^2)
    LEANG3.Except (sampleLaw μ id n) (ENNReal.ofReal ((64/63) * A / (κ^4 * a^6)))
      (fun s => ∀ j t, t ≤ b j →
        |(∑ i, growingMark y c r l t w (s i)) -
          ∫ v : Sample n, ∑ i, growingMark y c r l t w (v i) ∂sampleLaw μ id n| <
          κ * (a * 2^j)^2) := by
  dsimp only
  apply growing_oracle_dyadic_event μ n hr hc h₀ h₁ (by linarith) hκ
    (by positivity) w hw hlevel b hb
  refine dyadic_mark_energy_of_second μ n (fun j => growingMark y c r l (b j) w)
    (fun _ => measurable_growing hw ..) ha (by positivity)
    (fun _ => growing_bound hr hc h₀ h₁ hlevel) ?_
  intro j
  have h := mul_le_mul_of_nonneg_left
    (growing_second_moment_le μ (l := l) (b := b j) hw hr hc h₀ h₁ hlevel) (Nat.cast_nonneg n)
  linarith [hcenter j]

private theorem retained_eq_visit {y c r v l b : ℝ} (hb : b < y+c) (o : Observation) :
    retained y c r v l b (visitPair o.1) o.2 =
      if retainedVisit y c o ∈ Ioc l b then
        if o.2 = 0 then r/v
        else if o.2 = 1 then
          if y+c ≤ (visitPair o.1).2 then r/(v-(visitPair o.1).2)
          else if (visitPair o.1).1 ≤ y-c then r/(v-(visitPair o.1).1) else 0
        else r/(v-1)
      else 0 := by
  by_cases h₀ : o.2 = 0
  · simp [retained, retainedVisit, h₀]
  by_cases h₁ : o.2 = 1
  · by_cases hu : y+c ≤ (visitPair o.1).2
    · have hv : (visitPair o.1).2 ∉ Ioc l b :=
        fun h => (not_le_of_gt (hb.trans_le hu)) h.2
      simp [retained, retainedVisit, h₀, h₁, hu, hv]
    · by_cases hl : (visitPair o.1).1 ≤ y-c <;>
        simp [retained, retainedVisit, h₀, h₁, hu, hl]
  · simp [retained, retainedVisit, h₀, h₁]

/-- Freeze the level at the right end of each of two disjoint cells.
The lower bound holds row by row, including rows at the partition point. -/
theorem growing_two_cell_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {y c r l m b v₁ v₂ : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (hr : 0 ≤ r) (hc : 0 < c) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hlevel : ∀ t, |w t-y| ≤ c/2) (h₁level : |v₁-y| ≤ c/2) (h₂level : |v₂-y| ≤ c/2)
    (hlm : l ≤ m) (hmb : m ≤ b) (hb : b < y+c)
    (hw₁ : ∀ t ∈ Ioc l m, w t ≤ v₁) (hw₂ : ∀ t ∈ Ioc m b, w t ≤ v₂) :
    (∫ o : Observation, retained y c r v₁ l m (visitPair o.1) o.2 ∂observationLaw μ id) +
    (∫ o : Observation, retained y c r v₂ m b (visitPair o.1) o.2 ∂observationLaw μ id) ≤
    ∫ o, growingMark y c r l b w o ∂observationLaw μ id := by
  let P := observationLaw μ id
  have hi {v a d : ℝ} (hv : |v-y| ≤ c/2) :
      Integrable (fun o : Observation => retained y c r v a d (visitPair o.1) o.2) P := by
    simpa only [pow_one] using integrable_growing_power μ (l := a) (b := d)
      (w := fun _ => v) measurable_const hr hc h₀ h₁ (fun _ => hv) 1
  have hg : Integrable (growingMark y c r l b w) P := by
    simpa only [pow_one] using integrable_growing_power μ hw hr hc h₀ h₁ hlevel 1
  rw [← integral_add (hi h₁level) (hi h₂level)]
  refine integral_mono ((hi h₁level).add (hi h₂level)) hg (fun o => ?_)
  let t := retainedVisit y c o
  have hm := retained_eq_visit (r := r) (v := v₁) (l := l) (hmb.trans_lt hb) o
  have hn := retained_eq_visit (r := r) (v := v₂) (l := m) hb o
  change retained y c r v₁ l m (visitPair o.1) o.2 +
    retained y c r v₂ m b (visitPair o.1) o.2 ≤ retained y c r (w t) l b (visitPair o.1) o.2
  by_cases hleft : t ∈ Ioc l m
  · have hparent : t ∈ Ioc l b := ⟨hleft.1, hleft.2.trans hmb⟩
    have hright : t ∉ Ioc m b := fun h => (not_lt_of_ge hleft.2) h.1
    rw [hn, if_neg hright, add_zero]
    have hmono := retained_antitone hc hr h₀ h₁ (hlevel t) h₁level (hw₁ t hleft)
      (visitPair o.1) o.2 (l := l) (b := b)
    have heq :
        retained y c r v₁ l m (visitPair o.1) o.2 =
          retained y c r v₁ l b (visitPair o.1) o.2 := by
      rw [hm, retained_eq_visit hb, if_pos hleft, if_pos hparent]
    exact heq.le.trans hmono
  · by_cases hright : t ∈ Ioc m b
    · rw [hm, if_neg hleft, zero_add]
      have hmono := retained_antitone hc hr h₀ h₁ (hlevel t) h₂level (hw₂ t hright)
        (visitPair o.1) o.2 (l := m) (b := b)
      have hrestrict :
          retained y c r (w t) m b (visitPair o.1) o.2 ≤
            retained y c r (w t) l b (visitPair o.1) o.2 := by
        have hparent : t ∈ Ioc l b := ⟨hlm.trans_lt hright.1, hright.2⟩
        rw [retained_eq_visit (l := m) hb, retained_eq_visit (l := l) hb,
          if_pos hright, if_pos hparent]
      exact hmono.trans hrestrict
    · have hparent : t ∉ Ioc l b := fun h =>
        (le_or_gt t m).elim (fun htm => hleft ⟨h.1, htm⟩) (fun htm => hright ⟨htm,h.2⟩)
      rw [hm, hn, retained_eq_visit hb, if_neg hleft, if_neg hright, if_neg hparent, add_zero]

/-- The midpoint level on the buffered region, clipped for visits outside
that region so the row bound holds on the entire observation space. -/
def midpointLevel (y c x t : ℝ) : ℝ :=
  max (y-c/2) (min (y+c/2) ((x+t)/2))

/-- The clipped definition agrees with the manuscript level within the strip. -/
theorem midpointLevel_eq {y c x t : ℝ}
    (hx : |x-y| ≤ c/2) (ht : |t-y| ≤ c/2) :
    midpointLevel y c x t = (x+t)/2 := by
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  unfold midpointLevel
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- At each fixed rescaled right prefix, the moving midpoint has a
quadratic lower drift on the actual marked observation law. Two equal
cells preserve the curvature when their levels are frozen separately. -/
theorem eventual_fixed_prefix_drift (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y α z a p d : ℝ} (hK : ∀ q, |J q| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    (hp : 0 ≤ p)
    (hd : d < (2*J (y,y)/3) * (p*(a-z)/2 + p^2/8)) :
    ∀ᶠ n : ℕ in atTop,
      let r := LEANI1.scale n
      let c := LEANI1.cutoff α n
      let x := LEANINT.testLevel y z n
      d < (n : ℝ) * ∫ o, growingMark y c r (y+r*a) (y+r*(a+p))
        (midpointLevel y c x) o ∂observationLaw μ id := by
  let m := a+p/2
  let b := a+p
  let z₁ := (z+m)/2
  let z₂ := (z+b)/2
  let R := |a|+|m|+|b|
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m,b]; linarith
  have hRa : -R ≤ a := by dsimp [R]; linarith [neg_abs_le a, abs_nonneg m, abs_nonneg b]
  have hRb : b ≤ R := by dsimp [R]; linarith [le_abs_self b, abs_nonneg a, abs_nonneg m]
  have hleft := LEANJ1.tendsto_cell_mean μ hJ hμ hK hcont hdiag hy hy' hα hα'
    (z := z₁) hRa ham (hmb.trans hRb)
  have hright := LEANJ1.tendsto_cell_mean μ hJ hμ hK hcont hdiag hy hy' hα hα'
    (z := z₂) (hRa.trans ham) hmb hRb
  have hlim := hleft.add hright
  have hconst :
      (2*J (y,y)/3)/2*((m-z₁)^2-(a-z₁)^2) +
        (2*J (y,y)/3)/2*((b-z₂)^2-(m-z₂)^2) =
      (2*J (y,y)/3) * (p*(a-z)/2 + p^2/8) := by
    dsimp [z₁,z₂,m,b]
    ring
  rw [hconst] at hlim
  have he := hlim.eventually (eventually_gt_nhds hd)
  filter_upwards [he, LEANI1.eventually_cutoff_geometry (z := z₁) (R := b) hy hy' hα,
    LEANI1.eventually_cutoff_geometry (z := z₂) (R := b) hy hy' hα,
    eventually_gt_atTop (1 : ℕ)] with n hn ⟨hc,h₀,h₁,hz₁,hb⟩ ⟨_,_,_,hz₂,_⟩ hn'
  dsimp only
  let r := LEANI1.scale n
  let c := LEANI1.cutoff α n
  let x := LEANINT.testLevel y z n
  have hnp : (1 : ℝ) < n := by exact_mod_cast hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.log_pos hnp)) _)
  have hwindow : y+r*b < y+c := by
    change r*|b| < c/2 at hb
    linarith [mul_le_mul_of_nonneg_left (le_abs_self b) hr.le]
  have hw : Measurable (midpointLevel y c x) := by
    unfold midpointLevel
    exact measurable_const.max (measurable_const.min
      ((measurable_const.add measurable_id).div_const 2))
  have hlevel (t : ℝ) : |midpointLevel y c x t-y| ≤ c/2 := by
    apply abs_le.mpr
    unfold midpointLevel
    constructor
    · linarith [le_max_left (y-c/2) (min (y+c/2) ((x+t)/2))]
    · have h := max_le (show y-c/2 ≤ y+c/2 by linarith)
        (min_le_left (y+c/2) ((x+t)/2))
      linarith
  have hfreeze {s v t : ℝ} (ht : t ≤ y+r*s)
      (hv : |LEANINT.testLevel y v n-y| ≤ c/2) (hv' : v = (z+s)/2) :
      midpointLevel y c x t ≤ LEANINT.testLevel y v n := by
    have hl := (abs_le.mp hv).1
    unfold midpointLevel
    apply max_le (by linarith)
    apply (min_le_right _ _).trans
    change (y+r*z+t)/2 ≤ y+r*v
    rw [hv']
    linarith
  have hmean := growing_two_cell_mean μ hw hr.le hc h₀ h₁ hlevel hz₁ hz₂
    (add_le_add_left (mul_le_mul_of_nonneg_left ham hr.le) y)
    (add_le_add_left (mul_le_mul_of_nonneg_left hmb hr.le) y) hwindow
    (fun _ ht => hfreeze ht.2 hz₁ rfl) (fun _ ht => hfreeze ht.2 hz₂ rfl)
  change d < ((n : ℝ) * ∫ o, LEANI1.cell y α z₁ a m n o ∂observationLaw μ id) +
    ((n : ℝ) * ∫ o, LEANI1.cell y α z₂ m b n o ∂observationLaw μ id) at hn
  rw [← mul_add] at hn
  exact hn.trans_le (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n))

open private information_split partner_integrable log_partner_ratio outer_bound weight_bound pairWeight
  from GW.LEANJ1.Drift

/-- The logarithmic secant estimate holds on a growing rescaled strip.
Its unscaled width must vanish and be little-o of the retained cutoff. -/
theorem uniform_information_on_strip
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) {K y α : ℝ}
    (hK : ∀ q, |J q| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0))
    (hratio : Tendsto (fun n => width n / LEANI1.cutoff α n) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ w u,
      |w-y| ≤ width n → |u-y| ≤ width n →
      |LEANJ1.information J y (LEANI1.cutoff α n) w u / Real.log n - 2*J (y,y)/3| ≤ ε := by
  intro ε hε
  let j := J (y,y)
  let k (q : ℝ × ℝ) := (Real.toNNReal (J q) : ℝ)
  have hkEq (q : ℝ × ℝ) : k q = max (J q) 0 := Real.coe_toNNReal' _
  have hkj : k (y,y) = j := (hkEq _).trans (max_eq_left hdiag)
  have hk : Measurable k := hJ.real_toNNReal.coe_nnreal_real
  have hkc : ContinuousAt k (y,y) := by simpa only [hkEq] using hcont.max continuousAt_const
  have hK₀ := (abs_nonneg _).trans (hK (y,y))
  have hkb (q : ℝ × ℝ) : |k q| ≤ K := by
    rw [hkEq, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hK q)) hK₀
  obtain ⟨δ, hδ, C, hC, hnear⟩ :=
    LEANJ1.density_near_diagonal hkc hkb (show 0 < ε/8 by positivity)
  let D := 2*K/y + 2*K/(1-y) + C
  let B (n : ℕ) := Real.log ((1-y) / LEANI1.cutoff α n) + Real.log (y / LEANI1.cutoff α n)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hdlim : Tendsto (fun n : ℕ => D / Real.log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := D)).mul hL.inv_tendsto_atTop
  have hBlim : Tendsto (fun n => B n / Real.log n) atTop (𝓝 (2/3)) := by
    simpa only [B, add_div, show (1/3 : ℝ) + 1/3 = 2/3 by ring] using
      (log_partner_ratio (α := α) (sub_pos.mpr hy')).add (log_partner_ratio (α := α) hy)
  have hjlim : Tendsto (fun n => j * (B n / Real.log n)) atTop (𝓝 (2*j/3)) := by
    rw [show 2*j/3 = j*(2/3) by ring]
    exact hBlim.const_mul j
  have hsmall := hratio.const_mul (2*K)
  rw [mul_zero] at hsmall
  filter_upwards [LEANI1.eventually_cutoff_geometry (z := 0) (R := 0) hy hy' hα,
    hN.eventually_gt_atTop 1, hwidth.eventually_lt_const hδ,
    hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    hsmall.eventually_le_const (by positivity : 0 < ε/8),
    hdlim.eventually_le_const (by positivity : 0 < ε/4),
    hBlim.eventually_le_const (by norm_num : (2/3 : ℝ) < 1),
    Metric.tendsto_nhds.mp hjlim (ε/4) (by positivity)]
    with n ⟨hc,h₀,h₁,_,_⟩ hn hlocal hcut hsmall' hD hB hj w u hw hu
  let c := LEANI1.cutoff α n
  let L := Real.log n
  have hL₀ : 0 < L := Real.log_pos hn
  have hstrip : width n ≤ c/2 := by
    have h := (div_le_iff₀ hc).mp hcut
    linarith
  have hwc := hw.trans hstrip
  have huc := hu.trans hstrip
  have hrev : |y-w| ≤ c/2 := by rwa [abs_sub_comm]
  have huδ := hu.trans_lt hlocal
  have hright := LEANJ1.partner_log_error (a := y-w) (j := j) (M := K) hc h₁ hrev hK₀
    (k := fun d => k (u,y+d)) (fun d _ => hkb _)
    (fun d hd => by rw [← hkj]; exact (hnear u d huδ (hc.le.trans hd.1)).1)
    (partner_integrable (hk.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (fun d => hkb (u,y+d)) hc h₁ hrev)
  have hleft := LEANJ1.partner_log_error (a := w-y) (j := j) (M := K) hc h₀ hwc hK₀
    (k := fun d => k (y-d,u)) (fun d _ => hkb _)
    (fun d hd => by rw [← hkj]; exact (hnear u d huδ (hc.le.trans hd.1)).2)
    (partner_integrable (hk.comp ((measurable_const.sub measurable_id).prodMk measurable_const))
      (fun d => hkb (y-d,u)) hc h₀ hwc)
  rw [abs_sub_comm y w] at hright
  let tail := 1/w * (∫ v in Ioo (0 : ℝ) 1, pairWeight J (u,v)) +
    1/(1-w) * (∫ v in Ioo (0 : ℝ) 1, pairWeight J (v,u))
  have htail : |tail| ≤ 2*K/y + 2*K/(1-y) := by
    have aux {s t a : ℝ} (hs : 0 < s) (ht : s/2 ≤ t) (ha : |a| ≤ K) :
        |1/t*a| ≤ 2*K/s := by
      have hs' : 0 < s/2 := by positivity
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (hs'.trans_le ht)),
        show 2*K/s = (1/(s/2))*K by ring]
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one hs' ht) ha (abs_nonneg _) (by positivity)
    obtain ⟨hwl,hwu⟩ := abs_le.mp hwc
    exact (abs_add_le _ _).trans (add_le_add
      (aux hy (by linarith) (outer_bound (fun v => weight_bound (fun q _ => hK q) (u,v))))
      (aux (sub_pos.mpr hy') (by linarith)
        (outer_bound (fun v => weight_bound (fun q _ => hK q) (v,u)))))
  have herr : |LEANJ1.information J y c w u - j*B n| ≤
      D + (ε/8 + 2*K*(|w-y|/c))*B n := by
    rw [information_split hJ (fun q _ => hK q) hc h₀ h₁ hwc huc]
    change |tail + _ + _ - _| ≤ _
    dsimp [B]
    have combine (f g x x' : ℝ) : |tail+f+g-j*(x+x')| ≤ |tail|+|f-j*x|+|g-j*x'| := by
      rw [show tail+f+g-j*(x+x') = (tail+(f-j*x))+(g-j*x') by ring]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    apply (combine _ _ _ _).trans
    apply (add_le_add (add_le_add htail hright) hleft).trans
    dsimp [D]
    nlinarith only [mul_nonneg hC hc.le]
  have hf : 2*K*(|w-y|/c) ≤ ε/8 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw hc.le) (by positivity)).trans hsmall'
  have herr' : |LEANJ1.information J y c w u/L-j*(B n/L)| ≤ ε/2 := by
    rw [show LEANJ1.information J y c w u/L-j*(B n/L) =
      (LEANJ1.information J y c w u-j*B n)/L by ring, abs_div, abs_of_pos hL₀]
    apply (div_le_div_of_nonneg_right herr hL₀.le).trans
    rw [add_div, mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left hB
      (show 0 ≤ ε/8 + 2*K*(|w-y|/c) by positivity)
    linarith only [h, hD, hf]
  rw [Real.dist_eq] at hj
  change |LEANJ1.information J y c w u/L-2*j/3| ≤ ε
  rw [show LEANJ1.information J y c w u/L-2*j/3 =
    (LEANJ1.information J y c w u/L-j*(B n/L))+(j*(B n/L)-2*j/3) by ring]
  exact (abs_add_le _ _).trans (by linarith only [herr', hj, hε])

open private integrated_scores signed_density_bias from GW.LEANJ1.Drift

private theorem cell_mean_lower (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y c r L s t v σ ε D : ℝ} {n : ℕ} (hK : ∀ q, |J q| ≤ K)
    (hr : 0 < r) (hc : 0 < c) (hL : 0 < L) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hnorm : (n : ℝ)*r^3*L = 1) (hst : s ≤ t)
    (hw : |y+r*v-y| ≤ c/2)
    (hvisit : ∀ u ∈ Icc s t, |y+r*u-y| ≤ c/2)
    (hinfo : ∀ u ∈ Icc s t,
      |LEANJ1.information J y c (y+r*v) (y+r*u)/L-σ| ≤ ε)
    (hD : ∀ u ∈ Icc s t, |u-v| ≤ D) :
    σ/2*((t-v)^2-(s-v)^2) - (t-s)*(D*ε+4*K*((n : ℝ)*r^2*c)) ≤
      (n : ℝ) * ∫ o : Observation,
        retained y c r (y+r*v) (y+r*s) (y+r*t) (visitPair o.1) o.2 ∂observationLaw μ id := by
  let w := y+r*v
  let g (u : ℝ) := (n : ℝ)*r*LEANJ1.signedDensity J y c r w (y+r*u)
  have hst' := add_le_add_left (mul_le_mul_of_nonneg_left hst hr.le) y
  have hspan : Ioc (y+r*s) (y+r*t) ⊆ Ioo (0 : ℝ) 1 := by
    intro u hu
    obtain ⟨hs,_⟩ := abs_le.mp (hvisit s ⟨le_rfl,hst⟩)
    obtain ⟨_,ht⟩ := abs_le.mp (hvisit t ⟨hst,le_rfl⟩)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hb : y+r*t < y+c := by linarith [(abs_le.mp (hvisit t ⟨hst,le_rfl⟩)).2]
  rw [LEANJ1.signed_cell_integral μ hJ hμ (fun q _ => hK q) hr.le hc hw h₀ h₁ hb hst' hspan]
  have hg : (∫ u in s..t, g u) =
      (n : ℝ)*∫ u in y+r*s..y+r*t, LEANJ1.signedDensity J y c r w u := by
    unfold g
    rw [intervalIntegral.integral_const_mul]
    have he := intervalIntegral.integral_comp_mul_add (a := s) (b := t)
      (f := LEANJ1.signedDensity J y c r w) hr.ne' y
    simp only [smul_eq_mul, add_comm y] at he ⊢
    rw [he]
    field_simp
    ring
  change _ ≤ (n : ℝ)*∫ u in y+r*s..y+r*t, LEANJ1.signedDensity J y c r w u
  rw [← hg]
  obtain ⟨hl,hu⟩ := integrated_scores hJ (fun q _ => hK q) hr.le hc hw h₀ h₁
    (a := y+r*s) (b := y+r*t)
  have hI : IntervalIntegrable (LEANJ1.signedDensity J y c r w) volume (y+r*s) (y+r*t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst').mpr (hl.add hu)
  have hi := (hI.comp_add_left y).comp_mul_left r
  have hin : IntervalIntegrable g volume s t := by
    simpa only [g, Function.comp_def, add_comm y, add_sub_cancel_right,
      mul_div_cancel_left₀ _ hr.ne'] using hi.const_mul ((n : ℝ)*r)
  have hlin : IntervalIntegrable (fun u : ℝ => σ*(u-v)) volume s t :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have herr (u : ℝ) (hu : u ∈ Ioc s t) : |g u-σ*(u-v)| ≤ D*ε+4*K*((n : ℝ)*r^2*c) := by
    have hu' : u ∈ Icc s t := ⟨hu.1.le,hu.2⟩
    have hshift := hvisit u hu'
    have hclose : y+r*u ∈ Ioo (y-c) (y+c) := by
      obtain ⟨hlo,hhi⟩ := abs_le.mp hshift
      exact ⟨by linarith,by linarith⟩
    have hβ := signed_density_bias (fun q _ => hK q) hr.le hc.le hclose
    have hflat : (n : ℝ)*r^3 = 1/L := (eq_div_iff hL.ne').mpr hnorm
    have heq : g u = (n : ℝ)*r*LEANJ1.signedDensity J y c r (y+r*u) (y+r*u) +
        (u-v)*(LEANJ1.information J y c w (y+r*u)/L) := by
      unfold g
      rw [LEANJ1.signed_density_eq hJ (fun q _ => hK q) hr.le hc hw h₀ h₁ hshift]
      rw [show y+r*u-(y+r*v)=r*(u-v) by ring]
      rw [show ∀ A B : ℝ, (n:ℝ)*r*(A+r*(r*(u-v))*B) =
        (n:ℝ)*r*A + ((n:ℝ)*r^3)*(u-v)*B by intros; ring, hflat]
      ring
    rw [heq, add_sub_assoc, mul_comm σ (u-v), ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)*r), abs_mul]
    have hprod := mul_le_mul (hD u hu') (hinfo u hu') (abs_nonneg _) ((abs_nonneg _).trans (hD u hu'))
    have hscaled := mul_le_mul_of_nonneg_left hβ (show 0 ≤ (n : ℝ)*r by positivity)
    calc
      _ ≤ (n : ℝ)*r*(4*K*r*c) + D*ε := add_le_add hscaled hprod
      _ = _ := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => g u-σ*(u-v)) (a := s) (b := t) (C := D*ε+4*K*((n : ℝ)*r^2*c))
    (fun u hu => by rw [Real.norm_eq_abs]; exact herr u (by rwa [uIoc_of_le hst] at hu))
  have hquad := LEANG4.oracle_quadratic_drift (-s) t v σ
  rw [neg_neg] at hquad
  rw [intervalIntegral.integral_sub hin hlin, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst), hquad] at hbound
  linarith [(abs_le.mp hbound).1]

/-- A quadratic population drift bound uniform over prefixes in the
growing strip, including prefix lengths that depend on the sample size. -/
theorem eventual_growing_prefix_drift
    (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y α : ℝ} (hK : ∀ q, |J q| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 < J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α) (hα' : α < 1)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0))
    (hratio : Tendsto (fun n => width n / LEANI1.cutoff α n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ a z p : ℝ, 1 ≤ a → z ≤ a/2 → 0 ≤ p →
      LEANI1.scale n * |z| ≤ width n → LEANI1.scale n * |a+p| ≤ width n →
      let r := LEANI1.scale n
      let c := LEANI1.cutoff α n
      let x := LEANINT.testLevel y z n
      (2*J (y,y)/3)/16 * (p*(2*a+p)) ≤
        (n : ℝ) * ∫ o, growingMark y c r (y+r*a) (y+r*(a+p))
          (midpointLevel y c x) o ∂observationLaw μ id := by
  let σ := 2*J (y,y)/3
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hβlim := (LEANI1.cutoff_bias_scale_vanish hα').const_mul (4*K)
  rw [mul_zero] at hβlim
  filter_upwards [uniform_information_on_strip hJ hK hcont hdiag.le hy hy' hα width hwidth hratio
    (σ/32) (by positivity), hβlim.eventually_le_const (show 0 < σ/32 by positivity),
    LEANI1.eventually_cutoff_geometry (z := 0) (R := 0) hy hy' hα,
    hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop (1 : ℕ)] with n hinfo hβ ⟨hc,h₀,h₁,_,_⟩ hcut hn a z p ha hz hp hx hb
  dsimp only
  let r := LEANI1.scale n
  let c := LEANI1.cutoff α n
  let L := Real.log n
  let x := LEANINT.testLevel y z n
  let m := a+p/2
  let b := a+p
  let v₁ := (z+m)/2
  let v₂ := (z+b)/2
  let D := b-z
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := Real.log_pos hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) hL) _)
  have hnorm : (n : ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization (by linarith) hL
  have hbound : width n ≤ c/2 := by linarith [(div_le_iff₀ hc).mp hcut]
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m,b]; linarith
  have hzₐ : z ≤ a := by linarith
  have hstrip (u : ℝ) (hu : u ∈ Icc z b) : |y+r*u-y| ≤ width n := by
    rw [add_sub_cancel_left, abs_le]
    have hlo := mul_le_mul_of_nonneg_left hu.1 hr.le
    have hhi := mul_le_mul_of_nonneg_left hu.2 hr.le
    have hzl := mul_le_mul_of_nonneg_left (neg_abs_le z) hr.le
    have hbu := mul_le_mul_of_nonneg_left (le_abs_self b) hr.le
    constructor <;> linarith only [hlo,hhi,hzl,hbu,hx,hb]
  have hzm : z ≤ m := hzₐ.trans ham
  have hzb : z ≤ b := hzm.trans hmb
  have midpoint_mem {q : ℝ} (hlo : z ≤ q) (hhi : q ≤ b) : (z+q)/2 ∈ Icc z b := by
    constructor
    · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [mul_two]
      exact add_le_add_left hlo z
    · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      rw [mul_two]
      exact add_le_add hzb hhi
  have hv₁ : v₁ ∈ Icc z b := midpoint_mem hzm hmb
  have hv₂ : v₂ ∈ Icc z b := midpoint_mem hzb le_rfl
  have hcell {s t v : ℝ} (hs : z ≤ s) (ht : t ≤ b) (hst : s ≤ t) (hv : v ∈ Icc z b) :=
    cell_mean_lower μ hJ hμ hK hr hc hL h₀ h₁ hnorm hst ((hstrip v hv).trans hbound)
      (fun u hu => (hstrip u ⟨hs.trans hu.1,hu.2.trans ht⟩).trans hbound)
      (fun u hu => hinfo (y+r*v) (y+r*u) (hstrip v hv) (hstrip u ⟨hs.trans hu.1,hu.2.trans ht⟩))
      (D := D) (fun u hu => abs_le.mpr ⟨by dsimp [D]; linarith [hv.2,hu.1],
        by dsimp [D]; linarith [hv.1,hu.2]⟩)
  have h₁mean := hcell hzₐ hmb ham hv₁
  have h₂mean := hcell (hzₐ.trans ham) le_rfl hmb hv₂
  have hW : Measurable (midpointLevel y c x) :=
    measurable_const.max (measurable_const.min ((measurable_const.add measurable_id).div_const 2))
  have hWb (t : ℝ) : |midpointLevel y c x t-y| ≤ c/2 := by
    apply abs_le.mpr
    unfold midpointLevel
    constructor
    · linarith [le_max_left (y-c/2) (min (y+c/2) ((x+t)/2))]
    · linarith [max_le (show y-c/2 ≤ y+c/2 by linarith) (min_le_left (y+c/2) ((x+t)/2))]
  have hfreeze (t s : ℝ) (hs : (z+s)/2 ∈ Icc z b) (ht : t ≤ y+r*s) :
      midpointLevel y c x t ≤ y+r*((z+s)/2) := by
    have hl := (abs_le.mp ((hstrip _ hs).trans hbound)).1
    unfold midpointLevel
    apply max_le (by linarith)
    apply (min_le_right _ _).trans
    change (y+r*z+t)/2 ≤ _
    linarith
  have hwindow : y+r*b < y+c := by
    have hu := (abs_le.mp ((hstrip b ⟨hzb,le_rfl⟩).trans hbound)).2
    have hc' : 0 < c := hc
    exact ((sub_le_iff_le_add).mp hu).trans_lt
      (by rw [add_comm]; exact add_lt_add_left (half_lt_self hc') y)
  have hmean := growing_two_cell_mean μ hW hr.le hc h₀ h₁ hWb
    ((hstrip _ hv₁).trans hbound) ((hstrip _ hv₂).trans hbound)
    (add_le_add_left (mul_le_mul_of_nonneg_left ham hr.le) y)
    (add_le_add_left (mul_le_mul_of_nonneg_left hmb hr.le) y) hwindow
    (fun t ht => hfreeze t m hv₁ ht.2) (fun t ht => hfreeze t b hv₂ ht.2)
  have hmul := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  rw [mul_add] at hmul
  have hsum := (add_le_add h₁mean h₂mean).trans hmul
  have hquad : σ/2*((m-v₁)^2-(a-v₁)^2)+σ/2*((b-v₂)^2-(m-v₂)^2) =
      σ*(p*(a-z)/2+p^2/8) := by dsimp [m,b,v₁,v₂]; ring
  have hmargin : σ/16*(p*(2*a+p)) ≤
      σ*(p*(a-z)/2+p^2/8) - p*(D*(σ/32)+4*K*((n : ℝ)*r^2*c)) := by
    change 4*K*((n : ℝ)*r^2*c) ≤ σ/32 at hβ
    have hβp : p*(4*K*((n : ℝ)*r^2*c)) ≤ p*(σ/32) :=
      mul_le_mul_of_nonneg_left hβ hp
    have hza := mul_le_mul_of_nonneg_left (show a/2 ≤ a-z by linarith) (mul_nonneg hσ.le hp)
    have hpa := mul_le_mul_of_nonneg_left ha (mul_nonneg hσ.le hp)
    have hp2 := mul_nonneg hσ.le (sq_nonneg p)
    change σ/16*(p*(2*a+p)) ≤
      σ*(p*(a-z)/2+p^2/8) - p*((a+p-z)*(σ/32)+4*K*((n : ℝ)*r^2*c))
    ring_nf at hβp hza hpa hp2 ⊢
    linarith only [hβp, hza, hpa, hp2, mul_nonneg hσ.le hp]
  change σ/16*(p*(2*a+p)) ≤ (n : ℝ)*∫ o,
    growingMark y c r (y+r*a) (y+r*b) (midpointLevel y c x) o ∂observationLaw μ id
  refine hmargin.trans ?_
  convert hsum using 1
  rw [← hquad]
  dsimp [b]
  ring

/-- Independence is not needed for this equality of means. The coordinate
marginals of the finite product law are enough. -/
theorem growing_sample_mean (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    (n : ℕ) {y c r l b : ℝ} {w : ℝ → ℝ} (hw : Measurable w)
    (hr : 0 ≤ r) (hc : 0 < c) (h₀ : c ≤ y) (h₁ : c ≤ 1-y)
    (hlevel : ∀ t, |w t-y| ≤ c/2) :
    (∫ s : Sample n, ∑ i, growingMark y c r l b w (s i) ∂sampleLaw μ id n) =
      (n : ℝ)*∫ o, growingMark y c r l b w o ∂observationLaw μ id := by
  letI := sampleLaw_probability μ validCDF_id n
  let Y := growingMark y c r l b w
  have hm : Measurable Y := measurable_growing hw ..
  have hi (i : Fin n) : Integrable (fun s : Sample n => Y (s i)) (sampleLaw μ id n) :=
    ⟨(hm.comp (measurable_pi_apply i)).aestronglyMeasurable,
      hasFiniteIntegral_of_bounded (C := 2*r/c) (ae_of_all _ fun s => by
        rw [Real.norm_eq_abs]
        exact growing_bound hr hc h₀ h₁ hlevel (s i))⟩
  change (∫ s : Sample n, ∑ i, Y (s i) ∂sampleLaw μ id n) = _
  rw [integral_finset_sum _ fun i _ => hi i]
  have hproj (i : Fin n) : (∫ s : Sample n, Y (s i) ∂sampleLaw μ id n) =
      ∫ o, Y o ∂observationLaw μ id := by
    rw [← sampleLaw_map_eval μ i,
      integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable]
  simp only [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Y]

open private eventually_cutoff_small from GW.LEANJ2.SecondMoment

/-- A bounded multiple of the cube-root window is a valid growing strip
for the boundary cutoff whenever its logarithmic exponent exceeds 1/3. -/
theorem cube_root_strip_limits {α C : ℝ} (hα : 1/3 < α) :
    let width := fun n : ℕ => C * LEANI1.cutoff (1/3) n
    Tendsto width atTop (𝓝 0) ∧
      Tendsto (fun n => width n / LEANI1.cutoff α n) atTop (𝓝 0) := by
  dsimp only
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hN
  have hpos := LEANI1.eventually_cutoff_geometry (y := 1/2) (α := 1/3) (z := 0) (R := 0)
    (by norm_num) (by norm_num) (by norm_num)
  have ht : Tendsto (LEANI1.cutoff (1/3)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpos, eventually_cutoff_small (1/3) hε] with n h hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos h.1]
  constructor
  · simpa using ht.const_mul C
  · have H := ((tendsto_rpow_neg_atTop (show 0 < α-1/3 by linarith)).comp hL).const_mul C
    rw [mul_zero] at H
    apply H.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    have hl := Real.log_pos hn
    have hr : 0 < LEANI1.scale n :=
      inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) hl) _)
    dsimp only [Function.comp_apply]
    rw [show -(α-1/3) = 1/3-α by ring, Real.rpow_sub hl, LEANI1.cutoff, LEANI1.cutoff]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hl α).ne']
    ring

open private secants_integrable leftSecant rightSecant from GW.LEANJ1.Drift
open private rightRow leftRow k₀ from GW.LEANJ2.SecondMoment

private theorem center_rows_le_information {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {K y c u : ℝ} (hK : ∀ q, |J q| ≤ K) (hc : 0 < c)
    (h₀ : c ≤ y) (h₁ : c ≤ 1-y) (hu : |u-y| ≤ c/2) :
    rightRow J y c y u + leftRow J y c y u ≤ 2 * LEANJ1.information J y c y u := by
  have hy : 0 < y := hc.trans_le h₀
  have hy' : 0 < 1-y := hc.trans_le h₁
  have hw : |y-y| ≤ c/2 := by rw [sub_self, abs_zero]; positivity
  obtain ⟨hiL,hiR⟩ := secants_integrable hJ (fun q _ => hK q) hc hw h₀ h₁ (u := u)
  obtain ⟨hul,huu⟩ := abs_le.mp hu
  have hk (q : ℝ × ℝ) : 0 ≤ k₀ J q := NNReal.coe_nonneg _
  have sq_le {d q : ℝ} (hd : 0 < d) (hq : q ≤ 2*d) : q*(1/d)^2 ≤ 2*(1/d) := by
    rw [show q*(1/d)^2 = (q/d)*(1/d) by ring]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mpr hq) (by positivity)
  unfold rightRow leftRow LEANJ1.information
  rw [mul_add, ← integral_const_mul, ← integral_const_mul]
  apply add_le_add
  · refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_) (hiL.const_mul 2)
      (ae_of_all _ fun v => ?_)
    all_goals dsimp only [Pi.zero_apply]
    · by_cases hv : (u,v) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, lowerKernel]
        exact mul_nonneg (hk _) (add_nonneg (mul_nonneg hv.1.1.le (sq_nonneg _))
          (by
            split
            · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
            · exact le_rfl))
      · rw [indicator_of_not_mem hv]
    · by_cases hv : (u,v) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, leftSecant, pairWeight, indicator_of_mem hv, lowerKernel]
        change k₀ J (u,v) * _ ≤ 2 * (k₀ J (u,v) * _)
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hk _)
        rw [mul_add]
        apply add_le_add (sq_le hy (by linarith))
        split_ifs with hv'
        · rw [show y-v = -(v-y) by ring, div_neg, neg_sq]
          exact sq_le (by linarith) (by linarith)
        · norm_num
      · simp [leftSecant, pairWeight, indicator_of_not_mem hv]
  · refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_) (hiR.const_mul 2)
      (ae_of_all _ fun v => ?_)
    all_goals dsimp only [Pi.zero_apply]
    · by_cases hv : (v,u) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, upperKernel]
        exact mul_nonneg (hk _) (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hv.2.1.2.le) (sq_nonneg _))
          (by
            split
            · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
            · exact le_rfl))
      · rw [indicator_of_not_mem hv]
    · by_cases hv : (v,u) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, rightSecant, pairWeight, indicator_of_mem hv, upperKernel]
        change k₀ J (v,u) * _ ≤ 2 * (k₀ J (v,u) * _)
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (hk _)
        rw [mul_add, show y-1 = -(1-y) by ring, div_neg, neg_sq]
        apply add_le_add (sq_le hy' (by linarith))
        split_ifs with hv'
        · exact sq_le (by linarith) (by linarith)
        · norm_num
      · simp [rightSecant, pairWeight, indicator_of_not_mem hv]

/-- The fixed center-level parent has a second moment linear in its
rescaled length, uniformly on the growing strip. -/
theorem eventual_center_parent_second (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {K y α : ℝ} (hK : ∀ q, |J q| ≤ K) (hcont : ContinuousAt J (y,y))
    (hdiag : 0 ≤ J (y,y)) (hy : 0 < y) (hy' : y < 1) (hα : 0 < α)
    (width : ℕ → ℝ) (hwidth : Tendsto width atTop (𝓝 0))
    (hratio : Tendsto (fun n => width n / LEANI1.cutoff α n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ l b : ℝ, l ≤ b → |l-y| ≤ width n → |b-y| ≤ width n →
      let r := LEANI1.scale n
      let c := LEANI1.cutoff α n
      (n : ℝ) * (∫ o : Observation, retained y c r y l b (visitPair o.1) o.2 ^ 2
        ∂observationLaw μ id) ≤ 2*(2*J (y,y)/3 + 1) * ((b-l)/r) := by
  filter_upwards [uniform_information_on_strip hJ hK hcont hdiag hy hy' hα width hwidth hratio 1 one_pos,
    LEANI1.eventually_cutoff_geometry (z := 0) (R := 0) hy hy' hα,
    hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    eventually_gt_atTop (1 : ℕ)] with n hi ⟨hc,h₀,h₁,_,_⟩ hcut hn l b hlb hl hb
  dsimp only
  let r := LEANI1.scale n
  let c := LEANI1.cutoff α n
  let L := Real.log n
  let C := 2*(2*J (y,y)/3+1)
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := Real.log_pos hn'
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos (by linarith) hL) _)
  have hstrip : width n ≤ c/2 := by linarith [(div_le_iff₀ hc).mp hcut]
  have hcenter : |y-y| ≤ c/2 := by rw [sub_self,abs_zero]; positivity
  have hnorm : (n : ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization (by linarith) hL
  rw [LEANJ2.retained_second_moment_rows μ hJ hμ (fun q _ => hK q) hr.le hc hcenter h₀ h₁
    (by linarith [(abs_le.mp (hl.trans hstrip)).1]) (by linarith [(abs_le.mp (hb.trans hstrip)).2])]
  have hup (u : ℝ) (hu : u ∈ Icc l b) : |u-y| ≤ width n :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hl).1,hu.1],by linarith [(abs_le.mp hb).2,hu.2]⟩
  have hrow (u : ℝ) (hu : u ∈ Ioc l b) :
      rightRow J y c y u + leftRow J y c y u ≤ C*L := by
    have hu' := hup u ⟨hu.1.le,hu.2⟩
    have hcy : |y-y| ≤ width n := by rw [sub_self,abs_zero]; exact (abs_nonneg _).trans hl
    have hinfo := (abs_le.mp (hi y u hcy hu')).2
    have hinfo' : LEANJ1.information J y c y u ≤ (2*J (y,y)/3+1)*L := by
      apply (div_le_iff₀ hL).mp
      linarith
    exact (center_rows_le_information hJ hK hc h₀ h₁ (hu'.trans hstrip)).trans
      (by dsimp [C]; linarith)
  have hrows₀ (u : ℝ) : 0 ≤ rightRow J y c y u + leftRow J y c y u := by
    apply add_nonneg
    · apply integral_nonneg
      intro v
      dsimp only [Pi.zero_apply]
      by_cases hv : (u,v) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, lowerKernel]
        exact mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (mul_nonneg hv.1.1.le (sq_nonneg _))
          (by
            split
            · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
            · exact le_rfl))
      · simp [indicator_of_not_mem hv]
    · apply integral_nonneg
      intro v
      dsimp only [Pi.zero_apply]
      by_cases hv : (v,u) ∈ orderedTriangle 0 1
      · rw [indicator_of_mem hv, upperKernel]
        exact mul_nonneg (NNReal.coe_nonneg _) (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hv.2.1.2.le) (sq_nonneg _))
          (by
            split
            · exact mul_nonneg (sub_nonneg.mpr hv.2.2.le) (sq_nonneg _)
            · exact le_rfl))
      · simp [indicator_of_not_mem hv]
  have hI : (∫ u in Ioc l b, rightRow J y c y u + leftRow J y c y u) ≤ (b-l)*(C*L) := by
    calc
      _ ≤ ∫ u in Ioc l b, C*L := by
        apply integral_mono_of_nonneg (ae_of_all _ hrows₀) (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hrow u hu
      _ = (b-l)*(C*L) := by
        rw [← intervalIntegral.integral_of_le hlb, intervalIntegral.integral_const, smul_eq_mul]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hI (show 0 ≤ (n : ℝ)*r^2 by positivity)).trans_eq ?_
  change (n : ℝ)*r^2*((b-l)*(C*L)) = C*((b-l)/r)
  rw [← mul_div_assoc]
  apply (eq_div_iff hr.ne').mpr
  linear_combination (b-l)*C*hnorm

#print axioms retained_antitone
#print axioms retained_sq_le
#print axioms growing_second_moment_le
#print axioms growing_dyadic_of_center
#print axioms growing_two_cell_mean
#print axioms midpointLevel_eq
#print axioms eventual_fixed_prefix_drift
#print axioms uniform_information_on_strip
#print axioms eventual_growing_prefix_drift
#print axioms growing_sample_mean
#print axioms cube_root_strip_limits
#print axioms eventual_center_parent_second

end

end GW.LEANK1
