import GW.LEANFULLB.StripeOracleCoordinate
import GW.LEANFULLB.StripeDiscarded
import GW.LEANH4.Direction

/-! Rowwise damped likelihood bounds for the stripe experiment. -/

open Set
open scoped BigOperators

namespace GW.LEANFULLB

open LeanHalv
open LEANG1 (fits reduce visitPair)
open LEANH1 (density)
open LEANH4 (LabeledObservation cellDerivative fit_damped_direction_nonpos)
open private usesFirstVisit from GW.LEANFULLB.StripeOracleCoordinate

/-- Each retained local score is a reciprocal of the local level minus
a fixed partner (0 or 1 for the tails). A common gap floor at both
ends of the comparison segment suffices for the damping estimate. -/
theorem stripe_retained_reciprocal {x ρ η v w c d : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hx : x < w) (hd : 0 < d)
    (hgap : (w-c ≥ d ∧ v-c ≥ d) ∨ (c-w ≥ d ∧ c-v ≥ d)) :
    psi x ρ η v * (w-c)⁻¹ - ρ * d⁻¹^2 * Real.exp (-(w-x)/ρ) ≤
      psi x ρ η v * (v-c)⁻¹ := by
  have hseg : ∀ u ∈ uIcc w v, d ≤ |u-c| := by
    intro u hu
    rw [uIcc, mem_Icc] at hu
    rcases hgap with h | h
    · exact (show d ≤ u-c by linarith [(le_min (show c+d ≤ w by linarith)
        (show c+d ≤ v by linarith)).trans hu.1]).trans (le_abs_self _)
    · exact (show d ≤ -(u-c) by linarith [hu.2.trans (max_le
        (show w ≤ c-d by linarith) (show v ≤ c-d by linarith))]).trans (neg_le_abs _)
  have hderiv (u : ℝ) (hu : u ∈ uIcc w v) :
      HasDerivAt (fun a : ℝ => (a-c)⁻¹) (-((u-c)⁻¹)^2) u := by
    have hne : u-c ≠ 0 := abs_pos.mp (hd.trans_le (hseg u hu))
    convert ((hasDerivAt_id u).sub_const c).inv hne using 1
    simp [inv_pow, div_eq_mul_inv]
  refine retained_score hρ hη hx (sq_nonneg _) ?_
    (fun u hu => (hderiv u hu).hasDerivWithinAt) ?_
  · exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc w v)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
      (fun u _ => neg_nonpos.mpr (sq_nonneg _))
  · intro u hu
    rw [abs_neg, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_inv]
    exact pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (hd.trans_le (hseg u hu)) hd).2 (hseg u hu)) 2

/-- For a retained baseline middle mark the two comparison levels stay
on the same side of the fitted partner and at least half a true gap away. -/
theorem stripe_retained_base_segment {t p w f c b D : ℝ}
    (hb : 0 < b) (hlocal : |t-1/2| ≤ b/4) (hremote : b ≤ |p-1/2|)
    (hw : |w-t| ≤ b/4) (hf : |f-t| ≤ D) (hc : |c-p| ≤ D) (hD : D ≤ b/8) :
    let d := |p-t|/2
    (0 < d ∧ 3*b/8 ≤ d) ∧
      ((p < t → w-c ≥ d ∧ f-c ≥ d) ∧ (t < p → c-w ≥ d ∧ c-f ≥ d)) := by
  dsimp only
  have hdist := stripe_retained_gap hlocal hremote
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro hp
    rw [abs_of_neg (sub_neg.mpr hp), neg_sub] at hdist ⊢
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hf).1, (abs_le.mp hc).2]
  · intro hp
    rw [abs_of_pos (sub_pos.mpr hp)] at hdist ⊢
    constructor <;> linarith [(abs_le.mp hw).2, (abs_le.mp hf).2, (abs_le.mp hc).1]

/-- Either tail has a gap floor of one quarter on the segment if
the fitted and trial levels lie in the middle half of the unit interval. -/
theorem stripe_retained_tail_segment {v w : ℝ}
    (hv : v ∈ Icc (1/4 : ℝ) (3/4)) (hw : w ∈ Icc (1/4 : ℝ) (3/4)) :
    (w-0 ≥ 1/4 ∧ v-0 ≥ 1/4) ∧ (1-w ≥ 1/4 ∧ 1-v ≥ 1/4) := by
  exact ⟨⟨by linarith [hw.1], by linarith [hv.1]⟩, by linarith [hw.2], by linarith [hv.2]⟩

/-- The terminal fitted partner of the stripe stays at least one
eighth above both local comparison levels. -/
theorem stripe_retained_remote_segment {v w c : ℝ}
    (hv : v ≤ 5/8) (hw : w ≤ 5/8) (hc : 3/4 ≤ c) :
    c-w ≥ 1/8 ∧ c-v ≥ 1/8 := by
  exact ⟨by linarith, by linarith⟩

/-- One damping allowance covers the tails, the stripe and the baseline
middle marks. The distance to the test level can use the common minimum
on the window. -/
theorem stripe_retained_damping_bound {x ρ η v w c d b δ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ) (hsep : δ ≤ w-x)
    (hb : 0 < b) (hd : 0 < d) (hfloor : 1/8 ≤ d ∨ 3*b/8 ≤ d)
    (hgap : (w-c ≥ d ∧ v-c ≥ d) ∨ (c-w ≥ d ∧ c-v ≥ d)) :
    psi x ρ η v * (w-c)⁻¹ -
        64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ)) ≤ psi x ρ η v * (v-c)⁻¹ := by
  have hH : d⁻¹^2 ≤ 64*(1+b⁻¹^2) := by
    rcases hfloor with h | h
    · have hInv : d⁻¹ ≤ 8 := by
        simpa using (inv_le_inv₀ hd (by norm_num : 0 < (1 : ℝ)/8)).2 h
      have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hInv 2
      nlinarith only [hsq, sq_nonneg b⁻¹]
    · have hdb : b/8 ≤ d := by linarith
      have hInv : d⁻¹ ≤ 8*b⁻¹ := by
        simpa [inv_div] using (inv_le_inv₀ hd (div_pos hb (by norm_num : (0 : ℝ) < 8))).2 hdb
      have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hInv 2
      calc
        _ ≤ (8*b⁻¹)^2 := hsq
        _ ≤ _ := by ring_nf; linarith
  have hExp : Real.exp (-(w-x)/ρ) ≤ Real.exp (-δ/ρ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsep) hρ.le)
  have he : ρ * d⁻¹^2 * Real.exp (-(w-x)/ρ) ≤ 64*(ρ*(1+b⁻¹^2)*Real.exp (-δ/ρ)) := by
    calc
      _ ≤ ρ * (64*(1+b⁻¹^2)) * Real.exp (-δ/ρ) := by gcongr
      _ = _ := by ring
  exact (sub_le_sub_left he _).trans
    (stripe_retained_reciprocal hρ hη (sub_pos.mp (hδ.trans_le hsep)) hd hgap)

/-- The first qualifying endpoint of a discarded baseline middle mark
in the full window. Keeping this coordinate counts the row just once. -/
noncomputable def stripeDiscardedAt (a c b : ℝ) (o : LabeledObservation) : Option ℝ := by
  classical
  exact
    if o.1 = false ∧ o.2.2 = 1 then
      let p := visitPair o.2.1
      if p.1 ∈ Ioc a c ∧ |p.2-1/2| < b then some p.1
      else if p.2 ∈ Ioc a c ∧ |p.1-1/2| < b then some p.2 else none
    else none

/-- The single charge reproduces the discarded-row indicator on
each closed-right prefix of the full window. -/
theorem stripe_discarded_at_prefix {a c u b : ℝ} (hu : u ≤ c)
    (o : LabeledObservation) :
    o ∈ stripeDiscardedRows (Ioc a u) b ↔
      ∃ t, stripeDiscardedAt a c b o = some t ∧ t ≤ u := by
  classical
  let p := visitPair o.2.1
  have hp : p.1 ≤ p.2 := o.2.1.2.1.monotone (by decide : (0 : Fin 2) ≤ 1)
  change (o.1 = false ∧ o.2.2 = 1 ∧
    ((p.1 ∈ Ioc a u ∧ |p.2-1/2| < b) ∨ (p.2 ∈ Ioc a u ∧ |p.1-1/2| < b))) ↔ _
  have hsub : Ioc a u ⊆ Ioc a c := Ioc_subset_Ioc_right hu
  unfold stripeDiscardedAt
  change _ ↔ ∃ t, (if o.1 = false ∧ o.2.2 = 1 then
    if p.1 ∈ Ioc a c ∧ |p.2-1/2| < b then some p.1
    else if p.2 ∈ Ioc a c ∧ |p.1-1/2| < b then some p.2 else none
    else none) = some t ∧ t ≤ u
  by_cases hk : o.1 = false ∧ o.2.2 = 1
  · simp only [hk.1, hk.2, and_self, if_pos, true_and]
    split_ifs with h₁ h₂
    · simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun h => h.elim (fun h => h.1.2) (fun h => hp.trans h.1.2),
        fun ht => Or.inl ⟨⟨h₁.1.1, ht⟩, h₁.2⟩⟩
    · simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun h => h.elim (fun h => (h₁ ⟨hsub h.1, h.2⟩).elim)
        (fun h => h.1.2), fun ht => Or.inr ⟨⟨h₂.1.1, ht⟩, h₂.2⟩⟩
    · simp only [reduceCtorEq, false_and, exists_false]
      exact ⟨fun h => h.elim (fun h => h₁ ⟨hsub h.1, h.2⟩)
        (fun h => h₂ ⟨hsub h.1, h.2⟩), False.elim⟩
  · rw [if_neg hk]
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    exact fun h => hk ⟨h.1, h.2.1⟩

/-- The charge pays for all loss on a discarded middle mark. If the
direction at the lower visit is positive, that visit is the charge. -/
theorem stripe_discarded_direction {a c b x ρ η : ℝ} {F : ℝ → ℝ}
    (hF : Monotone F) (hρ : 0 < ρ) (hη : 0 ≤ η) (hstop : psi x ρ η (F c) = 0)
    (o : LabeledObservation) (hk : o.1 = false) (hj : o.2.2 = 1)
    (ha : (visitPair o.2.1).1 ≠ a)
    (hgap : F (visitPair o.2.1).1 < F (visitPair o.2.1).2)
    (hdis : (visitPair o.2.1).1 ∈ Ioc a c → |(visitPair o.2.1).2-1/2| < b) :
    let p := visitPair o.2.1;
    -(match stripeDiscardedAt a c b o with
      | none => 0
      | some t => (psi x ρ η (F t) + η)/ρ) ≤
      (direction F a x ρ η p.2 - direction F a x ρ η p.1)/(F p.2-F p.1) := by
  dsimp only
  let p := visitPair o.2.1
  have hp : p.1 ≤ p.2 := o.2.1.2.1.monotone (by decide : (0 : Fin 2) ≤ 1)
  change p.1 ≠ a at ha
  change F p.1 < F p.2 at hgap
  change p.1 ∈ Ioc a c → |p.2-1/2| < b at hdis
  have hd := discarded_direction (x := x) (η := η) (tL := a) hρ hp hgap
  have hnonneg : 0 ≤ (match stripeDiscardedAt a c b o with
      | none => 0
      | some t => (psi x ρ η (F t)+η)/ρ) := by
    split
    · exact le_rfl
    · exact div_nonneg (add_nonneg (psi_nonneg ..) hη) hρ.le
  rcases lt_or_gt_of_ne ha with hleft | hright
  · exact (neg_nonpos.mpr hnonneg).trans (hd.1 hleft)
  by_cases hc : c ≤ p.1
  · rw [direction_zero_right hF hρ hc hstop, direction_zero_right hF hρ (hc.trans hp) hstop,
      sub_self, zero_div]
    exact neg_nonpos.mpr hnonneg
  · have hw : p.1 ∈ Ioc a c := ⟨hright, (lt_of_not_ge hc).le⟩
    have hAt : stripeDiscardedAt a c b o = some p.1 := by
      classical
      unfold stripeDiscardedAt
      rw [if_pos ⟨hk, hj⟩]
      exact if_pos ⟨hw, hdis hw⟩
    rw [hAt]
    exact (hd.2 hright.le).2

/-- Abel's inequality for a finite set of real score coordinates, where
tied coordinates already share a single score. The basepoint can be a
zero-score coordinate. Only closed prefixes at support points are needed. -/
theorem stripe_weighted_closed_prefix (S : Finset ℝ) (y m : ℝ) (s w : ℝ → ℝ)
    (hy : y ∈ S) (hbase : ∀ t ∈ S, y ≤ t)
    (hw : Antitone w) (hnonneg : ∀ t ∈ S, 0 ≤ w t)
    (hp : ∀ t ∈ S, m ≤ ∑ u ∈ S.filter (· ≤ t), s u) :
    w y*m ≤ ∑ t ∈ S, w t*s t := by
  classical
  induction S using Finset.induction_on_max generalizing w with
  | h0 => simp at hy
  | step a S hmax ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (hmax _ h)
    have hwhole : m ≤ ∑ t ∈ insert a S, s t := by
      have hfilter : (insert a S).filter (· ≤ a) = insert a S := by
        apply Finset.filter_eq_self.mpr
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact le_rfl
        · exact (hmax _ ht).le
      simpa only [hfilter] using hp a (Finset.mem_insert_self a S)
    by_cases hya : y = a
    · subst y
      have hS : S = ∅ := by
        ext t
        simp only [Finset.not_mem_empty, iff_false]
        exact fun ht => (not_le_of_gt (hmax _ ht)) (hbase _ (Finset.mem_insert_of_mem ht))
      subst S
      simp at hwhole ⊢
      exact mul_le_mul_of_nonneg_left hwhole (hnonneg a (Finset.mem_insert_self _ _))
    · have hyS := (Finset.mem_insert.mp hy).resolve_left hya
      have hS (t : ℝ) (ht : t ∈ S) : m ≤ ∑ u ∈ S.filter (· ≤ t), s u := by
        have hfilter : (insert a S).filter (· ≤ t) = S.filter (· ≤ t) := by
          rw [Finset.filter_insert, if_neg (not_le_of_gt (hmax _ ht))]
        simpa only [hfilter] using hp t (Finset.mem_insert_of_mem ht)
      have hstep := ih (fun t => w t-w a) hyS (fun t ht => hbase _ (Finset.mem_insert_of_mem ht))
        (fun _ _ ht => sub_le_sub_right (hw ht) _) (fun t ht => sub_nonneg.mpr (hw (hmax _ ht).le)) hS
      have hlast := mul_le_mul_of_nonneg_left hwhole (hnonneg a (Finset.mem_insert_self _ _))
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hstep
      rw [Finset.sum_insert ha] at hlast ⊢
      rw [mul_add] at hlast
      linarith only [hstep, hlast, sub_mul (w y) (w a) m]

/-- Replacing the true partner with its fitted value preserves the
single coordinate that indexes the retained score. -/
theorem stripe_fitted_score_single_coordinate {W : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hW : ∀ t ∈ W, |t-1/2| ≤ b/4) (x c : ℝ) (F : ℝ → ℝ) (o : LabeledObservation) :
    stripeFittedScore (W ∩ Iic c) b x F o =
      (if stripeOracleCoordinate b o ≤ c then stripeFittedScore W b x F o else 0) := by
  classical
  by_cases hi : o.2.2 = 1
  · rcases o with ⟨k, v, i⟩
    change i = 1 at hi
    subst i
    let p := visitPair v
    cases k
    · by_cases hR : b ≤ |p.2-1/2|
      · have h₂ : p.2 ∉ W := fun h => by linarith [hW _ h]
        by_cases h : p.1 ≤ c <;>
          simp [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, ← one_div, p,
            hR, h₂, h]
      · by_cases h : p.2 ≤ c <;>
          simp [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, ← one_div, p,
            hR, h]
    · by_cases h : p.1 ≤ c <;>
        simp [stripeFittedScore, stripeOracleCoordinate, usesFirstVisit, p, h]
  · simpa only [stripeFittedScore, if_pos hi] using
      stripe_oracle_score_single_coordinate hb hW x c o

/-- Group arbitrary finite score jumps by coordinate. Moving jumps at or
before the plateau endpoint to that endpoint preserves both the weighted
sum and every eligible closed prefix. -/
theorem stripe_weighted_sample_prefix {ι : Type*} [Fintype ι]
    {y c m : ℝ} (hyc : y ≤ c) (coord score : ι → ℝ) (w : ℝ → ℝ)
    (hcoord : ∀ i, coord i ≤ c) (hw : Antitone w) (h₀ : ∀ t, 0 ≤ w t)
    (hplateau : ∀ t ≤ y, w t = w y)
    (hp : ∀ u ∈ Icc y c, m ≤ ∑ i, if coord i ≤ u then score i else 0) :
    w y*m ≤ ∑ i, w (coord i)*score i := by
  classical
  let g (i : ι) := max y (coord i)
  let S := insert y (Finset.univ.image g)
  let B (t : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => g i = t), score i
  have hS (t : ℝ) (ht : t ∈ S) : t ∈ Icc y c := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl, hyc⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨le_max_left _ _, max_le hyc (hcoord i)⟩
  have hmaps (i : ι) : g i ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hprefix (t : ℝ) (ht : t ∈ S) : m ≤ ∑ u ∈ S.filter (· ≤ t), B u := by
    dsimp only [B]
    rw [Finset.sum_fiberwise_eq_sum_filter, Finset.sum_filter]
    calc
      m ≤ ∑ i, if coord i ≤ t then score i else 0 := hp t (hS t ht)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.mem_filter, and_iff_right (hmaps i), g, max_le_iff,
          and_iff_right (hS t ht).1]
  calc
    w y*m ≤ ∑ t ∈ S, w t*B t :=
      stripe_weighted_closed_prefix S y m B w (Finset.mem_insert_self _ _)
        (fun t ht => (hS t ht).1) hw (fun t _ => h₀ t) hprefix
    _ = ∑ i, w (g i)*score i := by
      calc
        _ = ∑ t ∈ S, ∑ i ∈ Finset.univ.filter (fun i => g i = t), w (g i)*score i := by
          apply Finset.sum_congr rfl
          intro t _
          dsimp only [B]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = _ := Finset.sum_fiberwise_of_maps_to (fun i _ => hmaps i) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total (coord i) y with hi | hi
      · rw [show g i = y from max_eq_left hi, hplateau _ hi]
      · rw [show g i = coord i from max_eq_right hi]

/-- A charged coordinate belongs to the full window. -/
theorem stripe_discarded_at_mem {a c b t : ℝ} {o : LabeledObservation}
    (h : stripeDiscardedAt a c b o = some t) : t ∈ Ioc a c := by
  classical
  unfold stripeDiscardedAt at h
  by_cases hk : o.1 = false ∧ o.2.2 = 1
  · rw [if_pos hk] at h
    dsimp only at h
    split_ifs at h with h₁ h₂
    · exact (Option.some.inj h) ▸ h₁.1
    · exact (Option.some.inj h) ▸ h₂.1
  · simp [hk] at h

/-- The finite prefix lower bound for the actual labeled rows. A retained
score and a discarded charge keep their respective endpoint coordinates.
The latter contributes one even when both visits fall in a prefix. -/
theorem stripe_weighted_penalized_prefix {n : ℕ} {a y c b x ρ m : ℝ}
    (hyc : y ≤ c) (hb : 0 < b) (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (F : ℝ → ℝ) (row : Fin n → LabeledObservation) (w : ℝ → ℝ)
    (hw : Antitone w) (h₀ : ∀ t, 0 ≤ w t) (hplateau : ∀ t ≤ y, w t = w y)
    (hp : ∀ u ∈ Icc y c, m ≤ (∑ i, stripeFittedScore (Ioc a u) b x F (row i)) -
      stripeDiscardedCount (Ioc a u) b row / ρ) :
    w y*m ≤ (∑ i, w (stripeOracleCoordinate b (row i))*stripeFittedScore (Ioc a c) b x F (row i)) -
      (∑ i, (stripeDiscardedAt a c b (row i)).elim 0 w)/ρ := by
  classical
  let q (i : Fin n) := stripeOracleCoordinate b (row i)
  let B (i : Fin n) := stripeFittedScore (Ioc a c) b x F (row i)
  let charge (i : Fin n) := stripeDiscardedAt a c b (row i)
  let p : Fin n ⊕ Fin n → ℝ := Sum.elim (fun i => min (q i) c) (fun i => (charge i).getD y)
  let s : Fin n ⊕ Fin n → ℝ := Sum.elim B (fun i => (charge i).elim 0 (fun _ => -(1/ρ)))
  have hpbound : ∀ i, p i ≤ c := by
    rintro (i | i)
    · exact min_le_right _ _
    · change (charge i).getD y ≤ c
      cases h : charge i with
      | none => simpa only [h, Option.getD_none] using hyc
      | some t => exact (show (charge i).getD y = t by simp [h]) ▸
          (stripe_discarded_at_mem h).2
  have hB (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      stripeFittedScore (Ioc a u) b x F (row i) = if q i ≤ u then B i else 0 := by
    have he : Ioc a c ∩ Iic u = Ioc a u := by
      ext t
      exact ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨⟨ht.1, ht.2.trans hu⟩, ht.2⟩⟩
    simpa only [he] using stripe_fitted_score_single_coordinate hb hW x u F (row i)
  have hzero (i : Fin n) (hi : ¬ q i ≤ c) : B i = 0 := by
    simpa only [B, if_neg hi] using hB i c le_rfl
  have htermB (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      (if p (Sum.inl i) ≤ u then s (Sum.inl i) else 0) =
        stripeFittedScore (Ioc a u) b x F (row i) := by
    rw [hB i u hu]
    change (if min (q i) c ≤ u then B i else 0) = _
    by_cases hi : q i ≤ c
    · rw [min_eq_left hi]
    · simp [hzero i hi]
  have htermN (i : Fin n) (u : ℝ) (hu : u ≤ c) :
      (if p (Sum.inr i) ≤ u then s (Sum.inr i) else 0) =
        -((stripeDiscardedRows (Ioc a u) b).indicator (fun _ => (1 : ℝ)) (row i))/ρ := by
    have hi := stripe_discarded_at_prefix (a := a) (b := b) hu (row i)
    change (row i ∈ stripeDiscardedRows (Ioc a u) b ↔ ∃ t, charge i = some t ∧ t ≤ u) at hi
    change (if (charge i).getD y ≤ u then (charge i).elim 0 (fun _ => -(1/ρ)) else 0) = _
    cases h : charge i with
    | none =>
      have hn : row i ∉ stripeDiscardedRows (Ioc a u) b := by
        simp [h] at hi
        exact hi
      simp [h, indicator_apply, hn]
    | some t =>
      have ht : row i ∈ stripeDiscardedRows (Ioc a u) b ↔ t ≤ u := by
        simpa only [h, Option.some.injEq, exists_eq_left'] using hi
      simp [h, indicator_apply, ht, apply_ite (fun z : ℝ => -z/ρ), neg_div]
  have hprefix (u : ℝ) (hu : u ∈ Icc y c) : m ≤ ∑ i, if p i ≤ u then s i else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [htermB _ _ hu.2, htermN _ _ hu.2, neg_div, Finset.sum_neg_distrib,
      ← Finset.sum_div, ← sub_eq_add_neg, stripeDiscardedCount]
    exact hp u hu
  have hweighted := stripe_weighted_sample_prefix hyc p s w hpbound hw h₀ hplateau hprefix
  rw [Fintype.sum_sum_type] at hweighted
  have hweightedB (i : Fin n) : w (p (Sum.inl i))*s (Sum.inl i) = w (q i)*B i := by
    change w (min (q i) c)*B i = _
    by_cases hi : q i ≤ c
    · rw [min_eq_left hi]
    · simp [hzero i hi]
  have hweightedN (i : Fin n) :
      w (p (Sum.inr i))*s (Sum.inr i) = -((charge i).elim 0 w)/ρ := by
    change w ((charge i).getD y)*(charge i).elim 0 (fun _ => -(1/ρ)) = _
    cases h : charge i <;> simp [h, neg_div, div_eq_mul_inv]
  simpa only [hweightedB, hweightedN, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← sub_eq_add_neg, q, B, charge] using hweighted

/-- The finite likelihood switch for the observed rows. Given a
rowwise damping estimate and the penalized prefix margin, optimality
of the ordinary fit forces a strict crossing at the target. -/
theorem stripe_strict_crossing_of_rowwise_scores {n : ℕ} {a y c b x ρ η m e : ℝ}
    (hyc : y ≤ c) (hb : 0 < b) (hW : ∀ t ∈ Ioc a c, |t-1/2| ≤ b/4)
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hstop : psi x ρ η 1 = 0)
    {F : ℝ → ℝ} {row : Fin n → LabeledObservation} (hF : F ∈ fits (fun i => (row i).2))
    (hp : ∀ u ∈ Icc y c, m ≤ (∑ i, stripeFittedScore (Ioc a u) b x F (row i)) -
      stripeDiscardedCount (Ioc a u) b row / ρ)
    (hmargin : (n : ℝ)*e+(n : ℝ)*η/ρ < (1-η)*m)
    (hrow : ∀ i, psi x ρ η (F (stripeOracleCoordinate b (row i))) *
      stripeFittedScore (Ioc a c) b x F (row i) - e -
      (stripeDiscardedAt a c b (row i)).elim 0 (fun t => (psi x ρ η (F t)+η)/ρ) ≤
        cellDerivative (direction F a x ρ η) (reduce (row i).2) / density F (row i).2) :
    x < F y := by
  by_contra! hFy
  let w (t : ℝ) := psi x ρ η (F t)
  let s (i : Fin n) := w (stripeOracleCoordinate b (row i)) * stripeFittedScore (Ioc a c) b x F (row i)
  let Q (i : Fin n) := (stripeDiscardedAt a c b (row i)).elim 0 w
  have hw : Antitone w := (psi_antitone hρ).comp_monotone hF.1.1
  have hw₀ (t : ℝ) : 0 ≤ w t := psi_nonneg ..
  have hwy : w y = 1-η := psi_plateau hFy hη₁
  have hplateau (t : ℝ) (ht : t ≤ y) : w t = w y := by
    rw [hwy]
    exact psi_plateau ((hF.1.1 ht).trans hFy) hη₁
  have hweight : (1-η)*m ≤ (∑ i, s i) - (∑ i, Q i)/ρ := by
    have h := stripe_weighted_penalized_prefix hyc hb hW F row w hw hw₀ hplateau hp
    rw [hwy] at h
    exact h
  have hcharge (i : Fin n) :
      (stripeDiscardedAt a c b (row i)).elim 0 (fun t => (w t+η)/ρ) ≤ (Q i+η)/ρ := by
    dsimp only [Q]
    cases h : stripeDiscardedAt a c b (row i)
    · simpa only [h, Option.elim_none, zero_add] using div_nonneg hη hρ.le
    · simp [h]
  have hall (i : Fin n) : s i - e - (Q i+η)/ρ ≤
      cellDerivative (direction F a x ρ η) (reduce (row i).2) / density F (row i).2 := by
    exact (sub_le_sub_left (hcharge i) _).trans (hrow i)
  have hsum := (Finset.sum_le_sum fun i _ => hall i).trans
    (fit_damped_direction_nonpos (tL := a) hF hρ hstop)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div] at hsum
  linarith only [hmargin, hweight, hsum]

#print axioms stripe_retained_reciprocal
#print axioms stripe_retained_base_segment
#print axioms stripe_retained_tail_segment
#print axioms stripe_retained_remote_segment
#print axioms stripe_retained_damping_bound
#print axioms stripe_discarded_at_prefix
#print axioms stripe_discarded_direction
#print axioms stripe_weighted_closed_prefix
#print axioms stripe_fitted_score_single_coordinate
#print axioms stripe_weighted_sample_prefix
#print axioms stripe_discarded_at_mem
#print axioms stripe_weighted_penalized_prefix
#print axioms stripe_strict_crossing_of_rowwise_scores

end GW.LEANFULLB
