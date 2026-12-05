import GW.LEANANN.Localized

/-! Half-open radial parents for the localized annular score. -/

open Set MeasureTheory
open scoped BigOperators

namespace GW.LEANANN2

/-- The last dyadic cut is clipped to the end of its own segment. Taking
two segments, with the first ending at the buffer, creates no overlap. -/
noncomputable def radialCut (a b : ℝ) (i : ℕ) : ℝ :=
  min b (a * 2 ^ i)

theorem radialCut_mono {a b : ℝ} (ha : 0 ≤ a) : Monotone (radialCut a b) := by
  intro i j hij
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) ha)

theorem radialCut_cover {a b d : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hk : b ≤ a * 2 ^ k)
    (hd : d ∈ Ioc a b) :
    ∃! i : Fin k, d ∈ Ioc (radialCut a b i) (radialCut a b (i + 1)) := by
  classical
  have hstart : radialCut a b 0 = a := by simp [radialCut, min_eq_right hab]
  have hend : radialCut a b k = b := min_eq_left hk
  have hmono := radialCut_mono (b := b) ha
  let p := fun j : ℕ => d ≤ radialCut a b j
  have hpk : p k := by simpa [p, hend] using hd.2
  have hex : ∃ j, p j := ⟨k, hpk⟩
  have hj : p (Nat.find hex) := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    have hzero : Nat.find hex = 0 := Nat.eq_zero_of_le_zero h
    exact (not_le_of_gt hd.1) (by simpa [p, hzero, hstart] using hj)
  obtain ⟨j, hj'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hjk : j < k := by
    have hfind := Nat.find_min' hex hpk
    omega
  have hlow : radialCut a b j < d := by
    exact lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
  refine ⟨⟨j, hjk⟩, ⟨hlow, by simpa [p, hj', Nat.succ_eq_add_one] using hj⟩, ?_⟩
  intro i hi
  apply Fin.ext
  change i.val = j
  change radialCut a b i < d ∧ d ≤ radialCut a b (i + 1) at hi
  rcases lt_trichotomy i.val j with h | h | h
  · exact (not_lt_of_ge (hi.2.trans (hmono (Nat.succ_le_of_lt h))) hlow).elim
  · exact h
  · have hh : d ≤ radialCut a b (j + 1) := by simpa [p, hj', Nat.succ_eq_add_one] using hj
    exact (not_lt_of_ge (hh.trans (hmono (Nat.succ_le_of_lt h))) hi.1).elim

/-- Nonempty clipped cells have the original dyadic left endpoint. -/
theorem radialCut_active {a b : ℝ} {i : ℕ}
    (h : (Ioc (radialCut a b i) (radialCut a b (i + 1))).Nonempty) :
    radialCut a b i = a * 2 ^ i ∧ radialCut a b (i + 1) ≤ 2 * radialCut a b i := by
  obtain ⟨d, hd⟩ := h
  have hlt : radialCut a b i < radialCut a b (i + 1) := hd.1.trans_le hd.2
  have hright : radialCut a b (i + 1) ≤ b := min_le_left _ _
  have heq : radialCut a b i = a * 2 ^ i :=
    min_eq_right (by
      by_contra! h'
      exact (hlt.trans_le hright).ne (min_eq_left h'.le))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (min_le_right _ _).trans_eq (by rw [pow_succ]; ring)

#print axioms radialCut_mono
#print axioms radialCut_cover
#print axioms radialCut_active


/-- A coordinate interval with a specified convention at both endpoints. -/
private structure Coordinate where
  lo : ℝ
  hi : ℝ
  hlo : lo ∈ Icc 0 1
  hhi : hi ∈ Icc 0 1
  region : Set ℝ
  measurable : MeasurableSet region
  inner : Ioo lo hi ⊆ region
  outer : region ⊆ Icc lo hi

private def closed {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : Coordinate :=
  ⟨a, b, ha, hb, Icc a b, measurableSet_Icc, Ioo_subset_Icc_self, Subset.rfl⟩

private def openLeft {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : Coordinate :=
  ⟨a, b, ha, hb, Ioc a b, measurableSet_Ioc, Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩

private def openRight {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : Coordinate :=
  ⟨a, b, ha, hb, Ico a b, measurableSet_Ico, Ioo_subset_Ico_self, Ico_subset_Icc_self⟩

private def rectangle (tag : Fin 3) (x y : Coordinate) : LEANEMP2.TaggedRectangle 3 :=
  ⟨tag, x.lo, x.hi, y.lo, y.hi, x.hlo, x.hhi, y.hlo, y.hhi, x.region ×ˢ y.region,
    x.measurable.prod y.measurable, Set.prod_mono x.inner y.inner, Set.prod_mono x.outer y.outer⟩

/-- Geometry of an annulus whose outer comparison radius is inside the
compact design. -/
structure AnnularWindow (y s D : ℝ) : Prop where
  scale_pos : 0 < s
  near_le_outer : 8 * s ≤ D
  left_nonneg : 0 ≤ y - D
  right_le_one : y + D ≤ 1

private theorem AnnularWindow.endpoints {y s D : ℝ} (w : AnnularWindow y s D)
    {d : ℝ} (hd₀ : 0 ≤ d) (hd : d ≤ D) :
    y - d ∈ Icc 0 1 ∧ y + d ∈ Icc 0 1 :=
  ⟨⟨by linarith [w.left_nonneg], by linarith [w.right_le_one]⟩,
    ⟨by linarith [w.left_nonneg], by linarith [w.right_le_one]⟩⟩

private def localCoordinate {y s D : ℝ} (w : AnnularWindow y s D) : Coordinate :=
  closed (w.endpoints (by linarith [w.scale_pos] : 0 ≤ 3 * s)
    (by linarith [w.near_le_outer, w.scale_pos])).1
    (w.endpoints (by linarith [w.scale_pos] : 0 ≤ 3 * s)
      (by linarith [w.near_le_outer, w.scale_pos])).2

/-- Near middle, two tail parents, and far left and right middle parents. -/
def fixedParent {y s D : ℝ} (w : AnnularWindow y s D) (i : Fin 5) :
    LEANEMP2.TaggedRectangle 3 :=
  let l := localCoordinate w
  let h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  let near := w.endpoints (by linarith [w.scale_pos] : 0 ≤ 8 * s) w.near_le_outer
  let outer := w.endpoints (by linarith [w.scale_pos, w.near_le_outer] : 0 ≤ D) le_rfl
  ![rectangle 1 (closed near.1 near.2) (closed near.1 near.2),
    rectangle 0 l (closed h0 h1), rectangle 2 (closed h0 h1) l,
    rectangle 1 (openRight h0 outer.1) l, rectangle 1 l (openLeft outer.2 h1)] i

/-- A right band is open at the smaller radius and closed at the larger.
The reflected left band has the same radial convention. -/
def bandParent {y s D a b : ℝ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (haD : a ≤ D) (hb : 0 ≤ b) (hbD : b ≤ D)
    (right : Bool) : LEANEMP2.TaggedRectangle 3 :=
  let A := w.endpoints ha haD
  let B := w.endpoints hb hbD
  if right then rectangle 1 (localCoordinate w) (openLeft A.2 B.2)
  else rectangle 1 (openRight B.1 A.1) (localCoordinate w)

private theorem band_event_left {y s D a b x v : ℝ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (haD : a ≤ D) (hb : 0 ≤ b) (hbD : b ≤ D) (mark : Fin 3) :
    (mark, x, v) ∈ (bandParent w ha haD hb hbD false).event ↔
      mark = 1 ∧ y - x ∈ Ioc a b ∧ v ∈ Icc (y - 3 * s) (y + 3 * s) := by
  simp only [bandParent, Bool.false_eq_true, ↓reduceIte, rectangle, openRight, localCoordinate,
    closed, LEANEMP2.TaggedRectangle.event, mem_prod, mem_singleton_iff, mem_Ioc, mem_Ico]
  constructor <;> rintro ⟨hm, ⟨h₁, h₂⟩, hv⟩ <;> exact ⟨hm, ⟨by linarith, by linarith⟩, hv⟩

private theorem band_event_right {y s D a b x v : ℝ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (haD : a ≤ D) (hb : 0 ≤ b) (hbD : b ≤ D) (mark : Fin 3) :
    (mark, x, v) ∈ (bandParent w ha haD hb hbD true).event ↔
      mark = 1 ∧ x ∈ Icc (y - 3 * s) (y + 3 * s) ∧ v - y ∈ Ioc a b := by
  simp only [bandParent, ↓reduceIte, rectangle, openLeft, localCoordinate, closed,
    LEANEMP2.TaggedRectangle.event, mem_prod, mem_singleton_iff, mem_Ioc]
  constructor <;> rintro ⟨hm, hx, h₁, h₂⟩ <;> exact ⟨hm, hx, by linarith, by linarith⟩

private theorem radialCut_le {a b D : ℝ} (hb : b ≤ D) (i : ℕ) :
    radialCut a b i ≤ D :=
  (min_le_left _ _).trans hb

private theorem radialCut_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : ℕ) :
    0 ≤ radialCut a b i :=
  le_min (ha.trans hab) (by positivity)

/-- A clipped annular segment gives literal marked rectangles, with no
boundary exclusions from the empirical sample. -/
noncomputable def dyadicParent {y s D a b : ℝ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (right : Bool) (i : ℕ) :
    LEANEMP2.TaggedRectangle 3 :=
  bandParent w (radialCut_nonneg ha hab i) (radialCut_le hb i)
    (radialCut_nonneg ha hab (i + 1)) (radialCut_le hb (i + 1)) right

theorem dyadic_right_cover {y s D a b x v : ℝ} {k : ℕ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (hk : b ≤ a * 2 ^ k)
    (hx : x ∈ Icc (y - 3 * s) (y + 3 * s)) (hv : v - y ∈ Ioc a b) :
    ∃! i : Fin k, ((1 : Fin 3), x, v) ∈ (dyadicParent w ha hab hb true i).event := by
  simpa only [dyadicParent, band_event_right, hx, true_and] using radialCut_cover ha hab hk hv

theorem dyadic_left_cover {y s D a b x v : ℝ} {k : ℕ} (w : AnnularWindow y s D)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (hk : b ≤ a * 2 ^ k)
    (hx : y - x ∈ Ioc a b) (hv : v ∈ Icc (y - 3 * s) (y + 3 * s)) :
    ∃! i : Fin k, ((1 : Fin 3), x, v) ∈ (dyadicParent w ha hab hb false i).event := by
  simpa only [dyadicParent, band_event_left, hv, and_true, true_and] using
    radialCut_cover ha hab hk hx

#print axioms dyadic_right_cover
#print axioms dyadic_left_cover

private theorem radialCut_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (i : ℕ) :
    Ioc (radialCut a b i) (radialCut a b (i + 1)) ⊆ Ioc a b := by
  intro x hx
  have hstart : radialCut a b 0 = a := by simp [radialCut, min_eq_right hab]
  exact ⟨(hstart ▸ radialCut_mono ha (Nat.zero_le i)).trans_lt hx.1,
    hx.2.trans (min_le_left _ _)⟩

private theorem sum_partition {α : Type*} [Fintype α] {p : α → Prop} {q : Prop} {z : ℝ}
    [DecidablePred p] [Decidable q] (hsub : ∀ i, p i → q) (hcover : q → ∃! i, p i) :
    (∑ i, if p i then z else 0) = if q then z else 0 := by
  classical
  split_ifs with h
  · obtain ⟨i, hi, hu⟩ := hcover h
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun h' => hj (hu j h'))
    · exact fun hh => (hh (Finset.mem_univ i)).elim
  · exact Finset.sum_eq_zero (fun i _ => if_neg (fun hi => h (hsub i hi)))

private theorem segment_score {y s D a b t v z : ℝ} {k : ℕ}
    (w : AnnularWindow y s D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (hk : b ≤ a * 2 ^ k) (mark : Fin 3) :
    (∑ i : Fin k, (dyadicParent w ha hab hb false i).event.indicator (fun _ => z) (mark,t,v)) =
      (Ioc a b).indicator
        (fun _ => (({1} : Set (Fin 3)) ×ˢ Icc (y - 3*s) (y + 3*s)).indicator
          (fun _ => z) (mark,v)) (y - t) ∧
    (∑ i : Fin k, (dyadicParent w ha hab hb true i).event.indicator (fun _ => z) (mark,t,v)) =
      (Ioc a b).indicator
        (fun _ => (({1} : Set (Fin 3)) ×ˢ Icc (y - 3*s) (y + 3*s)).indicator
          (fun _ => z) (mark,t)) (v - y) := by
  classical
  constructor
  · simp only [dyadicParent, indicator_apply, band_event_left, mem_prod, mem_singleton_iff]
    rw [← ite_and]
    apply sum_partition
    · exact fun i h => ⟨radialCut_subset ha hab i h.2.1, h.1, h.2.2⟩
    · rintro ⟨hRad, rfl, hLocal⟩
      simpa only [true_and, hLocal, and_true] using radialCut_cover ha hab hk hRad
  · simp only [dyadicParent, indicator_apply, band_event_right, mem_prod, mem_singleton_iff]
    rw [← ite_and]
    apply sum_partition
    · exact fun i h => ⟨radialCut_subset ha hab i h.2.2, h.1, h.2.1⟩
    · rintro ⟨hRad, rfl, hLocal⟩
      simpa only [true_and, hLocal] using radialCut_cover ha hab hk hRad

private theorem split_radius_indicator {a b D d z : ℝ} (hab : a ≤ b) (hbD : b ≤ D) :
    (Ioc a b).indicator (fun _ => z) d + (Ioc b D).indicator (fun _ => z) d =
      (Ioc a D).indicator (fun _ => z) d := by
  have hd : Disjoint (Ioc a b) (Ioc b D) :=
    disjoint_left.2 (fun _ hx hx' => (not_lt_of_ge hx.2 hx'.1))
  have h := congrFun (indicator_union_of_disjoint (f := fun _ => z) hd) d
  rw [Ioc_union_Ioc_eq_Ioc hab hbD] at h
  exact h.symm

open LEANG1 LEANMIX LEANK1B

/-- The score associated to the parent mark in fitted coordinates. -/
noncomputable def parentWeight (S : ℝ → ℝ → ℝ) (mark : Fin 3) (x v : ℝ) : ℝ :=
  ![S 0 x, S x v, S v 1] mark

private theorem weight_of_observation (S : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (o : Observation) :
    weakScore S F (reduce o) = parentWeight S o.2 (F (o.1.val 0)) (F (o.1.val 1)) := by
  rcases o with ⟨v, i⟩
  have hmid : occupied v (1 : Fin 3) = .inr (.inl (v.val 0,v.val 1)) := occupied_middle v 0
  have hlast : occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) := occupied_last v
  fin_cases i <;> simp [reduce, weakScore, parentWeight, hmid, hlast]

/-- The fixed rectangles and two independently clipped dyadic segments
sum to the actual weak score. The buffer point belongs to the inner
segment and both points at radius 8s belong to the near rectangle. -/
theorem concrete_parent_decomposition
    {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8 * s ≤ b) (hbD : b ≤ D) (hk : b ≤ (8 * s) * 2 ^ k) (hm : D ≤ b * 2 ^ m)
    {S : ℝ → ℝ → ℝ}
    (fit : ℝ → ℝ)
    (hleft : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S 0 (fit t) = 0)
    (hright : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S (fit t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y - 3*s) (y + 3*s) → v ∉ Icc (y - 3*s) (y + 3*s) →
      S (fit t) (fit v) = 0)
    (o : Observation) :
    let h8 : 0 ≤ 8 * s := by linarith [w.scale_pos]
    let hb : 0 ≤ b := h8.trans hsb
    let z := LEANC3.taggedObservation o
    let val := fun p : Fin 3 × (ℝ × ℝ) => parentWeight S p.1 (fit p.2.1) (fit p.2.2)
    weakScore S fit (reduce o) =
      (∑ i : Fin 5, (fixedParent w i).event.indicator val z) +
      ((∑ i : Fin k, (dyadicParent w h8 hsb hbD false i).event.indicator val z) +
       (∑ i : Fin m, (dyadicParent w hb hbD le_rfl false i).event.indicator val z)) +
      ((∑ i : Fin k, (dyadicParent w h8 hsb hbD true i).event.indicator val z) +
       (∑ i : Fin m, (dyadicParent w hb hbD le_rfl true i).event.indicator val z)) := by
  classical
  dsimp only
  let t := o.1.val 0
  let v := o.1.val 1
  let z := parentWeight S o.2 (fit t) (fit v)
  have h8 : 0 ≤ 8 * s := by linarith [w.scale_pos]
  have hb : 0 ≤ b := h8.trans hsb
  have htv : t < v := o.1.property.1 (by decide)
  have ht : t ∈ Icc 0 1 := Ioo_subset_Icc_self (o.1.property.2 0)
  have hv : v ∈ Icc 0 1 := Ioo_subset_Icc_self (o.1.property.2 1)
  have eqval (P : LEANEMP2.TaggedRectangle 3) :
      P.event.indicator (fun p => parentWeight S p.1 (fit p.2.1) (fit p.2.2))
        (LEANC3.taggedObservation o) = P.event.indicator (fun _ => z) (o.2,t,v) := by
    simp only [LEANC3.taggedObservation, indicator_apply, t, v, z]
  rw [weight_of_observation]
  change z = _
  simp_rw [eqval]
  obtain ⟨hl₁, hr₁⟩ := segment_score (t := t) (v := v) (z := z) w h8 hsb hbD hk o.2
  obtain ⟨hl₂, hr₂⟩ := segment_score (t := t) (v := v) (z := z) w hb hbD le_rfl hm o.2
  rw [hl₁, hl₂, hr₁, hr₂, split_radius_indicator hsb hbD, split_radius_indicator hsb hbD]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, fixedParent, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.head_cons, rectangle, closed, openLeft, openRight, localCoordinate,
    LEANEMP2.TaggedRectangle.event, indicator_apply, mem_prod, mem_singleton_iff, ht, hv,
    true_and, and_true]
  have hnear₀ : ∀ x ∈ Icc (y - 3*s) (y + 3*s), x ∈ Icc (y - 8*s) (y + 8*s) := by
    intro x hx
    exact ⟨by linarith [hx.1, w.scale_pos], by linarith [hx.2, w.scale_pos]⟩
  have hor₀ (x : ℝ) (hx : x ∈ Icc (y - 3*s) (y + 3*s)) :
      x ∈ Icc (y - D) (y + D) :=
    ⟨by linarith [hx.1, w.near_le_outer, w.scale_pos],
     by linarith [hx.2, w.near_le_outer, w.scale_pos]⟩
  rcases o with ⟨sched, mark⟩
  fin_cases mark
  · by_cases h : t ∈ Icc (y - 3*s) (y + 3*s)
    · simp [h]
    · simp [h, show z = 0 from hleft t h]
  · have hnL (h : t ∈ Icc (y - 3*s) (y + 3*s)) :
        t ∉ Ico 0 (y - D) ∧ y - t ∉ Ioc (8*s) D := by
      exact ⟨fun hn => (not_lt_of_ge (hor₀ _ h).1) hn.2,
        fun hn => by linarith [hn.1, h.1, w.scale_pos]⟩
    have hnR (h : v ∈ Icc (y - 3*s) (y + 3*s)) :
        v ∉ Ioc (y + D) 1 ∧ v - y ∉ Ioc (8*s) D := by
      exact ⟨fun hn => (not_lt_of_ge (hor₀ _ h).2) hn.1,
        fun hn => by linarith [hn.1, h.2, w.scale_pos]⟩
    by_cases htl : t ∈ Icc (y - 3*s) (y + 3*s)
    · have hnr := hnear₀ t htl
      have hlow : y - 8*s ≤ v := hnr.1.trans htv.le
      rcases le_or_gt v (y + 8*s) with h₁ | h₁
      · have h₂ : v ∈ Icc (y - 8*s) (y + 8*s) := ⟨hlow,h₁⟩
        have hf : v ∉ Ioc (y + D) 1 := fun h => by linarith [h.1,w.near_le_outer]
        have hd : v - y ∉ Ioc (8*s) D := fun h => by linarith [h.1]
        simp [htl, hnr, h₂, hnL htl, hf, hd]
      · have h₂ : v ∉ Icc (y - 8*s) (y + 8*s) := fun h => (not_le_of_gt h₁) h.2
        rcases le_or_gt v (y + D) with h₃ | h₃
        · have hf : v ∉ Ioc (y + D) 1 := fun h => (not_le_of_gt h.1) h₃
          have hd : v - y ∈ Ioc (8*s) D := ⟨by linarith,by linarith⟩
          simp [htl, hnr, h₂, hnL htl, hf, hd]
        · have hf : v ∈ Ioc (y + D) 1 := ⟨h₃,hv.2⟩
          have hd : v - y ∉ Ioc (8*s) D := fun h => by linarith [h.2]
          simp [htl, hnr, h₂, hnL htl, hf, hd]
    · by_cases hvl : v ∈ Icc (y - 3*s) (y + 3*s)
      · have hnr := hnear₀ v hvl
        have hupp : t ≤ y + 8*s := htv.le.trans hnr.2
        rcases le_or_gt (y - 8*s) t with h₁ | h₁
        · have h₂ : t ∈ Icc (y - 8*s) (y + 8*s) := ⟨h₁,hupp⟩
          have hf : t ∉ Ico 0 (y - D) := fun h => by linarith [h.2,w.near_le_outer]
          have hd : y - t ∉ Ioc (8*s) D := fun h => by linarith [h.1]
          simp [htl, hvl, hnr, h₂, hf, hd]
        · have h₂ : t ∉ Icc (y - 8*s) (y + 8*s) := fun h => (not_le_of_gt h₁) h.1
          rcases le_or_gt (y - D) t with h₃ | h₃
          · have hf : t ∉ Ico 0 (y - D) := fun h => (not_le_of_gt h.2) h₃
            have hd : y - t ∈ Ioc (8*s) D := ⟨by linarith,by linarith⟩
            simp [htl, hvl, hnr, h₂, hf, hd]
          · have hf : t ∈ Ico 0 (y - D) := ⟨ht.1,h₃⟩
            have hd : y - t ∉ Ioc (8*s) D := fun h => by linarith [h.2]
            simp [htl, hvl, hnr, h₂, hf, hd]
      · simp [htl, hvl, show z = 0 from hmid t v htl hvl]
  · by_cases h : v ∈ Icc (y - 3*s) (y + 3*s)
    · simp [h]
    · simp [h, show z = 0 from hright v h]

#print axioms concrete_parent_decomposition


/-- Index the two orientations of both segments alongside the five fixed parents. -/
abbrev ParentIndex (k m : ℕ) := Fin 5 ⊕ ((Fin k ⊕ Fin m) ⊕ (Fin k ⊕ Fin m))

noncomputable def annularParent {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8 * s ≤ b) (hbD : b ≤ D) : ParentIndex k m → LEANEMP2.TaggedRectangle 3
  | .inl i => fixedParent w i
  | .inr (.inl (.inl i)) => dyadicParent w (by linarith [w.scale_pos]) hsb hbD false i
  | .inr (.inl (.inr i)) => dyadicParent w (by linarith [w.scale_pos]) hbD le_rfl false i
  | .inr (.inr (.inl i)) => dyadicParent w (by linarith [w.scale_pos]) hsb hbD true i
  | .inr (.inr (.inr i)) => dyadicParent w (by linarith [w.scale_pos]) hbD le_rfl true i

noncomputable def parentRadius {k m : ℕ} (s b : ℝ) : ParentIndex k m → ℝ
  | .inl i => ![s, 1, 1, 1, 1] i
  | .inr (.inl (.inl i)) => (8 * s) * 2 ^ (i : ℕ)
  | .inr (.inl (.inr i)) => b * 2 ^ (i : ℕ)
  | .inr (.inr (.inl i)) => (8 * s) * 2 ^ (i : ℕ)
  | .inr (.inr (.inr i)) => b * 2 ^ (i : ℕ)

theorem parentRadius_pos {s b : ℝ} (hs : 0 < s) (hsb : 8 * s ≤ b)
    {k m : ℕ} (i : ParentIndex k m) : 0 < parentRadius s b i := by
  have hb : 0 < b := by linarith
  rcases i with i | ((i | i) | (i | i))
  · fin_cases i <;> simp [parentRadius, hs]
  all_goals unfold parentRadius; positivity

/-- The fixed near, far and tail rectangles and both buffered segments
meet the geometric budgets independently of the fit. -/
theorem concrete_parent_budgets {s b L : ℝ} {k m : ℕ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hsb : 8 * s ≤ b) (hL : 1 ≤ L)
    (hk : (k : ℝ) + m ≤ L) :
    (Fintype.card (ParentIndex k m) : ℝ) ≤ 7 * L ∧
    (∑ i : ParentIndex k m, 1 / parentRadius s b i) ≤ 6 / s := by
  have h8 : 0 < 8 * s := by positivity
  have hb := h8.trans_le hsb
  have hdyadic {a : ℝ} (ha : 0 < a) (j : ℕ) :
      (∑ i : Fin j, 1 / (a * (2 : ℝ) ^ (i : ℕ))) ≤ 2 / a := by
    simpa only [← Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / (a * (2 : ℝ) ^ i))] using
      LEANL6.dyadic_inverse_sum a ha j
  constructor
  · simp only [ParentIndex, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    linarith
  · simp only [ParentIndex, Fintype.sum_sum_type, parentRadius]
    have hf : (∑ i : Fin 5, 1 / ![s, (1 : ℝ), 1, 1, 1] i) = 1 / s + 4 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    rw [hf]
    have hA := hdyadic h8 k
    have hB := (hdyadic hb m).trans (div_le_div_of_nonneg_left (by norm_num) h8 hsb)
    have hscale : 4 ≤ 4 * (1 / s) := by
      rw [← mul_div_assoc, mul_one]
      exact (le_div_iff₀ hs).2 (by linarith)
    have heq : (2 : ℝ) / (8 * s) = (1 / s) / 4 := by ring
    rw [heq] at hA hB
    have hlast : (6 : ℝ) / s = 6 * (1 / s) := by ring
    rw [hlast]
    linarith

/-- The pointwise decomposition in the indexing used by
`GW.LEANANN.localized_annular_score`. -/
theorem annular_parent_decomposition
    {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8 * s ≤ b) (hbD : b ≤ D) (hk : b ≤ (8 * s) * 2 ^ k) (hm : D ≤ b * 2 ^ m)
    {F : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (hleft : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S 0 (F t) = 0)
    (hright : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S (F t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y - 3*s) (y + 3*s) → v ∉ Icc (y - 3*s) (y + 3*s) →
      S (F t) (F v) = 0)
    (o : Observation) :
    weakScore S F (reduce o) =
      ∑ i : ParentIndex k m, (annularParent w hsb hbD i).event.indicator
        (fun p => parentWeight S p.1 (F p.2.1) (F p.2.2)) (LEANC3.taggedObservation o) := by
  simpa only [ParentIndex, Fintype.sum_sum_type, annularParent, add_assoc] using
    concrete_parent_decomposition w hsb hbD hk hm F hleft hright hmid o

#print axioms parentRadius_pos
#print axioms concrete_parent_budgets
#print axioms annular_parent_decomposition


private theorem mass_of_widths (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (P : LEANEMP2.TaggedRectangle 3) {C G X Y : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hab : P.a ≤ P.b) (hce : P.c ≤ P.d)
    (hx : P.b - P.a ≤ X) (hy : P.d - P.c ≤ Y)
    (hcap : ∀ p ∈ Icc P.a P.b ×ˢ Icc P.c P.d, p ∈ orderedTriangle 0 1 →
      J p ≤ C ∧ LEANANN.markedGap P.tag p ≤ G) :
    ((observationLaw μ id).map LEANC3.taggedObservation).real P.event ≤ C * G * X * Y := by
  refine (LEANANN.marked_parent_mass_bound μ hJ hμ P hab hce hC hG P.outer hcap).trans ?_
  have hx₀ := sub_nonneg.mpr hab
  have hy₀ := sub_nonneg.mpr hce
  have hx₁ := hx₀.trans hx
  gcongr

private theorem fixed_mass (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} {C : ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hC : 0 ≤ C) (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s D : ℝ} (w : AnnularWindow y s D) (i : Fin 5) :
    ((observationLaw μ id).map LEANC3.taggedObservation).real (fixedParent w i).event ≤
      (4096 * C) * s * (parentRadius (k := 0) (m := 0) s D (.inl i))^2 := by
  have hs := w.scale_pos
  have hw₁ := w.left_nonneg
  have hw₂ := w.right_le_one
  have hD := w.near_le_outer
  have ht (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) :
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.1⟩
  fin_cases i
  · have h := mass_of_widths μ hJ hμ (fixedParent w 0) (G := 16*s) (X := 16*s) (Y := 16*s)
      hC (by positivity) (by change y - 8*s ≤ y + 8*s; linarith)
      (by change y - 8*s ≤ y + 8*s; linarith)
      (by change y + 8*s - (y - 8*s) ≤ 16*s; linarith)
      (by change y + 8*s - (y - 8*s) ≤ 16*s; linarith)
      (fun p hp htri => ⟨hJcap _ htri, by
        change p.2 - p.1 ≤ 16*s
        have hp₁ : p.1 ∈ Icc (y - 8*s) (y + 8*s) := hp.1
        have hp₂ : p.2 ∈ Icc (y - 8*s) (y + 8*s) := hp.2
        linarith [hp₁.1,hp₂.2]⟩)
    exact h.trans_eq (by change C * (16*s) * (16*s) * (16*s) = 4096 * C * s * s^2; ring)
  · have h := mass_of_widths μ hJ hμ (fixedParent w 1) (G := 1) (X := 6*s) (Y := 1)
      hC zero_le_one (by change y - 3*s ≤ y + 3*s; linarith) zero_le_one
      (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith) (by change (1 : ℝ) - 0 ≤ 1; norm_num)
      (fun p _ htri => ⟨hJcap _ htri, (ht p htri).1.2.le⟩)
    refine h.trans ?_
    change C * 1 * (6*s) * 1 ≤ 4096*C*s*1^2
    nlinarith [mul_nonneg hC hs.le]
  · have h := mass_of_widths μ hJ hμ (fixedParent w 2) (G := 1) (X := 1) (Y := 6*s)
      hC zero_le_one zero_le_one (by change y - 3*s ≤ y + 3*s; linarith)
      (by change (1 : ℝ) - 0 ≤ 1; norm_num) (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith)
      (fun p _ htri => ⟨hJcap _ htri, by change 1 - p.2 ≤ 1; linarith [(ht p htri).2.1]⟩)
    refine h.trans ?_
    change C * 1 * 1 * (6*s) ≤ 4096*C*s*1^2
    nlinarith [mul_nonneg hC hs.le]
  · have h := mass_of_widths μ hJ hμ (fixedParent w 3) (G := 1) (X := 1) (Y := 6*s)
      hC zero_le_one hw₁ (by change y - 3*s ≤ y + 3*s; linarith)
      (by change y - D - 0 ≤ 1; linarith) (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith)
      (fun p _ htri => ⟨hJcap _ htri, by
        change p.2 - p.1 ≤ 1
        linarith [(ht p htri).2.2, (ht p htri).1.1]⟩)
    refine h.trans ?_
    change C * 1 * 1 * (6*s) ≤ 4096*C*s*1^2
    nlinarith [mul_nonneg hC hs.le]
  · have h := mass_of_widths μ hJ hμ (fixedParent w 4) (G := 1) (X := 6*s) (Y := 1)
      hC zero_le_one (by change y - 3*s ≤ y + 3*s; linarith) hw₂
      (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith) (by change 1 - (y + D) ≤ 1; linarith)
      (fun p _ htri => ⟨hJcap _ htri, by
        change p.2 - p.1 ≤ 1
        linarith [(ht p htri).2.2, (ht p htri).1.1]⟩)
    refine h.trans ?_
    change C * 1 * (6*s) * 1 ≤ 4096*C*s*1^2
    nlinarith [mul_nonneg hC hs.le]

private theorem dyadic_mass (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} {C : ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hC : 0 ≤ C) (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s D a b : ℝ} (w : AnnularWindow y s D)
    (hsa : 8*s ≤ a) (hab : a ≤ b) (hb : b ≤ D) (right : Bool) (i : ℕ) :
    ((observationLaw μ id).map LEANC3.taggedObservation).real
      (dyadicParent w (by linarith [w.scale_pos]) hab hb right i).event ≤
      (4096 * C) * s * (a * 2 ^ i)^2 := by
  have hs := w.scale_pos
  have ha : 0 ≤ a := by linarith
  let r := a * (2 : ℝ)^i
  have hs' : 8*s ≤ r := hsa.trans (by
    exact le_mul_of_one_le_right ha (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  have hmono := radialCut_mono (b := b) ha (Nat.le_succ i)
  have hlow := radialCut_nonneg ha hab i
  have hupp : radialCut a b (i+1) ≤ 2*r :=
    (min_le_right _ _).trans_eq (by rw [pow_succ]; dsimp [r]; ring)
  have hprod : 0 ≤ C*s*r^2 := by positivity
  cases right
  · let P := dyadicParent w ha hab hb false i
    have h := mass_of_widths μ hJ hμ P (G := 3*r) (X := 2*r) (Y := 6*s)
      hC (by positivity)
      (by change y - radialCut a b (i+1) ≤ y - radialCut a b i; linarith)
      (by change y - 3*s ≤ y + 3*s; linarith)
      (by change y - radialCut a b i - (y - radialCut a b (i+1)) ≤ 2*r; linarith)
      (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith)
      (fun p hp htri => ⟨hJcap _ htri, by
        change p.2 - p.1 ≤ 3*r
        have hp₁ : p.1 ∈ Icc (y - radialCut a b (i+1)) (y - radialCut a b i) := hp.1
        have hp₂ : p.2 ∈ Icc (y - 3*s) (y + 3*s) := hp.2
        linarith [hp₁.1,hp₂.2]⟩)
    exact h.trans (show C * (3*r) * (2*r) * (6*s) ≤ 4096*C*s*r^2 by nlinarith)
  · let P := dyadicParent w ha hab hb true i
    have h := mass_of_widths μ hJ hμ P (G := 3*r) (X := 6*s) (Y := 2*r)
      hC (by positivity)
      (by change y - 3*s ≤ y + 3*s; linarith)
      (by change y + radialCut a b i ≤ y + radialCut a b (i+1); linarith)
      (by change y + 3*s - (y - 3*s) ≤ 6*s; linarith)
      (by change y + radialCut a b (i+1) - (y + radialCut a b i) ≤ 2*r; linarith)
      (fun p hp htri => ⟨hJcap _ htri, by
        change p.2 - p.1 ≤ 3*r
        have hp₁ : p.1 ∈ Icc (y - 3*s) (y + 3*s) := hp.1
        have hp₂ : p.2 ∈ Icc (y + radialCut a b i) (y + radialCut a b (i+1)) := hp.2
        linarith [hp₁.1,hp₂.2]⟩)
    exact h.trans (show C * (3*r) * (6*s) * (2*r) ≤ 4096*C*s*r^2 by nlinarith)

/-- True marked-law masses on the concrete annular parents. -/
theorem concrete_parent_mass (μ : Measure (Schedule 1)) {J : ℝ × ℝ → ℝ} {C : ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hC : 0 ≤ C) (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D : ℝ} {k m : ℕ} (w : AnnularWindow y s D)
    (hsb : 8*s ≤ b) (hbD : b ≤ D) (i : ParentIndex k m) :
    ((observationLaw μ id).map LEANC3.taggedObservation).real (annularParent w hsb hbD i).event ≤
      (4096*C)*s*(parentRadius s b i)^2 := by
  rcases i with i | ((i | i) | (i | i))
  · exact fixed_mass μ hJ hμ hC hJcap w i
  · exact dyadic_mass μ hJ hμ hC hJcap w le_rfl hsb hbD false i
  · exact dyadic_mass μ hJ hμ hC hJcap w hsb hbD le_rfl false i
  · exact dyadic_mass μ hJ hμ hC hJcap w le_rfl hsb hbD true i
  · exact dyadic_mass μ hJ hμ hC hJcap w hsb hbD le_rfl true i

#print axioms concrete_parent_mass


/-- Instantiate the localized rectangle bound with the concrete annular
parents. The remaining certificate for each parent concerns the variation
of its actual fitted weight on the parent's own fitted box. -/
theorem centered_score_of_concrete_parents
    {n : ℕ} (row : Sample n) (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} {C : ℝ}
    (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (hC : 0 ≤ C) (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ C)
    {y s b D L Δ K V : ℝ} {k m : ℕ}
    (w : AnnularWindow y s D) (hsb : 8*s ≤ b) (hbD : b ≤ D)
    (hki : b ≤ (8*s)*2^k) (hmi : D ≤ b*2^m) (hkl : (k : ℝ) + m ≤ L)
    (hn : 0 < n) (hΔ : 0 < Δ) (hL : 1 ≤ L) (hs : Δ * L^6 ≤ s)
    (hnΔ : 1 ≤ (n : ℝ) * Δ^3) (hV : 0 ≤ V)
    {F φ : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hFit : F ∈ fits row)
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 0)
    (hsec : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, φ v - φ u = (v-u)*S u v)
    (hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |S u v| ≤ K)
    (hSm : Measurable (fun p : ℝ × ℝ => S p.1 p.2))
    (hleft : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S 0 (F t) = 0)
    (hright : ∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → S (F t) 1 = 0)
    (hmid : ∀ t v, t ∉ Icc (y - 3*s) (y + 3*s) → v ∉ Icc (y - 3*s) (y + 3*s) →
      S (F t) (F v) = 0)
    (A : ∀ i : ParentIndex k m, LEANANN.FittedParent (annularParent w hsb hbD i)
      F F (V / parentRadius s b i))
    (hw : ∀ i x v, (A i).weight x v = parentWeight S (annularParent w hsb hbD i).tag x v)
    (hcount : ∀ R : LEANEMP2.TaggedRectangle 3,
      |(∑ j, R.event.indicator (fun _ => (1 : ℝ)) (LEANC3.taggedObservation (row j))) -
        n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event| ≤
        2 * Real.sqrt (n * ((observationLaw μ id).map LEANC3.taggedObservation).real R.event * L) + 5 * L) :
    |(∫ o, weakScore S F (reduce o) ∂observationLaw μ id) / s| ≤
        (5 * V * (Real.sqrt (4096*C) + 1)) * (7 + 6) * Δ := by
  classical
  let P := annularParent (k := k) (m := m) w hsb hbD
  let ν := (observationLaw μ id).map LEANC3.taggedObservation
  letI := observationLaw_probability μ validCDF_id
  letI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hmax : s ≤ 1 := by
    linarith [w.left_nonneg, w.right_le_one, w.near_le_outer]
  obtain ⟨hcard, hinv⟩ := concrete_parent_budgets w.scale_pos hmax hsb hL hkl
  have hlevels : ∀ᵐ p : Fin 3 × ℝ × ℝ ∂ν, F p.2.1 ∈ Icc 0 1 ∧ F p.2.2 ∈ Icc 0 1 := by
    have hx := hFit.1.1.measurable.comp (measurable_fst.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.1))
    have hy := hFit.1.1.measurable.comp (measurable_snd.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.2))
    exact (ae_map_iff LEANC3.measurable_taggedObservation.aemeasurable
      ((hx measurableSet_Icc).inter (hy measurableSet_Icc))).2
      (Filter.Eventually.of_forall (fun o => ⟨hFit.1.2 _ (o.1.property.2 0),
        hFit.1.2 _ (o.1.property.2 1)⟩))
  have hmeas (i : Fin 3) : Measurable (fun p : Fin 3 × ℝ × ℝ =>
      parentWeight S i (F p.2.1) (F p.2.2)) := by
    have hx := hFit.1.1.measurable.comp (measurable_fst.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.1))
    have hy := hFit.1.1.measurable.comp (measurable_snd.comp measurable_snd :
      Measurable (fun p : Fin 3 × ℝ × ℝ => p.2.2))
    fin_cases i
    · exact hSm.comp (measurable_const.prodMk hx)
    · exact hSm.comp (hx.prodMk hy)
    · exact hSm.comp (hy.prodMk measurable_const)
  have hInt (i : ParentIndex k m) :
      IntegrableOn (fun p => (A i).weight (F p.2.1) (F p.2.2)) (P i).event ν := by
    simp_rw [hw]
    apply Integrable.integrableOn
    refine (integrable_const (μ := ν) K).mono' (hmeas (P i).tag).aestronglyMeasurable ?_
    filter_upwards [hlevels] with p hp
    rw [Real.norm_eq_abs]
    generalize (P i).tag = j
    fin_cases j
    · exact hD 0 (by simp) _ hp.1
    · exact hD _ hp.1 _ hp.2
    · exact hD _ hp.2 1 (by simp)
  have hparts (o : Observation) :
      weakScore S F (reduce o) = ∑ i : ParentIndex k m, (P i).event.indicator
        (fun p => (A i).weight (F p.2.1) (F p.2.2)) (LEANC3.taggedObservation o) := by
    rw [annular_parent_decomposition w hsb hbD hki hmi hleft hright hmid o]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : LEANC3.taggedObservation o ∈ (P i).event
    · rw [indicator_of_mem h, indicator_of_mem h, hw]
      have hi : (LEANC3.taggedObservation o).1 = (P i).tag := h.1
      rw [hi]
    · rw [indicator_of_not_mem h, indicator_of_not_mem h]
  exact LEANANN.localized_annular_score Finset.univ row μ P hFit hφ₀ hφ₁ hsec hD
    hn hΔ hL hs hnΔ (by positivity) hV (by norm_num) (by norm_num)
    (by simpa using hcard) hinv (fun i _ => parentRadius_pos w.scale_pos hsb i)
    A (fun i _ => concrete_parent_mass μ hJ hμ hC hJcap w hsb hbD i)
    (fun i _ => hInt i) hparts hcount

#print axioms centered_score_of_concrete_parents


/-- The exact support conditions used by the parent decomposition for a
compact bump, including diagonal middle scores and fitted tail plateaux. -/
theorem annular_bump_support {y s D Δ : ℝ} (w : AnnularWindow y s D)
    {F φ ψ : ℝ → ℝ} (hF : Monotone F) (hΔs : Δ < s)
    (hleft : |F (y - 3*s) - (y - 3*s)| ≤ Δ)
    (hright : |F (y + 3*s) - (y + 3*s)| ≤ Δ)
    (hφ' : ∀ x, HasDerivAt φ (ψ x) x) (hψc : Continuous ψ)
    (hφ : ∀ x, 2*s < |x-y| → φ x = 0) (hψ : ∀ x, 2*s < |x-y| → ψ x = 0) :
    (∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → LEANTILT2.score ψ 0 (F t) = 0) ∧
    (∀ t, t ∉ Icc (y - 3*s) (y + 3*s) → LEANTILT2.score ψ (F t) 1 = 0) ∧
    (∀ t v, t ∉ Icc (y - 3*s) (y + 3*s) → v ∉ Icc (y - 3*s) (y + 3*s) →
      LEANTILT2.score ψ (F t) (F v) = 0) := by
  have hr (t : ℝ) (ht : t ∉ Icc (y - 3*s) (y + 3*s)) : 3*s ≤ |t-y| := by
    contrapose! ht
    exact ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩
  have h0 : 2*s < |0 - y| :=
    (show 2*s < -(0-y) by linarith [w.left_nonneg,w.scale_pos,w.near_le_outer]).trans_le
      (neg_le_abs _)
  have h1 : 2*s < |1 - y| :=
    (show 2*s < 1-y by linarith [w.right_le_one,w.scale_pos,w.near_le_outer]).trans_le
      (le_abs_self _)
  have hzero {a b : ℝ} (ha : 2*s < |a-y|) (hb : 2*s < |b-y|) :
      LEANTILT2.score ψ a b = 0 := by
    by_cases hab : a = b
    · rw [← hab]
      simp [LEANTILT2.score, show ∀ u : ℝ, (1-u)*a+u*a = a by intro u; ring, hψ a ha]
    · have hz := LEANTILT2.gap_mul_score hφ' hψc a b
      rw [hφ a ha, hφ b hb, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hab))
  have hsupp (t : ℝ) (ht : t ∉ Icc (y - 3*s) (y + 3*s)) : 2*s < |F t-y| :=
    LEANANN.fitted_annular_support hF hΔs hleft hright t (hr t ht)
  exact ⟨fun t ht => hzero h0 (hsupp t ht), fun t ht => hzero (hsupp t ht) h1,
    fun t v ht hv => hzero (hsupp t ht) (hsupp v hv)⟩

#print axioms annular_bump_support

end GW.LEANANN2
