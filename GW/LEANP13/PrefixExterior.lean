import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Module
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deterministic exterior-prefix estimates for the GW case-two proof. -/

open Set Finset MeasureTheory Filter
open scoped BigOperators

namespace GW.LEANP13

/-- Either orientation of (12), written using signed gaps. -/
theorem reciprocal_score_difference {v f w : ℝ}
    (hor : (v < w ∧ f < w) ∨ (w < v ∧ w < f)) :
    (w - f)⁻¹ - (w - v)⁻¹ = (f - v) / (|v - w| * |f - w|) := by
  rcases hor with ⟨hv, hf⟩ | ⟨hv, hf⟩
  · rw [abs_of_neg (sub_neg.mpr hv), abs_of_neg (sub_neg.mpr hf)]
    field_simp [sub_ne_zero.mpr hv.ne, sub_ne_zero.mpr hf.ne,
      sub_ne_zero.mpr hv.ne', sub_ne_zero.mpr hf.ne']; ring_nf; simp
  · rw [abs_of_pos (sub_pos.mpr hv), abs_of_pos (sub_pos.mpr hf)]
    field_simp [sub_ne_zero.mpr hv.ne, sub_ne_zero.mpr hf.ne,
      sub_ne_zero.mpr hv.ne', sub_ne_zero.mpr hf.ne']; ring_nf; simp

/-- Pointwise reciprocal linearisation with the same lower buffer as Lemma 8.
`M` bounds the level error plus the exterior fit error. -/
theorem linearization_error {v f w y m M : ℝ}
    (hm : 0 ≤ m) (he : |f - v| ≤ m) (hw : |w - y| + m ≤ M)
    (hd : 0 < |v - y|) (hbuffer : 4 * M ≤ |v - y|) :
    |(f - v) / (|v - w| * |f - w|) - (f - v) / |v - y| ^ 2| ≤
      6 * m * M / |v - y| ^ 3 := by
  let d := |v - y|
  let a := |v - w|
  let b := |f - w|
  have ha : |a - d| ≤ M := by
    calc
      |a - d| ≤ |(v - w) - (v - y)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |w - y| := by rw [show (v - w) - (v - y) = -(w - y) by ring, abs_neg]
      _ ≤ M := by linarith
  have hb : |b - d| ≤ M := by
    calc
      |b - d| ≤ |(f - w) - (v - y)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(f - v) - (w - y)| := by congr 1; ring
      _ ≤ |f - v| + |w - y| := by simpa only [abs_neg, sub_eq_add_neg] using abs_add_le (f - v) (-(w - y))
      _ ≤ M := by linarith
  have hM : 0 ≤ M := le_trans (by positivity) hw
  have hal : d / 2 ≤ a := by
    have := (abs_le.mp ha).1
    linarith
  have hbl : d / 2 ≤ b := by
    have := (abs_le.mp hb).1
    linarith
  have hap : 0 < a := lt_of_lt_of_le (by positivity) hal
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hbl
  have hsplit : 1 / (a * b) - 1 / d ^ 2 =
      (d - a) / (a * d * b) + (d - b) / (b * d ^ 2) := by
    field_simp [hap.ne', hbp.ne', hd.ne']; ring
  have hden₁ : d ^ 3 / 4 ≤ a * d * b := by
    calc
      d ^ 3 / 4 = (d / 2) * d * (d / 2) := by ring
      _ ≤ a * d * b := by gcongr
  have hden₂ : d ^ 3 / 2 ≤ b * d ^ 2 := by
    calc
      d ^ 3 / 2 = (d / 2) * d ^ 2 := by ring
      _ ≤ b * d ^ 2 := by gcongr
  have hrec : |1 / (a * b) - 1 / d ^ 2| ≤ 6 * M / d ^ 3 := by
    rw [hsplit]
    calc
      _ ≤ |(d - a) / (a * d * b)| + |(d - b) / (b * d ^ 2)| := abs_add_le _ _
      _ ≤ M / (d ^ 3 / 4) + M / (d ^ 3 / 2) := by
        rw [abs_div, abs_div, abs_of_pos (show 0 < a * d * b by positivity),
          abs_of_pos (show 0 < b * d ^ 2 by positivity), abs_sub_comm d a, abs_sub_comm d b]
        exact add_le_add (div_le_div₀ hM ha (by positivity) hden₁)
          (div_le_div₀ hM hb (by positivity) hden₂)
      _ = _ := by ring
  change |(f - v) / (a * b) - (f - v) / d ^ 2| ≤ _
  rw [show (f - v) / (a * b) - (f - v) / d ^ 2 =
    (f - v) * (1 / (a * b) - 1 / d ^ 2) by ring, abs_mul]
  calc
    _ ≤ m * (6 * M / d ^ 3) := mul_le_mul he hrec (abs_nonneg _) hm
    _ = _ := by ring

/-- A width-`m` mesh clipped to a closed band. The last cell owns the right
endpoint even when the length is an integer multiple of the mesh width. -/
def bandCell (a b m : ℝ) (i : ℕ) : Set ℝ :=
  Icc a b ∩ Ico (a + (i : ℝ) * m) (a + ((i : ℝ) + 1) * m)

theorem bandCell_partition {a b m : ℝ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃! i : ℕ, i < ⌊(b - a) / m⌋₊ + 1 ∧ x ∈ bandCell a b m i := by
  let i := ⌊(x - a) / m⌋₊
  have hi₀ : (i : ℝ) ≤ (x - a) / m := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hm.le)
  have hi₁ : (x - a) / m < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨i, ⟨Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hm.le)), hx, ?_, ?_⟩, ?_⟩
  · linarith [(le_div_iff₀ hm).mp hi₀]
  · linarith [(div_lt_iff₀ hm).mp hi₁]
  · intro j hj
    have hj₀ : (j : ℝ) ≤ (x - a) / m := (le_div_iff₀ hm).mpr (by linarith [hj.2.2.1])
    have hj₁ : (x - a) / m < (j : ℝ) + 1 := (div_lt_iff₀ hm).mpr (by linarith [hj.2.2.2])
    apply le_antisymm
    · exact Nat.le_of_lt_succ (Nat.cast_lt.mp (by push_cast; linarith : (j : ℝ) < ((i + 1 : ℕ) : ℝ)))
    · exact Nat.le_of_lt_succ (Nat.cast_lt.mp (by push_cast; linarith : (i : ℝ) < ((j + 1 : ℕ) : ℝ)))

/-- A band of width at most `d` has at most `2 d / m` cells when `m ≤ d`. -/
theorem bandCell_count {a b m d : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hmd : m ≤ d) (hwidth : b - a ≤ d) :
    ((⌊(b - a) / m⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * d / m := by
  push_cast
  have hfloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hm.le)
  have hratio : 1 ≤ d / m := (le_div_iff₀ hm).mpr (by simpa using hmd)
  have hwidth' : (b - a) / m ≤ d / m := div_le_div_of_nonneg_right hwidth hm.le
  rw [mul_div_assoc]
  linarith

/-- Total variation on a cell, including jumps of the fitted monotone function. -/
theorem error_variation {F : ℝ → ℝ} {a b m : ℝ} (hF : MonotoneOn F (Icc a b))
    (hnear : ∀ x ∈ Icc a b, |F x - x| ≤ m) :
    eVariationOn (fun x => F x - x) (Icc a b) ≤ ENNReal.ofReal (2 * (b - a) + 2 * m) := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hs⟩⟩
  have hinc (i : ℕ) : 0 ≤ (F (u (i + 1)) + u (i + 1)) - (F (u i) + u i) :=
    sub_nonneg.mpr (add_le_add (hF (hs i) (hs (i + 1)) (hu (Nat.le_succ i))) (hu (Nat.le_succ i)))
  calc
    _ ≤ ∑ i ∈ range n, ENNReal.ofReal ((F (u (i + 1)) + u (i + 1)) - (F (u i) + u i)) := by
      apply sum_le_sum
      intro i _
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      have hF' := hF (hs i) (hs (i + 1)) (hu (Nat.le_succ i))
      have hu' := hu (Nat.le_succ i)
      change |(F (u (i + 1)) - u (i + 1)) - (F (u i) - u i)| ≤ _
      rw [abs_le]
      constructor <;> linarith
    _ = ENNReal.ofReal ((F (u n) + u n) - (F (u 0) + u 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hinc i)]
      exact congrArg ENNReal.ofReal (Finset.sum_range_sub (fun i => F (u i) + u i) n)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hl := (abs_le.mp (hnear (u 0) (hs 0))).1
      have hr := (abs_le.mp (hnear (u n) (hs n))).2
      linarith [(hs 0).1, (hs n).2]

theorem error_variation_le_four {F : ℝ → ℝ} {a b m : ℝ} (hF : MonotoneOn F (Icc a b))
    (hnear : ∀ x ∈ Icc a b, |F x - x| ≤ m) (hwidth : b - a ≤ m) :
    eVariationOn (fun x => F x - x) (Icc a b) ≤ ENNReal.ofReal (4 * m) :=
  (error_variation hF hnear).trans (ENNReal.ofReal_le_ofReal (by linarith))

/-- A clipped cell lies in the closed interval from its left grid point to
the smaller of its next grid point and the band endpoint. -/
theorem bandCell_subset_closed (a b m : ℝ) (i : ℕ) :
    bandCell a b m i ⊆ Icc (a + (i : ℝ) * m) (min b (a + ((i : ℝ) + 1) * m)) :=
  fun _ hx => ⟨hx.2.1, le_min hx.1.2 hx.2.2.le⟩

theorem cell_error_variation {F : ℝ → ℝ} {a b m : ℝ} (hm : 0 ≤ m)
    (hF : MonotoneOn F (Icc a b)) (hnear : ∀ x ∈ Icc a b, |F x - x| ≤ m) (i : ℕ) :
    eVariationOn (fun x => F x - x) (bandCell a b m i) ≤ ENNReal.ofReal (4 * m) := by
  have ha : a ≤ a + (i : ℝ) * m := le_add_of_nonneg_right (by positivity)
  have hs : Icc (a + (i : ℝ) * m) (min b (a + ((i : ℝ) + 1) * m)) ⊆ Icc a b :=
    Icc_subset_Icc ha (min_le_left _ _)
  refine (eVariationOn.mono _ (bandCell_subset_closed a b m i)).trans
    (error_variation_le_four (hF.mono hs) (fun x hx => hnear x (hs hx)) ?_)
  linarith [min_le_right b (a + ((i : ℝ) + 1) * m)]

/-- Summation by parts gives the discrete version of the one-coordinate
variation multiplier in (5). The masses can be signed and need not sum to zero. -/
theorem weighted_cell_discrepancy {k : ℕ} {w count : ℕ → ℝ} {D : ℝ}
    (hprefix : ∀ j ≤ k + 1, |∑ i ∈ range j, count i| ≤ D) :
    |∑ i ∈ range (k + 1), w i * count i| ≤
      (|w k| + ∑ i ∈ range k, |w (i + 1) - w i|) * D := by
  let P : ℕ → ℝ := fun j => ∑ i ∈ range j, count i
  have hparts : ∑ i ∈ range (k + 1), w i * count i =
      w k * P (k + 1) - ∑ i ∈ range k, (w (i + 1) - w i) * P (i + 1) := by
    simpa only [P, Nat.add_sub_cancel, smul_eq_mul] using sum_range_by_parts w count (k + 1)
  rw [hparts]
  calc
    _ ≤ |w k * P (k + 1)| + |∑ i ∈ range k, (w (i + 1) - w i) * P (i + 1)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (w k * P (k + 1)) (-(∑ i ∈ range k, (w (i + 1) - w i) * P (i + 1)))
    _ ≤ |w k| * D + ∑ i ∈ range k, |w (i + 1) - w i| * D := by
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hprefix _ le_rfl) (abs_nonneg _)
      · apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hprefix _ (by have := mem_range.mp hi; omega))
          (abs_nonneg _)
    _ = _ := by rw [add_mul, sum_mul]

private theorem reciprocal_weight_sequence {k : ℕ} {F : ℝ → ℝ} {y : ℝ}
    {u : ℕ → ℝ} {a b m d : ℝ}
    (hF : MonotoneOn F (Icc a b)) (hnear : ∀ v ∈ Icc a b, |F v - v| ≤ m)
    (hwidth : b - a ≤ m) (hm : 0 ≤ m) (hd : 0 < d)
    (hu : Monotone u) (hmem : ∀ i, u i ∈ Icc a b)
    (hgap : ∀ i, d ≤ |u i - y|)
    (hdir : Monotone (fun i => |u i - y|) ∨ Antitone (fun i => |u i - y|)) :
    let w := fun v => (F v - v) / |v - y| ^ 2
    |w (u k)| ≤ m / d ^ 2 ∧
      (∑ i ∈ range k, |w (u (i + 1)) - w (u i)|) ≤ 5 * m / d ^ 2 := by
  let e : ℕ → ℝ := fun i => F (u i) - u i
  let q : ℕ → ℝ := fun i => 1 / |u i - y| ^ 2
  have he i : |e i| ≤ m := hnear _ (hmem i)
  have hq₀ i : 0 ≤ q i := by positivity
  have hq i : q i ≤ 1 / d ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by gcongr; exact hgap i)
  have heTV : ∑ i ∈ range k, |e (i + 1) - e i| ≤ 4 * m := by
    have hv := (eVariationOn.sum_le (fun v => F v - v) k hu hmem).trans
      (error_variation_le_four hF hnear hwidth)
    have hdists i : edist (F (u (i + 1)) - u (i + 1)) (F (u i) - u i) =
        ENNReal.ofReal |e (i + 1) - e i| := by rw [edist_dist, Real.dist_eq]
    simp only [hdists, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg (e (i + 1) - e i))] at hv
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv
  have hqTV : ∑ i ∈ range k, |q (i + 1) - q i| ≤ 1 / d ^ 2 := by
    rcases hdir with hdir | hdir
    · have hmono : Antitone q := fun i j hij =>
        one_div_le_one_div_of_le (pow_pos (hd.trans_le (hgap i)) 2)
          (pow_le_pow_left₀ (abs_nonneg _) (hdir hij) _)
      calc
        _ = ∑ i ∈ range k, (q i - q (i + 1)) := by
          apply sum_congr rfl
          intro i _
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ i)))]
        _ = q 0 - q k := Finset.sum_range_sub' q k
        _ ≤ _ := sub_le_self _ (hq₀ k) |>.trans (hq 0)
    · have hmono : Monotone q := fun i j hij =>
        one_div_le_one_div_of_le (pow_pos (hd.trans_le (hgap j)) 2)
          (pow_le_pow_left₀ (abs_nonneg _) (hdir hij) _)
      calc
        _ = ∑ i ∈ range k, (q (i + 1) - q i) := by
          apply sum_congr rfl
          intro i _
          rw [abs_of_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ i)))]
        _ = q k - q 0 := Finset.sum_range_sub q k
        _ ≤ _ := sub_le_self _ (hq₀ 0) |>.trans (hq k)
  have hprod i : |e (i + 1) * q (i + 1) - e i * q i| ≤
      |e (i + 1) - e i| * (1 / d ^ 2) + m * |q (i + 1) - q i| := by
    rw [show e (i + 1) * q (i + 1) - e i * q i =
        (e (i + 1) - e i) * q (i + 1) + e i * (q (i + 1) - q i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hq₀ (i + 1))]
    gcongr
    · exact hq (i + 1)
    · exact he i
  have hTV : ∑ i ∈ range k, |e (i + 1) * q (i + 1) - e i * q i| ≤ 5 * m / d ^ 2 := by
    calc
      _ ≤ ∑ i ∈ range k, (|e (i + 1) - e i| * (1 / d ^ 2) +
          m * |q (i + 1) - q i|) := sum_le_sum fun i _ => hprod i
      _ ≤ (4 * m) * (1 / d ^ 2) + m * (1 / d ^ 2) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]
        gcongr
      _ = _ := by ring
  have hend : |e k * q k| ≤ m / d ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hq₀ k), div_eq_mul_one_div]
    exact mul_le_mul (he k) (hq k) (hq₀ k) hm
  simpa only [e, q, div_eq_mul_inv, one_mul] using And.intro hend hTV

/-- A sorted signed count on one cell, weighted by the exterior error
times the inverse square of the distance. -/
theorem reciprocal_cell_discrepancy {k : ℕ} {F : ℝ → ℝ} {y : ℝ} {u : ℕ → ℝ}
    {a b m d D : ℝ} {count : ℕ → ℝ}
    (hF : MonotoneOn F (Icc a b)) (hnear : ∀ v ∈ Icc a b, |F v - v| ≤ m)
    (hwidth : b - a ≤ m) (hm : 0 ≤ m) (hd : 0 < d)
    (hu : Monotone u) (hmem : ∀ i, u i ∈ Icc a b)
    (hgap : ∀ i, d ≤ |u i - y|)
    (hdir : Monotone (fun i => |u i - y|) ∨ Antitone (fun i => |u i - y|))
    (hprefix : ∀ j ≤ k + 1, |∑ i ∈ range j, count i| ≤ D) :
    |∑ i ∈ range (k + 1), ((F (u i) - u i) / |u i - y| ^ 2) * count i| ≤
      (6 * m / d ^ 2) * D := by
  let w := fun v => (F v - v) / |v - y| ^ 2
  obtain ⟨hend, hTV⟩ := reciprocal_weight_sequence (k := k) hF hnear hwidth hm hd hu hmem hgap hdir
  have hD : 0 ≤ D := (abs_nonneg _).trans (hprefix 0 (Nat.zero_le _))
  calc
    _ ≤ (|w (u k)| + ∑ i ∈ range k, |w (u (i + 1)) - w (u i)|) * D :=
      weighted_cell_discrepancy (w := w ∘ u) hprefix
    _ ≤ (m / d ^ 2 + 5 * m / d ^ 2) * D := mul_le_mul_of_nonneg_right (add_le_add hend hTV) hD
    _ = _ := by ring

/-- The near-band weight has bounded variation on the continuous cell.
Its anchored norm is the multiplier for the signed measure discrepancy. -/
theorem reciprocal_cell_variation {F : ℝ → ℝ} {a b y m d : ℝ} (hab : a ≤ b)
    (hF : MonotoneOn F (Icc a b)) (hnear : ∀ v ∈ Icc a b, |F v - v| ≤ m)
    (hwidth : b - a ≤ m) (hm : 0 ≤ m) (hd : 0 < d)
    (hgap : ∀ v ∈ Icc a b, d ≤ |v - y|) (hside : y ≤ a ∨ b ≤ y) :
    let w := fun v => (F v - v) / |v - y| ^ 2
    eVariationOn w (Icc a b) ≤ ENNReal.ofReal (5 * m / d ^ 2) ∧ |w a| ≤ m / d ^ 2 := by
  dsimp only
  constructor
  · apply iSup_le
    rintro ⟨k, ⟨u, hu, hmem⟩⟩
    have hdir : Monotone (fun i => |u i - y|) ∨ Antitone (fun i => |u i - y|) := by
      rcases hside with hside | hside
      · left
        intro i j hij
        dsimp only
        rw [abs_of_nonneg (sub_nonneg.mpr (hside.trans (hmem i).1)),
          abs_of_nonneg (sub_nonneg.mpr (hside.trans (hmem j).1))]
        exact sub_le_sub_right (hu hij) _
      · right
        intro i j hij
        dsimp only
        rw [abs_of_nonpos (sub_nonpos.mpr ((hmem j).2.trans hside)),
          abs_of_nonpos (sub_nonpos.mpr ((hmem i).2.trans hside))]
        exact neg_le_neg (sub_le_sub_right (hu hij) _)
    have hTV := (reciprocal_weight_sequence (k := k) hF hnear hwidth hm hd hu hmem
      (fun i => hgap _ (hmem i)) hdir).2
    change (∑ i ∈ range k, edist ((F (u (i + 1)) - u (i + 1)) / |u (i + 1) - y| ^ 2)
      ((F (u i) - u i) / |u i - y| ^ 2)) ≤ _
    simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hTV
  · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    rw [abs_div, abs_of_pos (pow_pos (hd.trans_le (hgap a ha)) 2)]
    exact div_le_div₀ hm (hnear a ha) (pow_pos hd _) (by gcongr; exact hgap a ha)

/-- The threshold discrepancy rule for bounded nonnegative weights.
The two finite measures need not have the same total mass. For a monotone
weight on a cell these threshold sets are one-sided intervals, including
the endpoint convention determined by the weight's actual values. -/
theorem threshold_integral_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {w : Ω → ℝ} {B D : ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hwB : ∀ x, w x ≤ B) (hB : 0 ≤ B)
    (hdisc : ∀ t ∈ Ioc 0 B, |μ.real {x | t ≤ w x} - ν.real {x | t ≤ w x}| ≤ D) :
    |(∫ x, w x ∂μ) - ∫ x, w x ∂ν| ≤ B * D := by
  have hwInt (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable w ρ :=
    (integrable_const B).mono' hw.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hw₀ x)] using hwB x)
  let σ := (volume : Measure ℝ).restrict (Ioc 0 B)
  let tail (ρ : Measure Ω) (t : ℝ) := ρ.real {x | t ≤ w x}
  have htail (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable (tail ρ) σ := by
    have hmeas : Measurable (tail ρ) := Antitone.measurable fun _ _ h =>
      measureReal_mono (fun _ hx => h.trans hx)
    refine (integrable_const (ρ.real univ)).mono' hmeas.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have hmu := (hwInt μ).integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall hw₀) (Eventually.of_forall hwB)
  have hnu := (hwInt ν).integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall hw₀) (Eventually.of_forall hwB)
  rw [hmu, hnu]
  change |(∫ t, tail μ t ∂σ) - ∫ t, tail ν t ∂σ| ≤ _
  rw [← integral_sub (htail μ) (htail ν)]
  calc
    _ ≤ ∫ t, |tail μ t - tail ν t| ∂σ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := σ) (fun t => tail μ t - tail ν t))
    _ ≤ ∫ _ : ℝ, D ∂σ := by
      apply integral_mono_ae ((htail μ).sub (htail ν)).abs (integrable_const D)
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hdisc)
    _ = _ := by simp [σ, setIntegral_const, Real.volume_real_Ioc, hB, smul_eq_mul]

/-- One-coordinate bounded-variation form of (5). The measures can be
the empirical and population measures restricted to a local cut and a
remote cell. Upper sets retain the exact endpoint values of the weight. -/
theorem bounded_variation_integral_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b D : ℝ} {w : ℝ → ℝ} {x : Ω → ℝ} (hab : a ≤ b)
    (hx : Measurable x) (hxRange : ∀ ω, x ω ∈ Icc a b)
    (hw : BoundedVariationOn w (Icc a b))
    (hdisc : ∀ S : Set ℝ, (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → u ∈ S → v ∈ S) →
      |μ.real (x ⁻¹' S) - ν.real (x ⁻¹' S)| ≤ D) :
    |(∫ ω, w (x ω) ∂μ) - ∫ ω, w (x ω) ∂ν| ≤
      (|w a| + (eVariationOn w (Icc a b)).toReal) * D := by
  let V := variationOnFromTo w (Icc a b) a
  let p := fun z => (V z + (w z - w a)) / 2
  let q := fun z => (V z - (w z - w a)) / 2
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hwloc := hw.locallyBoundedVariationOn
  have hstep {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      |w v - w u| ≤ V v - V u := by
    change |w v - w u| ≤ variationOnFromTo w (Icc a b) a v -
      variationOnFromTo w (Icc a b) a u
    rw [← variationOnFromTo.add hwloc ha hu hv, add_sub_cancel_left,
      variationOnFromTo.eq_of_le _ _ huv, ← Real.dist_eq, dist_edist]
    apply ENNReal.toReal_mono (hwloc u v hu hv)
    exact eVariationOn.edist_le w ⟨hv, huv, le_rfl⟩ ⟨hu, le_rfl, huv⟩
  have hpMono : MonotoneOn p (Icc a b) := by
    intro u hu v hv huv
    have := (abs_le.mp (hstep hu hv huv)).1
    dsimp [p]
    linarith
  have hqMono : MonotoneOn q (Icc a b) := by
    intro u hu v hv huv
    have := (abs_le.mp (hstep hu hv huv)).2
    dsimp [q]
    linarith
  have hpLeft : p a = 0 := by simp [p, V, variationOnFromTo.self]
  have hqLeft : q a = 0 := by simp [q, V, variationOnFromTo.self]
  have hcomponent (g : ℝ → ℝ) (hg : MonotoneOn g (Icc a b)) (hga : g a = 0) :
      (∀ (ρ : Measure Ω) [IsFiniteMeasure ρ], Integrable (fun ω => g (x ω)) ρ) ∧
      |(∫ ω, g (x ω) ∂μ) - ∫ ω, g (x ω) ∂ν| ≤ g b * D := by
    have hg₀ ω : 0 ≤ g (x ω) := hga ▸ hg ha (hxRange ω) (hxRange ω).1
    have hgB ω : g (x ω) ≤ g b := hg (hxRange ω) hb (hxRange ω).2
    have hgb : 0 ≤ g b := hga ▸ hg ha hb hab
    let c : ℝ → ℝ := fun z => max a (min b z)
    have hc z : c z ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hm : Monotone (g ∘ c) := fun u v huv =>
      hg (hc u) (hc v) (max_le_max le_rfl (min_le_min le_rfl huv))
    have hcx ω : c (x ω) = x ω := by
      simp only [c, min_eq_right (hxRange ω).2, max_eq_right (hxRange ω).1]
    have hmeas : Measurable (fun ω => g (x ω)) := by
      convert hm.measurable.comp hx using 1
      funext ω
      exact congrArg g (hcx ω).symm
    constructor
    · intro ρ _
      refine (integrable_const (g b)).mono' hmeas.aestronglyMeasurable ?_
      exact Eventually.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hg₀ ω)] using hgB ω
    · apply threshold_integral_discrepancy μ ν hmeas hg₀ hgB hgb
      intro t _
      exact hdisc {z | t ≤ g z} (fun u hu v hv huv ht => ht.trans (hg hu hv huv))
  obtain ⟨hpInt, hpBound⟩ := hcomponent p hpMono hpLeft
  obtain ⟨hqInt, hqBound⟩ := hcomponent q hqMono hqLeft
  have hdecomp (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      ∫ ω, w (x ω) ∂ρ = ρ.real univ * w a +
        (∫ ω, p (x ω) ∂ρ) - ∫ ω, q (x ω) ∂ρ := by
    have heq : (fun ω => w (x ω)) = (fun ω => (w a + p (x ω)) - q (x ω)) := by
      funext ω
      dsimp [p, q]
      ring
    have hpAdd : Integrable (fun ω => w a + p (x ω)) ρ :=
      (integrable_const (w a)).add (hpInt ρ)
    rw [heq, integral_sub hpAdd (hqInt ρ),
      integral_add (integrable_const (w a)) (hpInt ρ), integral_const, smul_eq_mul]
  have hmass : |μ.real univ - ν.real univ| ≤ D := by
    simpa using hdisc univ (fun _ _ _ _ _ _ => mem_univ _)
  have habs : |(μ.real univ - ν.real univ) * w a| ≤ |w a| * D := by
    rw [abs_mul, mul_comm _ |w a|]
    exact mul_le_mul_of_nonneg_left hmass (abs_nonneg _)
  have htotal : p b + q b = (eVariationOn w (Icc a b)).toReal := by
    calc
      _ = V b := by dsimp [p, q]; ring
      _ = _ := by
        rw [show V b = variationOnFromTo w (Icc a b) a b from rfl,
          variationOnFromTo.eq_of_le _ _ hab, inter_self]
  rw [hdecomp μ, hdecomp ν]
  let C := (μ.real univ - ν.real univ) * w a
  let P := (∫ ω, p (x ω) ∂μ) - ∫ ω, p (x ω) ∂ν
  let Q := (∫ ω, q (x ω) ∂μ) - ∫ ω, q (x ω) ∂ν
  calc
    _ = |(C + P) - Q| := by congr 1; dsimp [C, P, Q]; ring
    _ ≤ (|C| + |P|) + |Q| := (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ (|w a| * D + p b * D) + q b * D := add_le_add (add_le_add habs hpBound) hqBound
    _ = _ := by rw [← htotal]; ring

/-- Near linearized score discrepancy on a single cell. This directly
covers the empirical-minus-population weight when the two measures
have already been restricted to the prefix and marked cell. -/
theorem reciprocal_cell_integral_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : ℝ → ℝ} {x : Ω → ℝ} {a b y m d D : ℝ} (hab : a ≤ b)
    (hx : Measurable x) (hxRange : ∀ ω, x ω ∈ Icc a b)
    (hF : MonotoneOn F (Icc a b)) (hnear : ∀ v ∈ Icc a b, |F v - v| ≤ m)
    (hwidth : b - a ≤ m) (hm : 0 ≤ m) (hd : 0 < d)
    (hgap : ∀ v ∈ Icc a b, d ≤ |v - y|) (hside : y ≤ a ∨ b ≤ y)
    (hdisc : ∀ S : Set ℝ, (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → u ∈ S → v ∈ S) →
      |μ.real (x ⁻¹' S) - ν.real (x ⁻¹' S)| ≤ D) :
    let w := fun v => (F v - v) / |v - y| ^ 2
    |(∫ ω, w (x ω) ∂μ) - ∫ ω, w (x ω) ∂ν| ≤ (6 * m / d ^ 2) * D := by
  dsimp only
  let w := fun v => (F v - v) / |v - y| ^ 2
  obtain ⟨hTV, hleft⟩ := reciprocal_cell_variation (y := y) hab hF hnear hwidth hm hd hgap hside
  have hfinite : BoundedVariationOn w (Icc a b) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTV
  have hreal : (eVariationOn w (Icc a b)).toReal ≤ 5 * m / d ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hD : 0 ≤ D := (abs_nonneg _).trans (hdisc univ (fun _ _ _ _ _ _ => mem_univ _))
  refine (bounded_variation_integral_discrepancy μ ν hab hx hxRange hfinite hdisc).trans ?_
  apply mul_le_mul_of_nonneg_right _ hD
  calc
    _ ≤ m / d ^ 2 + 5 * m / d ^ 2 := add_le_add hleft hreal
    _ = _ := by ring

/-- Fixed-remote pointwise population bound in either orientation. -/
theorem fixed_remote_score_error {v f w δ : ℝ} (hδ : 0 < δ)
    (hv : δ ≤ |v - w|) (hf : δ ≤ |f - w|)
    (hor : (v < w ∧ f < w) ∨ (w < v ∧ w < f)) :
    |(w - f)⁻¹ - (w - v)⁻¹| ≤ |f - v| / δ ^ 2 := by
  rw [reciprocal_score_difference hor, abs_div,
    abs_of_pos (mul_pos (hδ.trans_le hv) (hδ.trans_le hf))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by rw [sq]; gcongr)

/-- For the constant test level of Proposition 13, a fixed-remote
parent needs only the one-coordinate variation rule. -/
theorem fixed_remote_constant_level_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {F : ℝ → ℝ} {x : Ω → ℝ} {a b w δ D : ℝ} (hab : a ≤ b)
    (hx : Measurable x) (hxRange : ∀ ω, x ω ∈ Icc a b)
    (hF : MonotoneOn F (Icc a b)) (hδ : 0 < δ)
    (hgap : ∀ v ∈ Icc a b, δ ≤ |w - v| ∧ δ ≤ |w - F v|)
    (hor : (∀ v ∈ Icc a b, v < w ∧ F v < w) ∨
      (∀ v ∈ Icc a b, w < v ∧ w < F v))
    (hdisc : ∀ S : Set ℝ, (∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → u ∈ S → v ∈ S) →
      |μ.real (x ⁻¹' S) - ν.real (x ⁻¹' S)| ≤ D) :
    let g := fun v => (w - F v)⁻¹ - (w - v)⁻¹
    |(∫ ω, g (x ω) ∂μ) - ∫ ω, g (x ω) ∂ν| ≤ (6 / δ) * D := by
  dsimp only
  let P := fun v => (w - F v)⁻¹
  let Q := fun v => (w - v)⁻¹
  let g := fun v => P v - Q v
  have hmono {G : ℝ → ℝ} (hG : MonotoneOn G (Icc a b))
      (h : (∀ v ∈ Icc a b, G v < w) ∨ (∀ v ∈ Icc a b, w < G v)) :
      MonotoneOn (fun v => (w - G v)⁻¹) (Icc a b) := by
    intro u hu v hv huv
    have hg := sub_le_sub_left (hG hu hv huv) w
    rcases h with h | h
    · exact (inv_le_inv₀ (sub_pos.mpr (h _ hu)) (sub_pos.mpr (h _ hv))).mpr hg
    · exact (inv_le_inv_of_neg (sub_neg.mpr (h _ hu)) (sub_neg.mpr (h _ hv))).mpr hg
  have hpMono : MonotoneOn P (Icc a b) :=
    hmono hF (hor.imp (fun h v hv => (h v hv).2) (fun h v hv => (h v hv).2))
  have hqMono : MonotoneOn Q (Icc a b) :=
    hmono (monotone_id.monotoneOn _) (hor.imp (fun h v hv => (h v hv).1) (fun h v hv => (h v hv).1))
  have hinv {z : ℝ} (hz : δ ≤ |z|) : |z⁻¹| ≤ 1 / δ := by
    rw [abs_inv, one_div]
    exact (inv_le_inv₀ (hδ.trans_le hz) hδ).mpr hz
  have hp v hv : |P v| ≤ 1 / δ := hinv (hgap v hv).2
  have hq v hv : |Q v| ≤ 1 / δ := hinv (hgap v hv).1
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hleft : |g a| ≤ 2 / δ := calc
    _ ≤ |P a| + |Q a| := abs_sub _ _
    _ ≤ 1 / δ + 1 / δ := add_le_add (hp a ha) (hq a ha)
    _ = _ := by ring
  have hTV : eVariationOn g (Icc a b) ≤ ENNReal.ofReal (4 / δ) := by
    apply iSup_le
    rintro ⟨k, ⟨u, hu, hus⟩⟩
    change (∑ i ∈ range k, edist (g (u (i + 1))) (g (u i))) ≤ _
    let f := fun v => P v + Q v
    have hinc i : 0 ≤ f (u (i + 1)) - f (u i) :=
      sub_nonneg.mpr (add_le_add (hpMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
        (hqMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i))))
    calc
      _ ≤ ∑ i ∈ range k, ENNReal.ofReal (f (u (i + 1)) - f (u i)) := by
        apply sum_le_sum
        intro i _
        rw [edist_dist, Real.dist_eq]
        apply ENNReal.ofReal_le_ofReal
        have hp' := hpMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
        have hq' := hqMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
        dsimp [g, f]
        rw [abs_le]
        constructor <;> linarith
      _ = ENNReal.ofReal (f (u k) - f (u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hinc i)]
        exact congrArg ENNReal.ofReal (Finset.sum_range_sub (f ∘ u) k)
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h₁ := (abs_le.mp (hp (u 0) (hus 0))).1
        have h₂ := (abs_le.mp (hq (u 0) (hus 0))).1
        have h₃ := (abs_le.mp (hp (u k) (hus k))).2
        have h₄ := (abs_le.mp (hq (u k) (hus k))).2
        change P (u k) + Q (u k) - (P (u 0) + Q (u 0)) ≤ _
        calc
          _ ≤ (1 / δ + 1 / δ) - (-(1 / δ) + -(1 / δ)) :=
            sub_le_sub (add_le_add h₃ h₄) (add_le_add h₁ h₂)
          _ = _ := by ring
  have hfinite : BoundedVariationOn g (Icc a b) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTV
  have hreal : (eVariationOn g (Icc a b)).toReal ≤ 4 / δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTV
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hD : 0 ≤ D := (abs_nonneg _).trans (hdisc univ (fun _ _ _ _ _ _ => mem_univ _))
  refine (bounded_variation_integral_discrepancy μ ν hab hx hxRange hfinite hdisc).trans ?_
  apply mul_le_mul_of_nonneg_right _ hD
  calc
    _ ≤ 2 / δ + 4 / δ := add_le_add hleft hreal
    _ = _ := by ring

/-- The clipped-band cardinality cancels the factor `m` in each cell's
variation multiplier. This applies to either a rectangle-event or a mean bound. -/
theorem linear_band_cost {ι : Type*} (cells : Finset ι) (cost : ι → ℝ)
    {d m K B : ℝ} (hd : 0 < d) (hm : 0 < m) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcard : (cells.card : ℝ) ≤ 2 * d / m)
    (hcost : ∀ i ∈ cells, cost i ≤ K * m / d ^ 2 * B) :
    ∑ i ∈ cells, cost i ≤ 2 * K / d * B := by
  calc
    _ ≤ ∑ _i ∈ cells, K * m / d ^ 2 * B := sum_le_sum hcost
    _ = (cells.card : ℝ) * (K * m / d ^ 2 * B) := by simp
    _ ≤ (2 * d / m) * (K * m / d ^ 2 * B) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp [hd.ne', hm.ne']; ring

/-- The deterministic prefix remainder is dominated by a count-only sum
over dyadic parents, with no assumption on the distribution of the observations. -/
theorem quadratic_count_majorant {ι : Type*} (parents : Finset ι) (sample : ι → Finset ℕ)
    (rem : ℕ → ℝ) (d : ι → ℝ) {m M : ℝ}
    (hrem : ∀ j ∈ parents, ∀ i ∈ sample j, |rem i| ≤ 6 * m * M / (d j) ^ 3) :
    |∑ j ∈ parents, ∑ i ∈ sample j, rem i| ≤
      ∑ j ∈ parents, (sample j).card * (6 * m * M / (d j) ^ 3) := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ sample j, 6 * m * M / (d j) ^ 3 := sum_le_sum (hrem j hj)
    _ = _ := by simp

/-- The raw score remainder on arbitrary retained prefixes is dominated by
full parent counts. The sample can be reused in every fit and every cut. -/
theorem prefix_score_remainder {ι : Type*} (parents : Finset ι)
    (parent keep : ι → Finset ℕ) (v f w : ℕ → ℝ) (d : ι → ℝ) {y m M : ℝ}
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hkeep : ∀ j ∈ parents, keep j ⊆ parent j)
    (hband : ∀ j ∈ parents, 0 < d j ∧ 4 * M ≤ d j)
    (hpoint : ∀ j ∈ parents, ∀ i ∈ keep j,
      d j ≤ |v i - y| ∧ |f i - v i| ≤ m ∧ |w i - y| + m ≤ M ∧
      ((v i < w i ∧ f i < w i) ∨ (w i < v i ∧ w i < f i))) :
    |∑ j ∈ parents, ∑ i ∈ keep j,
      ((w i - f i)⁻¹ - (w i - v i)⁻¹ - (f i - v i) / |v i - y| ^ 2)| ≤
      ∑ j ∈ parents, (parent j).card * (6 * m * M / (d j) ^ 3) := by
  have hrem (j) (hj : j ∈ parents) (i) (hi : i ∈ keep j) :
      |(w i - f i)⁻¹ - (w i - v i)⁻¹ - (f i - v i) / |v i - y| ^ 2| ≤
        6 * m * M / (d j) ^ 3 := by
    obtain ⟨hdv, he, hw, hor⟩ := hpoint j hj i hi
    obtain ⟨hd, hbuffer⟩ := hband j hj
    rw [reciprocal_score_difference hor]
    refine (linearization_error hm he hw (hd.trans_le hdv) (hbuffer.trans hdv)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) (by gcongr)
  refine (quadratic_count_majorant parents keep _ d hrem).trans ?_
  apply sum_le_sum
  intro j hj
  have hd := (hband j hj).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (hkeep j hj)) (by positivity)

/-- Uniform dyadic summation, including the half power from the linear
rectangle bound. The number of bands can depend on the cutoff. -/
theorem dyadic_band_cost {d p A : ℝ} (hd : 0 < d) (hp : 0 < p) (hA : 0 ≤ A)
    (k : ℕ) (cost : ℕ → ℝ)
    (hcost : ∀ i < k, cost i ≤ A * (d * (2 : ℝ) ^ i) ^ (-p)) :
    ∑ i ∈ range k, cost i ≤ A * d ^ (-p) / (1 - (2 : ℝ) ^ (-p)) := by
  let q : ℝ := (2 : ℝ) ^ (-p)
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)
  have hgeom : ∑ i ∈ range k, q ^ i ≤ 1 / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq₀ _)
  calc
    _ ≤ ∑ i ∈ range k, (A * d ^ (-p)) * q ^ i := by
      apply sum_le_sum
      intro i hi
      refine (hcost i (mem_range.mp hi)).trans_eq ?_
      rw [Real.mul_rpow hd.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        mul_comm (i : ℝ) (-p), Real.rpow_mul_natCast (by norm_num)]
      ring
    _ = (A * d ^ (-p)) * ∑ i ∈ range k, q ^ i := by rw [mul_sum]
    _ ≤ _ := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgeom (by positivity)

#print axioms reciprocal_score_difference
#print axioms linearization_error
#print axioms bandCell_partition
#print axioms bandCell_count
#print axioms error_variation
#print axioms error_variation_le_four
#print axioms bandCell_subset_closed
#print axioms cell_error_variation
#print axioms weighted_cell_discrepancy
#print axioms reciprocal_weight_sequence
#print axioms reciprocal_cell_discrepancy
#print axioms reciprocal_cell_variation
#print axioms threshold_integral_discrepancy
#print axioms bounded_variation_integral_discrepancy
#print axioms reciprocal_cell_integral_discrepancy
#print axioms fixed_remote_score_error
#print axioms fixed_remote_constant_level_discrepancy
#print axioms linear_band_cost
#print axioms quadratic_count_majorant
#print axioms prefix_score_remainder
#print axioms dyadic_band_cost

end GW.LEANP13
