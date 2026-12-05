import GW.LEANPRE.Brackets
import GW.LEANPRE.Entropy

/-! The dyadic partition and its rounded endpoint words form a finite cover. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANJ4A

open LEANPRE

private noncomputable def splitShape (f : ℝ → ℝ) (e : ℝ) : ℕ → ℝ → ℝ → Tree Unit
  | 0, _, _ => .nil
  | k + 1, a, b => if (b - a) * (f b - f a) ≤ e ^ 2 then .nil else
      .node () (splitShape f e k a ((a + b) / 2)) (splitShape f e k ((a + b) / 2) b)

private noncomputable def shapeIntervals : Tree Unit → ℝ → ℝ → List (ℝ × ℝ)
  | .nil, a, b => [(a, b)]
  | .node _ left right, a, b =>
      shapeIntervals left a ((a + b) / 2) ++ shapeIntervals right ((a + b) / 2) b

private theorem shapeIntervals_splitShape (f : ℝ → ℝ) (e : ℝ) (k : ℕ) (a b : ℝ) :
    shapeIntervals (splitShape f e k a b) a b = dyadicLeaves f e k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    by_cases h : (b - a) * (f b - f a) ≤ e ^ 2
    · simp [splitShape, dyadicLeaves, h, shapeIntervals]
    · simp [splitShape, dyadicLeaves, h, shapeIntervals, ih]

private theorem numNodes_lt_intervals (tree : Tree Unit) (a b : ℝ) :
    tree.numNodes < (shapeIntervals tree a b).length := by
  induction tree generalizing a b with
  | nil => simp [Tree.numNodes, shapeIntervals]
  | node _ left right hl hr =>
    simp only [Tree.numNodes, shapeIntervals, List.length_append]
    have h₁ := hl a ((a + b) / 2)
    have h₂ := hr ((a + b) / 2) b
    omega

private theorem ordered_leaves (f : ℝ → ℝ) (e : ℝ) (k : ℕ) (a b : ℝ) (hab : a ≤ b) :
    (dyadicLeaves f e k a b).Pairwise (fun p q => p.2 ≤ q.1) := by
  induction k generalizing a b with
  | zero => simp [dyadicLeaves]
  | succ k ih =>
    by_cases h : (b - a) * (f b - f a) ≤ e ^ 2
    · simp [dyadicLeaves, h]
    · let m := (a + b) / 2
      have ham : a ≤ m := by dsimp [m]; linarith
      have hmb : m ≤ b := by dsimp [m]; linarith
      rw [dyadicLeaves, if_neg h, List.pairwise_append]
      refine ⟨ih a m ham, ih m b hmb, ?_⟩
      intro p hp q hq
      exact ((dyadic_partition f e k a m ham).2.2.1 p hp).2.2.trans
        ((dyadic_partition f e k m b hmb).2.2.1 q hq).1

/-- Realize one bracket directly from its rounded leaf values. Starting
and ending leaves contribute by lower sup and upper inf, so shared endpoints
need no arbitrary tie break. -/
private noncomputable def lowerEdge (xs : List (ℝ × ℝ)) (lo : ℝ → ℝ) (t : ℝ) : ℝ :=
  (xs.map (fun p => if p.1 ≤ t then lo p.1 else 0)).foldr max 0

private noncomputable def upperEdge (xs : List (ℝ × ℝ)) (hi : ℝ → ℝ) (t : ℝ) : ℝ :=
  (xs.map (fun p => if t ≤ p.2 then hi p.2 else 1)).foldr min 1

private theorem lowerEdge_spec (xs : List (ℝ × ℝ)) (lo : ℝ → ℝ) (t : ℝ) :
    0 ≤ lowerEdge xs lo t ∧
    (∀ p ∈ xs, p.1 ≤ t → lo p.1 ≤ lowerEdge xs lo t) ∧
    ∀ y : ℝ, 0 ≤ y → (∀ p ∈ xs, p.1 ≤ t → lo p.1 ≤ y) → lowerEdge xs lo t ≤ y := by
  induction xs with
  | nil => simp [lowerEdge]
  | cons p xs ih =>
    simp only [lowerEdge, List.map_cons, List.foldr_cons]
    change 0 ≤ max _ (lowerEdge xs lo t) ∧ _ ∧ _
    refine ⟨ih.1.trans (le_max_right _ _), ?_, ?_⟩
    · intro q hq hqt
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [if_pos hqt]
        exact le_max_left _ _
      · exact (ih.2.1 q hq hqt).trans (le_max_right _ _)
    · intro y hy h
      refine max_le ?_ (ih.2.2 y hy (fun q hq => h q (List.mem_cons_of_mem p hq)))
      split_ifs with hp
      · exact h p List.mem_cons_self hp
      · exact hy

private theorem upperEdge_spec (xs : List (ℝ × ℝ)) (hi : ℝ → ℝ) (t : ℝ) :
    upperEdge xs hi t ≤ 1 ∧
    (∀ p ∈ xs, t ≤ p.2 → upperEdge xs hi t ≤ hi p.2) ∧
    ∀ y : ℝ, y ≤ 1 → (∀ p ∈ xs, t ≤ p.2 → y ≤ hi p.2) → y ≤ upperEdge xs hi t := by
  induction xs with
  | nil => simp [upperEdge]
  | cons p xs ih =>
    simp only [upperEdge, List.map_cons, List.foldr_cons]
    change min _ (upperEdge xs hi t) ≤ 1 ∧ _ ∧ _
    refine ⟨(min_le_right _ _).trans ih.1, ?_, ?_⟩
    · intro q hq htq
      rcases List.mem_cons.mp hq with rfl | hq
      · simp only [if_pos htq]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.1 q hq htq)
    · intro y hy h
      refine le_min ?_ (ih.2.2 y hy (fun q hq => h q (List.mem_cons_of_mem p hq)))
      split_ifs with hp
      · exact h p List.mem_cons_self hp
      · exact hy

private theorem lowerEdge_monotone (xs : List (ℝ × ℝ)) (lo : ℝ → ℝ) :
    Monotone (lowerEdge xs lo) := fun _ b hab =>
  (lowerEdge_spec xs lo _).2.2 _ (lowerEdge_spec xs lo b).1
    (fun p hp ht => (lowerEdge_spec xs lo b).2.1 p hp (ht.trans hab))

private theorem upperEdge_monotone (xs : List (ℝ × ℝ)) (hi : ℝ → ℝ) :
    Monotone (upperEdge xs hi) := fun a _ hab =>
  (upperEdge_spec xs hi _).2.2 _ (upperEdge_spec xs hi a).1
    (fun p hp ht => (upperEdge_spec xs hi a).2.1 p hp (hab.trans ht))

private theorem bracket_edge_width (xs : List (ℝ × ℝ)) (lo hi : ℝ → ℝ)
    (horder : lowerEdge xs lo ≤ upperEdge xs hi)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ xs, t ∈ Icc p.1 p.2)
    (hend : ∀ p ∈ xs, p.1 ≤ p.2) :
    (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((upperEdge xs hi t - lowerEdge xs lo t) ^ 2)) ≤
      ENNReal.ofReal ((xs.map (fun p => (p.2 - p.1) * (hi p.2 - lo p.1) ^ 2)).sum) := by
  let W (p : ℝ × ℝ) :=
    (Icc p.1 p.2).indicator (fun _ : ℝ => ENNReal.ofReal ((hi p.2 - lo p.1) ^ 2))
  have hmeas (p : ℝ × ℝ) : Measurable (W p) := measurable_const.indicator measurableSet_Icc
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ENNReal.ofReal ((upperEdge xs hi t - lowerEdge xs lo t) ^ 2) ≤
        (xs.map (fun p => W p t)).sum := by
    obtain ⟨p, hp, hpt⟩ := hc t ht
    have hwidth : upperEdge xs hi t - lowerEdge xs lo t ≤ hi p.2 - lo p.1 :=
      sub_le_sub ((upperEdge_spec xs hi t).2.1 p hp hpt.2) ((lowerEdge_spec xs lo t).2.1 p hp hpt.1)
    have hsum {a : ℝ≥0∞} {ys : List ℝ≥0∞} (ha : a ∈ ys) : a ≤ ys.sum := by
      induction ys with
      | nil => simp at ha
      | cons y ys ih =>
        rcases List.mem_cons.mp ha with rfl | ha
        · exact le_self_add
        · exact (ih ha).trans le_add_self
    have hW : W p t ≤ (xs.map (fun p => W p t)).sum := hsum (List.mem_map_of_mem hp)
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sub_nonneg.mpr (horder t)) hwidth 2)).trans ?_
    simpa [W, hpt] using hW
  have hsum (ys : List (ℝ × ℝ)) (hy : ∀ p ∈ ys, p.1 ≤ p.2) :
      (∫⁻ t, (ys.map (fun p => W p t)).sum ∂(volume : Measure ℝ)) =
        ENNReal.ofReal ((ys.map (fun p => (p.2 - p.1) * (hi p.2 - lo p.1) ^ 2)).sum) := by
    induction ys with
    | nil => simp
    | cons p ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [lintegral_add_left (hmeas p), ih (fun q hq => hy q (List.mem_cons_of_mem _ hq))]
      have hp := hy p List.mem_cons_self
      have hn : 0 ≤ (ys.map (fun p => (p.2 - p.1) * (hi p.2 - lo p.1) ^ 2)).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg (sub_nonneg.mpr (hy q (List.mem_cons_of_mem _ hq))) (sq_nonneg _)
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)) hn]
      congr 1
      dsimp [W]
      rw [lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, mul_comm,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hp)]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, (xs.map (fun p => W p t)).sum :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hpoint)
    _ ≤ ∫⁻ t, (xs.map (fun p => W p t)).sum :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := hsum xs hend

private noncomputable def paddedWord {K M : ℕ} (xs : List (ℝ × ℝ))
    (digit : ℝ × ℝ → ℕ) (hbound : ∀ p ∈ xs, digit p ≤ M)
    (horder : xs.Pairwise (fun p q => digit p ≤ digit q)) :
    {g : Fin K → Fin (M + 1) // Monotone g} := by
  let g (i : Fin K) : Fin (M + 1) :=
    if h : i.val < xs.length then
      ⟨digit xs[i.val], Nat.lt_succ_of_le (hbound _ (List.getElem_mem h))⟩
    else Fin.last M
  refine ⟨g, ?_⟩
  intro i j hij
  rcases lt_or_eq_of_le hij with hij' | rfl
  · dsimp [g]
    split_ifs with hi hj hj
    · exact List.pairwise_iff_getElem.mp horder _ _ hi hj hij'
    · exact Fin.le_last _
    · exfalso
      exact hi (lt_of_le_of_lt hij hj)
    · exact le_rfl
  · exact le_rfl

private theorem paddedWord_digit {K M : ℕ} (xs : List (ℝ × ℝ)) (digit : ℝ × ℝ → ℕ)
    (hbound : ∀ p ∈ xs, digit p ≤ M)
    (horder : xs.Pairwise (fun p q => digit p ≤ digit q))
    (i : Fin K) (hi : i.val < xs.length) :
    ((paddedWord xs digit hbound horder).val i).val = digit xs[i.val] := by
  simp [paddedWord, hi]

/-- A bounded dyadic depth and a uniform leaf-count bound give an actual
finite family of measurable brackets, with the predecessor's code count. -/
theorem dyadic_grid_brackets (M k K : ℕ) (hM : 0 < M)
    (hcap : 1 ≤ (2 : ℝ) ^ k * (1 / (M : ℝ)) ^ 2)
    (hK : ∀ f : ℝ → ℝ, Monotone f → (∀ t, f t ∈ Icc (0 : ℝ) 1) →
      (dyadicLeaves f (1 / (M : ℝ)) k 0 1).length ≤ K) :
    ∃ m ≤ 2 ^ (2 * K + 1 + 2 * (K + (M + 1))), ∃ l u : Fin m → ℝ → ℝ,
      (∀ i, Monotone (l i) ∧ Measurable (u i) ∧ l i ≤ u i ∧ (∀ t, 0 ≤ l i t ∧ u i t ≤ 1) ∧
        (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u i t - l i t) ^ 2)) ≤
          ENNReal.ofReal ((3 / (M : ℝ)) ^ 2)) ∧
      ∀ f : ℝ → ℝ, Monotone f → (∀ t, f t ∈ Icc (0 : ℝ) 1) →
        ∃ i, l i ≤ f ∧ f ≤ u i := by
  classical
  let D := {f : ℝ → ℝ // Monotone f ∧ ∀ t, f t ∈ Icc (0 : ℝ) 1}
  let e := (1 : ℝ) / M
  let xs (f : D) := dyadicLeaves f.val e k 0 1
  let shape (f : D) := splitShape f.val e k 0 1
  have hshape (f : D) : shapeIntervals (shape f) 0 1 = xs f :=
    shapeIntervals_splitShape f.val e k 0 1
  let low (f : D) (p : ℝ × ℝ) := ⌊(M : ℝ) * f.val p.1⌋₊
  let high (f : D) (p : ℝ × ℝ) := ⌈(M : ℝ) * f.val p.2⌉₊
  have hMf : (0 : ℝ) < M := by exact_mod_cast hM
  have hscaled₀ (f : D) (t : ℝ) : 0 ≤ (M : ℝ) * f.val t :=
    mul_nonneg hMf.le (f.property.2 t).1
  have hscaled₁ (f : D) (t : ℝ) : (M : ℝ) * f.val t ≤ M := by
    simpa using mul_le_mul_of_nonneg_left (f.property.2 t).2 hMf.le
  have hlow (f : D) : ∀ p ∈ xs f, low f p ≤ M := fun p _ =>
    (Nat.floor_mono (hscaled₁ f p.1)).trans_eq (Nat.floor_natCast M)
  have hhigh (f : D) : ∀ p ∈ xs f, high f p ≤ M := fun p _ =>
    (Nat.ceil_mono (hscaled₁ f p.2)).trans_eq (Nat.ceil_natCast M)
  have hends (f : D) (p : ℝ × ℝ) (hp : p ∈ xs f) : p.1 ≤ p.2 :=
    ((dyadic_partition f.val e k 0 1 zero_le_one).2.2.1 p hp).2.1
  have hpair (f : D) : (xs f).Pairwise (fun p q => p.2 ≤ q.1) :=
    ordered_leaves f.val e k 0 1 zero_le_one
  have hloPair (f : D) : (xs f).Pairwise (fun p q => low f p ≤ low f q) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp (hpair f) i j hi hj hij
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (f.property.1 ((hends f _ (List.getElem_mem hi)).trans h)) hMf.le)
  have hhiPair (f : D) : (xs f).Pairwise (fun p q => high f p ≤ high f q) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h := List.pairwise_iff_getElem.mp (hpair f) i j hi hj hij
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
      (f.property.1 (h.trans (hends f _ (List.getElem_mem hj)))) hMf.le)
  let lo (f : D) (t : ℝ) := (⌊(M : ℝ) * f.val t⌋₊ : ℝ) / M
  let hi (f : D) (t : ℝ) := (⌈(M : ℝ) * f.val t⌉₊ : ℝ) / M
  have hcastLo (f : D) (t : ℝ) :
      ((⌊(M : ℝ) * f.val t⌋₊ : ℕ) : ℝ) = ((⌊(M : ℝ) * f.val t⌋ : ℤ) : ℝ) := by
    rw [← Int.floor_toNat, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hscaled₀ f t))]
  have hcastHi (f : D) (t : ℝ) :
      ((⌈(M : ℝ) * f.val t⌉₊ : ℕ) : ℝ) = ((⌈(M : ℝ) * f.val t⌉ : ℤ) : ℝ) := by
    rw [← Int.ceil_toNat, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg (hscaled₀ f t))]
  let L (f : D) := lowerEdge (xs f) (lo f)
  let U (f : D) := upperEdge (xs f) (hi f)
  have hLf (f : D) : L f ≤ f.val := fun t =>
    (lowerEdge_spec (xs f) (lo f) t).2.2 _ (f.property.2 t).1 (fun p _ ht => by
      have hh := (round_grid hM (f.property.2 p.1)).2.1
      exact (show lo f p.1 ≤ f.val p.1 by simpa [lo, hcastLo] using hh).trans (f.property.1 ht))
  have hfU (f : D) : f.val ≤ U f := fun t =>
    (upperEdge_spec (xs f) (hi f) t).2.2 _ (f.property.2 t).2 (fun p _ ht => by
      have hh := (round_grid hM (f.property.2 p.2)).2.2.1
      exact (f.property.1 ht).trans (show f.val p.2 ≤ hi f p.2 by simpa [hi, hcastHi] using hh))
  have hw (f : D) :
      (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((U f t - L f t) ^ 2)) ≤
        ENNReal.ofReal ((3 / (M : ℝ)) ^ 2) := by
    have hc := (dyadic_partition f.val e k 0 1 zero_le_one).2.2.2
    apply (bracket_edge_width (xs f) (lo f) (hi f) ((hLf f).trans (hfU f)) hc (hends f)).trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [xs, e, lo, hi]
    simp_rw [hcastLo, hcastHi]
    exact (dyadic_rounded_width f.val f.property.1 (f.property.2 0).1
      (f.property.2 1).2 M k hM hcap).2
  obtain ⟨m, hm, ⟨embed⟩⟩ := bracket_code_count K (M + 1)
  have hshapeK (f : D) : (shape f).numNodes ≤ K := by
    have h := (numNodes_lt_intervals (shape f) 0 1).le
    rw [hshape] at h
    exact h.trans (hK f.val f.property.1 f.property.2)
  let code (f : D) : Fin m := embed
    (⟨shape f, hshapeK f⟩,
      paddedWord (xs f) (low f) (hlow f) (hloPair f),
      paddedWord (xs f) (high f) (hhigh f) (hhiPair f))
  have heq (f g : D) (h : code f = code g) : L f = L g ∧ U f = U g := by
    have h := embed.injective h
    have ht : shape f = shape g := congrArg (fun q => q.1.val) h
    have hxs : xs f = xs g := (hshape f).symm.trans ((congrArg (fun t => shapeIntervals t 0 1) ht).trans (hshape g))
    have h1 := congrArg (fun q => q.2.1.val) h
    have h2 := congrArg (fun q => q.2.2.val) h
    have hdigits (p : ℝ × ℝ) (hp : p ∈ xs f) : low f p = low g p ∧ high f p = high g p := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      have hjg : j < (xs g).length := hxs ▸ hj
      have hfK := hK f.val f.property.1 f.property.2
      let a : Fin K := ⟨j, hj.trans_le hfK⟩
      have hget : (xs f)[j] = (xs g)[j] := by simp [hxs]
      have hl' := congrArg Fin.val (congrFun h1 a)
      have hh' := congrArg Fin.val (congrFun h2 a)
      rw [paddedWord_digit _ _ _ _ _ hj, paddedWord_digit _ _ _ _ _ hjg] at hl' hh'
      simpa only [a, hget] using And.intro hl' hh'
    refine ⟨?_, ?_⟩
    · funext t
      change (List.map _ (xs f)).foldr max 0 = (List.map _ (xs g)).foldr max 0
      rw [← hxs]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hd := (hdigits p hp).1
      change ⌊(M : ℝ) * f.val p.1⌋₊ = ⌊(M : ℝ) * g.val p.1⌋₊ at hd
      simp [lo, hd]
    · funext t
      change (List.map _ (xs f)).foldr min 1 = (List.map _ (xs g)).foldr min 1
      rw [← hxs]
      congr 1
      apply List.map_congr_left
      intro p hp
      have hd := (hdigits p hp).2
      change ⌈(M : ℝ) * f.val p.2⌉₊ = ⌈(M : ℝ) * g.val p.2⌉₊ at hd
      simp [hi, hd]
  let rep (i : Fin m) : D :=
    if h : ∃ f : D, code f = i then h.choose else ⟨0, monotone_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨m, hm, L ∘ rep, U ∘ rep, ?_, ?_⟩
  · intro i
    let f := rep i
    exact ⟨lowerEdge_monotone _ _, (upperEdge_monotone _ _).measurable,
      (hLf f).trans (hfU f), fun t => ⟨(lowerEdge_spec _ _ t).1, (upperEdge_spec _ _ t).1⟩, hw f⟩
  · intro f hf hr
    let F : D := ⟨f, hf, hr⟩
    let i := code F
    have hhas : ∃ f : D, code f = i := ⟨F, rfl⟩
    have hrep : code (rep i) = i := by simpa [rep, dif_pos hhas] using hhas.choose_spec
    have h := heq (rep i) F hrep
    refine ⟨i, ?_, ?_⟩
    · change L (rep i) ≤ F.val
      exact h.1.symm ▸ hLf F
    · change F.val ≤ U (rep i)
      exact h.2.symm ▸ hfU F

/-- The monotone class has a finite Lebesgue-L² cover at every root width
e in (0,1], with log count bounded by 90/e. -/
theorem monotone_brackets {e : ℝ} (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ m : ℕ, (m : ℝ) ≤ Real.exp (90 / e) ∧ ∃ l u : Fin m → ℝ → ℝ,
      (∀ i, Monotone (l i) ∧ Measurable (u i) ∧ l i ≤ u i ∧
        (∀ t, 0 ≤ l i t ∧ u i t ≤ 1) ∧
        (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((u i t - l i t) ^ 2)) ≤ ENNReal.ofReal (e ^ 2)) ∧
      ∀ f : ℝ → ℝ, Monotone f → (∀ t, f t ∈ Icc (0 : ℝ) 1) →
        ∃ i, l i ≤ f ∧ f ≤ u i := by
  classical
  have hex : ∃ c : ℕ, 3 / e ≤ (2 : ℝ) ^ c := by
    obtain ⟨c, hc⟩ := add_one_pow_unbounded_of_pos (3 / e) (zero_lt_one : (0 : ℝ) < 1)
    norm_num at hc
    exact ⟨c, hc.le⟩
  let c := Nat.find hex
  let M : ℕ := 2 ^ c
  have hM : 0 < M := by dsimp [M]; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hM_eq : (M : ℝ) = (2 : ℝ) ^ c := by simp [M]
  have hMe : 3 / e ≤ (M : ℝ) := by rw [hM_eq]; exact Nat.find_spec hex
  have hupper : (M : ℝ) ≤ 6 / e := by
    rw [hM_eq]
    rcases Nat.eq_zero_or_pos c with hzero | hpos
    · rw [hzero, pow_zero]
      exact (le_div_iff₀ he).2 (by linarith)
    · have hmin : ¬ 3 / e ≤ (2 : ℝ) ^ (c - 1) :=
        Nat.find_min hex (by omega : c - 1 < c)
      have hc : c = (c - 1) + 1 := by omega
      conv_lhs => rw [hc, pow_succ]
      linarith [lt_of_not_ge hmin, show 6 / e = 2 * (3 / e) by ring]
  have hcap : 1 ≤ (2 : ℝ) ^ (2 * c) * (1 / (M : ℝ)) ^ 2 := by
    rw [mul_comm 2 c, pow_mul, ← hM_eq, ← mul_pow]
    simp [hMr.ne']
  have hK (f : ℝ → ℝ) (hf : Monotone f) (hr : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
      (dyadicLeaves f (1 / (M : ℝ)) (2 * c) 0 1).length ≤ 3 * M := by
    have hreal := dyadic_leaf_count f hf (one_div_pos.mpr hMr) (2*c) c 0 1 zero_le_one
    rw [← hM_eq] at hreal
    have hid : (M : ℝ) * (1 / (M : ℝ)) ^ 2 = 1 / M := by field_simp; ring
    rw [hid, div_div_eq_mul_div, div_one] at hreal
    have hmul := mul_le_mul_of_nonneg_right
      (show 2 * ((1 - 0) * (f 1 - f 0)) ≤ 2 by linarith [(hr 1).2, (hr 0).1]) hMr.le
    exact_mod_cast (show ((dyadicLeaves f (1 / (M : ℝ)) (2 * c) 0 1).length : ℝ) ≤
      3 * (M : ℝ) by linarith only [hreal, hmul])
  obtain ⟨m, hm, l, u, hbr, hcov⟩ := dyadic_grid_brackets M (2 * c) (3 * M) hM hcap hK
  have hw : 3 / (M : ℝ) ≤ e := (div_le_iff₀ hMr).2
    (by simpa only [mul_comm] using (div_le_iff₀ he).1 hMe)
  let E := 2 * (3 * M) + 1 + 2 * (3 * M + (M + 1))
  have hE : (E : ℝ) ≤ 90 / e := by
    dsimp [E]
    push_cast
    have hh : (3 : ℝ) ≤ 6 / e := (le_div_iff₀ he).2 (by linarith)
    linarith [show 90 / e = 15 * (6 / e) by ring]
  have hcount : (m : ℝ) ≤ Real.exp (90 / e) := calc
    _ ≤ (2 : ℝ) ^ E := by exact_mod_cast hm
    _ ≤ (Real.exp 1) ^ E :=
      pow_le_pow_left₀ (by norm_num) (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) _
    _ = Real.exp (E : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr hE
  refine ⟨m, hcount, l, u, ?_, hcov⟩
  intro i
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hbr i
  exact ⟨h₁, h₂, h₃, h₄, h₅.trans (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (by positivity) hw 2))⟩

#print axioms dyadic_grid_brackets
#print axioms monotone_brackets

end GW.LEANJ4A
