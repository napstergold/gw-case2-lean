import GW.LEANEMP2.BernsteinShell
import GW.LEANJ4A.Monotone

/-! A common two-sided empirical-process exception for bracketed exterior profiles. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANL1

open GW.LEANEMP (centeredCount)
open GW.LEANPRE (bernsteinSq entropyMajorant)

private theorem bernsteinSq_neg {X : Type*} [MeasurableSpace X]
    (P : Measure X) (f : X → ℝ) : bernsteinSq P (-f) = bernsteinSq P f := by
  simp [bernsteinSq, abs_neg]

/-- Negating a class swaps the bracket endpoints and preserves all widths. -/
private theorem entropyMajorant_neg {X ι : Type*} [MeasurableSpace X]
    {P : Measure X} {g : ι → X → ℝ} {H : ℝ → ℝ}
    (h : entropyMajorant P g H) : entropyMajorant P (fun k => -g k) H := by
  intro u hu
  obtain ⟨m, hm, lo, hi, hb, hc⟩ := h u hu
  refine ⟨m, hm, fun j => -hi j, fun j => -lo j, ?_, ?_⟩
  · intro j
    have he : -lo j - -hi j = hi j - lo j := by ext x; simp; ring
    simpa only [he] using And.intro (hb j).2.1.neg (And.intro (hb j).1.neg (hb j).2.2)
  · intro k
    obtain ⟨j, hl, hh⟩ := hc k
    exact ⟨j, fun x => neg_le_neg (hh x), fun x => neg_le_neg (hl x)⟩

/-- One measurable event controls both signs for every profile, with no
measurability requirement on the indexing type or on the choice of a profile. -/
theorem centered_brackets {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {n : ℕ} {sample : Fin n → Ω → X}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : ι → X → ℝ) (H : ℝ → ℝ) {R E z : ℝ}
    (hR : 0 < R) (hE : 0 ≤ E) (hz : 0 < z)
    (hH : ∀ j : ℕ, 0 ≤ H (R*(1/2)^j) ∧ H (R*(1/2)^j) ≤ E*3^j)
    (hball : ∀ k, Measurable (g k) ∧ Integrable (g k) P ∧
      bernsteinSq P (g k) ≤ ENNReal.ofReal (R^2))
    (hent : entropyMajorant P g H) :
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (6 * Real.exp (-z)) ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (g k)| ≤
        45 * Real.sqrt (n * R^2 * (z + 9*E + 1)) + 4*(z+E) := by
  let t := 45 * Real.sqrt (n * R^2 * (z + 9*E + 1)) + 4*(z+E)
  let upper : Set Ω := {ω | ∃ k, t < centeredCount P (fun i => sample i ω) (g k)}
  let lower : Set Ω := {ω | ∃ k, t < centeredCount P (fun i => sample i ω) (-g k)}
  have hu : Q upper ≤ ENNReal.ofReal (3 * Real.exp (-z)) :=
    GW.LEANEMP2.bernstein_entropy_shell_dyadic hs hind hlaw hn g H R E z
      hR hE hz hH hball hent
  have hl : Q lower ≤ ENNReal.ofReal (3 * Real.exp (-z)) :=
    GW.LEANEMP2.bernstein_entropy_shell_dyadic hs hind hlaw hn (fun k => -g k) H R E z
      hR hE hz hH (fun k => ⟨(hball k).1.neg, (hball k).2.1.neg,
        (bernsteinSq_neg P (g k)).symm ▸ (hball k).2.2⟩) (entropyMajorant_neg hent)
  refine ⟨toMeasurable Q (upper ∪ lower), measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    calc
      Q (upper ∪ lower) ≤ Q upper + Q lower := measure_union_le _ _
      _ ≤ ENNReal.ofReal (3 * Real.exp (-z)) + ENNReal.ofReal (3 * Real.exp (-z)) :=
        add_le_add hu hl
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · intro ω hω k
    have huv : ω ∉ upper ∪ lower :=
      fun h => hω (subset_toMeasurable Q _ h)
    have hneg : centeredCount P (fun i => sample i ω) (-g k) =
        -centeredCount P (fun i => sample i ω) (g k) := by
      simp [centeredCount, Finset.sum_neg_distrib, integral_neg]
      ring
    apply abs_le.mpr
    constructor
    · have hv := le_of_not_gt (fun h => huv (Or.inr ⟨k, h⟩))
      rw [hneg] at hv
      exact neg_le.mp hv
    · exact le_of_not_gt (fun h => huv (Or.inl ⟨k, h⟩))

/-- For bounded score increments a squared-width integral controls the
scale-one Bernstein width used by the stopping argument. -/
private theorem bernsteinSq_le_lintegral_sq {X : Type*} [MeasurableSpace X]
    (P : Measure X) (f : X → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    bernsteinSq P f ≤ 2 * (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂P) := by
  unfold bernsteinSq
  refine mul_le_mul_left' (lintegral_mono fun x => ?_) _
  apply ENNReal.ofReal_le_ofReal
  have h := Real.abs_exp_sub_one_sub_id_le (x := |f x|) (by simpa using hf x)
  exact ((le_abs_self _).trans h).trans_eq (sq_abs _)

/-- Transfer the checked monotone cover through a measurable, increasing
score decoder. Its Lipschitz coefficient may vary with the observation.
The squared-weight integral assumption concerns the retained partner law. -/
theorem decoded_monotone_entropy {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    (v : X → ℝ) (hv : Measurable v) (w : X → ℝ) (D : X → ℝ → ℝ)
    (hD : Measurable (fun p : X × ℝ => D p.1 p.2))
    (hLip : ∀ x a b, a ≤ b → 0 ≤ D x b - D x a ∧
      D x b - D x a ≤ w x * (b - a))
    (hBound : ∀ x a, |D x a| ≤ 1/2)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i))
    (hf01 : ∀ i t, f i t ∈ Set.Icc (0 : ℝ) 1)
    {K : ℝ} (hK : 0 < K)
    (hweight : ∀ l u : ℝ → ℝ, Measurable l → Measurable u →
      2 * (∫⁻ x, ENNReal.ofReal ((w x * (u (v x) - l (v x)))^2) ∂P) ≤
        ENNReal.ofReal (K^2) *
          ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((u t - l t)^2)) :
    entropyMajorant P (fun i x => D x (f i (v x))) (fun δ => 90 * max 1 (K / δ)) := by
  intro δ hδ
  let e := min 1 (δ / K)
  have he : 0 < e := lt_min (by norm_num) (div_pos hδ hK)
  have he₁ : e ≤ 1 := min_le_left _ _
  obtain ⟨m, hm, l, u, hbr, hcov⟩ := GW.LEANJ4A.monotone_brackets he he₁
  have he_inv : 1 / e = max 1 (K / δ) := by
    dsimp [e]
    by_cases h : δ / K ≤ 1
    · rw [min_eq_right h, one_div_div, max_eq_right]
      exact (le_div_iff₀ hδ).2 (by simpa using (div_le_iff₀ hK).1 h)
    · have hh := (le_div_iff₀ hK).1 (le_of_lt (lt_of_not_ge h))
      rw [min_eq_left (le_of_lt (lt_of_not_ge h)), div_one, max_eq_left]
      exact (div_le_iff₀ hδ).2 (by simpa using hh)
  have hcard : (m : ℝ) ≤ Real.exp (90 * max 1 (K / δ)) := by
    rw [← he_inv, mul_one_div]
    exact hm
  refine ⟨m, hcard, fun j x => D x (l j (v x)), fun j x => D x (u j (v x)), ?_, ?_⟩
  · intro j
    obtain ⟨hl, hu, hlu, _, hwidth⟩ := hbr j
    have hlm := hl.measurable
    refine ⟨hD.comp (measurable_id.prodMk (hlm.comp hv)),
      hD.comp (measurable_id.prodMk (hu.comp hv)), ?_⟩
    have hnonneg x := (hLip x (l j (v x)) (u j (v x)) (hlu (v x))).1
    have hsmall x : |D x (u j (v x)) - D x (l j (v x))| ≤ 1 := by
      rw [abs_of_nonneg (hnonneg x)]
      linarith [(abs_le.mp (hBound x (u j (v x)))).2,
        (abs_le.mp (hBound x (l j (v x)))).1]
    refine (bernsteinSq_le_lintegral_sq P _ hsmall).trans ?_
    calc
      _ ≤ 2 * ∫⁻ x, ENNReal.ofReal ((w x * (u j (v x) - l j (v x)))^2) ∂P := by
        refine mul_le_mul_left' (lintegral_mono fun x => ?_) _
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (hnonneg x) (hLip x _ _ (hlu (v x))).2 2
      _ ≤ ENNReal.ofReal (K^2) *
          ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((u j t - l j t)^2) :=
        hweight (l j) (u j) hlm hu
      _ ≤ ENNReal.ofReal (δ ^ 2) := by
        refine (mul_le_mul_left' hwidth _).trans ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg K), ← mul_pow]
        apply ENNReal.ofReal_le_ofReal
        have heδ := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) (δ/K)) hK.le
        rw [mul_comm K (δ / K), div_mul_cancel₀ _ hK.ne'] at heδ
        exact pow_le_pow_left₀ (by positivity) heδ 2
  · intro i
    obtain ⟨j, hl, hu⟩ := hcov (f i) (hf i) (hf01 i)
    exact ⟨j, fun x => sub_nonneg.mp (hLip x _ _ (hl (v x))).1,
      fun x => sub_nonneg.mp (hLip x _ _ (hu (v x))).1⟩

/-- The transferred entropy grows by at most a factor of two per halving. -/
theorem decoded_entropy_dyadic {K R : ℝ} (j : ℕ) :
    0 ≤ 90 * max 1 (K / (R * (1/2)^j)) ∧
      90 * max 1 (K / (R * (1/2)^j)) ≤ (90 * max 1 (K / R)) * 3^j := by
  have hpow : (1 : ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  have hdiv : K / (R * (1/2)^j) = (K / R) * 2^j := by
    rw [div_mul_eq_div_div, div_eq_mul_inv (K / R), ← inv_pow, inv_div, div_one]
  constructor
  · exact mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply max_le
    · exact (le_max_left 1 (K / R)).trans
        (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hpow)
    · rw [hdiv]
      exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (zero_le_one.trans (le_max_left _ _))

/-- A normalized score supported in a marked parent has squared
Bernstein radius at most half the mass of that parent. -/
theorem bernsteinSq_le_half_mass {X : Type*} [MeasurableSpace X]
    (P : Measure X) {S : Set X} (hS : MeasurableSet S) (f : X → ℝ)
    (hf : ∀ x, |f x| ≤ 1/2) (hzero : ∀ x ∉ S, f x = 0) :
    bernsteinSq P f ≤ ENNReal.ofReal (1/2) * P S := by
  refine (bernsteinSq_le_lintegral_sq P f (fun x => (hf x).trans (by norm_num))).trans ?_
  have hpoint x : ENNReal.ofReal ((f x)^2) ≤
      S.indicator (fun _ => ENNReal.ofReal (1/4)) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hs := pow_le_pow_left₀ (abs_nonneg (f x)) (hf x) 2
      rw [sq_abs] at hs
      exact ENNReal.ofReal_le_ofReal (by norm_num at hs ⊢; exact hs)
    · simp [Set.indicator_of_not_mem hx, hzero x hx]
  refine (mul_le_mul_left' (lintegral_mono hpoint) _).trans ?_
  rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, ← mul_assoc]
  rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Clipping the affine band score preserves its ordering and Lipschitz
bound. It is exact wherever the fitting-ball envelope holds. -/
theorem clipped_affine_score (w c a b : ℝ) (hw : 0 ≤ w) (hab : a ≤ b) :
    let D := fun t : ℝ => min (1/2) (max (-(1/2)) (w * t + c))
    (∀ t, |D t| ≤ 1/2) ∧
      (∀ t, |w * t + c| ≤ 1/2 → D t = w * t + c) ∧
      0 ≤ D b - D a ∧ D b - D a ≤ w * (b-a) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · intro t ht
    rw [max_eq_right (abs_le.mp ht).1, min_eq_right (abs_le.mp ht).2]
  · exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
      (add_le_add_right (mul_le_mul_of_nonneg_left hab hw) _)))
  · let e := w * (b-a)
    have he : 0 ≤ e := mul_nonneg hw (sub_nonneg.mpr hab)
    have hb : w * b + c = w * a + c + e := by dsimp [e]; ring
    apply sub_le_iff_le_add.mpr
    change _ ≤ e + _
    rw [add_comm e]
    rw [← min_add_add_right, ← max_add_add_right, hb]
    exact min_le_min (le_add_of_nonneg_right he)
      (max_le_max (le_add_of_nonneg_right he) le_rfl)

/-- Bracket a signed score on an uncertain slab. Where the inward and
outward masks disagree, the bracket includes zero and has width at most one. -/
theorem slab_mask_bracket {l g u : ℝ} (hl : -(1/2) ≤ l) (hlu : l ≤ g) (hgu : g ≤ u)
    (hu : u ≤ 1/2) (inner actual outer : Prop)
    [Decidable inner] [Decidable actual] [Decidable outer]
    (hia : inner → actual) (hao : actual → outer) :
    let lo := if inner then l else if outer then min 0 l else 0
    let hi := if inner then u else if outer then max 0 u else 0
    let score := if actual then g else 0
    lo ≤ score ∧ score ≤ hi ∧ hi - lo ≤ (if inner then u - l else if outer then 1 else 0) := by
  by_cases hi : inner
  · simp [hi, hia hi, hlu, hgu]
  by_cases ha : actual
  · simp only [hi, ha, hao ha, if_false, if_true]
    refine ⟨(min_le_right _ _).trans hlu, hgu.trans (le_max_right _ _), ?_⟩
    have hupper : max 0 u ≤ 1/2 := max_le (by norm_num) hu
    have hlower : -(1/2 : ℝ) ≤ min 0 l := le_min (by norm_num) hl
    linarith
  by_cases ho : outer
  · simp only [hi, ha, ho, if_false, if_true]
    refine ⟨min_le_left _ _, le_max_left _ _, ?_⟩
    have hupper : max 0 u ≤ 1/2 := max_le (by norm_num) hu
    have hlower : -(1/2 : ℝ) ≤ min 0 l := le_min (by norm_num) hl
    linarith
  · simp [hi, ha, ho]

#print axioms centered_brackets
#print axioms decoded_monotone_entropy
#print axioms decoded_entropy_dyadic
#print axioms bernsteinSq_le_half_mass
#print axioms clipped_affine_score
#print axioms slab_mask_bracket

end GW.LEANL1
