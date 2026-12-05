import GW.LEANBRK.Score
import GW.LEANM1.Bands

/-! Product brackets for disjoint retained partner cells. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANBRK2

open GW.LEANBRK
open GW.LEANPRE (bernsteinSq)
open GW.LEANEMP (centeredCount)

noncomputable section

private theorem masked_sum_eq {X : Type*} {N : ℕ} (S : Fin N → Set X)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (f : Fin N → X → ℝ)
    {x : X} {j : Fin N} (hx : x ∈ S j) :
    (∑ k, (S k).indicator (f k) x) = f j x := by
  classical
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), indicator_of_mem hx]
  intro k _ hk
  exact indicator_of_not_mem (fun hxk => Set.disjoint_left.mp (hS hk) hxk hx) _

private theorem masked_sum_abs_le {X : Type*} {N : ℕ} (S : Fin N → Set X)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) (f : Fin N → X → ℝ)
    (hf : ∀ j x, |f j x| ≤ 1/2) (x : X) :
    |∑ j, (S j).indicator (fun y => c j * f j y) x| ≤ 1/2 := by
  by_cases hx : ∃ j, x ∈ S j
  · obtain ⟨j, hj⟩ := hx
    rw [masked_sum_eq S hS _ hj, abs_mul, abs_of_nonneg (hc j).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc j).2).trans (hf j x)
  · have hzero (j : Fin N) : (S j).indicator (fun y => c j * f j y) x = 0 :=
      indicator_of_not_mem (not_exists.mp hx j) _
    simp [hzero]

private theorem bernsteinSq_masked_sum_le {X : Type*} [MeasurableSpace X]
    {N : ℕ} (P : Measure X) (S : Fin N → Set X)
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1) (f : Fin N → X → ℝ)
    (hf : ∀ j, Measurable (f j)) :
    bernsteinSq P (fun x => ∑ j, (S j).indicator (fun y => c j * f j y) x) ≤
      ∑ j, bernsteinSq P (f j) := by
  classical
  let φ (v : ℝ) := Real.exp v - 1 - v
  have hφ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : φ a ≤ φ b := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [← Real.exp_add, show a+(b-a) = b by ring] at h
    dsimp [φ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (Real.one_le_exp ha))]
  have hpt (x : X) :
      ENNReal.ofReal (φ |∑ j, (S j).indicator (fun y => c j * f j y) x|) ≤
        ∑ j, ENNReal.ofReal (φ |f j x|) := by
    by_cases hx : ∃ j, x ∈ S j
    · obtain ⟨j, hj⟩ := hx
      rw [masked_sum_eq S hS _ hj]
      refine (ENNReal.ofReal_le_ofReal (hφ (abs_nonneg _) ?_)).trans
          (Finset.single_le_sum (f := fun k => ENNReal.ofReal (φ |f k x|))
            (fun _ _ => zero_le _) (Finset.mem_univ j))
      rw [abs_mul, abs_of_nonneg (hc j).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc j).2
    · have hzero (j : Fin N) : (S j).indicator (fun y => c j * f j y) x = 0 :=
        indicator_of_not_mem (not_exists.mp hx j) _
      simp [hzero, φ]
  have hlin := lintegral_finset_sum (μ := P) (Finset.univ : Finset (Fin N))
    (f := fun j x => ENNReal.ofReal (φ |f j x|)) (fun j _ =>
      (((Real.measurable_exp.comp (hf j).abs).sub_const 1).sub (hf j).abs).ennreal_ofReal)
  unfold bernsteinSq
  rw [← Finset.mul_sum, ← hlin]
  exact mul_le_mul_left' (lintegral_mono hpt) _

/-- Mask and scale the component covers, then take their Cartesian product.
A row can incur width from at most one band. -/
theorem joint_inputs {X ι : Type*} [MeasurableSpace X] {N : ℕ}
    (P : Measure X) (S : Fin N → Set X) (hSm : ∀ j, MeasurableSet (S j))
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    (g : Fin N → ι → X → ℝ) (Rj W : Fin N → ℝ) {R : ℝ} (hR : 0 < R)
    (hRj : ∀ j, 0 < Rj j) (hRsum : ∑ j, (Rj j)^2 ≤ R^2)
    (hball : ∀ j k, Measurable (g j k) ∧ Integrable (g j k) P ∧
      bernsteinSq P (g j k) ≤ ENNReal.ofReal ((Rj j)^2))
    (hcov : ∀ j, boundedEntropyMajorant P (g j) (jointEntropy (Rj j) (W j))) :
    let G := fun k x => ∑ j, (S j).indicator (fun y => c j * g j k y) x
    (∀ k, Measurable (G k) ∧ Integrable (G k) P ∧
      bernsteinSq P (G k) ≤ ENNReal.ofReal (R^2)) ∧
    boundedEntropyMajorant P G
      (fun δ => (∑ j, (360*W j+16)) * max 1 (R/δ)) := by
  classical
  intro G
  constructor
  · intro k
    refine ⟨Finset.measurable_sum _ (fun j _ =>
        (measurable_const.mul (hball j k).1).indicator (hSm j)),
      integrable_finset_sum _ (fun j _ => ((hball j k).2.1.const_mul _).indicator (hSm j)), ?_⟩
    refine (bernsteinSq_masked_sum_le P S hS c hc (fun j => g j k)
      (fun j => (hball j k).1)).trans ?_
    refine (Finset.sum_le_sum (fun j _ => (hball j k).2.2)).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg (Rj j))]
    exact ENNReal.ofReal_le_ofReal hRsum
  · intro δ hδ
    let ε j := δ / R * Rj j
    have hε (j : Fin N) : 0 < ε j := mul_pos (div_pos hδ hR) (hRj j)
    choose m hm lo hi hwidth hcover using fun j => hcov j (ε j) (hε j)
    let T := ∀ j, Fin (m j)
    let index := Fintype.equivFin T
    let L (k : T) x := ∑ j, (S j).indicator (fun y => c j * lo j (k j) y) x
    let U (k : T) x := ∑ j, (S j).indicator (fun y => c j * hi j (k j) y) x
    refine ⟨Fintype.card T, ?_, L ∘ index.symm, U ∘ index.symm, ?_, ?_⟩
    · change ((Fintype.card (∀ j, Fin (m j)) : ℕ) : ℝ) ≤
        Real.exp ((∑ j, (360*W j+16)) * max 1 (R/δ))
      simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
      rw [Finset.sum_mul, Real.exp_sum]
      apply Finset.prod_le_prod (fun j _ => Nat.cast_nonneg (m j))
      intro j _
      have he : Rj j / ε j = R / δ := by
        dsimp [ε]
        field_simp [(hRj j).ne', hδ.ne', hR.ne']
        ring
      simpa only [jointEntropy, he] using hm j
    · intro k
      let i := index.symm k
      refine ⟨Finset.measurable_sum _ (fun j _ =>
          (measurable_const.mul (hwidth j (i j)).1).indicator (hSm j)),
        Finset.measurable_sum _ (fun j _ =>
          (measurable_const.mul (hwidth j (i j)).2.1).indicator (hSm j)), ?_, ?_⟩
      · have he : (U ∘ index.symm) k - (L ∘ index.symm) k =
            fun x => ∑ j, (S j).indicator (fun y => c j * (hi j (i j) y - lo j (i j) y)) x := by
          ext x
          simp only [Function.comp_apply, Pi.sub_apply, U, L, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hx : x ∈ S j <;> simp [hx, mul_sub, i]
        rw [he]
        refine (bernsteinSq_masked_sum_le P S hS c hc
          (fun j => hi j (i j) - lo j (i j))
          (fun j => (hwidth j (i j)).2.1.sub (hwidth j (i j)).1)).trans ?_
        refine (Finset.sum_le_sum (fun j _ => (hwidth j (i j)).2.2.1)).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg (ε j))]
        apply ENNReal.ofReal_le_ofReal
        simp only [ε, mul_pow, ← Finset.mul_sum]
        calc
          _ ≤ (δ/R)^2 * R^2 := mul_le_mul_of_nonneg_left hRsum (sq_nonneg _)
          _ = δ^2 := by field_simp
      · intro x
        exact ⟨masked_sum_abs_le S hS c hc (fun j => lo j (i j))
          (fun j y => ((hwidth j (i j)).2.2.2 y).1) x,
          masked_sum_abs_le S hS c hc (fun j => hi j (i j))
          (fun j y => ((hwidth j (i j)).2.2.2 y).2) x⟩
    · intro k
      choose j hjl hjh using fun b => hcover b k
      refine ⟨index j, ?_, ?_⟩
      · intro x
        change L (index.symm (index j)) x ≤ G k x
        rw [Equiv.symm_apply_apply]
        exact Finset.sum_le_sum fun b _ => by
          by_cases hx : x ∈ S b
          · simpa only [indicator_of_mem hx] using mul_le_mul_of_nonneg_left (hjl b x) (hc b).1
          · simp only [indicator_of_not_mem hx, le_refl]
      · intro x
        change G k x ≤ U (index.symm (index j)) x
        rw [Equiv.symm_apply_apply]
        exact Finset.sum_le_sum fun b _ => by
          by_cases hx : x ∈ S b
          · simpa only [indicator_of_mem hx] using mul_le_mul_of_nonneg_left (hjh b x) (hc b).1
          · simp only [indicator_of_not_mem hx, le_refl]

private theorem bernsteinSq_indicator_le {X : Type*} [MeasurableSpace X]
    (P : Measure X) (S : Set X) (f : X → ℝ) :
    bernsteinSq P (S.indicator f) ≤ bernsteinSq P f := by
  unfold bernsteinSq
  apply mul_le_mul_left' (lintegral_mono fun x => ?_) _
  by_cases hx : x ∈ S <;> simp [hx]

private theorem masked_entropy {X ι : Type*} [MeasurableSpace X]
    (P : Measure X) {S : Set X} (hS : MeasurableSet S) {g : ι → X → ℝ} {H : ℝ → ℝ}
    (hcov : boundedEntropyMajorant P g H) :
    GW.LEANPRE.entropyMajorant P (fun k => S.indicator (g k)) H := by
  intro δ hδ
  obtain ⟨m, hm, lo, hi, hw, hcover⟩ := hcov δ hδ
  refine ⟨m, hm, fun j => S.indicator (lo j), fun j => S.indicator (hi j), ?_, ?_⟩
  · intro j
    have he : S.indicator (hi j) - S.indicator (lo j) = S.indicator (hi j - lo j) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    exact ⟨(hw j).1.indicator hS, (hw j).2.1.indicator hS,
      he ▸ (bernsteinSq_indicator_le P S (hi j - lo j)).trans (hw j).2.2.1⟩
  · intro k
    obtain ⟨j, hl, hu⟩ := hcover k
    refine ⟨j, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S <;> simp [hx, hl x]
    · intro x
      by_cases hx : x ∈ S <;> simp [hx, hu x]

/-- The explicit two-sided deviation from the Bernstein bracket chain. -/
def shellBound (n : ℕ) (R E z : ℝ) : ℝ :=
  45 * Real.sqrt (n * R^2 * (z + 9*E + 1)) + 4*(z+E)

/-- The confidence exponent allocated to a retained band. -/
def bandConfidence (z : ℝ) (j : ℕ) : ℝ := z + j * Real.log 2

private theorem band_tail {N : ℕ} (z : ℝ) :
    (∑ j : Fin N, ENNReal.ofReal (6 * Real.exp (-bandConfidence z j))) ≤
      ENNReal.ofReal (12 * Real.exp (-z)) := by
  have he (j : Fin N) :
      Real.exp (-bandConfidence z j) = Real.exp (-z) * (1/2 : ℝ)^(j : ℕ) := by
    rw [bandConfidence, neg_add, Real.exp_add, ← mul_neg, Real.exp_nat_mul, Real.exp_neg (Real.log 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [he, ← mul_assoc]
  have h := GW.LEANM1.band_geometric_sum (N := N) (A := 6 * Real.exp (-z))
    (q := 1/2) (by positivity) (by norm_num) (by norm_num) (fun _ => le_rfl)
  convert h using 1
  ring

/-- The product cover and the bandwise geometric confidence allocation give
two bounds on the same measurable event, uniformly in the shared index. -/
theorem centered_joint {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (Q : Measure Ω) (P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {n N : ℕ} {sample : Fin n → Ω → X} (hn : 0 < n)
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    (S : Fin N → Set X) (hSm : ∀ j, MeasurableSet (S j))
    (hS : Pairwise (fun i j => Disjoint (S i) (S j))) (c : Fin N → ℝ)
    (hc : ∀ j, 0 ≤ c j ∧ c j ≤ 1)
    (g : Fin N → ι → X → ℝ) (Rj W : Fin N → ℝ) {R z : ℝ}
    (hR : 0 < R) (hz : 0 < z) (hRj : ∀ j, 0 < Rj j) (hW : ∀ j, 1/2 ≤ W j)
    (hRsum : ∑ j, (Rj j)^2 ≤ R^2)
    (hball : ∀ j k, Measurable (g j k) ∧ Integrable (g j k) P ∧
      bernsteinSq P (g j k) ≤ ENNReal.ofReal ((Rj j)^2))
    (hcov : ∀ j, boundedEntropyMajorant P (g j) (jointEntropy (Rj j) (W j))) :
    let E j := 360*W j+16
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (18*Real.exp (-z)) ∧
      ∀ ω ∉ bad, ∀ k,
        |centeredCount P (fun i => sample i ω)
          (fun x => ∑ j, (S j).indicator (fun y => c j * g j k y) x)| ≤
        min (shellBound n R (∑ j, E j) z)
          (∑ j, c j * shellBound n (Rj j) (E j) (bandConfidence z j)) := by
  classical
  intro E
  let G j k := (S j).indicator (g j k)
  let gScaled j k x := (S j).indicator (fun y => c j * g j k y) x
  let H δ := (∑ j, E j) * max 1 (R/δ)
  have hE j : 0 ≤ E j := by dsimp [E]; linarith [hW j]
  obtain ⟨hb, hcover⟩ := joint_inputs P S hSm hS c hc g Rj W hR hRj hRsum hball hcov
  have hH (k : ℕ) : 0 ≤ H (R*(1/2)^k) ∧
      H (R*(1/2)^k) ≤ (∑ j, E j)*3^k := by
    change 0 ≤ (∑ j, E j)*max 1 (R/(R*(1/2)^k)) ∧
      (∑ j, E j)*max 1 (R/(R*(1/2)^k)) ≤ (∑ j, E j)*3^k
    simp only [Finset.sum_mul]
    exact ⟨Finset.sum_nonneg (fun j _ => (jointEntropy_dyadic hR (hW j) k).1),
      Finset.sum_le_sum (fun j _ => (jointEntropy_dyadic hR (hW j) k).2)⟩
  obtain ⟨bad₁, hm₁, hq₁, hg₁⟩ := GW.LEANL1.centered_brackets Q P hs hind hlaw hn
    (fun k x => ∑ j, gScaled j k x) H hR (Finset.sum_nonneg fun j _ => hE j) hz hH hb hcover.toEntropy
  have hband (j : Fin N) : ∃ bad : Set Ω, MeasurableSet bad ∧
      Q bad ≤ ENNReal.ofReal (6 * Real.exp (-bandConfidence z j)) ∧
      ∀ ω ∉ bad, ∀ k, |centeredCount P (fun i => sample i ω) (gScaled j k)| ≤
        c j * shellBound n (Rj j) (E j) (bandConfidence z j) := by
    have hzj : 0 < bandConfidence z j :=
      add_pos_of_pos_of_nonneg hz (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
    obtain ⟨bad, hm, hq, hg⟩ := GW.LEANL1.centered_brackets Q P hs hind hlaw hn
      (G j) (jointEntropy (Rj j) (W j)) (hRj j) (hE j) hzj
      (jointEntropy_dyadic (hRj j) (hW j))
      (fun k => ⟨(hball j k).1.indicator (hSm j), (hball j k).2.1.indicator (hSm j),
        (bernsteinSq_indicator_le P (S j) (g j k)).trans (hball j k).2.2⟩)
      (masked_entropy P (hSm j) (hcov j))
    refine ⟨bad, hm, hq, fun ω hω k => ?_⟩
    have he : gScaled j k = fun x => c j * G j k x := by
      ext x
      by_cases hx : x ∈ S j <;> simp [gScaled, G, hx]
    rw [he, show centeredCount P (fun i => sample i ω) (fun x => c j * G j k x) =
        c j * centeredCount P (fun i => sample i ω) (G j k) by
          simp only [centeredCount, integral_const_mul, ← Finset.mul_sum]; ring,
      abs_mul, abs_of_nonneg (hc j).1]
    exact mul_le_mul_of_nonneg_left (hg ω hω k) (hc j).1
  obtain ⟨bad₂, hm₂, hq₂, hg₂⟩ := GW.LEANM1.centered_bands Q P sample gScaled _ _
    (fun j k => ((hball j k).2.1.const_mul _).indicator (hSm j)) hband
  refine ⟨bad₁ ∪ bad₂, hm₁.union hm₂, ?_, fun ω hω k => le_min
    (hg₁ ω (fun h => hω (Or.inl h)) k) (hg₂ ω (fun h => hω (Or.inr h)) k)⟩
  refine (measure_union_le _ _).trans (add_le_add hq₁ (hq₂.trans (band_tail z)) |>.trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show 6 * Real.exp (-z) + 12 * Real.exp (-z) = 18 * Real.exp (-z) by ring]

#print axioms joint_inputs
#print axioms centered_joint

end
end GW.LEANBRK2
