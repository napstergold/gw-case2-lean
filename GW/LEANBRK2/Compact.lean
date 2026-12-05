import GW.LEANBRK2.Joint

/-! The simultaneous bracket estimate on the compact marked observation law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace GW.LEANBRK2

open GW.LEANBRK GW.LEANG1 GW.LEANMIX
open GW.LEANEMP (centeredCount)

noncomputable section

/-- The partner interval, distance bounds and fitting-ball size for one band. -/
structure RetainedBand where
  upper : Bool
  left : ℝ
  width : ℝ
  gap : ℝ
  outer : ℝ
  error : ℝ
  width_pos : 0 < width
  gap_pos : 0 < gap
  outer_pos : 0 < outer
  error_pos : 0 < error

namespace RetainedBand

def interval (B : RetainedBand) : Set ℝ := Icc B.left (B.left+B.width)

def rows (B : RetainedBand) (a ℓ : ℝ) : Set Observation :=
  eligible B.upper (Icc a (a+ℓ)) B.interval

def amplitude (B : RetainedBand) : ℝ := 2*B.error/B.gap^2

def entropy (B : RetainedBand) : ℝ := 360*((B.width+2*B.error)/(2*B.error))+16

def radius (B : RetainedBand) (ℓ Jmax localRadius : ℝ) : ℝ :=
  Real.sqrt ((Jmax*(localRadius+B.outer))*ℓ*B.width)

def score (B : RetainedBand) (a ℓ s t y : ℝ) (F : ℝ → ℝ) : Observation → ℝ :=
  bandScore B.upper (Icc a (a+ℓ)) B.interval s t F B.error B.gap y

end RetainedBand

/-- Assign multiply eligible rows to their earliest band. Endpoint ownership
is pointwise and needs no deletion of a sample-dependent null event. -/
def retainedCell {N : ℕ} (B : Fin N → RetainedBand) (a ℓ : ℝ) (j : Fin N) :
    Set Observation :=
  (B j).rows a ℓ \ ⋃ k : Fin N, if k < j then (B k).rows a ℓ else ∅

private theorem mem_retainedCell {N : ℕ} (B : Fin N → RetainedBand)
    (a ℓ : ℝ) (j : Fin N) (o : Observation) :
    o ∈ retainedCell B a ℓ j ↔ o ∈ (B j).rows a ℓ ∧
      ∀ k < j, o ∉ (B k).rows a ℓ := by
  classical
  simp only [retainedCell, mem_diff, mem_iUnion, not_exists, mem_ite_empty_right,
    not_and]

private theorem measurable_retainedCell {N : ℕ} (B : Fin N → RetainedBand)
    (a ℓ : ℝ) (j : Fin N) : MeasurableSet (retainedCell B a ℓ j) := by
  have hrow (k : Fin N) : MeasurableSet ((B k).rows a ℓ) :=
    measurable_eligible (B k).upper measurableSet_Icc measurableSet_Icc
  apply (hrow j).diff (MeasurableSet.iUnion fun k => ?_)
  by_cases h : k < j <;> simp [h, hrow]

/-- Earlier eligible bands take priority, so the retained cells are disjoint. -/
theorem disjoint_retainedCell {N : ℕ} (B : Fin N → RetainedBand) (a ℓ : ℝ) :
    Pairwise fun i j => Disjoint (retainedCell B a ℓ i) (retainedCell B a ℓ j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro o hi hj
  rw [mem_retainedCell] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

/-- Every eligible row is retained in exactly one band, even at shared
closed-interval endpoints. -/
theorem iUnion_retainedCell {N : ℕ} (B : Fin N → RetainedBand) (a ℓ : ℝ) :
    (⋃ j, retainedCell B a ℓ j) = ⋃ j, (B j).rows a ℓ := by
  classical
  ext o
  simp only [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (mem_retainedCell B a ℓ j o).mp hj |>.1⟩
  · rintro ⟨j, hj⟩
    let K := Finset.univ.filter fun k => o ∈ (B k).rows a ℓ
    have hK : K.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let k := K.min' hK
    refine ⟨k, (mem_retainedCell B a ℓ k o).mpr ⟨
      (Finset.mem_filter.mp (K.min'_mem hK)).2, ?_⟩⟩
    intro i hi hrow
    exact (not_le_of_gt hi) (K.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrow⟩))

/-- Undo the band normalization on an eligible row. -/
theorem retained_score_eq (B : RetainedBand) {a ℓ s t y : ℝ} {F : ℝ → ℝ}
    {o : Observation} (ho : o ∈ B.rows a ℓ)
    (hcut : (visits B.upper o).1 ∈ Ioc s t) :
    B.amplitude * B.score a ℓ s t y F o =
      (F (visits B.upper o).2-(visits B.upper o).2)/|(visits B.upper o).2-y|^2 := by
  rw [RetainedBand.score, bandScore_of_mem _ _ _ _ _ ⟨ho, hcut⟩,
    RetainedBand.amplitude, ← mul_assoc]
  have he : (2*B.error/B.gap^2)*(B.gap^2/(2*B.error)) = 1 := by
    field_simp [B.error_pos.ne', B.gap_pos.ne']
  rw [he, one_mul]

/-- The weighted union of the two orientations of retained marked slabs,
with the exact reciprocal linear-score amplitudes. -/
theorem compact_retained_centered {Ω ι : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (μ : Measure (Schedule 1))
    [IsProbabilityMeasure (observationLaw μ id)]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n N : ℕ} {sample : Fin n → Ω → Observation} (hn : 0 < n) (hN : 0 < N)
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = observationLaw μ id)
    (B : Fin N → RetainedBand) {a ℓ y Jmax localRadius A z : ℝ}
    (hℓ : 0 < ℓ) (hJmax : 0 < Jmax) (hlocal : 0 ≤ localRadius)
    (hJcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ Jmax)
    (hlocalGap : ∀ u ∈ Icc a (a+ℓ), |u-y| ≤ localRadius)
    (hpartner : ∀ j, ∀ v ∈ (B j).interval, (B j).gap ≤ |v-y| ∧ |v-y| ≤ (B j).outer)
    (hA : 0 < A) (hAmp : ∀ j, (B j).amplitude ≤ A) (hz : 0 < z)
    (F : ι → ℝ → ℝ) (hF : ∀ i, Monotone (F i))
    (hfit : ∀ j i, GW.LeanHalv.fitsOn (F i) y (B j).outer (B j).error)
    (s t : ι → ℝ) (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a+ℓ) :
    let P := observationLaw μ id
    let Rj j := (B j).radius ℓ Jmax localRadius
    let R := Real.sqrt (∑ j, (Rj j)^2)
    let E j := (B j).entropy
    ∃ bad : Set Ω, MeasurableSet bad ∧ Q bad ≤ ENNReal.ofReal (18*Real.exp (-z)) ∧
      ∀ ω ∉ bad, ∀ k,
        |centeredCount P (fun i => sample i ω)
          (fun o => ∑ j, (retainedCell B a ℓ j).indicator
            (fun x => (B j).amplitude * (B j).score a ℓ (s k) (t k) y (F k) x) o)| ≤
        A * min (shellBound n R (∑ j, E j) z)
          (∑ j, ((B j).amplitude/A) * shellBound n (Rj j) (E j) (bandConfidence z j)) := by
  classical
  intro P Rj R E
  let W j := ((B j).width+2*(B j).error)/(2*(B j).error)
  let g j k := (B j).score a ℓ (s k) (t k) y (F k)
  have hRj j : 0 < Rj j := Real.sqrt_pos.mpr
    (mul_pos (mul_pos (mul_pos hJmax (add_pos_of_nonneg_of_pos hlocal (B j).outer_pos)) hℓ)
      (B j).width_pos)
  have hW j : 1/2 ≤ W j :=
    (le_div_iff₀ (mul_pos two_pos (B j).error_pos)).mpr
      (by linarith [(B j).width_pos, (B j).error_pos])
  have hRsum : 0 < ∑ j, (Rj j)^2 := Finset.sum_pos
    (fun j _ => pow_pos (hRj j) 2) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hc j : 0 ≤ (B j).amplitude/A ∧ (B j).amplitude/A ≤ 1 :=
    ⟨div_nonneg (mul_nonneg two_pos.le (B j).error_pos.le) (sq_nonneg _) |> fun h =>
      div_nonneg h hA.le,
      (div_le_iff₀ hA).mpr (by simpa only [one_mul] using hAmp j)⟩
  have hinputs j :
      (∀ k, Measurable (g j k) ∧ Integrable (g j k) P ∧
        GW.LEANPRE.bernsteinSq P (g j k) ≤ ENNReal.ofReal ((Rj j)^2)) ∧
      boundedEntropyMajorant P (g j) (jointEntropy (Rj j) (W j)) := by
    have hC := mul_pos hJmax (add_pos_of_nonneg_of_pos hlocal (B j).outer_pos)
    exact compact_band_inputs μ hJ hμ (B j).upper hℓ (B j).width_pos hC
      (B j).error_pos (B j).gap_pos
      (fun p hp hmem => marked_density_cap (B j).upper hJmax.le (hJcap p hp)
        (hlocalGap _ hmem.1) (hpartner j _ hmem.2).2)
      (fun v hv => (hpartner j v hv).1)
      F hF (fun i v hv => hfit j i v (by
        have h := abs_le.mp (hpartner j v hv).2
        exact ⟨by linarith [h.1], by linarith [h.2]⟩)) s t hcuts
  obtain ⟨bad, hm, hq, hg⟩ := centered_joint Q P hn hs hind hlaw
    (retainedCell B a ℓ) (measurable_retainedCell B a ℓ) (disjoint_retainedCell B a ℓ)
    (fun j => (B j).amplitude/A) hc g Rj W (Real.sqrt_pos.mpr hRsum) hz hRj hW
    (Real.sq_sqrt hRsum.le).ge (fun j => (hinputs j).1) (fun j => (hinputs j).2)
  refine ⟨bad, hm, hq, fun ω hω k => ?_⟩
  let f x := ∑ j, (retainedCell B a ℓ j).indicator
    (fun x => (B j).amplitude/A * g j k x) x
  have he : (fun o => ∑ j, (retainedCell B a ℓ j).indicator
      (fun x => (B j).amplitude * g j k x) o) = fun o => A * f o := by
    ext o
    rw [show A * f o = ∑ j, A * (retainedCell B a ℓ j).indicator
        (fun x => (B j).amplitude/A * g j k x) o by simp [f, Finset.mul_sum]]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ho : o ∈ retainedCell B a ℓ j
    · simp only [indicator_of_mem ho]
      field_simp [hA.ne']
    · simp [indicator_of_not_mem ho]
  change |centeredCount P (fun i => sample i ω)
    (fun o => ∑ j, (retainedCell B a ℓ j).indicator (fun x => (B j).amplitude * g j k x) o)| ≤ _
  rw [he, show centeredCount P (fun i => sample i ω) (fun x => A*f x) =
      A * centeredCount P (fun i => sample i ω) f by
        simp only [centeredCount, integral_const_mul, ← Finset.mul_sum]; ring,
    abs_mul, abs_of_pos hA]
  exact mul_le_mul_of_nonneg_left (hg ω hω k) hA.le

#print axioms disjoint_retainedCell
#print axioms iUnion_retainedCell
#print axioms retained_score_eq
#print axioms compact_retained_centered

end
end GW.LEANBRK2
