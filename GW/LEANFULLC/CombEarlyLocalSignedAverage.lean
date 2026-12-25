import GW.LEANFULLC.CombEarlyCellMoments

/-! The four local contributions are combined before taking the
conditional average. Their dependence within one cell is unrestricted. -/

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GW.LEANFULLC


noncomputable section

structure CombEarlyLocalRows (n : ℕ) where
  earlySize : ℕ
  gapSize : ℕ
  lateSize : ℕ
  bufferSize : ℕ
  early : Fin earlySize ↪ Fin n
  gap : Fin gapSize ↪ Fin n
  late : Fin lateSize ↪ Fin n
  buffer : Fin bufferSize ↪ Fin n

def CombEarlyLocalRows.ranks {n : ℕ} (a : CombEarlyLocalRows n) : Finset (Fin n) :=
  univ.map a.early ∪ univ.map a.gap ∪ univ.map a.late ∪ univ.map a.buffer

def CombEarlyLocalRows.counts {n : ℕ} (a : CombEarlyLocalRows n) (D : CombDesign) (N : ℝ) : Prop :=
  Disjoint (univ.map a.early) (univ.map a.late) ∧
  (N/8 ≤ a.earlySize ∧ (a.earlySize:ℝ) ≤ N) ∧
  (N/8 ≤ a.lateSize ∧ (a.lateSize:ℝ) ≤ N) ∧
  (a.gapSize:ℝ) ≤ D.filler*D.theta*N ∧ (a.bufferSize:ℝ) ≤ D.filler*N/4

def combEarlyLocalSignedScore {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3) (u : Fin n → ℝ)
    (a : CombEarlyLocalRows n) (w : Fin n → CombRankRow) : ℝ :=
  let Y := combEarlyToothMinimum u a.early a.late w
  let X := |combEarlyOracleSum u (univ.map a.gap) w|
  let R := combEarlyDiscrepancyMax D label u a.early 1 w +
    combEarlyDiscrepancyMax D label u a.gap 0 w + combEarlyDiscrepancyMax D label u a.late 2 w
  let W := combEarlyStretch D label u a.buffer a.bufferSize 0 w
  (13/100:ℝ)*(Y-X-500*D.peakWidth*R)-W

private theorem measurable_local_score {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) (a : CombEarlyLocalRows n) :
    Measurable (combEarlyLocalSignedScore D label u a) := by
  have hY : Measurable (combEarlyToothMinimum u a.early a.late) :=
    measurable_const.max ((measurable_combEarlyOracleSum u _).min
      (measurable_combEarlyOracleSum u _).neg)
  have hX := (measurable_combEarlyOracleSum u (univ.map a.gap)).abs
  have hR := ((measurable_combEarlyDiscrepancyMax D label u a.early 1).add
    (measurable_combEarlyDiscrepancyMax D label u a.gap 0)).add
      (measurable_combEarlyDiscrepancyMax D label u a.late 2)
  have hW := measurable_combEarlyStretch D label u a.buffer a.bufferSize 0
  exact (((hY.sub hX).sub (hR.const_mul _)).const_mul _).sub hW

private theorem local_score_agree {n : ℕ} (D : CombDesign) (label : Fin n → Fin 3)
    (u : Fin n → ℝ) (a : CombEarlyLocalRows n) (w z : Fin n → CombRankRow)
    (h : ∀ k ∈ a.ranks, w k = z k) :
    combEarlyLocalSignedScore D label u a w = combEarlyLocalSignedScore D label u a z := by
  have hsum (J : Finset (Fin n)) (hJ : J ⊆ a.ranks) :
      combEarlyOracleSum u J w = combEarlyOracleSum u J z :=
    sum_congr rfl fun k hk => by rw [h _ (hJ hk)]
  have hcomp {m : ℕ} (e : Fin m ↪ Fin n) (he : univ.map e ⊆ a.ranks) : w ∘ e = z ∘ e := by
    funext i
    exact h _ (he (mem_map.2 ⟨i,mem_univ _,rfl⟩))
  have hE : univ.map a.early ⊆ a.ranks :=
    subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hG : univ.map a.gap ⊆ a.ranks :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have hL : univ.map a.late ⊆ a.ranks := subset_union_right.trans subset_union_left
  have hB : univ.map a.buffer ⊆ a.ranks := subset_union_right
  simp only [combEarlyLocalSignedScore, combEarlyToothMinimum, hsum _ hE, hsum _ hG,
    hsum _ hL, combEarlyDiscrepancyMax, combEarlyStretch, hcomp _ hE, hcomp _ hG,
    hcomp _ hL, hcomp _ hB]

private theorem mean_le_of_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {q : ℝ} (hq : 0 ≤ q) (hM : (∫ w, X w ^ 2 ∂μ) ≤ q^2) :
    (∫ w, X w ∂μ) ≤ q := (comb_early_mean_le_sqrt hX hM).trans_eq (Real.sqrt_sq hq)

private theorem local_score_sq_le {y x r w a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    ((13/100:ℝ)*(y-x-a*r)-w)^2 ≤ 4*(y^2+x^2+r^2+w^2) := by
  have ha : |a*r| ≤ |r| := by
    rw [abs_mul, abs_of_nonneg ha₀]
    exact mul_le_of_le_one_left (abs_nonneg _) ha₁
  have h₁ : |y-x-a*r| ≤ |y|+|x|+|r| :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _)) ha)
  have h₂ : |(13/100:ℝ)*(y-x-a*r)-w| ≤ |y|+|x|+|r|+|w| := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 13/100)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans h₁
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  refine h₃.trans ?_
  have h₄ :
      (|y|+|x|+|r|+|w|)^2 ≤ 4*(|y|^2+|x|^2+|r|^2+|w|^2) := by
    nlinarith only [sq_nonneg (|y|-|x|),sq_nonneg (|y|-|r|),sq_nonneg (|y|-|w|),
      sq_nonneg (|x|-|r|),sq_nonneg (|x|-|w|),sq_nonneg (|r|-|w|)]
  simpa only [sq_abs] using h₄

set_option maxHeartbeats 800000 in
theorem comb_early_local_signed_moments {D : CombDesign} (hD : D.allowed) {n : ℕ}
    (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (a : CombEarlyLocalRows n) {N : ℝ} (hN : 1568/3 ≤ N) (ha : a.counts D N) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let Z := combEarlyLocalSignedScore D label u a
    MemLp Z 2 μ ∧ (1/1000:ℝ)/10*Real.sqrt N ≤ (∫ w, Z w ∂μ) ∧
      (∫ w, Z w^2 ∂μ) ≤ 3000000*N := by
  intro μ Z
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (combReturnRowKernel D (label i) (u i)) := inferInstance
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let Y := combEarlyToothMinimum u a.early a.late
  let X (w : Fin n → CombRankRow) := |combEarlyOracleSum u (univ.map a.gap) w|
  let R (w : Fin n → CombRankRow) := combEarlyDiscrepancyMax D label u a.early 1 w +
    combEarlyDiscrepancyMax D label u a.gap 0 w + combEarlyDiscrepancyMax D label u a.late 2 w
  let W := combEarlyStretch D label u a.buffer a.bufferSize 0
  obtain ⟨hEL,⟨he₀,he₁⟩,⟨hl₀,hl₁⟩,hg,hb⟩ := ha
  obtain ⟨⟨hY,hYm,hY₂⟩,⟨hX,hX₂⟩,⟨hR,hR₂⟩,hW,hW₂⟩ :=
    comb_early_cell_conditional_moments hD label u hu a.early a.gap a.late a.buffer
      hEL hN he₀ he₁ hl₀ hl₁ hg hb
  have hN₀ : 0 ≤ N := by linarith only [hN]
  obtain ⟨hlam,_,_,hθ,_,hw₀,_,hw,hf₀,hf,hfill,_⟩ := hD
  have hpeak : 0 ≤ 500*D.peakWidth := by positivity
  have hpeak₁ : 500*D.peakWidth ≤ 1 := by linarith only [hw]
  have ha₀ : 0 ≤ D.filler*N := mul_nonneg hf₀.le hN₀
  have hB : D.filler*D.theta*N ≤ D.filler*N := by
    have ht := hθ.trans (by norm_num : (1/8:ℝ) ≤ 1)
    rw [mul_right_comm D.filler]
    exact mul_le_of_le_one_right ha₀ ht
  have hF : D.filler*N ≤ N := mul_le_of_le_one_left hN₀ (hf.trans (by norm_num))
  have hX₂' := hX₂.trans (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 196))
  have hXm : (∫ w, X w ∂μ) ≤ 14*(Real.sqrt D.filler*Real.sqrt N) := by
    apply mean_le_of_second_moment (μ := μ) hX (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hf₀.le,Real.sq_sqrt hN₀]
    exact hX₂'.trans_eq (by ring)
  have hRm : (∫ w, R w ∂μ) ≤ 700*Real.sqrt N := by
    apply mean_le_of_second_moment (μ := μ) hR (by positivity)
    rw [mul_pow,Real.sq_sqrt hN₀]
    exact hR₂.trans_eq (by ring)
  have hWm : (∫ w, W w ∂μ) ≤ 500*(Real.sqrt D.filler*Real.sqrt N) := by
    apply mean_le_of_second_moment (μ := μ) hW (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hf₀.le,Real.sq_sqrt hN₀]
    exact hW₂.trans_eq (by ring)
  have hzEq : Z =
      (13/100:ℝ) • (Y-X-(500*D.peakWidth) • R)-W := by
    funext w
    simp only [Z, combEarlyLocalSignedScore, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Y, X, R, W]
  have hZ : MemLp Z 2 μ := hzEq ▸
    (((hY.sub hX).sub (hR.const_smul (500*D.peakWidth))).const_smul (13/100:ℝ)).sub hW
  refine ⟨hZ, ?_, ?_⟩
  · have hYI := hY.integrable one_le_two
    have hXI := hX.integrable one_le_two
    have hRI := hR.integrable one_le_two
    have hWI := hW.integrable one_le_two
    change _ ≤ ∫ w, (13/100:ℝ)*(Y w-X w-500*D.peakWidth*R w)-W w ∂μ
    rw [integral_sub (f := fun w => (13/100:ℝ)*(Y w-X w-500*D.peakWidth*R w))
      (((hYI.sub hXI).sub (hRI.const_mul _)).const_mul _) hWI, integral_const_mul,
      integral_sub (f := fun w => Y w-X w) (hYI.sub hXI) (hRI.const_mul _),
      integral_sub hYI hXI, integral_const_mul]
    have hR' := mul_le_mul_of_nonneg_left hRm hpeak
    have hR'' := mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg N)
    have hfill' : 1028*Real.sqrt D.filler ≤ (1/1000:ℝ)/128 := by
      linarith only [hfill,show 0 ≤ 205*D.filler*D.lambda/4 by positivity]
    have hfill'' := mul_le_mul_of_nonneg_right hfill' (Real.sqrt_nonneg N)
    have hnn := mul_nonneg (Real.sqrt_nonneg D.filler) (Real.sqrt_nonneg N)
    nlinarith only [hYm,hXm,hWm,hR',hR'',hfill'',hnn,Real.sqrt_nonneg N]
  · have hI := ((hY.integrable_sq.add hX.integrable_sq).add hR.integrable_sq).add hW.integrable_sq
    calc
      _ ≤ ∫ w, 4*(Y w^2+X w^2+R w^2+W w^2) ∂μ :=
        integral_mono hZ.integrable_sq (hI.const_mul _) (fun _ => local_score_sq_le hpeak hpeak₁)
      _ ≤ _ := by
        rw [integral_const_mul, integral_add (f := fun w => Y w^2+X w^2+R w^2)
          ((hY.integrable_sq.add hX.integrable_sq).add hR.integrable_sq) hW.integrable_sq,
          integral_add (f := fun w => Y w^2+X w^2) (hY.integrable_sq.add hX.integrable_sq) hR.integrable_sq,
          integral_add hY.integrable_sq hX.integrable_sq]
        linarith only [hY₂,hX₂',hR₂,hW₂,hF,hN₀]

set_option maxHeartbeats 500000 in
theorem comb_early_conditional_local_signed_average {D : CombDesign} (hD : D.allowed)
    {n K : ℕ} (label : Fin n → Fin 3) (u : Fin n → ℝ) (hu : ∀ i, u i ∈ combCheckpointBand)
    (a : Fin K → CombEarlyLocalRows n) {N δ : ℝ} (hN : 1568/3 ≤ N)
    (ha : ∀ i, (a i).counts D N) (hdis : Pairwise (Disjoint on fun i => (a i).ranks)) (hδ : 0 < δ) :
    let μ := Measure.pi fun i => combReturnRowKernel D (label i) (u i)
    let Z := fun i => combEarlyLocalSignedScore D label u (a i)
    μ {w | (∑ i, Z i w) ≤ (1/1000:ℝ)/10*Real.sqrt N*K-δ} ≤
      ENNReal.ofReal ((K:ℝ)*(3000000*N)/δ^2) := by
  classical
  intro μ Z
  let ν i := combReturnRowKernel D (label i) (u i)
  letI (i : Fin n) := comb_return_row_markov hD (label i)
  letI (i : Fin n) : IsProbabilityMeasure (ν i) := by dsimp only [ν]; infer_instance
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have h i := comb_early_local_signed_moments hD label u hu (a i) hN (ha i)
  have hi (i k : Fin K) (hik : i ≠ k) : IndepFun (Z i) (Z k) μ :=
    comb_early_indep_of_agree ν (hdis hik) (measurable_local_score D label u (a i))
      (measurable_local_score D label u (a k))
      (local_score_agree D label u (a i)) (local_score_agree D label u (a k))
  have ht := comb_early_local_average_deviation univ Z (fun i _ => (h i).1)
    (fun i _ k _ hik => hi i k hik) (fun i _ => (h i).2.2) hδ
  refine (measure_mono ?_).trans (by simpa only [card_univ,Fintype.card_fin] using ht)
  intro w hw
  have hm := sum_le_sum (s := univ) fun i _ => (h i).2.1
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (K:ℝ)] at hm
  change (∑ i, Z i w) ≤ _ at hw
  have hs : δ ≤ -((∑ i, Z i w)-(∑ i, ∫ z, Z i z ∂μ)) := by linarith only [hm,hw]
  exact hs.trans (neg_le_abs _)

#print axioms comb_early_local_signed_moments
#print axioms comb_early_conditional_local_signed_average

end

end GW.LEANFULLC
