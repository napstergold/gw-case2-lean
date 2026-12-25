import GW.LEANFULLA.AnnularMass
import GW.LEANFULLA.ExteriorLinearBands

/-! The expected linear exterior error on an actual clipped band of middle marks. -/

open Function MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open private countingSample from GW.LEANANN.Localized

def exteriorLocalVisit (upper : Bool) (c : Cell) : ℝ :=
  if upper then (taggedCell c).2.2 else (taggedCell c).2.1

def exteriorPartnerVisit (upper : Bool) (c : Cell) : ℝ :=
  if upper then (taggedCell c).2.1 else (taggedCell c).2.2

def exteriorMiddleRegion (upper : Bool) (S B : Set ℝ) : Set Cell :=
  ((Prod.fst ∘ taggedCell) ⁻¹' {(1 : Fin 3)} ∩ exteriorLocalVisit upper ⁻¹' S) ∩
    exteriorPartnerVisit upper ⁻¹' B

def linearExteriorDiscrepancy (μ : Design) {n : ℕ} (s : CellSample n)
    (upper : Bool) (S B : Set ℝ) (y : ℝ) (F : ℝ → ℝ) : ℝ :=
  let R := exteriorMiddleRegion upper S B
  let Y := exteriorPartnerVisit upper
  let w (c : Cell) := (F (Y c) - Y c) / |Y c - y| ^ 2
  (∫ c in R, w c ∂countingSample s) - n * ∫ c in R, w c ∂cellLaw μ

theorem measurable_exteriorLocalVisit (upper : Bool) : Measurable (exteriorLocalVisit upper) := by
  cases upper
  · exact measurable_fst.comp (measurable_snd.comp measurable_taggedCell)
  · exact measurable_snd.comp (measurable_snd.comp measurable_taggedCell)

theorem measurable_exteriorPartnerVisit (upper : Bool) :
    Measurable (exteriorPartnerVisit upper) := by
  cases upper
  · exact measurable_snd.comp (measurable_snd.comp measurable_taggedCell)
  · exact measurable_fst.comp (measurable_snd.comp measurable_taggedCell)

theorem measurableSet_exteriorMiddleRegion (upper : Bool) {S B : Set ℝ}
    (hS : MeasurableSet S) (hB : MeasurableSet B) : MeasurableSet (exteriorMiddleRegion upper S B) :=
  (((measurable_fst.comp measurable_taggedCell) (measurableSet_singleton _)).inter
    (measurable_exteriorLocalVisit upper hS)).inter (measurable_exteriorPartnerVisit upper hB)

/-- The width of a partner cell costs one factor of its mesh size. The
occupied middle probability supplies a separate factor of the band radius. -/
theorem mixed_exterior_middle_box_mass (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u a b D : ℝ} (hlu : l ≤ u) (hab : a ≤ b) (hD : 0 ≤ D)
    (hdist : ∀ t ∈ Icc l u, ∀ v ∈ Icc a b, |v-t| ≤ D) :
    (cellLaw μ).real (exteriorMiddleRegion upper (Icc l u) (Icc a b)) ≤ M*D*(u-l)*(b-a) := by
  cases upper
  · let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ (Icc l u ×ˢ Icc a b)
    have he : exteriorMiddleRegion false (Icc l u) (Icc a b) = taggedCell ⁻¹' R := by
      ext c
      exact and_assoc
    rw [he, ← map_measureReal_apply measurable_taggedCell
      ((measurableSet_singleton _).prod (measurableSet_Icc.prod measurableSet_Icc))]
    exact mixed_middle_rectangle_mass μ hbase hJ hlu hab hM hD
      (fun p hp => ⟨hcap p hp.1, (le_abs_self _).trans (hdist _ hp.2.1 _ hp.2.2)⟩)
  · let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ (Icc a b ×ˢ Icc l u)
    have he : exteriorMiddleRegion true (Icc l u) (Icc a b) = taggedCell ⁻¹' R := by
      ext c
      exact and_assoc.trans (and_congr_right fun _ => and_comm)
    rw [he, ← map_measureReal_apply measurable_taggedCell
      ((measurableSet_singleton _).prod (measurableSet_Icc.prod measurableSet_Icc))]
    rw [mul_right_comm]
    exact mixed_middle_rectangle_mass μ hbase hJ hab hlu hM hD
      (fun p hp => ⟨hcap p hp.1, (le_abs_self _).trans
        ((abs_sub_comm _ _).trans_le (hdist _ hp.2.2 _ hp.2.1))⟩)

private theorem exterior_middle_partition (upper : Bool) {a b m : ℝ} (hm : 0 < m)
    (S B : Set ℝ) (hB : B ⊆ Icc a b) :
    let cells := Finset.range (⌊(b-a)/m⌋₊ + 1)
    let R (i : ℕ) := exteriorMiddleRegion upper S (B ∩ LEANP13.bandCell a b m i)
    exteriorMiddleRegion upper S B = (⋃ i ∈ cells, R i) ∧
      Set.Pairwise (↑cells) (Disjoint on R) := by
  intro cells R
  constructor
  · ext c
    simp only [Set.mem_iUnion, cells, Finset.mem_range]
    constructor
    · intro hc
      obtain ⟨i, hi, _⟩ := LEANP13.bandCell_partition hm (hB hc.2)
      exact ⟨i, hi.1, hc.1, hc.2, hi.2⟩
    · rintro ⟨i, _, hmark, hB', _⟩
      exact ⟨hmark, hB'⟩
  · intro i hi j hj hij
    refine Set.disjoint_left.mpr fun c hc hc' => hij ?_
    obtain ⟨k, _, hk⟩ := LEANP13.bandCell_partition hm (hB hc.2.1)
    exact (hk i ⟨Finset.mem_range.mp hi, hc.2.2⟩).trans
      (hk j ⟨Finset.mem_range.mp hj, hc'.2.2⟩).symm

set_option maxHeartbeats 1200000 in
/-- A width-\(m\) mesh covers a clipped band, with every partner counted once.
The majorant is common to all interval restrictions of the parent and to
all monotone fits with error at most \(m\) on the band itself. -/
theorem mixed_linearized_clipped_band_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u a b y m d : ℝ} (hlu : l ≤ u) (hab : a ≤ b)
    (hm : 0 < m) (hmd : m ≤ d) (hwidth : b-a ≤ d)
    (hl : y-d ≤ l) (hu : u ≤ y+d)
    (hside : (y+d ≤ a ∧ b ≤ y+2*d) ∨ (y-2*d ≤ a ∧ b ≤ y-d))
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Icc a b) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s (S : Set ℝ) (F : ℝ → ℝ), OrdConnected S → Monotone F →
        (∀ v ∈ B, |F v-v| ≤ m) →
        |linearExteriorDiscrepancy μ s upper (Icc l u ∩ S) B y F| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤ 384 * Real.sqrt (n*(3*M)*(u-l)*m/d) := by
  classical
  let cells := Finset.range (⌊(b-a)/m⌋₊ + 1)
  let X := exteriorLocalVisit upper
  let Y := exteriorPartnerVisit upper
  let L (i : ℕ) := a + (i : ℝ)*m
  let U (i : ℕ) := min b (a + ((i : ℝ)+1)*m)
  let Bᵢ (i : ℕ) := B ∩ LEANP13.bandCell a b m i
  let P₀ i := exteriorMiddleRegion upper (Icc l u) (Bᵢ i)
  have hd := hm.trans_le hmd
  have hlu' := sub_nonneg.mpr hlu
  have hLU i (hi : i ∈ cells) : L i ≤ U i := by
    have hi' : i ≤ ⌊(b-a)/m⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hfloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hm.le)
    have hmul := (le_div_iff₀ hm).mp ((Nat.cast_le.mpr hi').trans hfloor)
    exact le_min (by dsimp [L]; linarith) (by dsimp [L]; nlinarith)
  have hspan i : U i - L i ≤ m := by
    dsimp [U, L]
    linarith [min_le_right b (a + ((i : ℝ)+1)*m)]
  have hI i : Icc (L i) (U i) ⊆ Icc a b :=
    Icc_subset_Icc (le_add_of_nonneg_right (by positivity)) (min_le_left _ _)
  have hBᵢ i : Bᵢ i ⊆ Icc (L i) (U i) :=
    inter_subset_right.trans (LEANP13.bandCell_subset_closed a b m i)
  have hBᵢm i : MeasurableSet (Bᵢ i) :=
    hB.inter (measurableSet_Icc.inter measurableSet_Ico)
  have hdist v (hv : v ∈ Icc a b) : d ≤ |v-y| ∧ |v-y| ≤ 2*d := by
    rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg (show 0 ≤ v-y by linarith [hv.1])]
      constructor <;> linarith [hv.1, hv.2]
    · rw [abs_of_nonpos (show v-y ≤ 0 by linarith [hv.2])]
      constructor <;> linarith [hv.1, hv.2]
  have hmass i (hi : i ∈ cells) :
      (cellLaw μ).real (P₀ i ∩ Y ⁻¹' Icc (L i) (U i)) ≤ (3*M)*(u-l)*d*m := by
    refine (measureReal_mono (μ := cellLaw μ) (s₂ :=
      exteriorMiddleRegion upper (Icc l u) (Icc (L i) (U i))) (fun _ hc =>
        ⟨hc.1.1, hc.2⟩)).trans ?_
    refine (mixed_exterior_middle_box_mass μ hJ hbase hM hcap upper hlu (hLU i hi)
      (show 0 ≤ 3*d by positivity) (fun t ht v hv => ?_)).trans ?_
    · have ht' : |y-t| ≤ d := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (abs_sub_le v y t).trans (by linarith [(hdist v (hI i hv)).2])
    · calc
        _ ≤ M*(3*d)*(u-l)*m :=
          mul_le_mul_of_nonneg_left (hspan i) (by positivity)
        _ = _ := by ring
  obtain ⟨V, hV, hVI, hDom, hMean⟩ :=
    mixed_linearized_band_expectation_of_parents (P₀ := P₀) μ n
      (fun i => measurableSet_exteriorMiddleRegion upper measurableSet_Icc (hBᵢm i))
      (measurable_exteriorLocalVisit upper) (measurable_exteriorPartnerVisit upper)
      cells L U (M := 3*M) (l := u-l) hm hd
      (by simpa only [cells, Finset.card_range] using LEANP13.bandCell_count hab hm hmd hwidth)
      hLU (fun i _ => hspan i) (fun i _ v hv => (hdist v (hI i hv)).1)
      (fun i _ => hside.imp
        (fun h => (show y ≤ a by linarith [h.1]).trans
          (le_add_of_nonneg_right (by positivity)))
        (fun h => (show U i ≤ b from min_le_left _ _).trans (by linarith [h.2]))) hmass
  refine ⟨V, hV, hVI, ?_, hMean⟩
  intro s S F hS hF hnear
  let F' (v : ℝ) := max (v-m) (min (v+m) (F v))
  have hF' : Monotone F' := fun v w hvw =>
    max_le_max (sub_le_sub_right hvw _) (min_le_min (add_le_add_right hvw _) (hF hvw))
  have hnear' v : |F' v-v| ≤ m := by
    have hlo : v-m ≤ F' v := le_max_left _ _
    have hhi : F' v ≤ v+m := max_le (by linarith) (min_le_left _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hEq (v : ℝ) (hv : v ∈ B) : F' v = F v := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hnear v hv)
    simp only [F', min_eq_right (show F v ≤ v+m by linarith),
      max_eq_right (show v-m ≤ F v by linarith)]
  let R i := exteriorMiddleRegion upper (Icc l u ∩ S) (Bᵢ i)
  let W (c : Cell) := (F (Y c) - Y c) / |Y c - y| ^ 2
  let W' (c : Cell) := (F' (Y c) - Y c) / |Y c - y| ^ 2
  have hR i : MeasurableSet (R i) := measurableSet_exteriorMiddleRegion upper
    (measurableSet_Icc.inter hS.measurableSet) (hBᵢm i)
  have hrestrict i : (P₀ i ∩ Y ⁻¹' Icc (L i) (U i)) ∩ X ⁻¹' S = R i := by
    ext c
    constructor
    · rintro ⟨⟨⟨⟨htag, hx⟩, hb⟩, _⟩, hs⟩
      exact ⟨⟨htag, hx, hs⟩, hb⟩
    · rintro ⟨⟨htag, hx, hs⟩, hb⟩
      exact ⟨⟨⟨⟨htag, hx⟩, hb⟩, hBᵢ i hb⟩, hs⟩
  have hIntegrable (Q : Measure Cell) [IsFiniteMeasure Q] i : IntegrableOn W (R i) Q := by
    have hW : Measurable W :=
      ((hF.measurable.comp (measurable_exteriorPartnerVisit upper)).sub
        (measurable_exteriorPartnerVisit upper)).div
        (((measurable_exteriorPartnerVisit upper).sub_const y).abs.pow_const 2)
    refine (integrable_const (m/d^2)).mono' hW.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := Q) (hR i)] with c hc
    have hv : Y c ∈ B := hc.2.1
    have hcd := (hdist (Y c) (hBsub hv)).1
    rw [Real.norm_eq_abs, show W c = (F (Y c)-Y c) / |Y c-y|^2 from rfl,
      abs_div, abs_of_nonneg (sq_nonneg |Y c-y|)]
    exact div_le_div₀ hm.le (hnear _ hv) (pow_pos hd _) (pow_le_pow_left₀ hd.le hcd 2)
  have hIntegralEq (Q : Measure Cell) i :
      (∫ c in R i, W' c ∂Q) = ∫ c in R i, W c ∂Q := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Q) (hR i)] with c hc
    simp only [W', W, hEq (Y c) hc.2.1]
  obtain ⟨hUnion, hDisjoint⟩ := exterior_middle_partition upper hm (Icc l u ∩ S) B hBsub
  have hAdd (Q : Measure Cell) [IsFiniteMeasure Q] :
      (∫ c in exteriorMiddleRegion upper (Icc l u ∩ S) B, W c ∂Q) =
        ∑ i ∈ cells, ∫ c in R i, W c ∂Q := by
    rw [hUnion]
    exact integral_finset_biUnion cells (fun i _ => hR i) hDisjoint (fun i _ => hIntegrable Q i)
  have h := hDom s S F' hS (fun _ _ => hF'.monotoneOn _) (fun _ _ v _ => hnear' v)
  change ∑ i ∈ cells, (let A := (P₀ i ∩ Y ⁻¹' Icc (L i) (U i)) ∩ X ⁻¹' S
    |(∫ c in A, W' c ∂countingSample s) - n * ∫ c in A, W' c ∂cellLaw μ|) ≤ V s at h
  simp only [hrestrict, hIntegralEq] at h
  change |(∫ c in exteriorMiddleRegion upper (Icc l u ∩ S) B, W c ∂countingSample s) -
    n * ∫ c in exteriorMiddleRegion upper (Icc l u ∩ S) B, W c ∂cellLaw μ| ≤ V s
  rw [hAdd, hAdd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans h

#print axioms mixed_exterior_middle_box_mass
#print axioms mixed_linearized_clipped_band_expectation

end GW.LEANFULLA
