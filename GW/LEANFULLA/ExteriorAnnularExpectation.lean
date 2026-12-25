import GW.LEANFULLA.ExteriorLinearDyadic
import GW.LEANFULLA.ExteriorQuadraticExpectation
import GW.LEANFULLB.MarkedPartner
import GW.LEANPEEL2.Exterior
import GW.LEANQR.Tilt

/-! Combine the linear and nonlinear estimates on the retained annulus. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANBRK (orient)
open LEANPEEL (partnerBand partnerDistance partnerBand_ordConnected
  partnerBand_disjoint partnerBand_union)
open private countingSample from GW.LEANANN.Localized
open private middle_integral_of_tagged_law from GW.LEANFULLB.MarkedPartner
open private chart chart_left chart_right chart_volume chart_mem from GW.LEANQR.Tilt

def exteriorScoreCorrection {n : ℕ} (s : CellSample n)
    (upper : Bool) (S B : Set ℝ) (F w : ℝ → ℝ) : ℝ :=
  ∑ j, (exteriorMiddleRegion upper S B).indicator (fun c =>
    (w (exteriorLocalVisit upper c)-F (exteriorPartnerVisit upper c))⁻¹ -
      (w (exteriorLocalVisit upper c)-exteriorPartnerVisit upper c)⁻¹) (s j)

def exteriorLinearMean (μ : Design) (upper : Bool) (S B : Set ℝ) (y : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ c in exteriorMiddleRegion upper S B,
    (F (exteriorPartnerVisit upper c)-exteriorPartnerVisit upper c) /
      |exteriorPartnerVisit upper c-y|^2 ∂cellLaw μ

/-- The native occupied-cell mean has density equal to the adjacent
intensity times the probability of the occupied middle cell. -/
theorem mixed_exterior_linear_mean_integral {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (upper : Bool)
    {S B : Set ℝ} (hS : MeasurableSet S) (hB : MeasurableSet B)
    (y : ℝ) {F : ℝ → ℝ} (hF : Measurable F) :
    exteriorLinearMean μ upper S B y F =
      ∫ p in orient upper ⁻¹' (S ×ˢ B) ∩ orderedTriangle 0 1,
        J p * (p.2-p.1) * ((F (orient upper p).2-(orient upper p).2) / |(orient upper p).2-y|^2) := by
  let A := orient upper ⁻¹' (S ×ˢ B)
  let R : Set (Fin 3 × (ℝ × ℝ)) := {(1 : Fin 3)} ×ˢ A
  let f (p : ℝ × ℝ) := (F (orient upper p).2-(orient upper p).2) / |(orient upper p).2-y|^2
  have hOrient : Measurable (orient upper) := by
    cases upper
    · exact measurable_id
    · exact measurable_swap
  have hA : MeasurableSet A := hOrient (hS.prod hB)
  have hR : MeasurableSet R := (measurableSet_singleton _).prod hA
  have hp : Measurable (fun p => (orient upper p).2) := measurable_snd.comp hOrient
  have hf : Measurable f := ((hF.comp hp).sub hp).div ((hp.sub_const y).abs.pow_const 2)
  have hRegion : exteriorMiddleRegion upper S B = taggedCell ⁻¹' R := by
    ext c
    cases upper <;> exact and_assoc
  have hfun (c : Cell) : exteriorPartnerVisit upper c = (orient upper (taggedCell c).2).2 := by
    cases upper <;> rfl
  unfold exteriorLinearMean
  simp only [hRegion, hfun]
  calc
    _ = ∫ p in R, (f ∘ Prod.snd) p ∂(cellLaw μ).map taggedCell :=
      (setIntegral_map (μ := cellLaw μ) hR (hf.comp measurable_snd).aestronglyMeasurable
        measurable_taggedCell.aemeasurable).symm
    _ = _ := by
      simpa only [Function.comp_apply, Nat.cast_one, one_smul, one_mul] using
        middle_integral_of_tagged_law hμ 1 hA hf

/-- Passing to the partner's radial distance turns the occupied-cell
population mean into a rectangle integral on either side of the prefix. -/
theorem mixed_exterior_linear_mean_radial {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (upper : Bool)
    {S : Set ℝ} (hS : MeasurableSet S) {y d D : ℝ} (hd : 0 ≤ d)
    (hL : 0 < y-D) (hR : y+D < 1) (hLocal : ∀ t ∈ S, |t-y| < d)
    {F : ℝ → ℝ} (hF : Measurable F) :
    let partner (r : ℝ) := if upper then y-r else y+r
    exteriorLinearMean μ upper S (partnerDistance upper y ⁻¹' Ico d D) y F =
      ∫ p in S ×ˢ Ico d D, J (chart upper y p) * ((chart upper y p).2-(chart upper y p).1) *
        ((F (partner p.2)-partner p.2)/p.2^2) := by
  intro partner
  let T := chart upper y
  let B := partnerDistance upper y ⁻¹' Ico d D
  let A := (orient upper ⁻¹' (S ×ˢ B)) ∩ orderedTriangle 0 1
  let g (p : ℝ × ℝ) := J p * (p.2-p.1) *
    ((F (orient upper p).2-(orient upper p).2) / |(orient upper p).2-y|^2)
  have hDistance : Measurable (partnerDistance upper y) := by
    cases upper
    · exact measurable_id.sub_const y
    · exact measurable_const.sub measurable_id
  have hB : MeasurableSet B := hDistance measurableSet_Ico
  have hCoords (p : ℝ × ℝ) : orient upper (T p) = (p.1, partner p.2) := by
    cases upper
    · rw [show T p = chart false y p from rfl, chart_right]
      rfl
    · rw [show T p = chart true y p from rfl, chart_left]
      rfl
  have hRad r : partnerDistance upper y (partner r) = r := by
    cases upper <;> simp [partnerDistance, partner]
  have hPre : T ⁻¹' A = S ×ˢ Ico d D := by
    ext p
    change ((orient upper (T p)).1 ∈ S ∧ (orient upper (T p)).2 ∈ B) ∧
      T p ∈ orderedTriangle 0 1 ↔ p.1 ∈ S ∧ p.2 ∈ Ico d D
    rw [hCoords]
    change (p.1 ∈ S ∧ partnerDistance upper y (partner p.2) ∈ Ico d D) ∧
      T p ∈ orderedTriangle 0 1 ↔ p.1 ∈ S ∧ p.2 ∈ Ico d D
    rw [hRad]
    exact ⟨And.left, fun h => ⟨h, chart_mem upper hL hR (hLocal _ h.1) (Ico_subset_Icc_self h.2)⟩⟩
  rw [mixed_exterior_linear_mean_integral hμ upper hS hB y hF]
  change (∫ p in A, g p) = _
  rw [← (chart_volume upper y).setIntegral_preimage_emb T.measurableEmbedding g A, hPre]
  apply setIntegral_congr_fun (hS.prod measurableSet_Ico)
  intro p hp
  have hRadAbs : |partner p.2-y| = p.2 := by
    have h := hd.trans hp.2.1
    cases upper
    · change |y+p.2-y| = p.2
      rw [show y+p.2-y = p.2 by ring, abs_of_nonneg h]
    · change |y-p.2-y| = p.2
      rw [show y-p.2-y = -p.2 by ring, abs_neg, abs_of_nonneg h]
  change g (T p) = J (T p) * ((T p).2-(T p).1) * ((F (partner p.2)-partner p.2)/p.2^2)
  dsimp only [g]
  rw [hCoords p, hRadAbs]

private theorem exterior_score_minus_linear_mean (μ : Design) {n : ℕ} (s : CellSample n)
    (upper : Bool) {S B : Set ℝ} (hS : MeasurableSet S) (hB : MeasurableSet B)
    (y : ℝ) (F w : ℝ → ℝ) (hF : Measurable F) :
    exteriorScoreCorrection s upper S B F w - n * exteriorLinearMean μ upper S B y F =
      linearExteriorDiscrepancy μ s upper S B y F +
      ∑ j, (exteriorMiddleRegion upper S B).indicator
        (fun c => exteriorTaylorRemainder F w y
          (exteriorLocalVisit upper c) (exteriorPartnerVisit upper c)) (s j) := by
  classical
  let R := exteriorMiddleRegion upper S B
  let X := exteriorLocalVisit upper
  let Y := exteriorPartnerVisit upper
  let raw (c : Cell) := (w (X c)-F (Y c))⁻¹ - (w (X c)-Y c)⁻¹
  let lin (c : Cell) := (F (Y c)-Y c)/|Y c-y|^2
  let rem (c : Cell) := exteriorTaylorRemainder F w y (X c) (Y c)
  let pop := n * exteriorLinearMean μ upper S B y F
  have hR := measurableSet_exteriorMiddleRegion upper hS hB
  have hY := measurable_exteriorPartnerVisit upper
  have hlin : StronglyMeasurable (R.indicator lin) :=
    ((((hF.comp hY).sub hY).div ((hY.sub_const y).abs.pow_const 2)).indicator hR).stronglyMeasurable
  have hCount : (∫ c in R, lin c ∂countingSample s) = ∑ j, R.indicator lin (s j) := by
    rw [← integral_indicator hR, countingSample, integral_finset_sum_measure]
    · exact Finset.sum_congr rfl (fun j _ => integral_dirac' _ _ hlin)
    · exact fun _ _ => integrable_dirac' hlin
  have he : (∑ j, R.indicator raw (s j)) =
      (∑ j, R.indicator lin (s j)) + ∑ j, R.indicator rem (s j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : s j ∈ R
    · simp only [indicator_of_mem h, raw, lin, rem, exteriorTaylorRemainder]
      ring
    · simp only [indicator_of_not_mem h, add_zero]
  change (∑ j, R.indicator raw (s j)) - pop =
    ((∫ c in R, lin c ∂countingSample s) - pop) + ∑ j, R.indicator rem (s j)
  rw [hCount, he]
  ring

private theorem exterior_score_on_annulus {n K : ℕ} (s : CellSample n)
    (upper : Bool) (S : Set ℝ) {y d D : ℝ} (hd : 0 ≤ d) (hK : D ≤ FG_GWC2.dyad d K)
    (F w : ℝ → ℝ) :
    exteriorScoreCorrection s upper S (partnerDistance upper y ⁻¹' Ico d D) F w =
      ∑ i ∈ Finset.range K, exteriorScoreCorrection s upper S (partnerBand upper y d D i) F w := by
  classical
  let B (i : Fin K) := partnerBand upper y d D i
  let X := exteriorLocalVisit upper
  let Y := exteriorPartnerVisit upper
  let raw (c : Cell) := (w (X c)-F (Y c))⁻¹ - (w (X c)-Y c)⁻¹
  have hPart (c : Cell) : (exteriorMiddleRegion upper S (⋃ i, B i)).indicator raw c =
      ∑ i : Fin K, (exteriorMiddleRegion upper S (B i)).indicator raw c := by
    by_cases h : c ∈ exteriorMiddleRegion upper S (⋃ i, B i)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h.2
      have hm : c ∈ exteriorMiddleRegion upper S (B i) := ⟨h.1, hi⟩
      rw [indicator_of_mem h, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), indicator_of_mem hm]
      intro j _ hj
      have hDis := partnerBand_disjoint upper y d D hd (fun he => hj (Fin.ext he))
      exact indicator_of_not_mem (fun h' => Set.disjoint_left.mp hDis h'.2 hi) _
    · rw [indicator_of_not_mem h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_not_mem (fun h' => h ⟨h'.1, mem_iUnion.mpr ⟨i, h'.2⟩⟩) _
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ j, (exteriorMiddleRegion upper S (partnerDistance upper y ⁻¹' Ico d D)).indicator
    raw (s j)) = ∑ i : Fin K, ∑ j, (exteriorMiddleRegion upper S (B i)).indicator raw (s j)
  rw [Finset.sum_comm, ← partnerBand_union upper y d D hd hK]
  exact Finset.sum_congr rfl (fun j _ => hPart (s j))

private theorem exterior_band_abs_bounds (upper : Bool) {y d D v : ℝ} {i : ℕ}
    (hd : 0 ≤ d) (hv : v ∈ partnerBand upper y d D i) : d ≤ |v-y| ∧ |v-y| ≤ D := by
  have hlo := (FG_GWC2.le_dyad hd i).trans hv.1.1
  have heq : |v-y| = partnerDistance upper y v := by
    cases upper
    · exact abs_of_nonneg (hd.trans hlo)
    · rw [abs_sub_comm]
      exact abs_of_nonneg (hd.trans hlo)
  rw [heq]
  exact ⟨hlo, hv.2.le⟩

private theorem exterior_linear_mean_on_annulus (μ : Design) [IsFiniteMeasure (cellLaw μ)]
    (upper : Bool) {S : Set ℝ} (hS : MeasurableSet S)
    {y m d D : ℝ} {K : ℕ} (hd : 0 < d) (hK : D ≤ FG_GWC2.dyad d K) (hm : 0 ≤ m)
    {F : ℝ → ℝ} (hF : Measurable F) (hFit : ∀ v, |v-y| ≤ D → |F v-v| ≤ m) :
    exteriorLinearMean μ upper S (partnerDistance upper y ⁻¹' Ico d D) y F =
      ∑ i ∈ Finset.range K, exteriorLinearMean μ upper S (partnerBand upper y d D i) y F := by
  let B (i : Fin K) := partnerBand upper y d D i
  let R (i : Fin K) := exteriorMiddleRegion upper S (B i)
  let Y := exteriorPartnerVisit upper
  let f (c : Cell) := (F (Y c)-Y c) / |Y c-y|^2
  have hY := measurable_exteriorPartnerVisit upper
  have hf : Measurable f := ((hF.comp hY).sub hY).div ((hY.sub_const y).abs.pow_const 2)
  have hR (i : Fin K) : MeasurableSet (R i) :=
    measurableSet_exteriorMiddleRegion upper hS
      (partnerBand_ordConnected upper y d D i).measurableSet
  have hI (i : Fin K) : IntegrableOn f (R i) (cellLaw μ) := by
    refine (integrable_const (m/d^2)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := cellLaw μ) (hR i)] with c hc
    have hgap := exterior_band_abs_bounds upper hd.le hc.2
    rw [Real.norm_eq_abs, show f c = (F (Y c)-Y c) / |Y c-y|^2 from rfl,
      abs_div, abs_of_nonneg (sq_nonneg |Y c-y|)]
    exact div_le_div₀ hm (hFit _ hgap.2) (pow_pos hd _) (pow_le_pow_left₀ hd.le hgap.1 2)
  have hUnion : exteriorMiddleRegion upper S (⋃ i, B i) = ⋃ i, R i := by
    ext c
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h.2
      exact mem_iUnion.mpr ⟨i, h.1, hi⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨hi.1, mem_iUnion.mpr ⟨i, hi.2⟩⟩
  have hDisjoint : Pairwise fun i j => Disjoint (R i) (R j) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp (partnerBand_disjoint upper y d D hd.le (fun he => hij (Fin.ext he))) hi.2 hj.2
  rw [← Fin.sum_univ_eq_sum_range]
  change (∫ c in exteriorMiddleRegion upper S (partnerDistance upper y ⁻¹' Ico d D), f c ∂cellLaw μ) =
    ∑ i : Fin K, ∫ c in R i, f c ∂cellLaw μ
  rw [← partnerBand_union upper y d D hd.le hK, hUnion]
  exact integral_fintype_iUnion hR hDisjoint hI

set_option maxHeartbeats 900000 in
/-- The fitted score on the geometric annulus is compared with the sum
of its linearized population means. The random bound is common to all
prefixes, fits and test levels allowed by the buffer. -/
theorem mixed_annular_score_expectation (μ : Design)
    [IsProbabilityMeasure (cellLaw μ)] (n : ℕ)
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (upper : Bool) {l u y m d D G : ℝ} (hlu : l ≤ u) (hm : 0 < m) (hmd : m ≤ d)
    (hG : 0 ≤ G) (hbuffer : 4*G ≤ d) (hl : y-d ≤ l) (hu : u ≤ y+d)
    (K : ℕ) (hK : D ≤ FG_GWC2.dyad d K) :
    ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
      (∀ s, 0 ≤ V s) ∧
      (∀ s (S : Set ℝ) (F w : ℝ → ℝ), OrdConnected S → Monotone F →
        (∀ v, |v-y| ≤ D → |F v-v| ≤ m) → (∀ t ∈ Icc l u, |w t-y|+m ≤ G) →
        |exteriorScoreCorrection s upper (Icc l u ∩ S) (partnerDistance upper y ⁻¹' Ico d D) F w -
          n * exteriorLinearMean μ upper (Icc l u ∩ S) (partnerDistance upper y ⁻¹' Ico d D) y F| ≤ V s) ∧
      (∫ s, V s ∂cellSampleLaw μ n) ≤
        384 * Real.sqrt (n*(3*M)*(u-l)*m/d) / (1 - (2 : ℝ) ^ (-(1/2 : ℝ))) +
          36*n*M*(u-l)*m*G/d := by
  let B := partnerBand upper y d D
  have hd := hm.trans_le hmd
  have hB (i : ℕ) : MeasurableSet (B i) :=
    (partnerBand_ordConnected upper y d D i).measurableSet
  have hSide i (_ : i < K) : let e := d*(2:ℝ)^i
      B i ⊆ if upper then Icc (y-2*e) (y-e) else Icc (y+e) (y+2*e) :=
    LEANPEEL2.partnerBand_side upper y d D i
  obtain ⟨L, hL, hLI, hLdom, hLmean⟩ := mixed_linearized_dyadic_expectation
    μ n hJ hbase hM hcap upper hlu hm hmd hl hu K B (fun i _ => hB i) hSide
  obtain ⟨Q, hQ, hQI, hQ₀, hQdom, hQmean⟩ := mixed_quadratic_dyadic_expectation
    μ n hJ hbase hM hcap upper hlu hm.le hd hG hbuffer hl hu K B (fun i _ => hB i) hSide
  have hL₀ s : 0 ≤ L s :=
    (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
      (hLdom s univ id ordConnected_univ monotone_id (fun _ _ _ _ => by simpa using hm.le))
  refine ⟨fun s => L s+Q s, hL.add hQ, hLI.add hQI,
    (fun s => add_nonneg (hL₀ s) (hQ₀ s)), ?_, ?_⟩
  · intro s S F w hS hF hFit hlevel
    have hnear i (_ : i < K) v (hv : v ∈ B i) : |F v-v| ≤ m := by
      exact hFit v (exterior_band_abs_bounds upper hd.le hv).2
    let A := Icc l u ∩ S
    let R i := exteriorMiddleRegion upper A (B i)
    let err (c : Cell) := exteriorTaylorRemainder F w y
      (exteriorLocalVisit upper c) (exteriorPartnerVisit upper c)
    let lin i := linearExteriorDiscrepancy μ s upper A (B i) y F
    let rem i := ∑ j, (R i).indicator err (s j)
    have hA : MeasurableSet A := measurableSet_Icc.inter hS.measurableSet
    have hsplit (i : ℕ) : exteriorScoreCorrection s upper A (B i) F w -
        n * exteriorLinearMean μ upper A (B i) y F = lin i + rem i :=
      exterior_score_minus_linear_mean μ s upper hA (hB i) y F w hF.measurable
    rw [exterior_score_on_annulus s upper A hd.le hK,
      exterior_linear_mean_on_annulus μ upper hA hd hK hm.le hF.measurable hFit,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    change |∑ i ∈ Finset.range K, (exteriorScoreCorrection s upper A (B i) F w -
      n * exteriorLinearMean μ upper A (B i) y F)| ≤ L s + Q s
    simp only [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => abs_add_le (lin i) (rem i))).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hLdom s S F hS hF hnear) (hQdom s S F w hnear hlevel)
  · rw [integral_add hLI hQI]
    exact add_le_add hLmean hQmean

#print axioms mixed_annular_score_expectation
#print axioms mixed_exterior_linear_mean_integral
#print axioms mixed_exterior_linear_mean_radial

end GW.LEANFULLA
