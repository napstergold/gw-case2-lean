import GW.LEANPEEL2.Parents
import GW.LEANPEEL2.Assembly
import GW.FG_GWC4.Slab

/-! The clipped bands on the actual exterior of a quantile prefix. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace GW.LEANPEEL2

open LEANG1 LEANMIX LEANPEEL FG_GWC4 LEANBRK

noncomputable section

/-- The integral beyond a given radius uses the two quantile support
endpoints, with the cutoff endpoint included in both orientations. -/
def exterior (upper : Bool) (y b : ℝ) : Set ℝ :=
  if upper then Ioc 0 (y-b) else Ico (y+b) 1

theorem partnerBand_side (upper : Bool) (y b D : ℝ) (k : ℕ) :
    partnerBand upper y b D k ⊆
      if upper then Icc (y - 2 * (b * 2 ^ k)) (y - b * 2 ^ k)
        else Icc (y + b * 2 ^ k) (y + 2 * (b * 2 ^ k)) := by
  have hq : FG_GWC2.dyad b k = b * 2 ^ k := by unfold FG_GWC2.dyad; ring
  cases upper
  · intro v hv
    change v - y ∈ Ico (FG_GWC2.dyad b k) (FG_GWC2.dyad b k + FG_GWC2.dyad b k) ∩ Iio D at hv
    rw [hq] at hv
    exact ⟨by linarith [hv.1.1], by linarith [hv.1.2]⟩
  · intro v hv
    change y - v ∈ Ico (FG_GWC2.dyad b k) (FG_GWC2.dyad b k + FG_GWC2.dyad b k) ∩ Iio D at hv
    rw [hq] at hv
    exact ⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩

/-- Clipped inner and middle ranges and the remote range account for every
retained marked visit. The identity is exact at the two radial cutoffs. -/
theorem exterior_cell_partition (upper : Bool) (S : Set ℝ) (F w : ℝ → ℝ)
    {y b d D : ℝ} (hb : 0 ≤ b) (hd : b ≤ d) (hD : d ≤ D)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    (o : Observation) :
    cellScore upper S (exterior upper y b) F w o =
      (∑ j : Fin K, cellScore upper S (partnerBand upper y b d j) F w o) +
      (∑ j : Fin H, cellScore upper S (partnerBand upper y d D j) F w o) +
      cellScore upper S (exterior upper y D) F w o := by
  classical
  rw [dyadic_cellScore_eq_annulus upper S F w o hb hK,
    dyadic_cellScore_eq_annulus upper S F w o (hb.trans hd) hH]
  have hp : (visits upper o).2 ∈ Ioo (0 : ℝ) 1 := by
    cases upper
    · rw [visits_false]; exact (visitPair_mem_Ioo o.1).2
    · rw [visits_true]; exact (visitPair_mem_Ioo o.1).1
  let q := partnerDistance upper y (visits upper o).2
  have he (z : ℝ) : (visits upper o).2 ∈ exterior upper y z ↔ z ≤ q := by
    cases upper
    · change (y+z ≤ (visits false o).2 ∧ (visits false o).2 < 1) ↔
        z ≤ (visits false o).2-y
      rw [and_iff_left hp.2]
      constructor <;> intro h <;> linarith
    · change (0 < (visits true o).2 ∧ (visits true o).2 ≤ y-z) ↔
        z ≤ y-(visits true o).2
      rw [and_iff_right hp.1]
      constructor <;> intro h <;> linarith
  simp only [cellScore, indicator_apply, eligible, mem_setOf_eq, mem_prod, mem_preimage, he]
  change (if o.2 = 1 ∧ (visits upper o).1 ∈ S ∧ b ≤ q then _ else 0) =
    (if o.2 = 1 ∧ (visits upper o).1 ∈ S ∧ q ∈ Ico b d then _ else 0) +
    (if o.2 = 1 ∧ (visits upper o).1 ∈ S ∧ q ∈ Ico d D then _ else 0) +
    (if o.2 = 1 ∧ (visits upper o).1 ∈ S ∧ D ≤ q then _ else 0)
  by_cases h : o.2 = 1 ∧ (visits upper o).1 ∈ S
  · obtain ⟨h₁,h₂⟩ := h
    by_cases hbq : b ≤ q
    · by_cases hdq : d ≤ q
      · by_cases hDq : D ≤ q <;>
          simp [h₁,h₂,hbq,hdq,hDq, not_lt_of_ge hdq, not_lt_of_ge,
            show q < D ↔ ¬ D ≤ q from lt_iff_not_ge q D]
      · have hDq : ¬ D ≤ q := fun h => hdq (hD.trans h)
        simp [h₁,h₂,hbq,hdq,hDq, lt_of_not_ge hdq]
    · have hdq : ¬ d ≤ q := fun h => hbq (hd.trans h)
      have hDq : ¬ D ≤ q := fun h => hdq (hD.trans h)
      simp [h₁,h₂,hbq,hdq,hDq]
  · simp [← and_assoc, h]

/-- The concrete prefix bound in one orientation. The inner count uses
the parent length, the middle mass uses the actual cut length, and the
same weighted absolute error controls the remote fluctuation and mean. -/
theorem signed_prefix_side (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (row : Sample n) (upper : Bool) {l t u y a b d D m U T E τ ℓ : ℝ}
    (hlt : l ≤ t) (htu : t ≤ u) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D)
    (hbuf : 8*(a+m) ≤ b) (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : ValidCDF F) (hw : Monotone w) (hlevel : ∀ t', |w t'-y| ≤ a)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hinner : innerCount upper (Ioc l u) (partnerBand upper y b d) b K row ≤ T)
    (hℓ : ∫ o in eligible upper (Ioc l t) (exterior upper y D),
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id ≤ ℓ)
    (hpop : |(∑ j : Fin H, n * ∫ o, cellScore upper (Ioc l t)
      (partnerBand upper y d D j) F w o ∂observationLaw μ id) - τ| ≤ E) :
    |(∑ i, cellScore upper (Ioc l t) (exterior upper y b) F w (row i)) - τ| ≤
      (64/49*m*T) + (11 * Real.sqrt (U*m*n*(3*M*(t-l))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2 * Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ)) + E := by
  let P := observationLaw μ id
  letI : IsProbabilityMeasure P := observationLaw_probability μ validCDF_id
  have ha := (abs_nonneg _).trans (hlevel 0)
  have hD := hb.trans_le (hbd.trans hdD)
  have hg : 0 < 7*D/8 := by positivity
  have hballBand (z A : ℝ) (k : ℕ) (hz : 0 ≤ z) (hA : A ≤ D)
      {v : ℝ} (hv : v ∈ partnerBand upper y z A k) : |F v-v| ≤ m := by
    apply hball
    have hq : 0 ≤ FG_GWC2.dyad z k := hz.trans (FG_GWC2.le_dyad hz k)
    cases upper
    · change v-y ∈ Ico (FG_GWC2.dyad z k) _ ∩ Iio A at hv
      rw [abs_of_nonneg (hq.trans hv.1.1)]
      exact hv.2.le.trans hA
    · change y-v ∈ Ico (FG_GWC2.dyad z k) _ ∩ Iio A at hv
      rw [abs_sub_comm, abs_of_nonneg (hq.trans hv.1.1)]
      exact hv.2.le.trans hA
  have hext : (exterior upper y D).OrdConnected := by
    cases upper
    · exact ordConnected_Ico
    · exact ordConnected_Ioc
  let lo := if upper then 0 else y+D-m
  let hi := if upper then y-D+m else 1
  have hband : ∀ v ∈ exterior upper y D, v ∈ Icc lo hi ∧ F v ∈ Icc lo hi := by
    have h₁ := hball (y+D) (by rw [add_sub_cancel_left, abs_of_pos hD])
    have h₂ := hball (y-D) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hD])
    cases upper
    · intro v hv
      change v ∈ Ico (y+D) 1 at hv
      exact remote_hull_above hF h₁ hv (hD₀.trans (by linarith [hv.1]))
    · intro v hv
      change v ∈ Ioc 0 (y-D) at hv
      exact remote_hull_below hF h₂ hv (by linarith [hv.2])
  have hgap : ∀ t', ∀ v ∈ Icc lo hi, 7*D/8 ≤ |w t'-v| := by
    intro t' v hv
    rcases abs_le.mp (hlevel t') with ⟨hw₁,hw₂⟩
    cases upper
    · change y+D-m ≤ v ∧ v ≤ 1 at hv
      rw [abs_sub_comm]
      exact (show 7*D/8 ≤ v-w t' by linarith [hv.1]).trans (le_abs_self _)
    · change 0 ≤ v ∧ v ≤ y-D+m at hv
      exact (show 7*D/8 ≤ w t'-v by linarith [hv.2]).trans (le_abs_self _)
  have hmean := remote_mean_le P n upper (S := Ioc l t) measurableSet_Ioc hext.measurableSet
    hF.1.measurable hw.measurable hg hgap hband
  have hside (z A : ℝ) :
      (∀ k, partnerBand upper y z A k ⊆ Icc (y+z*2^k) (y+2*(z*2^k))) ∨
      (∀ k, partnerBand upper y z A k ⊆ Icc (y-2*(z*2^k)) (y-z*2^k)) := by
    cases upper
    · exact Or.inl (partnerBand_side false y z A)
    · exact Or.inr (partnerBand_side true y z A)
  have hlen : hi-lo ≤ 1 := by cases upper <;> dsimp [lo,hi] <;> linarith
  have hlohi : lo ≤ hi := by cases upper <;> dsimp [lo,hi] <;> linarith
  have h := signed_levelset_side P row upper (Ioc_subset_Ioc_right htu)
    ordConnected_Ioc (partnerBand upper y b d) (partnerBand upper y d D)
    hF.1 hw hm hb hbd hbuf (mul_nonneg (by positivity) (sub_nonneg.mpr hlt)) hU hlevel
    (hside b d) (hside d D) (partnerBand_ordConnected upper y d D)
    (fun k _ v hv => hballBand b d k hb.le hdD hv)
    (fun k _ v hv => hballBand d D k (hb.le.trans hbd) le_rfl hv)
    (fun k _ => compact_partnerBand_mass μ hJ hμ hM₀ hM upper hlt Ioc_subset_Icc_self
      hlo hhi (by linarith) (hb.le.trans hbd) k)
    hrect hinner hext hg hlohi hlen hgap hband hpop hmean
  have heq :
      (∑ i, cellScore upper (Ioc l t) (exterior upper y b) F w (row i)) =
        (∑ j : Fin K, ∑ i, cellScore upper (Ioc l t) (partnerBand upper y b d j) F w (row i)) +
        (∑ j : Fin H, ∑ i, cellScore upper (Ioc l t) (partnerBand upper y d D j) F w (row i)) +
          ∑ i, cellScore upper (Ioc l t) (exterior upper y D) F w (row i) := by
    simp_rw [exterior_cell_partition upper _ F w hb.le hbd hdD K H hK hH,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  rw [heq]
  refine h.trans ?_
  let L := ∫ o in eligible upper (Ioc l t) (exterior upper y D),
    |F (visits upper o).2 - (visits upper o).2| ∂P
  change L ≤ ℓ at hℓ
  have hnℓ := mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg n)
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnℓ hU)
  have hA := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 by norm_num)
  have hB := mul_le_mul_of_nonneg_left hnℓ (show 0 ≤ ((7*D/8)^2)⁻¹ by positivity)
  have hC := mul_le_mul_of_nonneg_left hA (show 0 ≤ ((7*D/8)^2)⁻¹ by positivity)
  change _ + _ + ((7*D/8)^2)⁻¹ * (2*Real.sqrt (U*(n*L)) + 5*U) + E +
    ((7*D/8)^2)⁻¹*(n*L) ≤ _
  linarith

/-- The two centered orientations keep their population signs through
the addition. Only the combined signed population term needs a tilt bound. -/
theorem signed_prefix_both (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (row : Sample n) {l t u y a b d D m U T E ℓ : ℝ}
    (hlt : l ≤ t) (htu : t ≤ u) (hlo : y-a ≤ l) (hhi : t ≤ y+a)
    (hm : 0 ≤ m) (hb : 0 < b) (hbd : b ≤ d) (hdD : d ≤ D)
    (hbuf : 8*(a+m) ≤ b) (hD₀ : 0 < y-D) (hD₁ : y+D < 1)
    (K H : ℕ) (hK : d ≤ FG_GWC2.dyad b K) (hH : D ≤ FG_GWC2.dyad d H)
    {F w : ℝ → ℝ} (hF : ValidCDF F) (hw : Monotone w) (hlevel : ∀ t', |w t'-y| ≤ a)
    (hball : ∀ v, |v-y| ≤ D → |F v-v| ≤ m)
    (hU : 0 ≤ U) (hrect : EligibleCounts (observationLaw μ id) row U)
    (hinner : ∀ upper, innerCount upper (Ioc l u) (partnerBand upper y b d) b K row ≤ T)
    (hℓ : ∀ upper, ∫ o in eligible upper (Ioc l t) (exterior upper y D),
      |F (visits upper o).2 - (visits upper o).2| ∂observationLaw μ id ≤ ℓ)
    (τ : Bool → ℝ)
    (hpop : ∀ upper, |(∑ j : Fin H, n * ∫ o, cellScore upper (Ioc l t)
      (partnerBand upper y d D j) F w o ∂observationLaw μ id) - τ upper| ≤ E) :
    |exteriorCorrection row F w (Ioc l t) y b - (τ false + τ true)| ≤
      2 * ((64/49*m*T) + (11 * Real.sqrt (U*m*n*(3*M*(t-l))/d) + 18*U/d) +
        (((7*D/8)^2)⁻¹ * (2 * Real.sqrt (U*(n*ℓ)) + 5*U + n*ℓ)) + E) := by
  have h upper := signed_prefix_side μ hJ hμ hM₀ hM row upper hlt htu hlo hhi
    hm hb hbd hdD hbuf hD₀ hD₁ K H hK hH hF hw hlevel hball hU hrect
    (hinner upper) (hℓ upper) (hpop upper)
  unfold exteriorCorrection
  rw [Finset.sum_add_distrib]
  change |(∑ i, cellScore false _ (exterior false y b) F w (row i)) +
    (∑ i, cellScore true _ (exterior true y b) F w (row i)) - (τ false + τ true)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h false) (h true)).trans_eq (by ring))

#print axioms partnerBand_side
#print axioms exterior_cell_partition
#print axioms signed_prefix_side
#print axioms signed_prefix_both

end
end GW.LEANPEEL2
