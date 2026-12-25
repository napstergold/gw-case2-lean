import GW.LEANFULLB.FixedTruthRemoteCover
import GW.LEANFULLB.FixedTruthRemotePopulation
import GW.LEANFULLB.FixedTruthPartnerScore

/-! The remote fitted-minus-true middle score at the penalized cut in ESM S15.3. -/

open Function MeasureTheory Set
open Finset (range)
open scoped ENNReal

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts legalCells taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)

private def remoteAnchor (upper : Bool) (p : ℝ × ℝ) :=
  if upper then p.2 else p.1

private def remotePartner (upper : Bool) (p : ℝ × ℝ) :=
  if upper then p.1 else p.2

private noncomputable def remoteWeight (F : ℝ → ℝ) (a b : ℝ) (upper : Bool)
    (p : Fin 3 × (ℝ × ℝ)) : ℝ :=
  2*|F (remotePartner upper p.2)-remotePartner upper p.2|/(remoteShellDistance a b upper p.2)^2

/-- The score increase for a middle row whose block endpoint is the
one selected by `upper` and whose partner lies outside the window. -/
noncomputable def fixedTruthRemoteRowScore (F : ℝ → ℝ) (a b y ρ : ℝ) (upper : Bool)
    (c : Cell) : ℝ := by
  classical
  exact match c with
  | .inr (.inl p) =>
    if remoteAnchor upper p ∈ Ico a b ∧ remotePartner upper p ∉ Icc (y-ρ) (y+ρ) then
      blockRowScore (Ico a b) F c - blockRowScore (Ico a b) id c
    else 0
  | _ => 0

private theorem remote_gap_of_cut {a b y ρ : ℝ} (hρ : 0 < ρ)
    (ha : |a-y| ≤ 3*ρ/4) (hb : |b-y| ≤ 4*ρ/5)
    (hA : Ico a b ⊆ Icc (y-ρ) (y+ρ)) (upper : Bool) {p : ℝ × ℝ} (hp : p.1 < p.2)
    (hx : remoteAnchor upper p ∈ Ico a b) (hv : remotePartner upper p ∉ Icc (y-ρ) (y+ρ)) :
    ρ/5 ≤ remoteShellDistance a b upper p := by
  have hw := hA hx
  cases upper
  · change y-ρ ≤ p.1 ∧ p.1 ≤ y+ρ at hw
    change ρ/5 ≤ p.2-b
    have hv' : y+ρ < p.2 := lt_of_not_ge (fun h => hv ⟨hw.1.trans hp.le,h⟩)
    linarith [(abs_le.mp hb).2]
  · change y-ρ ≤ p.2 ∧ p.2 ≤ y+ρ at hw
    change ρ/5 ≤ a-p.1
    have hv' : p.1 < y-ρ := lt_of_not_ge (fun h => hv ⟨h,hp.le.trans hw.2⟩)
    linarith [(abs_le.mp ha).1]

private theorem remote_score_point {F : ℝ → ℝ} {a b E : ℝ} (upper : Bool) {p : ℝ × ℝ}
    (hp : p.1 < p.2) (hx : remoteAnchor upper p ∈ Ico a b)
    (hd : 0 < remoteShellDistance a b upper p) (hgap : 4*E ≤ remoteShellDistance a b upper p)
    (he₁ : |F p.1-p.1| ≤ E) (he₂ : |F p.2-p.2| ≤ E)
    (he : 0 ≤ F (remoteAnchor upper p)-remoteAnchor upper p) :
    blockRowScore (Ico a b) F (.inr (.inl p)) - blockRowScore (Ico a b) id (.inr (.inl p)) ≤
      remoteWeight F a b upper (1,p) := by
  have hle {d g N : ℝ} (hd : 0 < d) (h : d ≤ g) (hN : 0 ≤ N) : N/g^2 ≤ N/d^2 :=
    div_le_div_of_nonneg_left hN (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le h _)
  cases upper
  · change p.1 ∈ Ico a b at hx
    change 0 < p.2-b at hd
    change 4*E ≤ p.2-b at hgap
    have hnot : p.2 ∉ Ico a b := fun h => by linarith [h.2]
    have hdist : p.2-b ≤ p.2-p.1 := by linarith [hx.2]
    have h := fixed_truth_far_partner he₁ he₂ he (show 4*E ≤ |p.1-p.2| by
      rw [abs_of_neg (sub_neg.mpr hp)]; linarith) hp.ne
    simp only [if_neg (not_lt_of_ge hp.le)] at h
    change _ ≤ 2*|F p.2-p.2|/(p.2-b)^2
    simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hx,
      indicator_of_not_mem hnot, zero_sub, LEANMIX.cellMass, id_eq, neg_div]
    rw [neg_sub_neg]
    exact h.trans (hle hd hdist (by positivity))
  · change p.2 ∈ Ico a b at hx
    change 0 < a-p.1 at hd
    change 4*E ≤ a-p.1 at hgap
    have hnot : p.1 ∉ Ico a b := fun h => by linarith [h.1]
    have hdist : a-p.1 ≤ p.2-p.1 := by linarith [hx.1]
    have h := fixed_truth_far_partner he₂ he₁ he (show 4*E ≤ |p.2-p.1| by
      rw [abs_of_pos (sub_pos.mpr hp)]; linarith) hp.ne'
    simp only [if_pos hp] at h
    change _ ≤ 2*|F p.1-p.1|/(a-p.1)^2
    simp only [blockRowScore, cellSlope, blockDirection, indicator_of_mem hx,
      indicator_of_not_mem hnot, sub_zero, LEANMIX.cellMass, id_eq]
    exact h.trans (hle hd hdist (by positivity))

private def emptyRemoteRectangle : TaggedRectangle 3 where
  tag := 1
  a := 0
  b := 0
  c := 0
  d := 0
  ha := by simp
  hb := by simp
  hc := by simp
  hd := by simp
  region := ∅
  measurable_region := MeasurableSet.empty
  inner := by simp
  outer := empty_subset _

/-- The remote part of the actual fitted-minus-true block score, in
either orientation. The finite-sample conditions are those used at the
penalized cut, with the width and the coarse error both small against
the window radius. -/
theorem fixed_truth_remote_cut_score {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    [IsFiniteMeasure (cellLaw μ)] {n : ℕ} {row : Rows Cell n}
    (hrect : RectangleCounts μ row) (hrow : ∀ i, row i ∈ legalCells)
    {F : ℝ → ℝ} (hF : Monotone F) (hunit : ∀ x ∈ Icc 0 1, F x ∈ Icc 0 1)
    {y K ρ a b E : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b)
    (hacut : |a-y| ≤ 3*ρ/4) (hbcut : |b-y| ≤ 4*ρ/5) (hlen : b-a ≤ ρ/5)
    (hE : 4*E ≤ ρ/5) (herr : ∀ x ∈ Icc 0 1, |F x-x| ≤ E)
    (hfit : ∀ x ∈ Ico a b, 0 ≤ F x-x)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) (upper : Bool) :
    let u := 20*Real.log ((n : ℝ)+1)
    (∑ i, fixedTruthRemoteRowScore F a b y ρ upper (row i)) ≤
      144*Real.sqrt (24*K*(b-a)*n*u) + 120*u/(ρ/5) +
      (n : ℝ)*(48*K*(b-a)*(∫ v in Icc (0 : ℝ) 1, |F v-v|)) := by
  classical
  dsimp only
  set s := ρ/5 with hsdef
  have hs : 0 < s := by positivity
  have hℓ : 0 ≤ b-a := sub_nonneg.mpr hab
  have hA x (hx : x ∈ Ico a b) : |x-y| ≤ ρ := by
    exact abs_le.mpr ⟨by linarith [hx.1,(abs_le.mp hacut).1],
      by linarith [hx.2,(abs_le.mp hbcut).2]⟩
  have hAw : Ico a b ⊆ Icc (y-ρ) (y+ρ) := by
    intro x hx
    obtain ⟨hl,hr⟩ := abs_le.mp (hA x hx)
    exact ⟨by linarith,by linarith⟩
  let w := remoteWeight F a b upper
  let M := (cellLaw μ).map taggedCell
  let u := 20*Real.log ((n : ℝ)+1)
  let Q := 144*Real.sqrt (24*K*(b-a)*n*u) + 120*u/s
  obtain ⟨k,hwidth,hcover,hdisj⟩ := fixed_truth_remote_cut_cover hs ha hb upper
  let R (j : ℕ) := if hj : j ∈ range k then
    fixedTruthRemoteRectangle ha hb (show 0 < s*2^j by positivity) upper (hwidth j hj)
    else emptyRemoteRectangle
  have hR j (hj : j ∈ range k) :
      R j = fixedTruthRemoteRectangle ha hb (show 0 < s*2^j by positivity) upper (hwidth j hj) :=
    dif_pos hj
  have hgeom j (hj : j ∈ range k) := fixed_truth_remote_rectangle_geometry ha hb
    (show 0 < s*2^j by positivity) upper (hwidth j hj)
    (hlen.trans (le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num)))) hA
  have hreg j (hj : j ∈ range k) (p : ℝ × ℝ) :
      p ∈ (R j).region ↔ remoteAnchor upper p ∈ Ico a b ∧
        remotePartner upper p ∈ Icc 0 1 ∧ remoteShellDistance a b upper p ∈ Ico (s*2^j) (2*(s*2^j)) := by
    rw [hR j hj]
    exact fixed_truth_remote_rectangle_region ha hb
      (show 0 < s*2^j by positivity) upper (hwidth j hj) p
  have htag j (hj : j ∈ range k) : (R j).tag = 1 := by rw [hR j hj]; exact (hgeom j hj).1
  have hdis : Set.Pairwise (↑(range k)) (Disjoint on (fun j => (R j).event)) := by
    intro i hi j hj hij
    change Disjoint (R i).event (R j).event
    rw [disjoint_left]
    intro p hp hp'
    exact (disjoint_left.mp (hdisj i hi j hj hij)) (by simpa only [hR i hi] using hp.2)
      (by simpa only [hR j hj] using hp'.2)
  have hw₀ p : 0 ≤ w p := by dsimp [w, remoteWeight]; positivity
  have hrows : (∑ i, fixedTruthRemoteRowScore F a b y ρ upper (row i)) ≤
      ∑ j ∈ range k, ∑ i, (R j).event.indicator w (taggedCell (row i)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have hi := hrow i
    generalize row i = c at hi ⊢
    have hnonneg : 0 ≤ ∑ j ∈ range k, (R j).event.indicator w (taggedCell c) :=
      Finset.sum_nonneg (fun _ _ => indicator_nonneg (fun p _ => hw₀ p) _)
    rcases c with t | p | t
    · exact hnonneg
    · by_cases h : remoteAnchor upper p ∈ Ico a b ∧ remotePartner upper p ∉ Icc (y-ρ) (y+ρ)
      · rw [fixedTruthRemoteRowScore, if_pos h]
        have hlegal : p ∈ orderedTriangle 0 1 := hi
        have h₁ := Ioo_subset_Icc_self hlegal.1
        have h₂ := Ioo_subset_Icc_self hlegal.2.1
        have hv : remotePartner upper p ∈ Icc 0 1 := by cases upper <;> assumption
        have hd := remote_gap_of_cut hρ hacut hbcut hAw upper hlegal.2.2 h.1 h.2
        obtain ⟨j,hj,hp⟩ := hcover p h.1 hv hd
        have hevent : taggedCell (.inr (.inl p)) ∈ (R j).event := by
          rw [hR j hj]
          exact ⟨by simpa only [hR j hj] using (htag j hj).symm, hp⟩
        calc
          _ ≤ w (taggedCell (.inr (.inl p))) :=
            remote_score_point upper hlegal.2.2 h.1 (hs.trans_le hd) (hE.trans hd)
              (herr _ h₁) (herr _ h₂) (hfit _ h.1)
          _ = (R j).event.indicator w (taggedCell (.inr (.inl p))) :=
            (indicator_of_mem hevent _).symm
          _ ≤ _ := Finset.single_le_sum (f := fun l =>
            (R l).event.indicator w (taggedCell (.inr (.inl p))))
              (fun _ _ => indicator_nonneg (fun z _ => hw₀ z) _) hj
      · rw [fixedTruthRemoteRowScore, if_neg h]
        exact hnonneg
    · exact hnonneg
  have hreach : remoteShellReach a b upper ≤ 1 := by cases upper <;> dsimp [remoteShellReach] <;> linarith [ha.2,hb.1]
  have hcenter := fixed_truth_remote_shell_weighted_sum (E := E) (F := F) hμ hrect hK hρ.le hℓ hs zero_le_one
    (by linarith) (show E ≤ s by linarith) hdensity R upper
    (fun j hj => (hwidth j hj).trans hreach) htag
    (fun j hj => by rw [hR j hj]; exact (hgeom j hj).2.1)
    (fun j hj p hp => by
      rw [hR j hj] at hp
      exact ((hgeom j hj).2.2.2.2 p hp.1).1)
    (fun j hj p hp => by
      rw [hR j hj] at hp
      exact ((hgeom j hj).2.2.2.2 p hp.1).2)
    (fun j hj => by rw [hR j hj]; exact (hgeom j hj).2.2.1)
    (c := if upper then a else b)
    (fun j hj v hv => by
      rw [hR j hj] at hv
      have hsep := (hgeom j hj).2.2.2.1 v hv
      cases upper <;> exact hsep) hF herr
  have hcenter' : (∑ j ∈ range k, |(∑ i, (R j).event.indicator w (taggedCell (row i))) -
      n*(∫ p in (R j).event, w p ∂M)|) ≤ Q := by
    dsimp only at hcenter
    rw [Real.sqrt_one, mul_one] at hcenter
    cases upper <;> exact hcenter

  let S := ⋃ j ∈ range k, (R j).region
  have hS : MeasurableSet S := Finset.measurableSet_biUnion _ (fun j _ => (R j).measurable_region)
  have hevents : (⋃ j ∈ range k, (R j).event) = {(1 : Fin 3)} ×ˢ S := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj,ht,hp⟩ := mem_iUnion₂.mp hp
      exact ⟨by simpa only [htag j hj] using ht, mem_iUnion₂.mpr ⟨j,hj,hp⟩⟩
    · rintro ⟨ht,hp⟩
      obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨j,hj,by simpa only [htag j hj] using ht,hp⟩
  have hwm : Measurable w := by
    cases upper
    · exact (measurable_const.mul ((hF.measurable.comp
        (measurable_snd.comp measurable_snd)).sub (measurable_snd.comp measurable_snd)).abs).div
        (((measurable_snd.comp measurable_snd).sub measurable_const).pow_const _)
    · exact (measurable_const.mul ((hF.measurable.comp
        (measurable_fst.comp measurable_snd)).sub (measurable_fst.comp measurable_snd)).abs).div
        ((measurable_const.sub (measurable_fst.comp measurable_snd)).pow_const _)
  have hm j : MeasurableSet (R j).event := (measurableSet_singleton _).prod (R j).measurable_region
  have hi j (hj : j ∈ range k) : IntegrableOn w (R j).event M := by
    letI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ _
    letI : IsFiniteMeasure (M.restrict (R j).event) := inferInstance
    refine (integrable_const (2*E/s^2 : ℝ)).mono' hwm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := M) (hm j)] with p hp
    obtain ⟨_,hv,hd⟩ := (hreg j hj p.2).mp hp.2
    have hdist : s ≤ remoteShellDistance a b upper p.2 :=
      (le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))).trans hd.1
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ p)]
    change 2*|F (remotePartner upper p.2)-remotePartner upper p.2|/(remoteShellDistance a b upper p.2)^2 ≤ _
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (herr _ hv) (by norm_num))
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by
        have := (abs_nonneg _).trans (herr _ hv)
        positivity) (sq_pos_of_pos hs) (pow_le_pow_left₀ hs.le hdist _))
  have hpop := fixed_truth_remote_population_cost hμ hK hab hdensity upper hS
    (fun p hp => by
      obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp.1
      exact Ico_subset_Icc_self ((hreg j hj p).mp hp).1)
    (c := if upper then a else b)
    (fun p hp => by
      obtain ⟨j,hj,hp⟩ := mem_iUnion₂.mp hp.1
      have h := (hreg j hj p).mp hp
      have hsd : s ≤ s*2^j := le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num))
      have hnear := hA _ h.1
      rw [hR j hj] at hp
      have hfar := ((hgeom j hj).2.2.2.2 p hp).2
      have hDist := h.2.2.1
      cases upper <;> dsimp [remoteShellDistance, remoteAnchor] at hnear hDist ⊢ <;> constructor <;> linarith)
    hF hunit n
  have hpop' : (∫ p in {(1 : Fin 3)} ×ˢ S, w p ∂((n : ℝ≥0∞) • M)) ≤
      (n : ℝ)*(48*K*(b-a)*(∫ v in Icc (0 : ℝ) 1, |F v-v|)) := by
    cases upper <;> exact hpop
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    ← hevents, integral_finset_biUnion (range k) (fun j _ => hm j) hdis hi, Finset.mul_sum] at hpop'
  have hsum : (∑ j ∈ range k, ∑ i, (R j).event.indicator w (taggedCell (row i))) ≤
      Q + (n : ℝ)*(48*K*(b-a)*(∫ v in Icc (0 : ℝ) 1, |F v-v|)) := by
    calc
      _ ≤ ∑ j ∈ range k, (|(∑ i, (R j).event.indicator w (taggedCell (row i))) -
          n*(∫ p in (R j).event, w p ∂M)| + n*(∫ p in (R j).event, w p ∂M)) := by
        apply Finset.sum_le_sum
        intro j _
        linarith [le_abs_self ((∑ i, (R j).event.indicator w (taggedCell (row i))) -
          n*(∫ p in (R j).event, w p ∂M))]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hcenter' hpop'
  exact hrows.trans hsum

#print axioms fixed_truth_remote_cut_score

end GW.LEANFULLB
