import GW.LEANFULLB.FixedTruthShellSums
import GW.LEANFULLB.FixedTruthPartnerScore
import GW.LEANFULLB.FixedTruthCounts

/-! Apply the nearby shell counts to the ordinary fitted likelihood scores. -/

open Set

namespace GW.LEANFULLB

open LEANMIX LEANG1
open LEANFULLA (RectangleCounts legalCells taggedCell)
open LEANEMP2 (TaggedRectangle)

private theorem trimmed_interval_sandwich {l r c d : ℝ} (hlr : l ≤ r) :
    Ioo (projIcc l r hlr c : ℝ) (projIcc l r hlr d : ℝ) ⊆ Icc l r ∩ Icc c d ∧
    Icc l r ∩ Icc c d ⊆ Icc (projIcc l r hlr c : ℝ) (projIcc l r hlr d : ℝ) := by
  simp only [coe_projIcc]
  constructor
  · intro x hx
    rcases hx with ⟨hx₁, hx₂⟩
    have hxl : l < x := (le_max_left _ _).trans_lt hx₁
    have hxr : x < r := hx₂.trans_le (max_le hlr (min_le_left _ _))
    have hxc : c ≤ x := by
      by_contra! h
      exact (not_lt_of_ge (le_min hxr.le h.le)) ((le_max_right _ _).trans_lt hx₁)
    have hxd : x ≤ d := by
      by_contra! h
      exact (not_lt_of_ge (max_le hxl.le ((min_le_right _ _).trans h.le))) hx₂
    exact ⟨⟨hxl.le, hxr.le⟩, hxc, hxd⟩
  · rintro x ⟨⟨hxl,hxr⟩,hxc,hxd⟩
    exact ⟨max_le hxl ((min_le_right _ _).trans hxc),
      (le_min hxr hxd).trans (le_max_right _ _)⟩

private theorem trimmed_interval_width {l r c d : ℝ} (hlr : l ≤ r) (hcd : c ≤ d) :
    (projIcc l r hlr d : ℝ) - (projIcc l r hlr c : ℝ) ≤ d-c := by
  have h := (LipschitzWith.projIcc hlr).dist_le_mul d c
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hcd)] using (le_abs_self _).trans h

/-- A middle-mark shell trimmed to the closed window `[l,r]`. Closed
shell boundaries allow a row on a boundary to be counted in both bounds. -/
noncomputable def fixedTruthTrimmedShell {a b l r : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (hlr : l ≤ r)
    (D : ℝ) (upper : Bool) : TaggedRectangle 3 := by
  let c := if upper then a-2*D else b+D
  let d := if upper then a-D else b+2*D
  let lo := projIcc l r hlr c
  let hi := projIcc l r hlr d
  have hlo : (lo : ℝ) ∈ Icc 0 1 := ⟨hl.1.trans lo.2.1, lo.2.2.trans hr.2⟩
  have hhi : (hi : ℝ) ∈ Icc 0 1 := ⟨hl.1.trans hi.2.1, hi.2.2.trans hr.2⟩
  let S := Icc l r ∩ Icc c d
  have hm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hs := trimmed_interval_sandwich (c := c) (d := d) hlr
  cases upper
  · exact ⟨1,a,b,lo,hi,ha,hb,hlo,hhi,Ico a b ×ˢ S,measurableSet_Ico.prod hm,
      prod_mono Ioo_subset_Ico_self hs.1,prod_mono Ico_subset_Icc_self hs.2⟩
  · exact ⟨1,lo,hi,a,b,hlo,hhi,ha,hb,S ×ˢ Ico a b,hm.prod measurableSet_Ico,
      prod_mono hs.1 Ioo_subset_Ico_self,prod_mono hs.2 Ico_subset_Icc_self⟩

theorem fixed_truth_trimmed_shell_geometry {a b y w D : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hl : y-w ∈ Icc 0 1) (hr : y+w ∈ Icc 0 1)
    (hw : 0 ≤ w) (hA : Ico a b ⊆ Icc (y-w) (y+w)) (hD : 0 ≤ D)
    (hlen : b-a ≤ D) (upper : Bool) :
    let R := fixedTruthTrimmedShell ha hb hl hr (by linarith) D upper
    R.tag = 1 ∧
    (if upper then R.b-R.a ≤ D ∧ R.d-R.c ≤ b-a
      else R.b-R.a ≤ b-a ∧ R.d-R.c ≤ D) ∧
    (∀ p ∈ R.region, |(if upper then p.2 else p.1)-y| ≤ w ∧
      p.2-p.1 ∈ Icc D (3*D)) := by
  cases upper
  · dsimp [fixedTruthTrimmedShell]
    refine ⟨rfl, ⟨le_rfl, ?_⟩, ?_⟩
    · have h := trimmed_interval_width (l := y-w) (r := y+w)
        (c := b+D) (d := b+2*D) (by linarith) (by linarith)
      linarith
    · rintro ⟨x,v⟩ ⟨hx,_,hv⟩
      obtain ⟨hlx,hrx⟩ := hA hx
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        ⟨by linarith [hx.2,hv.1], by linarith [hx.1,hv.2]⟩⟩
  · dsimp [fixedTruthTrimmedShell]
    refine ⟨rfl, ⟨?_, le_rfl⟩, ?_⟩
    · have h := trimmed_interval_width (l := y-w) (r := y+w)
        (c := a-2*D) (d := a-D) (by linarith) (by linarith)
      linarith
    · rintro ⟨v,x⟩ ⟨⟨_,hv⟩,hx⟩
      obtain ⟨hlx,hrx⟩ := hA hx
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
        ⟨by linarith [hx.1,hv.2], by linarith [hx.2,hv.1]⟩⟩

#print axioms fixed_truth_trimmed_shell_geometry

/-- The score increase contributed by a nearby middle row in the given
orientation. The short-gap event separates its two endpoints from each other. -/
noncomputable def fixedTruthNearRowScore (F : ℝ → ℝ) (a ℓ y ρ : ℝ) (upper : Bool)
    (c : Cell) : ℝ := by
  classical
  exact match c with
  | .inr (.inl p) =>
    if (if upper then p.2 ∈ Ico a (a+ℓ) ∧ p.1 ∈ Icc (y-ρ) (y+ρ)
        else p.1 ∈ Ico a (a+ℓ) ∧ p.2 ∈ Icc (y-ρ) (y+ρ)) then
      blockRowScore (Ico a (a+ℓ)) F c - blockRowScore (Ico a (a+ℓ)) id c
    else 0
  | _ => 0

private theorem near_weight_le {ℓ q D d : ℝ} (hℓ : 0 ≤ ℓ) (hq : 0 ≤ q)
    (hD : 0 < D) (hd : D ≤ d) :
    4*(ℓ/d^2+q/d) ≤ 4*(ℓ/D^2+q/D) := by
  have hs : D^2 ≤ d^2 :=
    pow_le_pow_left₀ hD.le hd _
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_left hℓ (by positivity) hs)
      (div_le_div_of_nonneg_left hq hD hd)) (by norm_num)

/-- Both orientations of the nearby score use the same dyadic cover.
The rectangle counts bound the sum of the actual score differences on
the short-gap event, including partners on the edge of the window. -/
theorem fixed_truth_near_middle_score {μ : Design} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hμ : MixedSmooth μ s₀ s₁ J) {n : ℕ} {row : Rows Cell n}
    (hrect : RectangleCounts μ row) (hrow : ∀ i, row i ∈ legalCells)
    {F : ℝ → ℝ} (hF : Monotone F) (hpos : ∀ i, 0 < cellMass F (row i))
    {y K δ ρ a ℓ q : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hℓδ : ℓ ≤ δ) (hq : q ∈ Icc 0 (1/2))
    (hl : y-ρ ∈ Icc 0 1) (hr : y+ρ ∈ Icc 0 1)
    (ha : a ∈ Icc (y-ρ) (y+ρ)) (hb : a+ℓ ∈ Icc (y-ρ) (y+ρ))
    (hshort : ∀ i, row i ∉ fixedTruthShortCells y ρ (4*δ))
    (hfit : ∀ x ∈ Ico a (a+ℓ), F a-a-ℓ ≤ F x-x)
    (hpartner : ∀ v ∈ fixedTruthGrid row, |v-y| ≤ ρ → F v-v ≤ F a-a+q*|v-a|)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1))) :
    ∃ k : ℕ, ((k : ℝ)-1)*Real.log 2 ≤ Real.log ((2*ρ)/(2*δ)) ∧
      ∀ upper : Bool, let u := 20*Real.log ((n : ℝ)+1)
        let N := 12*K*n
        (∑ i, fixedTruthNearRowScore F a ℓ y ρ upper (row i)) ≤
          8*N*ℓ^2*(2*ρ)*k+16*N*ℓ*(2*ρ)^2*q+48*u*ℓ/(2*δ)^2+48*u*q/(2*δ) := by
  classical
  have hρ : 0 < ρ := hδ.trans_le hδρ
  have hspan : Icc (y-ρ) (y+ρ) ⊆ Icc 0 1 :=
    fun _ hx => ⟨hl.1.trans hx.1, hx.2.trans hr.2⟩
  have hA : Ico a (a+ℓ) ⊆ Icc (y-ρ) (y+ρ) :=
    fun _ hx => ⟨ha.1.trans hx.1, hx.2.le.trans hb.2⟩
  obtain ⟨k,hwidth,hcover,hlog⟩ := fixed_truth_dyadic_cover
    (show 0 < 2*δ by positivity) (show 2*δ ≤ 2*ρ by linarith)
  refine ⟨k,hlog,?_⟩
  intro upper
  dsimp only
  let D (j : ℕ) := (2*δ)*2^j
  let W (j : ℕ) := 4*(ℓ/(D j)^2+q/D j)
  let R (j : ℕ) := fixedTruthTrimmedShell (hspan ha) (hspan hb) hl hr
    (by linarith) (D j) upper
  let C (j : ℕ) (c : Cell) := (R j).event.indicator (fun _ => (1 : ℝ)) (taggedCell c)
  have hD j : 0 < D j := by dsimp [D]; positivity
  have hDδ j : 2*δ ≤ D j :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hDℓ j : (a+ℓ)-a ≤ D j := by linarith [hDδ j]
  have hW j : 0 ≤ W j := by
    exact mul_nonneg (by norm_num) (add_nonneg (div_nonneg hℓ (sq_nonneg _))
      (div_nonneg hq.1 (hD j).le))
  have hc j c : 0 ≤ W j*C j c := mul_nonneg (hW j)
    (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hgeom j := fixed_truth_trimmed_shell_geometry (hspan ha) (hspan hb)
    hl hr hρ.le hA (hD j).le (hDℓ j) upper
  have hsum := fixed_truth_near_rectangles_score_sum hμ hrect hK
    (show 0 < 2*δ by positivity) (show 0 ≤ 2*ρ by positivity) hℓ hq.1 hdensity R upper hwidth
    (fun j _ => (hgeom j).1)
    (fun j _ => by simpa only [add_sub_cancel_left] using (hgeom j).2.1)
    (fun j _ p hp => ((hgeom j).2.2 p hp.1).1.trans (by linarith))
    (fun j _ p hp => ((hgeom j).2.2 p hp.1).2.2)
  refine le_trans ?_ hsum
  change (∑ i, fixedTruthNearRowScore F a ℓ y ρ upper (row i)) ≤
    ∑ j ∈ Finset.range k, W j*(∑ i, C j (row i))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have hi := hrow i
  have hs := hshort i
  have hp := hpos i
  have hg := fixed_truth_endpoints_subset_grid row i
  generalize row i = c at hi hs hp hg ⊢
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range k, W j*C j c :=
    Finset.sum_nonneg (fun j _ => hc j c)
  rcases c with t | ⟨t,u⟩ | u
  · exact hnonneg
  · have htu : t < u := hi.2.2
    have hlong (hw : t ∈ Icc (y-ρ) (y+ρ) ∨ u ∈ Icc (y-ρ) (y+ρ)) : 4*δ < u-t := by
      by_contra! hh
      exact hs ⟨.inl (t,u), ⟨(t,u), ⟨⟨sub_nonneg.mpr htu.le,hh⟩,hw⟩,rfl⟩,rfl⟩
    cases upper
    · by_cases h : t ∈ Ico a (a+ℓ) ∧ u ∈ Icc (y-ρ) (y+ρ)
      · obtain ⟨ht,hu⟩ := h
        have hbig := hlong (Or.inr hu)
        obtain ⟨j,hj,hband⟩ := hcover (u-(a+ℓ)) ⟨by linarith [ht.1], by linarith [hu.2,hb.1]⟩
        change u-(a+ℓ) ∈ Ico (D j) (2*D j) at hband
        have hd : D j ≤ u-t := by linarith [hband.1,ht.2]
        have hevent : taggedCell (.inr (.inl (t,u))) ∈ (R j).event := by
          change (1 : Fin 3) ∈ ({1} : Set (Fin 3)) ∧
            t ∈ Ico a (a+ℓ) ∧ u ∈ Icc (y-ρ) (y+ρ) ∧ u ∈ Icc (a+ℓ+D j) (a+ℓ+2*D j)
          exact ⟨rfl,ht,hu,by linarith [hband.1],by linarith [hband.2]⟩
        have hpoint := fixed_truth_local_lower_partner ht (show a+ℓ ≤ u by linarith [hband.1,hD j])
          hq htu (hfit t ht) (hpartner u (hg (by simp [cellEndpoints]))
            (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)) hp
        simp only [fixedTruthNearRowScore, Bool.false_eq_true, if_false]
        rw [if_pos ⟨ht,hu⟩]
        calc
          _ ≤ W j := hpoint.trans (near_weight_le hℓ hq.1 (hD j) hd)
          _ = W j*C j (.inr (.inl (t,u))) := by simp [C, indicator_of_mem hevent]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hc j _) hj
      · simpa only [fixedTruthNearRowScore, Bool.false_eq_true, if_false, if_neg h] using hnonneg
    · by_cases h : u ∈ Ico a (a+ℓ) ∧ t ∈ Icc (y-ρ) (y+ρ)
      · obtain ⟨hu,ht⟩ := h
        have hbig := hlong (Or.inl ht)
        obtain ⟨j,hj,hband⟩ := hcover (a-t) ⟨by linarith [hu.2], by linarith [ht.1,ha.2]⟩
        change a-t ∈ Ico (D j) (2*D j) at hband
        have hd : D j ≤ u-t := by linarith [hband.1,hu.1]
        have hevent : taggedCell (.inr (.inl (t,u))) ∈ (R j).event := by
          change (1 : Fin 3) ∈ ({1} : Set (Fin 3)) ∧
            (t ∈ Icc (y-ρ) (y+ρ) ∧ t ∈ Icc (a-2*D j) (a-D j)) ∧ u ∈ Ico a (a+ℓ)
          exact ⟨rfl,⟨ht,by linarith [hband.2],by linarith [hband.1]⟩,hu⟩
        have hpoint := fixed_truth_local_upper_partner hF hu (show t < a by linarith [hband.1,hD j])
          hq (show 2*ℓ ≤ u-t by linarith) (hpartner t (hg (by simp [cellEndpoints]))
            (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))
        simp only [fixedTruthNearRowScore, if_true]
        rw [if_pos ⟨hu,ht⟩]
        calc
          _ ≤ W j := hpoint.trans (near_weight_le hℓ hq.1 (hD j) hd)
          _ = W j*C j (.inr (.inl (t,u))) := by simp [C, indicator_of_mem hevent]
          _ ≤ _ := Finset.single_le_sum (fun j _ => hc j _) hj
      · simpa only [fixedTruthNearRowScore, if_true, if_neg h] using hnonneg
  · exact hnonneg

#print axioms fixed_truth_near_middle_score

end GW.LEANFULLB
