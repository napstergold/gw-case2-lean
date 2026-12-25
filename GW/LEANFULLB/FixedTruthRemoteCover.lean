import GW.LEANFULLB.FixedTruthRemoteSum

/-! Disjoint dyadic rectangles for partners separated from the comparison block. -/

open Set
open Finset (range)

namespace GW.LEANFULLB

open LEANEMP2 (TaggedRectangle)

/-- The partner coordinate, the distance from the corresponding block end,
and the largest possible distance for a partner in the unit interval. -/
def remoteShellDistance (a b : ℝ) (upper : Bool) (p : ℝ × ℝ) : ℝ :=
  if upper then a-p.1 else p.2-b

def remoteShellReach (a b : ℝ) (upper : Bool) : ℝ :=
  if upper then a else 1-b

/-- Clip the partner interval to the support. Half-open bands make the
shells disjoint even if a sample visit lies on a dyadic boundary. -/
noncomputable def fixedTruthRemoteRectangle {a b D : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hD : 0 < D) (upper : Bool)
    (hreach : D ≤ remoteShellReach a b upper) : TaggedRectangle 3 := by
  cases upper
  · change D ≤ 1-b at hreach
    have hl : b+D ∈ Icc 0 1 := ⟨by linarith [hb.1], by linarith⟩
    have hr : min 1 (b+2*D) ∈ Icc 0 1 :=
      ⟨le_min (by norm_num) (by linarith [hb.1]), min_le_left _ _⟩
    refine ⟨1,a,b,b+D,min 1 (b+2*D),ha,hb,hl,hr,
      Ico a b ×ˢ (Icc 0 1 ∩ Ico (b+D) (b+2*D)),
      measurableSet_Ico.prod (measurableSet_Icc.inter measurableSet_Ico), ?_, ?_⟩
    · rintro p ⟨hx,hv⟩
      exact ⟨Ioo_subset_Ico_self hx, ⟨by linarith [hv.1,hl.1],
        hv.2.le.trans (min_le_left _ _)⟩, hv.1.le, hv.2.trans_le (min_le_right _ _)⟩
    · rintro p ⟨hx,hv,hband⟩
      exact ⟨Ico_subset_Icc_self hx, hband.1, le_min hv.2 hband.2.le⟩
  · change D ≤ a at hreach
    have hl : max 0 (a-2*D) ∈ Icc 0 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ha.2])⟩
    have hr : a-D ∈ Icc 0 1 := ⟨by linarith, by linarith [ha.2]⟩
    refine ⟨1,max 0 (a-2*D),a-D,a,b,hl,hr,ha,hb,
      (Icc 0 1 ∩ Ioc (a-2*D) (a-D)) ×ˢ Ico a b,
      (measurableSet_Icc.inter measurableSet_Ioc).prod measurableSet_Ico, ?_, ?_⟩
    · rintro p ⟨hv,hx⟩
      exact ⟨⟨⟨(le_max_left _ _).trans hv.1.le, hv.2.le.trans hr.2⟩,
        (le_max_right _ _).trans_lt hv.1, hv.2.le⟩, Ioo_subset_Ico_self hx⟩
    · rintro p ⟨⟨hv,hband⟩,hx⟩
      exact ⟨⟨max_le hv.1 hband.1.le, hband.2⟩, Ico_subset_Icc_self hx⟩

theorem fixed_truth_remote_rectangle_region {a b D : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hD : 0 < D) (upper : Bool)
    (hreach : D ≤ remoteShellReach a b upper) (p : ℝ × ℝ) :
    p ∈ (fixedTruthRemoteRectangle ha hb hD upper hreach).region ↔
      (if upper then p.2 else p.1) ∈ Ico a b ∧
      (if upper then p.1 else p.2) ∈ Icc 0 1 ∧
      remoteShellDistance a b upper p ∈ Ico D (2*D) := by
  cases upper
  · simp only [fixedTruthRemoteRectangle, remoteShellDistance, Bool.false_eq_true, if_false,
      mem_prod, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨hx,hv,h₁,h₂⟩
      exact ⟨hx,hv,by linarith,by linarith⟩
    · rintro ⟨hx,hv,h₁,h₂⟩
      exact ⟨hx,hv,by linarith,by linarith⟩
  · simp only [fixedTruthRemoteRectangle, remoteShellDistance, if_true, mem_prod, mem_inter_iff,
      mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hv,h₁,h₂⟩,hx⟩
      exact ⟨hx,hv,by linarith,by linarith⟩
    · rintro ⟨hx,hv,h₁,h₂⟩
      exact ⟨⟨hv,by linarith,by linarith⟩,hx⟩

theorem fixed_truth_remote_rectangle_geometry {a b y ρ D : ℝ} (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (hD : 0 < D) (upper : Bool)
    (hreach : D ≤ remoteShellReach a b upper) (hlen : b-a ≤ D)
    (hA : ∀ x ∈ Ico a b, |x-y| ≤ ρ) :
    let R := fixedTruthRemoteRectangle ha hb hD upper hreach
    R.tag = 1 ∧
    (if upper then R.b-R.a ≤ D ∧ R.d-R.c ≤ b-a
      else R.b-R.a ≤ b-a ∧ R.d-R.c ≤ D) ∧
    (if upper then R.a else R.c) ≤ (if upper then R.b else R.d) ∧
    (∀ v ∈ Icc (if upper then R.a else R.c) (if upper then R.b else R.d),
      D ≤ if upper then a-v else v-b) ∧
    (∀ p ∈ R.region, |(if upper then p.2 else p.1)-y| ≤ ρ ∧ p.2-p.1 ≤ 3*D) := by
  dsimp only
  have hregion p hp := (fixed_truth_remote_rectangle_region ha hb hD upper hreach p).mp hp
  cases upper
  · change D ≤ 1-b at hreach
    refine ⟨rfl, ⟨le_rfl,?_⟩, ?_, ?_, ?_⟩
    · change min 1 (b+2*D)-(b+D) ≤ D
      linarith [min_le_right (1 : ℝ) (b+2*D)]
    · change b+D ≤ min 1 (b+2*D)
      exact le_min (by linarith) (by linarith)
    · intro v hv
      change b+D ≤ v ∧ v ≤ min 1 (b+2*D) at hv
      change D ≤ v-b
      linarith [hv.1]
    · intro p hp
      obtain ⟨hx, _, hd⟩ := hregion p hp
      change p.1 ∈ Ico a b at hx
      change p.2-b ∈ Ico D (2*D) at hd
      exact ⟨hA _ hx, by linarith [hx.1, hd.2]⟩
  · change D ≤ a at hreach
    refine ⟨rfl, ⟨?_,le_rfl⟩, ?_, ?_, ?_⟩
    · change a-D-max 0 (a-2*D) ≤ D
      linarith [le_max_right (0 : ℝ) (a-2*D)]
    · change max 0 (a-2*D) ≤ a-D
      exact max_le (by linarith) (by linarith)
    · intro v hv
      change max 0 (a-2*D) ≤ v ∧ v ≤ a-D at hv
      change D ≤ a-v
      linarith [hv.2]
    · intro p hp
      obtain ⟨hx, _, hd⟩ := hregion p hp
      change p.2 ∈ Ico a b at hx
      change a-p.1 ∈ Ico D (2*D) at hd
      exact ⟨hA _ hx, by linarith [hx.2, hd.2]⟩

theorem fixed_truth_remote_cut_cover {s a b : ℝ} (hs : 0 < s) (ha : a ∈ Icc 0 1)
    (hb : b ∈ Icc 0 1) (upper : Bool) :
    ∃ (k : ℕ) (hwidth : ∀ j ∈ range k, s*2^j ≤ remoteShellReach a b upper),
      let R (j : ℕ) (hj : j ∈ range k) :=
        fixedTruthRemoteRectangle ha hb (show 0 < s*2^j by positivity) upper (hwidth j hj)
      (∀ p : ℝ × ℝ, (if upper then p.2 else p.1) ∈ Ico a b →
        (if upper then p.1 else p.2) ∈ Icc 0 1 → s ≤ remoteShellDistance a b upper p →
        ∃ j, ∃ hj : j ∈ range k, p ∈ (R j hj).region) ∧
      (∀ i (hi : i ∈ range k) j (hj : j ∈ range k), i ≠ j →
        Disjoint (R i hi).region (R j hj).region) := by
  have hmax (p : ℝ × ℝ) (hv : (if upper then p.1 else p.2) ∈ Icc 0 1) :
      remoteShellDistance a b upper p ≤ remoteShellReach a b upper := by
    cases upper
    · exact sub_le_sub_right hv.2 b
    · exact sub_le_self a hv.1
  by_cases h : s ≤ remoteShellReach a b upper
  · obtain ⟨k,hwidth,hcover,_⟩ := fixed_truth_dyadic_cover hs h
    refine ⟨k,hwidth, ?_, ?_⟩
    · intro p hx hv hd
      obtain ⟨j,hj,hband⟩ := hcover _ ⟨hd,hmax p hv⟩
      exact ⟨j,hj,(fixed_truth_remote_rectangle_region ha hb _ upper _ p).mpr ⟨hx,hv,hband⟩⟩
    · intro i hi j hj hne
      rw [disjoint_left]
      intro p hp hp'
      have hband := ((fixed_truth_remote_rectangle_region ha hb _ upper _ p).mp hp).2.2
      have hband' := ((fixed_truth_remote_rectangle_region ha hb _ upper _ p).mp hp').2.2
      have hstep {i j : ℕ} (hij : i < j) : 2*(s*2^i) ≤ s*2^j := calc
        _ = s*2^(i+1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hs.le
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact (not_lt_of_ge (hband'.1.trans' (hstep hij))) hband.2
      · exact (not_lt_of_ge (hband.1.trans' (hstep hji))) hband'.2
  · have hempty : ∀ j ∈ range 0, s*2^j ≤ remoteShellReach a b upper := by simp
    refine ⟨0,hempty,?_,by simp⟩
    intro p _ hv hd
    exact (h (hd.trans (hmax p hv))).elim

#print axioms fixed_truth_remote_rectangle_region
#print axioms fixed_truth_remote_rectangle_geometry
#print axioms fixed_truth_remote_cut_cover

end GW.LEANFULLB
