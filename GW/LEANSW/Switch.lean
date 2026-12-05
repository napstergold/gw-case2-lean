import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite likelihood switch in the GW case-2 paper, Lemma 10.
Only indices below `n` are used in a vector with `n` entries. -/

open Set Finset Filter
open scoped BigOperators Topology

namespace GW.LEANSW

def Admissible (n : ℕ) (lo hi : ℝ) (f : ℕ → ℝ) : Prop :=
  MonotoneOn f (Set.Iio n) ∧ ∀ j < n, lo ≤ f j ∧ f j ≤ hi

noncomputable def prefixScore (score : ℕ → ℝ) (c : ℕ) : ℝ :=
  ∑ j ∈ range c, score j

noncomputable def cutCount (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℕ :=
  ((range n).filter (fun j => f j ≤ x)).card

/-- All levels at most the test level, including ties, form an initial segment. -/
theorem filter_eq_range_cutCount {n : ℕ} {f : ℕ → ℝ} (hf : MonotoneOn f (Set.Iio n))
    (x : ℝ) :
    (range n).filter (fun j => f j ≤ x) = range (cutCount n f x) := by
  classical
  let h : ∃ j, n ≤ j ∨ x < f j := ⟨n, Or.inl le_rfl⟩
  let c := Nat.find h
  have hcn : c ≤ n := Nat.find_min' (H := h) (Or.inl le_rfl)
  have heq : (range n).filter (fun j => f j ≤ x) = range c := by
    ext j
    simp only [mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hjn, hjx⟩
      by_contra! hcj
      rcases Nat.find_spec h with hnc | hcx
      · omega
      · exact (not_lt_of_ge (le_trans (hf (lt_of_le_of_lt hcj hjn) hjn hcj) hjx)) hcx
    · intro hjc
      have hmin := Nat.find_min h hjc
      exact ⟨lt_of_lt_of_le hjc hcn, le_of_not_gt (fun hjx => hmin (Or.inr hjx))⟩
  simp [cutCount, heq]

theorem cutCount_le (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : cutCount n f x ≤ n := by
  simpa [cutCount] using (card_filter_le (range n) (fun j => f j ≤ x))

private noncomputable def shift (f : ℕ → ℝ) (a b : ℕ) (d : ℝ) (j : ℕ) : ℝ :=
  if a ≤ j ∧ j < b then f j + d else f j

private theorem shift_admissible {n a b : ℕ} {lo hi d : ℝ} {f : ℕ → ℝ}
    (hf : Admissible n lo hi f)
    (hbox : ∀ j < n, a ≤ j → j < b → lo ≤ f j + d ∧ f j + d ≤ hi)
    (hleft : ∀ i j, i < a → a ≤ j → j < b → j < n → f i ≤ f j + d)
    (hright : ∀ i j, a ≤ i → i < b → b ≤ j → j < n → f i + d ≤ f j) :
    Admissible n lo hi (shift f a b d) := by
  refine ⟨?_, ?_⟩
  · intro i hi' j hj hij
    change i < n at hi'
    change j < n at hj
    have hmono := hf.1 hi' hj hij
    unfold shift
    split_ifs with hil hjl hjl
    · exact add_le_add_right hmono _
    · exact hright i j hil.1 hil.2 (by omega) hj
    · exact hleft i j (by omega) hjl.1 hjl.2 hj
    · exact hmono
  · intro j hj
    unfold shift
    split_ifs with hb
    · exact hbox j hj hb.1 hb.2
    · exact hf.2 j hj

/-- Along a feasible one-sided block shift, the signed block derivative is nonpositive. -/
private theorem block_derivative_nonpos {n a b : ℕ} {lo hi ε σ : ℝ}
    {f : ℕ → ℝ} {ℓ : ℕ → ℝ → ℝ}
    {D : ℕ → Set ℝ} (hbn : b ≤ n) (hε : 0 < ε)
    (hD : ∀ j < n, D j ∈ 𝓝 (f j))
    (hmax : ∀ g, Admissible n lo hi g → (∀ j < n, g j ∈ D j) →
      (∑ j ∈ range n, ℓ j (g j)) ≤ ∑ j ∈ range n, ℓ j (f j))
    (hd : ∀ j < n, DifferentiableAt ℝ (ℓ j) (f j))
    (hshift : ∀ t ∈ Set.Icc 0 ε, Admissible n lo hi (shift f a b (σ * t))) :
    σ * (∑ j ∈ Finset.Ico a b, deriv (ℓ j) (f j)) ≤ 0 := by
  let g : ℝ → ℝ := fun t => ∑ j ∈ range n, ℓ j (shift f a b (σ * t) j)
  have hdomain : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ range n, shift f a b (σ * t) j ∈ D j := by
    rw [eventually_all_finset]
    intro j hj
    have hc : Continuous (fun t : ℝ => shift f a b (σ * t) j) := by
      unfold shift
      split_ifs
      · exact continuous_const.add (continuous_const.mul continuous_id)
      · exact continuous_const
    apply hc.continuousAt.preimage_mem_nhds
    simpa [shift] using hD j (Finset.mem_range.mp hj)
  have hgmax : IsLocalMaxOn g (Set.Icc 0 ε) 0 := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff]
    filter_upwards [hdomain] with t ht ht'
    change g t ≤ g 0
    simpa [g, shift] using hmax _ (hshift t ht') (fun j hj => ht j (Finset.mem_range.mpr hj))
  have hdg : HasDerivAt g
      (∑ j ∈ range n, if a ≤ j ∧ j < b then σ * deriv (ℓ j) (f j) else 0) 0 := by
    apply HasDerivAt.sum
    intro j hj
    by_cases h : a ≤ j ∧ j < b
    · simp only [shift, if_pos h]
      have hlin : HasDerivAt (fun t : ℝ => f j + σ * t) σ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add (f j)
      have hterm := (hd j (Finset.mem_range.mp hj)).hasDerivAt
      rw [show f j = f j + σ * 0 by ring] at hterm
      simpa only [Function.comp_def, mul_zero, add_zero, mul_comm] using hterm.comp 0 hlin
    · simp only [shift, if_neg h]
      exact hasDerivAt_const 0 _
  have hcone : ε ∈ posTangentConeAt (Set.Icc (0 : ℝ) ε) 0 := by
    have hs : segment ℝ (0 : ℝ) ε ⊆ Set.Icc 0 ε := by
      rw [segment_eq_Icc hε.le]
    simpa using sub_mem_posTangentConeAt_of_segment_subset hs
  have hsign := hgmax.hasFDerivWithinAt_nonpos hdg.hasFDerivAt.hasFDerivWithinAt hcone
  have hfilter : (range n).filter (fun j => a ≤ j ∧ j < b) = Finset.Ico a b := by
    ext j
    simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsum : (∑ j ∈ range n, if a ≤ j ∧ j < b then σ * deriv (ℓ j) (f j) else 0) =
      σ * (∑ j ∈ Finset.Ico a b, deriv (ℓ j) (f j)) := by
    rw [← sum_filter, hfilter, mul_sum]
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, hsum, smul_eq_mul]
    at hsign
  exact nonpos_of_mul_nonpos_right (by simpa [mul_comm] using hsign) hε

/-- The number of fitted levels at most `x` is the largest minimizing cut.
The proof gives strict score separation for every later cut. -/
theorem finite_likelihood_switch {n : ℕ} {lo hi x : ℝ} {f : ℕ → ℝ}
    {ℓ : ℕ → ℝ → ℝ} {D : ℕ → Set ℝ} (hlo : lo ≤ x) (hhi : x < hi)
    (hf : Admissible n lo hi f)
    (hD : ∀ j < n, D j ∈ 𝓝 (f j))
    (hmax : ∀ g, Admissible n lo hi g → (∀ j < n, g j ∈ D j) →
      (∑ j ∈ range n, ℓ j (g j)) ≤ ∑ j ∈ range n, ℓ j (f j))
    (hd : ∀ j < n, ∀ w ∈ Set.uIcc (f j) x, DifferentiableAt ℝ (ℓ j) w)
    (hanti : ∀ j < n, StrictAntiOn (deriv (ℓ j)) (Set.uIcc (f j) x)) :
    let c := cutCount n f x
    let P := prefixScore (fun j => deriv (ℓ j) x)
    IsGreatest {k | k ≤ n ∧ ∀ i ≤ n, P k ≤ P i} c ∧
      ∀ k ≤ n, c < k → P c < P k := by
  classical
  intro c P
  have hcn : c ≤ n := cutCount_le n f x
  have hcut (j : ℕ) : (j < n ∧ f j ≤ x) ↔ j < c := by
    simpa only [mem_filter, Finset.mem_range] using
      Finset.ext_iff.mp (filter_eq_range_cutCount hf.1 x) j
  have hbefore {j : ℕ} (hj : j < c) : f j ≤ x := ((hcut j).mpr hj).2
  have hafter {j : ℕ} (hj : j < n) (hcj : c ≤ j) : x < f j :=
    lt_of_not_ge (fun h => (not_lt_of_ge hcj) ((hcut j).mp ⟨hj, h⟩))
  have hd' (j : ℕ) (hj : j < n) : DifferentiableAt ℝ (ℓ j) (f j) :=
    hd j hj _ (Set.left_mem_uIcc)
  have hprefix {a b : ℕ} (hab : a ≤ b) :
      P a + (∑ j ∈ Finset.Ico a b, deriv (ℓ j) x) = P b :=
    sum_range_add_sum_Ico _ hab
  have hearly (k : ℕ) (hkc : k < c) : P c ≤ P k := by
    let U := if c < n then f c else hi
    have hxU : x < U := by
      dsimp [U]
      split_ifs with hc'
      · exact hafter hc' le_rfl
      · exact hhi
    have hUhi : U ≤ hi := by
      dsimp [U]
      split_ifs with hc'
      · exact (hf.2 c hc').2
      · rfl
    have hUj {j : ℕ} (hcj : c ≤ j) (hjn : j < n) : U ≤ f j := by
      have hcn' : c < n := lt_of_le_of_lt hcj hjn
      simpa only [U, if_pos hcn'] using hf.1 hcn' hjn hcj
    have hsign := block_derivative_nonpos (a := k) (b := c) (σ := 1)
      hcn (sub_pos.mpr hxU) hD hmax hd' (by
        intro t ht
        simp only [one_mul]
        apply shift_admissible hf
        · intro j hj _ hjc
          constructor
          · linarith [(hf.2 j hj).1, ht.1]
          · linarith [hbefore hjc, ht.2]
        · intro i j hi hj _ hjn
          have hij : i ≤ j := by omega
          linarith [hf.1 (lt_of_le_of_lt hij hjn) hjn hij, ht.1]
        · intro i j _ hic hcj hjn
          linarith [hbefore hic, ht.2, hUj hcj hjn])
    have hs := sum_le_sum (s := Finset.Ico k c) (fun j hj => by
      have hjc := (Finset.mem_Ico.mp hj).2
      have hjn := lt_of_lt_of_le hjc hcn
      exact (hanti j hjn).antitoneOn Set.left_mem_uIcc Set.right_mem_uIcc (hbefore hjc))
    rw [one_mul] at hsign
    linarith [hprefix hkc.le]
  have hlate (k : ℕ) (hkn : k ≤ n) (hck : c < k) : P c < P k := by
    have hcn' : c < n := lt_of_lt_of_le hck hkn
    have hxc := hafter hcn' le_rfl
    have hsign := block_derivative_nonpos (a := c) (b := k) (σ := -1)
      hkn (sub_pos.mpr hxc) hD hmax hd' (by
        intro t ht
        rw [neg_one_mul]
        apply shift_admissible hf
        · intro j hj hcj _
          constructor
          · linarith [hlo, ht.2, hf.1 hcn' hj hcj]
          · linarith [(hf.2 j hj).2, ht.1]
        · intro i j hic hcj _ hjn
          linarith [hbefore hic, hf.1 hcn' hjn hcj, ht.2]
        · intro i j _ hik hkj hjn
          have hij : i ≤ j := by omega
          linarith [hf.1 (lt_of_le_of_lt hij hjn) hjn hij, ht.1])
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico c k) :
        deriv (ℓ j) (f j) < deriv (ℓ j) x := by
      obtain ⟨hcj, hjk⟩ := Finset.mem_Ico.mp hj
      have hjn := lt_of_lt_of_le hjk hkn
      exact hanti j hjn Set.right_mem_uIcc Set.left_mem_uIcc (hafter hjn hcj)
    have hs := sum_lt_sum (fun j hj => (hterm j hj).le)
      ⟨c, Finset.mem_Ico.mpr ⟨le_rfl, hck⟩, hterm c (Finset.mem_Ico.mpr ⟨le_rfl, hck⟩)⟩
    rw [neg_one_mul] at hsign
    linarith [hprefix hck.le]
  refine ⟨⟨⟨hcn, ?_⟩, ?_⟩, hlate⟩
  · intro i hin
    rcases lt_trichotomy i c with h | rfl | h
    · exact hearly i h
    · exact le_rfl
    · exact (hlate i hin h).le
  · intro k hk
    exact le_of_not_gt (fun h => (not_lt_of_ge (hk.2 c hcn)) (hlate k hk.1 h))

/-- A retained observation has precisely one informative coordinate in the window.
Middle marks carry the fixed fitted value at the exterior partner. -/
inductive Mark
  | leftTail
  | rightTail
  | lowerPartner (v : ℝ)
  | upperPartner (v : ℝ)

namespace Mark

noncomputable def gap : Mark → ℝ → ℝ
  | .leftTail, w => w
  | .rightTail, w => 1 - w
  | .lowerPartner v, w => w - v
  | .upperPartner v, w => v - w

def sign : Mark → ℝ
  | .leftTail | .lowerPartner _ => 1
  | .rightTail | .upperPartner _ => -1

noncomputable def logTerm (m : Mark) (w : ℝ) : ℝ := Real.log (m.gap w)

noncomputable def score (m : Mark) (w : ℝ) : ℝ := m.sign / m.gap w

private theorem hasDerivAt_gap (m : Mark) (w : ℝ) : HasDerivAt m.gap m.sign w := by
  cases m with
  | leftTail => exact hasDerivAt_id w
  | rightTail => simpa [gap, sign] using (hasDerivAt_id w).const_sub (1 : ℝ)
  | lowerPartner v =>
      change HasDerivAt (fun z : ℝ => z - v) 1 w
      exact (hasDerivAt_id w).sub_const v
  | upperPartner v => simpa [gap, sign] using (hasDerivAt_id w).const_sub v

/-- The four retained scores are the derivatives of their conditional log factors. -/
theorem hasDerivAt_logTerm (m : Mark) {w : ℝ} (hw : 0 < m.gap w) :
    HasDerivAt m.logTerm (m.score w) w := by
  simpa [logTerm, score, Function.comp_def, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_log hw.ne').comp w (m.hasDerivAt_gap w)

private theorem gap_pos_of_mem_uIcc (m : Mark) {a b w : ℝ}
    (ha : 0 < m.gap a) (hb : 0 < m.gap b) (hw : w ∈ Set.uIcc a b) :
    0 < m.gap w := by
  rcases le_total a b with h | h
  · rw [Set.uIcc_of_le h] at hw
    cases m <;> simp only [gap] at * <;> linarith [hw.1, hw.2]
  · rw [Set.uIcc_comm, Set.uIcc_of_le h] at hw
    cases m <;> simp only [gap] at * <;> linarith [hw.1, hw.2]

theorem strictAntiOn_deriv (m : Mark) {a b : ℝ} (ha : 0 < m.gap a) (hb : 0 < m.gap b) :
    StrictAntiOn (deriv m.logTerm) (Set.uIcc a b) := by
  intro u hu v hv huv
  have hpu := m.gap_pos_of_mem_uIcc ha hb hu
  have hpv := m.gap_pos_of_mem_uIcc ha hb hv
  rw [(m.hasDerivAt_logTerm hpu).deriv, (m.hasDerivAt_logTerm hpv).deriv]
  cases m with
  | leftTail => exact one_div_lt_one_div_of_lt hpu huv
  | rightTail =>
      simp only [score, sign, gap, neg_div] at *
      exact neg_lt_neg (one_div_lt_one_div_of_lt hpv (by linarith))
  | lowerPartner z =>
      simp only [score, sign, gap] at *
      exact one_div_lt_one_div_of_lt hpu (by linarith)
  | upperPartner z =>
      simp only [score, sign, gap, neg_div] at *
      exact neg_lt_neg (one_div_lt_one_div_of_lt hpv (by linarith))

end Mark

/-- The fitted-exterior retained-score process, including the score at a jump time. -/
noncomputable def retainedProcess (n : ℕ) (t : ℕ → ℝ) (m : ℕ → Mark)
    (x y₀ r s : ℝ) : ℝ :=
  r * ∑ j ∈ (range n).filter (fun j => t j ≤ y₀ + r * s), (m j).score x

/-- This identifies the actual marked sum with the rescaled derivative prefix. -/
theorem retainedProcess_eq_prefix {n : ℕ} {t : ℕ → ℝ} {m : ℕ → Mark} {x : ℝ}
    (ht : MonotoneOn t (Set.Iio n)) (hx : ∀ j < n, 0 < (m j).gap x)
    (y₀ r s : ℝ) :
    retainedProcess n t m x y₀ r s =
      r * prefixScore (fun j => deriv (m j).logTerm x) (cutCount n t (y₀ + r * s)) := by
  unfold retainedProcess prefixScore
  congr 1
  calc
    _ = ∑ j ∈ (range n).filter (fun j => t j ≤ y₀ + r * s), deriv (m j).logTerm x := by
      apply sum_congr rfl
      intro j hj
      exact ((m j).hasDerivAt_logTerm (hx j (Finset.mem_range.mp (mem_filter.mp hj).1))).deriv.symm
    _ = _ := by rw [filter_eq_range_cutCount ht]

/-- The left endpoint represents the empty prefix, and the last included jump
represents a positive prefix. -/
noncomputable def cutLocation (t : ℕ → ℝ) (y₀ r R : ℝ) (c : ℕ) : ℝ :=
  if c = 0 then -R else (t (c - 1) - y₀) / r

theorem cutLocation_represents {n c : ℕ} {t : ℕ → ℝ} {y₀ r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R) (hc : c ≤ n)
    (ht : StrictMonoOn t (Set.Iio n))
    (hwindow : ∀ j < n, y₀ - r * R < t j ∧ t j < y₀ + r * R) :
    cutLocation t y₀ r R c ∈ Set.Icc (-R) R ∧
      cutCount n t (y₀ + r * cutLocation t y₀ r R c) = c := by
  classical
  by_cases hc0 : c = 0
  · subst c
    simp only [cutLocation, if_true]
    refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
    have he : (range n).filter (fun j => t j ≤ y₀ + r * -R) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hjn, hle⟩ := mem_filter.mp hj
      linarith [(hwindow j (Finset.mem_range.mp hjn)).1]
    simp only [cutCount, he, Finset.card_empty]
  · have hcn : c - 1 < n := by omega
    have hrep : y₀ + r * cutLocation t y₀ r R c = t (c - 1) := by
      rw [cutLocation, if_neg hc0, mul_comm r, div_mul_cancel₀ _ hr.ne']
      ring
    refine ⟨?_, ?_⟩
    · rw [cutLocation, if_neg hc0]
      exact ⟨(le_div_iff₀ hr).2 (by linarith [(hwindow _ hcn).1]),
        (div_le_iff₀ hr).2 (by linarith [(hwindow _ hcn).2])⟩
    · rw [hrep]
      have he : (range n).filter (fun j => t j ≤ t (c - 1)) = range c := by
        ext j
        simp only [mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hjn, hle⟩
          exact lt_of_not_ge (fun hcj =>
            (not_lt_of_ge hle) (ht hcn hjn (by omega : c - 1 < j)))
        · intro hjc
          have hjn := lt_of_lt_of_le hjc hc
          exact ⟨hjn, ht.monotoneOn hjn hcn (by omega : j ≤ c - 1)⟩
      simp [cutCount, he]

/-- The window-specific likelihood switch, with positivity imposed only on the
observed log factors. Its cut representative minimizes the retained process. -/
theorem retainedProcess_switch {n : ℕ} {t f : ℕ → ℝ} {m : ℕ → Mark}
    {lo hi x y₀ r R : ℝ} (hlo : lo ≤ x) (hhi : x < hi) (hr : 0 < r) (hR : 0 ≤ R)
    (hf : Admissible n lo hi f)
    (hfit : ∀ j < n, 0 < (m j).gap (f j)) (hx : ∀ j < n, 0 < (m j).gap x)
    (hmax : ∀ g, Admissible n lo hi g → (∀ j < n, 0 < (m j).gap (g j)) →
      (∑ j ∈ range n, (m j).logTerm (g j)) ≤ ∑ j ∈ range n, (m j).logTerm (f j))
    (ht : StrictMonoOn t (Set.Iio n))
    (hwindow : ∀ j < n, y₀ - r * R < t j ∧ t j < y₀ + r * R) :
    let c := cutCount n f x
    let S := retainedProcess n t m x y₀ r
    IsMinOn S (Set.Icc (-R) R) (cutLocation t y₀ r R c) ∧
      cutLocation t y₀ r R c ∈ Set.Icc (-R) R ∧
      ∀ s, c < cutCount n t (y₀ + r * s) → S (cutLocation t y₀ r R c) < S s := by
  intro c S
  obtain ⟨hsw, hlate⟩ :=
    finite_likelihood_switch (ℓ := fun j => (m j).logTerm)
      (D := fun j => {w | 0 < (m j).gap w}) hlo hhi hf
      (fun j hj => ((m j).hasDerivAt_gap (f j)).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (hfit j hj)))
      hmax
      (fun j hj _ hw => ((m j).hasDerivAt_logTerm
        ((m j).gap_pos_of_mem_uIcc (hfit j hj) (hx j hj) hw)).differentiableAt)
      (fun j hj => (m j).strictAntiOn_deriv (hfit j hj) (hx j hj))
  obtain ⟨hmem, hrep⟩ := cutLocation_represents hr hR hsw.1.1 ht hwindow
  have hid (s : ℝ) := retainedProcess_eq_prefix ht.monotoneOn hx y₀ r s
  have hre : S (cutLocation t y₀ r R c) =
      r * prefixScore (fun j => deriv (m j).logTerm x) c := by
    rw [show S = retainedProcess n t m x y₀ r from rfl, hid, hrep]
  refine ⟨?_, hmem, ?_⟩
  · intro s _
    change S _ ≤ S s
    rw [hre, show S = retainedProcess n t m x y₀ r from rfl, hid]
    exact mul_le_mul_of_nonneg_left (hsw.1.2 _ (cutCount_le _ _ _)) hr.le
  · intro s hs
    rw [hre, show S = retainedProcess n t m x y₀ r from rfl, hid]
    exact mul_lt_mul_of_pos_left (hlate _ (cutCount_le _ _ _) hs) hr

/-- Ordered trial levels extend over the inactive coordinates, preserving the
full fitted function outside the open window, including at its endpoints. -/
theorem exists_monotone_extension {n : ℕ} {a b : ℝ} {t f : ℕ → ℝ} {F : ℝ → ℝ}
    (hF : Monotone F) (hab : a ≤ b) (ht : StrictMonoOn t (Set.Iio n))
    (hwin : ∀ j < n, t j ∈ Set.Ioo a b)
    (hf : Admissible n (F a) (F b) f) :
    ∃ G : ℝ → ℝ, Monotone G ∧ Set.EqOn G F (Set.Ioo a b)ᶜ ∧
      ∀ j < n, G (t j) = f j := by
  let A (w : ℝ) : Set ℝ := insert (F a) {v | ∃ j < n, t j ≤ w ∧ v = f j}
  have hAne (w : ℝ) : (A w).Nonempty := ⟨F a, Set.mem_insert _ _⟩
  have hAle (w : ℝ) (u : ℝ) (hu : u ∈ A w) : u ≤ F b := by
    rcases Set.mem_insert_iff.mp hu with rfl | ⟨j, hj, _, rfl⟩
    · exact hF hab
    · exact (hf.2 j hj).2
  let G (w : ℝ) : ℝ := if w ∈ Set.Ioo a b then sSup (A w) else F w
  refine ⟨G, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ Set.Ioo a b <;> by_cases hv : v ∈ Set.Ioo a b
    · simp only [G, if_pos hu, if_pos hv]
      refine csSup_le (hAne u) (fun z hz => ?_)
      apply le_csSup ⟨F b, hAle v⟩
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨j, hj, hjt, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, hj, hjt.trans huv, rfl⟩
    · simp only [G, if_pos hu, if_neg hv]
      have hbv : b ≤ v := by
        by_contra! hbv
        exact hv ⟨hu.1.trans_le huv, hbv⟩
      exact (csSup_le (hAne u) (hAle u)).trans (hF hbv)
    · simp only [G, if_neg hu, if_pos hv]
      have hua : u ≤ a := by
        by_contra! hua
        exact hu ⟨hua, huv.trans_lt hv.2⟩
      exact (hF hua).trans (le_csSup ⟨F b, hAle v⟩ (Set.mem_insert _ _))
    · simpa only [G, if_neg hu, if_neg hv] using hF huv
  · intro w hw
    exact if_neg hw
  · intro j hj
    rw [show G (t j) = sSup (A (t j)) from if_pos (hwin j hj)]
    refine le_antisymm (csSup_le (hAne _) ?_) (le_csSup ⟨F b, hAle _⟩ ?_)
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨k, hk, hkt, rfl⟩
      · exact (hf.2 j hj).1
      · exact hf.1 hk hj (le_of_not_gt (fun hjk => (not_lt_of_ge hkt) (ht hj hk hjk)))
    · exact Set.mem_insert_of_mem _ ⟨j, hj, le_rfl, rfl⟩

/-- Fixing exterior values and dropping the resulting constant likelihood
contribution preserves optimality of the fitted informative vector. -/
theorem conditional_optimality {n : ℕ} {a b : ℝ} {t : ℕ → ℝ} {F : ℝ → ℝ}
    {m : ℕ → Mark} {objective : (ℝ → ℝ) → ℝ} {constant : ℝ}
    (hF : Monotone F) (hab : a ≤ b) (ht : StrictMonoOn t (Set.Iio n))
    (hwin : ∀ j < n, t j ∈ Set.Ioo a b)
    (hpositive : ∀ j < n, 0 < (m j).gap (F (t j)))
    (hmax : ∀ G, Monotone G → Set.EqOn G F (Set.Ioo a b)ᶜ →
      (∀ j < n, 0 < (m j).gap (G (t j))) → objective G ≤ objective F)
    (hseparable : ∀ G, Monotone G → Set.EqOn G F (Set.Ioo a b)ᶜ →
      (∀ j < n, 0 < (m j).gap (G (t j))) →
      objective G = constant + ∑ j ∈ range n, (m j).logTerm (G (t j))) :
    ∀ f, Admissible n (F a) (F b) f → (∀ j < n, 0 < (m j).gap (f j)) →
      (∑ j ∈ range n, (m j).logTerm (f j)) ≤ ∑ j ∈ range n, (m j).logTerm (F (t j)) := by
  intro f hf hfit
  obtain ⟨G, hG, hGout, hGfit⟩ := exists_monotone_extension hF hab ht hwin hf
  have hposG (j : ℕ) (hj : j < n) : 0 < (m j).gap (G (t j)) := by
    simpa only [hGfit j hj] using hfit j hj
  have hle := hmax G hG hGout hposG
  rw [hseparable G hG hGout hposG, hseparable F hF (fun _ _ => rfl) hpositive] at hle
  rw [sum_congr rfl (fun j hj => congrArg (m j).logTerm (hGfit j (Finset.mem_range.mp hj)))]
    at hle
  exact le_of_add_le_add_left hle

-- Audit both entry points and all intermediate theorems.
#print axioms filter_eq_range_cutCount
#print axioms cutCount_le
#print axioms shift_admissible
#print axioms block_derivative_nonpos
#print axioms finite_likelihood_switch
#print axioms Mark.hasDerivAt_gap
#print axioms Mark.hasDerivAt_logTerm
#print axioms Mark.gap_pos_of_mem_uIcc
#print axioms Mark.strictAntiOn_deriv
#print axioms retainedProcess_eq_prefix
#print axioms cutLocation_represents
#print axioms retainedProcess_switch
#print axioms exists_monotone_extension
#print axioms conditional_optimality

end GW.LEANSW
