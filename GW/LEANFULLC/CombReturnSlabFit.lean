import GW.LEANSW.Separation
import GW.LEANH1.Sampling

/-! Apply the finite likelihood switch to each deterministic slab cut. -/

open MeasureTheory Set Finset
open scoped BigOperators Topology

namespace GW.LEANFULLC

open LEANG1 LEANMIX
open LEANSW (Mark Admissible cutCount cutCount_le prefixScore)
open private hasDerivAt_gap gap_pos_of_mem_uIcc from GW.LEANSW.Switch

noncomputable section

/-- The informative coordinates of an ordinary two-visit row. -/
def combSwitchObservation (o : Observation) : LEANSW.Observation :=
  if o.2 = 0 then .left (visitPair o.1).1
  else if o.2 = 1 then .middle (visitPair o.1).1 (visitPair o.1).2
  else .right (visitPair o.1).2

private def switchGap (F : ℝ → ℝ) : LEANSW.Observation → ℝ
  | .left u => F u
  | .middle u v => F v - F u
  | .right v => 1 - F v

private theorem switchGap_eq_density (F : ℝ → ℝ) (o : Observation) :
    switchGap F (combSwitchObservation o) = LEANH1.density F o := by
  obtain ⟨v, m⟩ := o
  fin_cases m
  · rfl
  · change F (v.val 1) - F (v.val 0) = cellMass F (occupied v (1 : Fin 3))
    rw [show occupied v (1 : Fin 3) = .inr (.inl (v.val 0, v.val 1)) from occupied_middle v (0 : Fin 1)]
    rfl
  · change 1 - F (v.val 1) = cellMass F (occupied v (2 : Fin 3))
    rw [show occupied v (2 : Fin 3) = .inr (.inr (v.val 1)) from occupied_last v]
    rfl

private theorem comb_logTerm_ofCaseTwo (F : ℝ → ℝ) (o : Observation) :
    (combSwitchObservation o).logTerm F = Real.log (LEANH1.density F o) := by
  rw [← switchGap_eq_density]
  cases combSwitchObservation o <;> rfl

private theorem switchGap_of_some {W : Set ℝ} {F G : ℝ → ℝ} {o : LEANSW.Observation}
    {tm : ℝ × Mark} (hout : EqOn G F Wᶜ) (hsep : o.separated W)
    (h : o.localize W F = some tm) : switchGap G o = tm.2.gap (G tm.1) := by
  classical
  cases o with
  | left u =>
    by_cases hu : u ∈ W
    · simp [LEANSW.Observation.localize, hu] at h
      subst tm
      rfl
    · simp [LEANSW.Observation.localize, hu] at h
  | right v =>
    by_cases hv : v ∈ W
    · simp [LEANSW.Observation.localize, hv] at h
      subst tm
      rfl
    · simp [LEANSW.Observation.localize, hv] at h
  | middle u v =>
    by_cases hu : u ∈ W
    · have hv : v ∉ W := fun hv => hsep ⟨hu, hv⟩
      simp [LEANSW.Observation.localize, hu] at h
      subst tm
      change G v - G u = F v - G u
      rw [hout hv]
    · by_cases hv : v ∈ W
      · simp [LEANSW.Observation.localize, hu, hv] at h
        subst tm
        change G v - G u = G v - F u
        rw [hout hu]
      · simp [LEANSW.Observation.localize, hu, hv] at h

private theorem comb_localized_gap {W : Set ℝ} {F G : ℝ → ℝ} {o : Observation}
    {tm : ℝ × Mark} (hout : EqOn G F Wᶜ) (hsep : (combSwitchObservation o).separated W)
    (h : (combSwitchObservation o).localize W F = some tm) :
    LEANH1.density G o = tm.2.gap (G tm.1) := by
  rw [← switchGap_eq_density, switchGap_of_some hout hsep h]

private theorem comb_unlocalized_gap {W : Set ℝ} {F G : ℝ → ℝ} {o : Observation}
    (hout : EqOn G F Wᶜ) (h : (combSwitchObservation o).localize W F = none) :
    LEANH1.density G o = LEANH1.density F o := by
  rw [← switchGap_eq_density, ← switchGap_eq_density]
  generalize combSwitchObservation o = obs at h ⊢
  classical
  cases obs with
  | left u =>
    have hu : u ∉ W := by simpa [LEANSW.Observation.localize] using h
    exact hout hu
  | right v =>
    have hv : v ∉ W := by simpa [LEANSW.Observation.localize] using h
    simp only [switchGap, hout hv]
  | middle u v =>
    have hu : u ∉ W := by
      intro hu
      simp [LEANSW.Observation.localize, hu] at h
    have hv : v ∉ W := by simpa [LEANSW.Observation.localize, hu] using h
    simp only [switchGap, hout hu, hout hv]

private theorem comb_cut_mem {n : ℕ} {v : ℕ → ℝ} (hv : MonotoneOn v (Set.Iio n))
    {j : ℕ} {z : ℝ} : (j < n ∧ v j ≤ z) ↔ j < cutCount n v z := by
  simpa only [mem_filter, Finset.mem_range] using
    Finset.ext_iff.mp (LEANSW.filter_eq_range_cutCount hv z) j

/-- The minimizing cut of the score at the test level, for an ordinary
NPMLE once its observations have been ordered in the checkpoint window. -/
theorem comb_return_fit_test_cut {N n : ℕ} {w : Sample N} {F : ℝ → ℝ} (hF : F ∈ fits w)
    {a b y : ℝ} {t : ℕ → ℝ} {m : ℕ → Mark} (hab : a ≤ b)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (ht : StrictMonoOn t (Set.Iio n)) (hwin : ∀ j < n, t j ∈ Ioo a b)
    (hlo : F a ≤ y) (hhi : y < F b)
    (hsep : ∀ o ∈ List.ofFn (fun i : Fin N => combSwitchObservation (w i)),
      o.separated (Ioo a b))
    (henum : ((List.ofFn (fun i : Fin N => combSwitchObservation (w i))).filterMap
      (LEANSW.Observation.localize (Ioo a b) F)).Perm
      (List.ofFn (fun j : Fin n => (t j, m j))))
    (hy : ∀ j < n, 0 < (m j).gap y) :
    let c := cutCount n (F ∘ t) y
    let P := prefixScore (fun j => (m j).score y)
    (∀ k ≤ n, P c ≤ P k) ∧ ∀ k ≤ n, c < k → P c < P k := by
  have hmono := hF.1.1
  let W := Ioo a b
  let data := List.ofFn (fun i : Fin N => combSwitchObservation (w i))
  have hpos (j : ℕ) (hj : j < n) : 0 < (m j).gap (F (t j)) := by
    have htm : (t j, m j) ∈ List.ofFn (fun j : Fin n => (t j, m j)) :=
      List.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩
    obtain ⟨o, ho, hloc⟩ := List.mem_filterMap.1 (henum.mem_iff.2 htm)
    obtain ⟨i, hi⟩ := List.mem_ofFn.1 ho
    subst o
    rw [← comb_localized_gap (F := F) (G := F) (fun _ _ => rfl)
      (hsep _ (List.mem_ofFn.2 ⟨i, rfl⟩)) hloc]
    exact (LEANH1.fit_log_superlevel hF).1 i |>.2
  have hmax (G : ℝ → ℝ) (hG : Monotone G) (hout : EqOn G F Wᶜ)
      (hGpos : ∀ j < n, 0 < (m j).gap (G (t j))) :
      (data.map (LEANSW.Observation.logTerm G)).sum ≤
        (data.map (LEANSW.Observation.logTerm F)).sum := by
    have hvalid : ValidCDF G := by
      refine ⟨hG, fun x hx => ?_⟩
      by_cases hmem : x ∈ W
      · have hlo' := hG hmem.1.le
        have hhi' := hG hmem.2.le
        rw [hout (show a ∉ W from fun h => (lt_irrefl a) h.1)] at hlo'
        rw [hout (show b ∉ W from fun h => (lt_irrefl b) h.2)] at hhi'
        exact ⟨(hF.1.2 a ha).1.trans hlo', hhi'.trans (hF.1.2 b hb).2⟩
      · rw [hout hmem]
        exact hF.1.2 x hx
    have hGps (i : Fin N) : 0 < LEANH1.density G (w i) := by
      have hsep' := hsep _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      cases hl : (combSwitchObservation (w i)).localize W F with
      | none =>
          rw [comb_unlocalized_gap hout hl]
          exact (LEANH1.fit_log_superlevel hF).1 i |>.2
      | some tm =>
          have hmem : tm ∈ data.filterMap (LEANSW.Observation.localize W F) :=
            List.mem_filterMap.2 ⟨combSwitchObservation (w i), List.mem_ofFn.2 ⟨i, rfl⟩, hl⟩
          obtain ⟨j, htm⟩ := List.mem_ofFn.1 (henum.mem_iff.1 hmem)
          rw [← htm] at hl
          rw [comb_localized_gap hout hsep' hl]
          exact hGpos j j.isLt
    have hFps (i : Fin N) := (LEANH1.fit_log_superlevel hF).1 i |>.2
    have hle := hF.2 G hvalid
    change (∏ i, LEANH1.density G (w i)) ≤ ∏ i, LEANH1.density F (w i) at hle
    simp only [data, List.map_ofFn, List.sum_ofFn, Function.comp_apply, comb_logTerm_ofCaseTwo]
    rw [← Real.log_prod _ _ (fun i _ => (hGps i).ne'),
      ← Real.log_prod _ _ (fun i _ => (hFps i).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ => hGps i) hle
  have hmax' := LEANSW.conditional_optimality (m := m) hmono hab ht hwin hpos hmax
    (fun G _ hout _ => LEANSW.Observation.window_logLikelihood_decomposition
      (G := G) hout hsep henum)
  have hf : Admissible n (F a) (F b) (F ∘ t) :=
    ⟨fun i hi j hj hij => hmono (ht.monotoneOn hi hj hij),
      fun j hj => ⟨hmono (hwin j hj).1.le, hmono (hwin j hj).2.le⟩⟩
  obtain ⟨hc, hstrict⟩ := LEANSW.finite_likelihood_switch (ℓ := fun j => (m j).logTerm)
    (D := fun j => {v | 0 < (m j).gap v}) hlo hhi hf
    (fun j hj => (hasDerivAt_gap (m j) _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hpos j hj)))
    hmax'
    (fun j hj _ hv => ((m j).hasDerivAt_logTerm
      (gap_pos_of_mem_uIcc (m j) (hpos j hj) (hy j hj) hv)).differentiableAt)
    (fun j hj => (m j).strictAntiOn_deriv (hpos j hj) (hy j hj))
  have heq (k : ℕ) (hk : k ≤ n) :
      prefixScore (fun j => deriv (m j).logTerm y) k =
      prefixScore (fun j => (m j).score y) k := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ((m j).hasDerivAt_logTerm (hy j ((mem_range.1 hj).trans_le hk))).deriv
  have hcn := cutCount_le n (F ∘ t) y
  exact ⟨fun k hk => by simpa only [heq _ hcn, heq k hk] using hc.1.2 k hk,
    fun k hk hck => by simpa only [heq _ hcn, heq k hk] using hstrict k hk hck⟩

/-- At an upper exceedance, the backward prefix from the right slab end
covers the slab. It has nonnegative score at the test. -/
theorem comb_return_upper_slab_fit {n : ℕ} {F : ℝ → ℝ} {t s : ℕ → ℝ} {u x y : ℝ}
    (hF : Monotone F) (ht : MonotoneOn t (Set.Iio n)) (hex : y < F u)
    (hmin : ∀ k ≤ n, prefixScore s (cutCount n (F ∘ t) y) ≤ prefixScore s k) :
    let c := cutCount n (F ∘ t) y
    let k := cutCount n t (u+x/2)
    let J := Finset.Ico c k
    0 ≤ ∑ j ∈ J, s j ∧
      (∀ j ∈ J, t j ≤ u+x/2) ∧
      ∀ j < n, t j ∈ Ioc u (u+x/2) → j ∈ J := by
  intro c k J
  have hk := cutCount_le n t (u+x/2)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hck : c ≤ k
    · have hs := sum_range_add_sum_Ico s hck
      have hm := hmin k hk
      change (∑ j ∈ range c, s j) ≤ ∑ j ∈ range k, s j at hm
      change 0 ≤ ∑ j ∈ Ico c k, s j
      linarith
    · simp [J, Finset.Ico_eq_empty (by omega : ¬ c < k)]
  · intro j hj
    exact ((comb_cut_mem ht).2 (mem_Ico.1 hj).2).2
  · intro j hj hmem
    have hcf : c ≤ j := le_of_not_gt fun h => (not_le_of_gt (hex.trans_le (hF hmem.1.le)))
      ((comb_cut_mem (fun _ hi _ hj hij => hF (ht hi hj hij))).2 h).2
    exact mem_Ico.2 ⟨hcf, (comb_cut_mem ht).1 ⟨hj, hmem.2⟩⟩

/-- At a lower exceedance, the forward prefix from the left slab end
covers the slab. It has nonpositive score at the test. -/
theorem comb_return_lower_slab_fit {n : ℕ} {F : ℝ → ℝ} {t s : ℕ → ℝ} {u x y : ℝ}
    (hF : Monotone F) (ht : MonotoneOn t (Set.Iio n)) (hex : F u ≤ y)
    (hmin : ∀ k ≤ n, prefixScore s (cutCount n (F ∘ t) y) ≤ prefixScore s k) :
    let c := cutCount n (F ∘ t) y
    let k := cutCount n t (u-x/2)
    let J := Finset.Ico k c
    (∑ j ∈ J, s j) ≤ 0 ∧
      (∀ j ∈ J, u-x/2 < t j) ∧
      ∀ j < n, t j ∈ Ioc (u-x/2) u → j ∈ J := by
  intro c k J
  have hk := cutCount_le n t (u-x/2)
  have hc := cutCount_le n (F ∘ t) y
  refine ⟨?_, ?_, ?_⟩
  · by_cases hkc : k ≤ c
    · have hs := sum_range_add_sum_Ico s hkc
      have hm := hmin k hk
      change (∑ j ∈ range c, s j) ≤ ∑ j ∈ range k, s j at hm
      change (∑ j ∈ Ico k c, s j) ≤ 0
      linarith
    · simp [J, Finset.Ico_eq_empty (by omega : ¬ k < c)]
  · intro j hj
    rcases mem_Ico.1 hj with ⟨hkj, hjc⟩
    exact lt_of_not_ge fun h => (not_lt_of_ge hkj)
      ((comb_cut_mem ht).1 ⟨hjc.trans_le hc, h⟩)
  · intro j hj hmem
    have hkj : k ≤ j := le_of_not_gt fun h =>
      (not_le_of_gt hmem.1) ((comb_cut_mem ht).2 h).2
    exact mem_Ico.2 ⟨hkj, (comb_cut_mem (fun _ hi _ hj hij => hF (ht hi hj hij))).1
      ⟨hj, (hF hmem.2).trans hex⟩⟩

#print axioms comb_return_fit_test_cut
#print axioms comb_return_upper_slab_fit
#print axioms comb_return_lower_slab_fit

end

end GW.LEANFULLC
