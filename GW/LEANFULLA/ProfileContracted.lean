import GW.LEANFULLA.ProfileSplitInverse

/-! Maximizing an additive likelihood on a contracted level band. -/

open Filter MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

namespace GW.LEANFULLA

/-- The first fitted coordinate strictly above the level, using
the rightmost split if there is none. -/
def profileVectorSplit {N : ℕ} (fit : Fin N → ℝ) (v : ℝ) : ℕ :=
  sInf (insert N {i | ∃ h : i < N, v < fit ⟨i,h⟩})

private theorem profile_vector_split_le {N : ℕ} (fit : Fin N → ℝ) (v : ℝ) :
    profileVectorSplit fit v ≤ N :=
  Nat.sInf_le (mem_insert _ _)

/-- An ordered vector is below the level precisely before its split. -/
theorem profile_vector_split_iff {N : ℕ} {fit : Fin N → ℝ} (hf : Monotone fit)
    (v : ℝ) (i : Fin N) : fit i ≤ v ↔ i.1 < profileVectorSplit fit v := by
  classical
  let S := insert N {i | ∃ h : i < N, v < fit ⟨i,h⟩}
  constructor
  · intro hi
    by_contra! h
    have hmem : sInf S ∈ S := Nat.sInf_mem (insert_nonempty _ _)
    rcases mem_insert_iff.mp hmem with htop | ⟨hk,hk'⟩
    · change sInf S ≤ i.1 at h
      exact (not_le_of_gt i.isLt) (htop.symm.le.trans h)
    · exact (not_le_of_gt hk') ((hf (Fin.le_iff_val_le_val.mpr h)).trans hi)
  · intro h
    by_contra! hv
    have hi : i.1 ∈ S := mem_insert_of_mem N (show i.1 ∈ {j | ∃ hj : j < N, v < fit ⟨j,hj⟩}
      from ⟨i.isLt,hv⟩)
    exact (not_le_of_gt h) (Nat.sInf_le hi)

/-- Extend the finite coordinate scores to the natural indices used by prefixes. -/
def profileNatScore {N : ℕ} (score : Fin N → ℝ → ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  if hi : i < N then score ⟨i,hi⟩ v else 0

private theorem profile_prefix_with_fin_scores {N k : ℕ} (hk : k ≤ N)
    (score : Fin N → ℝ → ℝ) (v : ℝ) :
    profilePrefix (profileNatScore score) v k =
      ∑ i : Fin N, if i.1 < k then score i v else 0 := by
  classical
  unfold profilePrefix
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun i hi => (⟨i,(Finset.mem_range.mp hi).trans_le hk⟩ : Fin N))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_range.mp hi⟩
  · intro a _ b _ h
    exact congrArg Fin.val h
  · intro i hi
    exact ⟨i.1,Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,Fin.ext rfl⟩
  · intro i hi
    exact dif_pos ((Finset.mem_range.mp hi).trans_le hk)

private theorem profile_tail_eq {N k : ℕ} (hk : k ≤ N)
    (score : Fin N → ℝ → ℝ) (v : ℝ) :
    (∑ i : Fin N, if k ≤ i.1 then score i v else 0) =
      (∑ i : Fin N, score i v) - profilePrefix (profileNatScore score) v k := by
  classical
  rw [profile_prefix_with_fin_scores hk,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : k ≤ i.1
  · simp [h, not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem profile_indicator_sum_integrable {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (score : Fin N → ℝ → ℝ) (hcont : ∀ i, ContinuousOn (score i) (Icc a b))
    (fit : Fin N → ℝ) :
    IntervalIntegrable (fun v => ∑ i, (Iic (fit i)).indicator (score i) v) volume a b := by
  have hi (i : Fin N) : IntervalIntegrable ((Iic (fit i)).indicator (score i)) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    exact (((hcont i).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Iic
  have heq : (fun v => ∑ i, (Iic (fit i)).indicator (score i) v) =
      ∑ i, (Iic (fit i)).indicator (score i) := by
    funext v
    rw [Finset.sum_apply]
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => hi i)

private theorem ae_profile_avoid_values {N : ℕ} {a b : ℝ} (fit : Fin N → ℝ) :
    ∀ᵐ v ∂(volume.restrict (Icc a b)), ∀ i, v ≠ fit i := by
  apply eventually_all.mpr
  intro i
  exact ae_mono Measure.restrict_le_self <| ae_iff.mpr (by
    simpa only [not_not,Set.setOf_eq_eq_singleton] using
      (measure_singleton (μ := (volume : Measure ℝ)) (fit i)))

/-- If the chosen splits minimize their admissible prefixes, the vector
reconstructed from them maximizes the objective over every feasible
competitor on the contracted band. Its value is the integral of the
total score less the minimum prefix, plus the value at the lower cut. -/
theorem profile_contracted_maximum {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (obj score : Fin N → ℝ → ℝ)
    (hderiv : ∀ i v, v ∈ Icc a b → HasDerivAt (obj i) (score i v) v)
    (hcont : ∀ i, ContinuousOn (score i) (Icc a b))
    (cuts : ℝ → Finset ℕ) (cut : ℝ → ℕ)
    (hmono : MonotoneOn cut (Icc a b))
    (hcap : ∀ v ∈ Icc a b, cut v ≤ N)
    (hmin : ∀ v ∈ Icc a b, IsLeastProfileSplit (profileNatScore score) v (cuts v) (cut v)) :
    let f := profileSplitInverse (N := N) a b cut
    IntervalIntegrable (fun v => (∑ i, score i v) - profilePrefix (profileNatScore score) v (cut v))
      volume a b ∧
    ((∑ i, (obj i (f i) - obj i a)) =
      ∫ v in a..b, (∑ i, score i v) - profilePrefix (profileNatScore score) v (cut v)) ∧
    (∀ fit : Fin N → ℝ, Monotone fit → (∀ i, fit i ∈ Icc a b) →
      (∀ v ∈ Icc a b, profileVectorSplit fit v ∈ cuts v) →
        (∑ i, obj i (fit i)) ≤ ∑ i, obj i (f i)) := by
  classical
  let f := profileSplitInverse (N := N) a b cut
  let active (fit : Fin N → ℝ) (v : ℝ) := ∑ i, (Iic (fit i)).indicator (score i) v
  have hf := profile_split_inverse_mem hab cut (N := N)
  have hrep : ∀ᵐ v ∂(volume.restrict (Icc a b)),
      active f v = (∑ i, score i v) - profilePrefix (profileNatScore score) v (cut v) := by
    filter_upwards [ae_profile_split_inverse_level (N := N) hmono,ae_profile_avoid_values f,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with v he hn hv
    rw [← profile_tail_eq (hcap v hv)]
    apply Finset.sum_congr rfl
    intro i _
    have hv' : v ≤ f i ↔ cut v ≤ i.1 := by
      calc
        v ≤ f i ↔ v < f i := ⟨fun h => lt_of_le_of_ne h (hn i),le_of_lt⟩
        _ ↔ ¬ f i ≤ v := lt_iff_not_ge _ _
        _ ↔ ¬ i.1 < cut v := not_congr (he i)
        _ ↔ _ := not_lt
    simp only [indicator_apply,mem_Iic,hv']
  have hrep' : active f =ᵐ[volume.restrict (uIoc a b)]
      (fun v => (∑ i, score i v) - profilePrefix (profileNatScore score) v (cut v)) := by
    rw [uIoc_of_le hab]
    exact hrep.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  have hfInt := profile_indicator_sum_integrable hab score hcont f
  refine ⟨hfInt.congr hrep',?_,?_⟩
  · rw [profile_sum_eq_integral hab obj score f hf hderiv hcont]
    exact intervalIntegral.integral_congr_ae_restrict hrep'
  · intro fit hfit hfitI hcuts
    have hc : ∀ᵐ v ∂(volume.restrict (Icc a b)),
        active fit v = (∑ i, score i v) -
          profilePrefix (profileNatScore score) v (profileVectorSplit fit v) := by
      filter_upwards [ae_profile_avoid_values fit] with v hn
      rw [← profile_tail_eq (profile_vector_split_le fit v)]
      apply Finset.sum_congr rfl
      intro i _
      have hv' : v ≤ fit i ↔ profileVectorSplit fit v ≤ i.1 := by
        calc
          v ≤ fit i ↔ v < fit i := ⟨fun h => lt_of_le_of_ne h (hn i),le_of_lt⟩
          _ ↔ ¬ fit i ≤ v := lt_iff_not_ge _ _
          _ ↔ ¬ i.1 < profileVectorSplit fit v := not_congr (profile_vector_split_iff hfit v i)
          _ ↔ _ := not_lt
      simp only [indicator_apply,mem_Iic,hv']
    have hpoint : active fit ≤ᵐ[volume.restrict (Icc a b)] active f := by
      filter_upwards [hrep,hc,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
        with v hF hfitv hv
      rw [hF,hfitv,sub_le_sub_iff_left]
      exact (hmin v hv).2.1 _ (hcuts v hv)
    have hval := intervalIntegral.integral_mono_ae_restrict hab
      (profile_indicator_sum_integrable hab score hcont fit)
      (profile_indicator_sum_integrable hab score hcont f) hpoint
    rw [← profile_sum_eq_integral hab obj score fit hfitI hderiv hcont,
      ← profile_sum_eq_integral hab obj score f hf hderiv hcont,
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_le_sub_iff_right] at hval
    exact hval

#print axioms profile_contracted_maximum

private theorem profile_vector_split_mem_pinned {N k : ℕ} {pin v : ℝ}
    {fit : Fin N → ℝ} (hf : Monotone fit) (hk : k ≤ N)
    (hl : ∀ i : Fin N, i.1 < k → fit i ≤ pin)
    (hr : ∀ i : Fin N, k ≤ i.1 → pin ≤ fit i) :
    profileVectorSplit fit v ∈ pinnedProfileCuts (Finset.range (N+1)) k pin v := by
  have hmem : profileVectorSplit fit v ∈ Finset.range (N+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (profile_vector_split_le fit v))
  by_cases hv : v < pin
  · rw [pinnedProfileCuts,if_pos hv,Finset.mem_filter]
    refine ⟨hmem,?_⟩
    by_contra! h
    let i : Fin N := ⟨k,h.trans_le (profile_vector_split_le fit v)⟩
    exact (not_le_of_gt (hv.trans_le (hr i le_rfl))) ((profile_vector_split_iff hf v i).mpr h)
  · rw [pinnedProfileCuts,if_neg hv,Finset.mem_filter]
    refine ⟨hmem,?_⟩
    by_contra! h
    let i : Fin N := ⟨profileVectorSplit fit v,h.trans_le hk⟩
    exact (lt_irrefl _) ((profile_vector_split_iff hf v i).mp ((hl i h).trans (le_of_not_gt hv)))

/-- The gap between the free and pinned maxima on a contracted band is
the integral of the difference of their minimum prefixes. -/
theorem profile_contracted_gap {N k : ℕ} {a b pin : ℝ} (hpin : pin ∈ Icc a b) (hk : k ≤ N)
    (obj score : Fin N → ℝ → ℝ)
    (hderiv : ∀ i v, v ∈ Icc a b → HasDerivAt (obj i) (score i v) v)
    (hcont : ∀ i, ContinuousOn (score i) (Icc a b))
    (hscore : ∀ i, AntitoneOn (score i) (Icc a b)) :
    let cuts := Finset.range (N+1)
    let C := profilePrefix (profileNatScore score)
    let admissible (f : Fin N → ℝ) := Monotone f ∧ ∀ i, f i ∈ Icc a b
    let pinAdmissible (f : Fin N → ℝ) := admissible f ∧
      (∀ i, i.1 < k → f i ≤ pin) ∧ (∀ i, k ≤ i.1 → pin ≤ f i)
    let value (f : Fin N → ℝ) := ∑ i, obj i (f i)
    ∃ cu cp : ℝ → ℕ, ∃ fu fp : Fin N → ℝ,
      (∀ v ∈ Icc a b, IsLeastProfileSplit (profileNatScore score) v cuts (cu v)) ∧
      (∀ v ∈ Icc a b, IsLeastProfileSplit (profileNatScore score) v
        (pinnedProfileCuts cuts k pin v) (cp v)) ∧
      admissible fu ∧ pinAdmissible fp ∧
      (∀ f, admissible f → value f ≤ value fu) ∧
      (∀ f, pinAdmissible f → value f ≤ value fp) ∧
      value fu - value fp = ∫ v in a..b, C v (cp v) - C v (cu v) := by
  classical
  let cuts := Finset.range (N+1)
  let pcuts := pinnedProfileCuts cuts k pin
  let C := profilePrefix (profileNatScore score)
  have hab := hpin.1.trans hpin.2
  have hkn : k ∈ cuts := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hkp (v : ℝ) : k ∈ pcuts v := by
    by_cases hv : v < pin <;> simp [pcuts,pinnedProfileCuts,hv,hkn]
  have hsub (v : ℝ) : pcuts v ⊆ cuts := by
    unfold pcuts pinnedProfileCuts
    split <;> exact Finset.filter_subset _ _
  choose cu hcu using (fun v : ℝ => exists_least_profile_split (profileNatScore score) v ⟨k,hkn⟩)
  choose cp hcp using (fun v : ℝ => exists_least_profile_split (profileNatScore score) v ⟨k,hkp v⟩)
  have heu : ∀ v ∈ Icc a b, cu v ≤ N := fun v _ => Nat.le_of_lt_succ (Finset.mem_range.mp (hcu v).1)
  have hep : ∀ v ∈ Icc a b, cp v ≤ N := fun v _ =>
    Nat.le_of_lt_succ (Finset.mem_range.mp (hsub v (hcp v).1))
  have hnat (i : ℕ) : AntitoneOn (profileNatScore score i) (Icc a b) := by
    intro v hv w hw hvw
    by_cases hi : i < N
    · simpa only [profileNatScore,dif_pos hi] using hscore ⟨i,hi⟩ hv hw hvw
    · simp only [profileNatScore,dif_neg hi,le_refl]
  have hmu : MonotoneOn cu (Icc a b) := fun v hv w hw hh =>
    least_profile_split_mono hnat hv hw hh (hcu v) (hcu w)
  have hmp : MonotoneOn cp (Icc a b) := fun v hv w hw hh =>
    least_pinned_profile_split_mono hnat hv hw hh (hcp v) (hcp w)
  let fu := profileSplitInverse (N := N) a b cu
  let fp := profileSplitInverse (N := N) a b cp
  obtain ⟨hiu,hvu,hmaxu⟩ := profile_contracted_maximum hab obj score hderiv hcont
    (fun _ => cuts) cu hmu heu (fun v _ => hcu v)
  obtain ⟨hip,hvp,hmaxp⟩ := profile_contracted_maximum hab obj score hderiv hcont
    pcuts cp hmp hep (fun v _ => hcp v)
  have hleft (v : ℝ) (_ : v ∈ Icc a b) (hv : v < pin) : cp v ≤ k :=
    (Finset.mem_filter.mp (by
      simpa only [pcuts,pinnedProfileCuts,if_pos hv] using (hcp v).1 :
        cp v ∈ cuts.filter (· ≤ k))).2
  have hright : k ≤ cp pin :=
    (Finset.mem_filter.mp (by
      simpa only [pcuts,pinnedProfileCuts,if_neg (lt_irrefl pin)] using (hcp pin).1 :
        cp pin ∈ cuts.filter (k ≤ ·))).2
  have hpinfit (i : Fin N) := profile_split_inverse_pin hpin cp hleft hright i
  refine ⟨cu,cp,fu,fp,fun v _ => hcu v,fun v _ => hcp v,
    ⟨profile_split_inverse_mono hab cu,profile_split_inverse_mem hab cu⟩,
    ⟨⟨profile_split_inverse_mono hab cp,profile_split_inverse_mem hab cp⟩,
      fun i => (hpinfit i).1,fun i => (hpinfit i).2⟩,?_,?_,?_⟩
  · rintro f ⟨hm,hi⟩
    exact hmaxu f hm hi (fun v _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (profile_vector_split_le f v)))
  · rintro f ⟨⟨hm,hi⟩,hl,hr⟩
    exact hmaxp f hm hi (fun v _ => profile_vector_split_mem_pinned hm hk hl hr)
  · let U v := (∑ i, score i v) - C v (cu v)
    let P v := (∑ i, score i v) - C v (cp v)
    have heq : (fun v => C v (cp v) - C v (cu v)) = fun v => U v - P v := by
      funext v
      dsimp only [U,P]
      ring
    change (∑ i, obj i (fu i)) - (∑ i, obj i (fp i)) = ∫ v in a..b, C v (cp v) - C v (cu v)
    rw [heq,intervalIntegral.integral_sub (show IntervalIntegrable U volume a b from hiu)
      (show IntervalIntegrable P volume a b from hip)]
    change (∑ i, obj i (fu i)) - (∑ i, obj i (fp i)) = (∫ v in a..b, U v) - ∫ v in a..b, P v
    rw [← (show (∑ i, (obj i (fu i) - obj i a)) = ∫ v in a..b, U v from hvu),
      ← (show (∑ i, (obj i (fp i) - obj i a)) = ∫ v in a..b, P v from hvp),
      Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    ring

#print axioms profile_contracted_gap

end GW.LEANFULLA
