import GW.LEANFULLA.ProfileFrozen
import GW.LEANG2.Switch

/-! Reduce the frozen CDF profiles to ordered coordinates. -/

open Filter Function Set
open scoped BigOperators Topology

noncomputable section

namespace GW.LEANFULLA

open LEANSW (Mark Observation)
open LEANG2 (mass)
open private mass_eq_of_localize sum_log_eq from GW.LEANG2.Switch
open private LEANSW.Observation.sum_logTerm_localize from GW.LEANSW.Separation

/-- Interpolate finite interior values and leave the prescribed exterior
fixed, including both cuts. Visits that do not affect the likelihood need
no extra coordinates. -/
theorem exists_frozen_interpolation {l u : ℝ} (hlu : l < u)
    {E v : ℝ → ℝ} (hE : IsCDF E) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Ioo l u) (hv : MonotoneOn v S)
    (hb : ∀ t ∈ S, v t ∈ Icc (E l) (E u)) :
    ∃ F, IsCDF F ∧ EqOn F E (Ioo l u)ᶜ ∧ EqOn F v S := by
  let A (x : ℝ) := insert (E l) (v '' ((S : Set ℝ) ∩ Iic x))
  let V (x : ℝ) := sSup (A x)
  let F (x : ℝ) := if x ∈ Ioo l u then V x else E x
  have hne (x : ℝ) : (A x).Nonempty := insert_nonempty _ _
  have hbound (x : ℝ) : ∀ w ∈ A x, w ≤ E u := by
    rintro w (rfl | ⟨t, ht, rfl⟩)
    · exact hE.1 hlu.le
    · exact (hb t ht.1).2
  have hVlo (x : ℝ) : E l ≤ V x := le_csSup ⟨E u,hbound x⟩ (mem_insert _ _)
  have hVhi (x : ℝ) : V x ≤ E u := csSup_le (hne x) (hbound x)
  have hVmono : Monotone V := fun x y hxy =>
    csSup_le_csSup ⟨E u,hbound y⟩ (hne x)
      (insert_subset_insert (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy))))
  have hVeq (x : ℝ) (hx : x ∈ S) : V x = v x := by
    apply le_antisymm (csSup_le (hne x) ?_)
      (le_csSup ⟨E u,hbound x⟩ (Or.inr ⟨x,⟨hx,mem_Iic.mpr le_rfl⟩,rfl⟩))
    rintro w (rfl | ⟨t,ht,rfl⟩)
    · exact (hb x hx).1
    · exact hv ht.1 hx ht.2
  have hmono : Monotone F := by
    intro x y hxy
    by_cases hx : x ∈ Ioo l u <;> by_cases hy : y ∈ Ioo l u
    · simpa only [F,if_pos hx,if_pos hy] using hVmono hxy
    · have huy : u ≤ y := le_of_not_gt fun hyu => hy ⟨hx.1.trans_le hxy,hyu⟩
      simpa only [F,if_pos hx,if_neg hy] using (hVhi x).trans (hE.1 huy)
    · have hxl : x ≤ l := le_of_not_gt fun hlx => hx ⟨hlx,hxy.trans_lt hy.2⟩
      simpa only [F,if_neg hx,if_pos hy] using (hE.1 hxl).trans (hVlo y)
    · simpa only [F,if_neg hx,if_neg hy] using hE.1 hxy
  have hright (x : ℝ) : ContinuousWithinAt F (Ici x) x := by
    by_cases hx : x < l ∨ u ≤ x
    · have heq : F =ᶠ[𝓝[Ici x] x] E := by
        rcases hx with hxl | hux
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxl)] with y hy
          exact if_neg fun hy' => (not_lt_of_ge hy.le) hy'.1
        · filter_upwards [self_mem_nhdsWithin (s := Ici x)] with y hy
          exact if_neg fun hy' => (not_lt_of_ge (hux.trans hy)) hy'.2
      exact (hE.2.1 x).congr_of_eventuallyEq heq (if_neg (fun h =>
        hx.elim (fun z => (not_lt_of_ge z.le) h.1) (fun z => (not_lt_of_ge z) h.2)))
    · push_neg at hx
      have hnear : ∀ᶠ y : ℝ in 𝓝 x, ∀ t ∈ (S : Set ℝ) ∩ Ioi x, y < t :=
        (S.finite_toSet.subset inter_subset_left).eventually_all.mpr
          (fun t ht => Iio_mem_nhds (show x < t from ht.2))
      have heq : F =ᶠ[𝓝[Ici x] x] fun _ => F x := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
          self_mem_nhdsWithin (s := Ici x)] with y hy hyu hxy
        have hset : (S : Set ℝ) ∩ Iic y = (S : Set ℝ) ∩ Iic x := by
          ext t
          exact and_congr_right fun ht =>
            ⟨fun hty => mem_Iic.mpr (le_of_not_gt fun hxt =>
              (not_lt_of_ge (mem_Iic.mp hty)) (hy t ⟨ht,hxt⟩)),
              fun htx => mem_Iic.mpr ((mem_Iic.mp htx).trans hxy)⟩
        have hyv : V y = V x := by simp only [V,A,hset]
        by_cases h : x = l
        · subst x
          have hEmpty : (S : Set ℝ) ∩ Iic l = ∅ := by
            apply eq_empty_iff_forall_not_mem.mpr
            rintro t ⟨ht,htl⟩
            exact (not_lt_of_ge htl) (hS ht).1
          have hVl : V l = E l := by simp [V,A,hEmpty]
          simp only [F,mem_Ioo,lt_irrefl,false_and,if_false]
          split
          · exact hyv.trans hVl
          · have hyEq : y = l := le_antisymm (le_of_not_gt fun hly => ‹¬ (l < y ∧ y < u)› ⟨hly,hyu⟩) hxy
            rw [hyEq]
        · have hxW : x ∈ Ioo l u := ⟨lt_of_le_of_ne hx.1 (Ne.symm h),hx.2⟩
          simpa only [F,if_pos hxW,if_pos (show y ∈ Ioo l u from ⟨hxW.1.trans_le hxy,hyu⟩)] using hyv
      exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl
  have hout : EqOn F E (Ioo l u)ᶜ := fun _ ht => if_neg ht
  have hbot : Tendsto F atBot (𝓝 0) := hE.2.2.1.congr' (by
    filter_upwards [eventually_le_atBot l] with t ht
    exact (hout (fun h => (not_lt_of_ge ht) h.1)).symm)
  have htop : Tendsto F atTop (𝓝 1) := hE.2.2.2.congr' (by
    filter_upwards [eventually_ge_atTop u] with t ht
    exact (hout (fun h => (not_lt_of_ge ht) h.2)).symm)
  exact ⟨F,⟨hmono,hright,hbot,htop⟩,hout,fun t ht => (if_pos (hS ht)).trans (hVeq t ht)⟩

#print axioms exists_frozen_interpolation

/-- The constraints on the informative coordinates of a frozen profile. -/
def FrozenVector {N : ℕ} (T : Fin N → ℝ) (A B : ℝ) (pin : Option (ℝ × ℝ))
    (f : Fin N → ℝ) : Prop :=
  Monotone f ∧ (∀ i, f i ∈ Icc A B) ∧
    ∀ p ∈ pin, ∀ i, (T i < p.1 → f i ≤ p.2) ∧ (p.1 < T i → p.2 ≤ f i)

theorem exists_frozen_vector_interpolation {l u : ℝ} (hlu : l < u)
    {E : ℝ → ℝ} (hE : IsCDF E) {N : ℕ} {T f : Fin N → ℝ}
    (ht : StrictMono T) (hw : ∀ i, T i ∈ Ioo l u) (pin : Option (ℝ × ℝ))
    (hp : ∀ p ∈ pin, p.1 ∈ Ioo l u ∧ p.2 ∈ Icc (E l) (E u) ∧ ∀ i, T i ≠ p.1)
    (hf : FrozenVector T (E l) (E u) pin f) :
    ∃ F, IsCDF F ∧ EqOn F E (Ioo l u)ᶜ ∧
      (∀ p ∈ pin, F p.1 = p.2) ∧ ∀ i, F (T i) = f i := by
  classical
  let Q := Finset.univ.image (fun i => (T i,f i)) ∪ pin.toList.toFinset
  let S := Q.image Prod.fst
  have hdata (p : ℝ × ℝ) : p ∈ Q ↔ (∃ i, (T i,f i) = p) ∨ p ∈ pin := by
    simp [Q]
  have hmono (p q : ℝ × ℝ) (hP : p ∈ Q) (hQ : q ∈ Q) (h : p.1 ≤ q.1) : p.2 ≤ q.2 := by
    rcases (hdata p).mp hP with ⟨i,rfl⟩ | hi
    · rcases (hdata q).mp hQ with ⟨j,rfl⟩ | hj
      · exact hf.1 (ht.le_iff_le.mp h)
      · exact (hf.2.2 q hj i).1 (lt_of_le_of_ne h ((hp q hj).2.2 i))
    · rcases (hdata q).mp hQ with ⟨j,rfl⟩ | hj
      · exact (hf.2.2 p hi j).2 (lt_of_le_of_ne h ((hp p hi).2.2 j).symm)
      · have he : p = q := by cases pin <;> simp_all
        exact (congrArg Prod.snd he).le
  have hvalues (p : ℝ × ℝ) (hP : p ∈ Q) : p.1 ∈ Ioo l u ∧ p.2 ∈ Icc (E l) (E u) := by
    rcases (hdata p).mp hP with ⟨i,rfl⟩ | hi
    · exact ⟨hw i,hf.2.1 i⟩
    · exact ⟨(hp p hi).1,(hp p hi).2.1⟩
  let v (t : ℝ) := sSup {z : ℝ | (t,z) ∈ Q}
  have hv (p : ℝ × ℝ) (hP : p ∈ Q) : v p.1 = p.2 := by
    have he : {z : ℝ | (p.1,z) ∈ Q} = {p.2} := by
      ext z
      refine ⟨fun hz => ?_,fun hz => ?_⟩
      · exact mem_singleton_iff.mpr (le_antisymm
          (hmono (p.1,z) p hz hP le_rfl) (hmono p (p.1,z) hP hz le_rfl))
      · rwa [mem_singleton_iff.mp hz]
    simp only [v,he,csSup_singleton]
  have hwin : (S : Set ℝ) ⊆ Ioo l u := by
    intro t ht'
    obtain ⟨p,hP,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht')
    exact (hvalues p hP).1
  have hvmono : MonotoneOn v S := by
    intro x hx y hy hxy
    obtain ⟨p,hP,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨q,hQ,rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hv p hP,hv q hQ]
    exact hmono p q hP hQ hxy
  have hvbound : ∀ t ∈ S, v t ∈ Icc (E l) (E u) := by
    intro t ht'
    obtain ⟨p,hP,rfl⟩ := Finset.mem_image.mp ht'
    rw [hv p hP]
    exact (hvalues p hP).2
  obtain ⟨F,hF,hout,hfit⟩ := exists_frozen_interpolation hlu hE S hwin hvmono hvbound
  refine ⟨F,hF,hout,fun p hi => ?_,fun i => ?_⟩
  · have hP := (hdata p).mpr (Or.inr hi)
    exact (hfit (Finset.mem_image_of_mem Prod.fst hP)).trans (hv p hP)
  · have hP := (hdata (T i,f i)).mpr (Or.inl ⟨i,rfl⟩)
    exact (hfit (Finset.mem_image_of_mem Prod.fst hP)).trans (hv (T i,f i) hP)

open private ofCell from GW.LEANG2.Model

/-- This list is in sample order and retains all observed cell factors. -/
def frozenObservations {a b : ℝ} {n : ℕ} (w : Sample a b n) : List LEANSW.Observation :=
  List.ofFn fun i => ofCell (occupiedCell (w i))

private theorem frozen_product_eq {a b : ℝ} {n : ℕ} (w : Sample a b n) (F : ℝ → ℝ) :
    likelihood w F = ((frozenObservations w).map (mass F)).prod := by
  rw [frozenObservations,List.map_ofFn,List.prod_ofFn]
  unfold likelihood LEANMIX.reducedLikelihood
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply]
  cases occupiedCell (w i) with
  | inl v => rfl
  | inr c => cases c <;> rfl

/-- The ordinary log likelihood with its zero-product convention. -/
def profileAdditiveValue {N : ℕ} (m : Fin N → Mark) (f : Fin N → ℝ) : EReal :=
  if ∀ i, 0 < (m i).gap (f i) then
    ((∑ i, (m i).logTerm (f i)) : ℝ)
  else ⊥

private theorem frozen_log_eq {a b l u : ℝ} {n N : ℕ} (w : Sample a b n)
    {E F : ℝ → ℝ} (hout : EqOn F E (Ioo l u)ᶜ) (T : Fin N → ℝ) (m : Fin N → Mark)
    (hsep : ∀ o ∈ frozenObservations w, o.separated (Ioo l u))
    (henum : ((frozenObservations w).filterMap (Observation.localize (Ioo l u) E)).Perm
      (List.ofFn (fun i => (T i,m i))))
    (hconst : ∀ o ∈ frozenObservations w,
      o.localize (Ioo l u) E = none → 0 < mass E o)
    (hnonneg : ∀ o ∈ frozenObservations w, 0 ≤ mass F o) :
    logLikelihood (likelihood w F) =
      (Observation.exteriorLogLikelihood (Ioo l u) E (frozenObservations w) : EReal) +
      profileAdditiveValue m (F ∘ T) := by
  have hrow (i : Fin N) : ∃ o ∈ frozenObservations w,
      o.localize (Ioo l u) E = some (T i,m i) := by
    apply List.mem_filterMap.mp
    exact henum.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hpos : (∀ o ∈ frozenObservations w, 0 < mass F o) ↔ ∀ i, 0 < (m i).gap (F (T i)) := by
    constructor
    · intro h i
      obtain ⟨o,ho,hm⟩ := hrow i
      simpa only [mass_eq_of_localize hout (hsep o ho),hm] using h o ho
    · intro h o ho
      have he := mass_eq_of_localize hout (hsep o ho)
      cases hloc : o.localize (Ioo l u) E with
      | none => simpa only [he,hloc] using hconst o ho hloc
      | some p =>
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp (henum.mem_iff.mp
          (List.mem_filterMap.mpr ⟨o,ho,hloc⟩))
        simpa only [he,hloc,← hi] using h i
  rw [frozen_product_eq]
  unfold profileAdditiveValue
  simp only [Function.comp_apply]
  by_cases hp : ∀ i, 0 < (m i).gap (F (T i))
  · have hp' := hpos.mpr hp
    have hprod : 0 < ((frozenObservations w).map (mass F)).prod :=
      List.prod_pos (by simpa using hp')
    rw [logLikelihood,if_pos hprod,if_pos hp,← EReal.coe_add,← sum_log_eq hp']
    congr 1
    rw [LEANSW.Observation.sum_logTerm_localize hout hsep, (henum.map
      fun tm => tm.2.logTerm (F tm.1)).sum_eq, List.map_ofFn, List.sum_ofFn]
    rfl
  · have hz : ((frozenObservations w).map (mass F)).prod = 0 := by
      push_neg at hp
      obtain ⟨i,hi⟩ := hp
      obtain ⟨o,ho,hm⟩ := hrow i
      have he : mass F o = (m i).gap (F (T i)) := by
        rw [mass_eq_of_localize hout (hsep o ho),hm]
      have hz : mass F o = 0 := le_antisymm (he.symm ▸ hi) (hnonneg o ho)
      exact List.prod_eq_zero (List.mem_map.mpr ⟨o,ho,hz⟩)
    rw [hz,logLikelihood,if_neg (lt_irrefl _),if_neg hp,EReal.add_bot]

#print axioms exists_frozen_vector_interpolation
#print axioms frozen_log_eq

private theorem frozen_mass_nonneg {a b : ℝ} {n : ℕ} (w : Sample a b n)
    {F : ℝ → ℝ} (hF : IsCDF F) :
    ∀ o ∈ frozenObservations w, 0 ≤ mass F o := by
  intro o ho
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ho
  obtain ⟨j,t,k⟩ := w i
  have h0 (x : ℝ) : 0 ≤ F x :=
    le_of_tendsto hF.2.2.1 ((eventually_le_atBot x).mono fun _ hx => hF.1 hx)
  have h1 (x : ℝ) : F x ≤ 1 :=
    ge_of_tendsto hF.2.2.2 ((eventually_ge_atTop x).mono fun _ hx => hF.1 hx)
  induction k using Fin.cases with
  | zero => exact h0 _
  | succ k =>
    induction k using Fin.lastCases with
    | last =>
      simpa only [occupiedCell,Fin.cases_succ,Fin.lastCases_last,ofCell,mass] using sub_nonneg.mpr (h1 _)
    | cast h =>
      simp only [occupiedCell,Fin.cases_succ,Fin.lastCases_castSucc,ofCell,mass]
      exact sub_nonneg.mpr (hF.1 (t.2.1 (Fin.castSucc_lt_succ h)).le)

/-- On separation, every feasible frozen CDF gives a feasible finite
vector with exactly the same log likelihood, and conversely. The
identity includes competitors with zero likelihood. -/
theorem frozenProfile_eq_additive {a b l u : ℝ} {n N : ℕ} (w : Sample a b n) (hlu : l < u)
    {E : ℝ → ℝ} (hE : IsCDF E) (hpos : 0 < likelihood w E)
    {T : Fin N → ℝ} (ht : StrictMono T) (hw : ∀ i, T i ∈ Ioo l u)
    (m : Fin N → Mark) (pin : Option (ℝ × ℝ))
    (hp : ∀ p ∈ pin, p.1 ∈ Ioo l u ∧ p.2 ∈ Icc (E l) (E u) ∧ ∀ i, T i ≠ p.1)
    (hsep : ∀ o ∈ frozenObservations w, o.separated (Ioo l u))
    (henum : ((frozenObservations w).filterMap (Observation.localize (Ioo l u) E)).Perm
      (List.ofFn (fun i => (T i,m i)))) :
    frozenProfile w E l u pin =
      ⨆ f : {f : Fin N → ℝ // FrozenVector T (E l) (E u) pin f},
        (Observation.exteriorLogLikelihood (Ioo l u) E (frozenObservations w) : EReal) +
        profileAdditiveValue m f := by
  have hconst (o) (ho : o ∈ frozenObservations w) : 0 < mass E o := by
    apply lt_of_le_of_ne (frozen_mass_nonneg w hE o ho)
    intro hz
    exact hpos.ne' ((frozen_product_eq w E).trans
      (List.prod_eq_zero (List.mem_map.mpr ⟨o,ho,hz.symm⟩)))
  have hlog (F) (hF : IsCDF F) (hout : EqOn F E (Ioo l u)ᶜ) :
      logLikelihood (likelihood w F) =
        (Observation.exteriorLogLikelihood (Ioo l u) E (frozenObservations w) : EReal) +
        profileAdditiveValue m (F ∘ T) :=
    frozen_log_eq w hout T m hsep henum (fun o ho _ => hconst o ho) (frozen_mass_nonneg w hF)
  unfold frozenProfile
  apply le_antisymm
  · apply iSup_le
    rintro ⟨F,hF,hout,hpin⟩
    have hl : F l = E l := hout (fun h => lt_irrefl l h.1)
    have hu : F u = E u := hout (fun h => lt_irrefl u h.2)
    have hvec : FrozenVector T (E l) (E u) pin (F ∘ T) := by
      refine ⟨hF.1.comp ht.monotone,fun i => ?_,fun p hP i => ?_⟩
      · exact ⟨hl.symm ▸ hF.1 (hw i).1.le,hu.symm ▸ hF.1 (hw i).2.le⟩
      · exact ⟨fun h => hpin p hP ▸ hF.1 h.le,fun h => hpin p hP ▸ hF.1 h.le⟩
    exact le_iSup_of_le ⟨F ∘ T,hvec⟩ (hlog F hF hout).le
  · apply iSup_le
    rintro ⟨f,hf⟩
    obtain ⟨F,hF,hout,hpin,he⟩ := exists_frozen_vector_interpolation hlu hE ht hw pin hp hf
    have hf' : F ∘ T = f := funext he
    exact le_iSup_of_le ⟨F,hF,hout,hpin⟩ (by rw [hlog F hF hout,hf'])

#print axioms frozenProfile_eq_additive

end GW.LEANFULLA
