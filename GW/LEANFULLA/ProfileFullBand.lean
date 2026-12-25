import GW.LEANFULLA.ProfileAdditive
import GW.LEANFULLA.ProfileContracted
import GW.LEANFULLA.FixedExteriorGeometry

/-! The finite level identity when every retained term is positive at the cuts. -/

open Filter Set
open scoped BigOperators Interval

noncomputable section

namespace GW.LEANFULLA

open LEANSW (Mark)
open private LEANSW.Mark.hasDerivAt_gap from GW.LEANSW.Switch

private theorem frozenVector_some_iff {N k : ℕ} {T f : Fin N → ℝ} {A B t y : ℝ}
    (hleft : ∀ i, T i < t ↔ i.1 < k) (hne : ∀ i, T i ≠ t) :
    FrozenVector T A B (some (t,y)) f ↔
      (Monotone f ∧ ∀ i, f i ∈ Icc A B) ∧
      (∀ i, i.1 < k → f i ≤ y) ∧ (∀ i, k ≤ i.1 → y ≤ f i) := by
  have hr (i : Fin N) : t < T i ↔ k ≤ i.1 := by
    rw [lt_iff_le_and_ne]
    have he' : t ≤ T i ↔ k ≤ i.1 := by rw [← not_lt, hleft, not_lt]
    exact ⟨fun h => he'.mp h.1,fun h => ⟨he'.mpr h,(hne i).symm⟩⟩
  constructor
  · intro hf
    refine ⟨⟨hf.1,hf.2.1⟩,fun i hi => ?_,fun i hi => ?_⟩
    · exact (hf.2.2 (t,y) (by simp) i).1 ((hleft i).mpr hi)
    · exact (hf.2.2 (t,y) (by simp) i).2 ((hr i).mpr hi)
  · rintro ⟨⟨hf,hb⟩,hl,hh⟩
    refine ⟨hf,hb,?_⟩
    intro p hp i
    have he : (t,y) = p := by simpa using hp
    subst p
    exact ⟨fun h => hl i ((hleft i).mp h),fun h => hh i ((hr i).mp h)⟩

private theorem retained_mark_score_continuous (m : Mark) {A B : ℝ}
    (hp : ∀ v ∈ Icc A B, 0 < m.gap v) : ContinuousOn m.score (Icc A B) := by
  intro v hv
  exact (continuousAt_const.div (LEANSW.Mark.hasDerivAt_gap m v).continuousAt (hp v hv).ne').continuousWithinAt

private theorem retained_mark_score_antitone (m : Mark) {A B : ℝ} (hAB : A ≤ B)
    (hp : ∀ v ∈ Icc A B, 0 < m.gap v) : AntitoneOn m.score (Icc A B) := by
  intro v hv w hw hvw
  rcases hvw.lt_or_eq with hlt | rfl
  · have ha := m.strictAntiOn_deriv (hp A (left_mem_Icc.mpr hAB))
      (hp B (right_mem_Icc.mpr hAB))
    rw [uIcc_of_le hAB] at ha
    simpa only [(m.hasDerivAt_logTerm (hp v hv)).deriv,(m.hasDerivAt_logTerm (hp w hw)).deriv]
      using (ha hv hw hlt).le
  · exact le_rfl

/-- If the retained probabilities are positive throughout the full cut
band, the ordinary free and pinned frozen profiles satisfy (S11.3)
directly on that band. Each least split minimizes the stated finite
prefix over its corresponding candidate set. -/
theorem profile_full_band_gap {a b l u t y : ℝ} {n N k : ℕ} (w : Sample a b n)
    (htw : t ∈ Ioo l u) {E : ℝ → ℝ} (hE : IsCDF E) (hEpos : 0 < likelihood w E)
    (hy : y ∈ Icc (E l) (E u)) {T : Fin N → ℝ}
    (ht : StrictMono T) (hw : ∀ i, T i ∈ Ioo l u)
    (htne : ∀ i, T i ≠ t) (hleft : ∀ i, T i < t ↔ i.1 < k) (hk : k ≤ N)
    (m : Fin N → Mark)
    (hsep : ∀ o ∈ frozenObservations w, o.separated (Ioo l u))
    (henum : ((frozenObservations w).filterMap (LEANSW.Observation.localize (Ioo l u) E)).Perm
      (List.ofFn (fun i => (T i,m i))))
    (hpos : ∀ i v, v ∈ Icc (E l) (E u) → 0 < (m i).gap v) :
    let q := profileNatScore (fun i => (m i).score)
    let cuts := Finset.range (N+1)
    ∃ cu cp : ℝ → ℕ,
      (∀ v ∈ Icc (E l) (E u), IsLeastProfileSplit q v cuts (cu v)) ∧
      (∀ v ∈ Icc (E l) (E u),
        IsLeastProfileSplit q v (pinnedProfileCuts cuts k y v) (cp v)) ∧
      frozenProfile w E l u none - frozenProfile w E l u (some (t,y)) =
        ((∫ v in E l..E u, profilePrefix q v (cp v) - profilePrefix q v (cu v)) : ℝ) := by
  let C := LEANSW.Observation.exteriorLogLikelihood (Ioo l u) E (frozenObservations w)
  let obj (i : Fin N) := (m i).logTerm
  let score (i : Fin N) := (m i).score
  obtain ⟨cu,cp,fu,fp,hcu,hcp,hfu,hfp,hmaxu,hmaxp,hgap⟩ := profile_contracted_gap hy hk
    obj score (fun i v hv => (m i).hasDerivAt_logTerm (hpos i v hv))
    (fun i => retained_mark_score_continuous (m i) (hpos i))
    (fun i => retained_mark_score_antitone (m i) (hy.1.trans hy.2) (hpos i))
  have hlu := htw.1.trans htw.2
  have huf : FrozenVector T (E l) (E u) none fu := ⟨hfu.1,hfu.2,by simp⟩
  have hpf : FrozenVector T (E l) (E u) (some (t,y)) fp :=
    (frozenVector_some_iff hleft htne).mpr hfp
  have hadd (f : Fin N → ℝ) (hf : ∀ i, f i ∈ Icc (E l) (E u)) :
      (C : EReal) + profileAdditiveValue m f = ((C + ∑ i, obj i (f i) : ℝ) : EReal) := by
    rw [profileAdditiveValue,if_pos (fun i => hpos i (f i) (hf i)), EReal.coe_add]
  have hprofile (pin : Option (ℝ × ℝ)) (fstar : Fin N → ℝ)
      (hstar : FrozenVector T (E l) (E u) pin fstar)
      (hp : ∀ p ∈ pin, p.1 ∈ Ioo l u ∧ p.2 ∈ Icc (E l) (E u) ∧ ∀ i, T i ≠ p.1)
      (hmax : ∀ f, FrozenVector T (E l) (E u) pin f →
        (∑ i, obj i (f i)) ≤ (∑ i, obj i (fstar i))) :
      frozenProfile w E l u pin = ((C + ∑ i, obj i (fstar i) : ℝ) : EReal) := by
    rw [frozenProfile_eq_additive w hlu hE hEpos ht hw m pin hp hsep henum]
    apply le_antisymm
    · apply iSup_le
      rintro ⟨f,hf⟩
      rw [hadd f hf.2.1,EReal.coe_le_coe_iff]
      exact add_le_add_left (hmax f hf) C
    · exact le_iSup_of_le ⟨fstar,hstar⟩ (hadd fstar hstar.2.1).ge
  have hu := hprofile none fu huf (by simp) (fun f hf => hmaxu f ⟨hf.1,hf.2.1⟩)
  have hp := hprofile (some (t,y)) fp hpf (by simpa using ⟨htw,hy,htne⟩)
    (fun f hf => hmaxp f ((frozenVector_some_iff hleft htne).mp hf))
  refine ⟨cu,cp,hcu,hcp,?_⟩
  rw [hu,hp,← EReal.coe_sub,add_sub_add_left_eq_sub,hgap]

/-- A separation cutoff dominates the errors at the two cuts and at
the two remote comparison points. Monotonicity then controls every
more distant partner, including when a trial level equals a cut. -/
theorem profile_retained_gap_positive {E : ℝ → ℝ} (hE : IsCDF E)
    {l u p q : ℝ} (hlo : E p < E l) (hhi : E u < E q)
    {o : LEANSW.Observation}
    (hremote : ∀ x x', o = .middle x x' →
      (x ∈ Ioo l u → q ≤ x') ∧ (x' ∈ Ioo l u → x ≤ p))
    {tm : ℝ × Mark} (hmark : o.localize (Ioo l u) E = some tm)
    {v : ℝ} (hv : v ∈ Icc (E l) (E u)) :
    0 < tm.2.gap v := by
  have hzero : 0 ≤ E p :=
    le_of_tendsto hE.2.2.1 ((eventually_le_atBot p).mono fun _ hx => hE.1 hx)
  have hone : E q ≤ 1 :=
    ge_of_tendsto hE.2.2.2 ((eventually_ge_atTop q).mono fun _ hx => hE.1 hx)
  cases o with
  | left x =>
    by_cases hx : x ∈ Ioo l u <;> simp [LEANSW.Observation.localize,hx] at hmark
    subst tm
    exact hzero.trans_lt (hlo.trans_le hv.1)
  | right x =>
    by_cases hx : x ∈ Ioo l u <;> simp [LEANSW.Observation.localize,hx] at hmark
    subst tm
    exact sub_pos.mpr (hv.2.trans_lt (hhi.trans_le hone))
  | middle x x' =>
    by_cases hx : x ∈ Ioo l u
    · have hx' := (hremote x x' rfl).1 hx
      simp [LEANSW.Observation.localize,hx] at hmark
      subst tm
      exact sub_pos.mpr (hv.2.trans_lt (hhi.trans_le (hE.1 hx')))
    · by_cases hx' : x' ∈ Ioo l u <;> simp [LEANSW.Observation.localize,hx,hx'] at hmark
      have hp := (hremote x x' rfl).2 hx'
      subst tm
      exact sub_pos.mpr (((hE.1 hp).trans_lt hlo).trans_le hv.1)

#print axioms profile_full_band_gap
#print axioms profile_retained_gap_positive

/-- For a fixed spatial window, the fitted cut levels are strictly
inside the fitted values at the two ends of the retained cutoff. -/
theorem eventual_mixed_cut_level_separation {y D R B : ℝ}
    (hD : 0 < D) (h0 : 0 < y-D) (h1 : y+D < 1) (hR : 0 < R) (hB : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop,
      let b := LEANI1.cutoff (5/12) n
      let r := LEANI1.scale n
      let l := y-r*R
      let u := y+r*R
      y-b < l ∧ l < u ∧ u < y+b ∧
      ∀ E : ℝ → ℝ, LeanHalv.fitsOn E y D (B*LEANFULLB.cubeRate n) →
        E (y-b) < E l ∧ E u < E (y+b) := by
  filter_upwards [eventually_mixed_fixed_exterior_geometry (z := R) hD h0 h1 hR hB] with n h
  obtain ⟨_,hr,_,hh,_,hlu,_,_,hΔ,_,hbD,hfour,_,_,hwindow⟩ := h
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let l := y-r*R
  let u := y+r*R
  let h := r*(Real.log n)^(1/3 : ℝ)
  have hrr := mul_pos hr hR
  have hleft := hwindow l (left_mem_Icc.mpr hlu.le)
  have hdist : r*R ≤ R*h := by
    have he : |y-r*R-y| = r*R := by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hrr]
    exact (he ▸ hleft.2.1 : r*R ≤ R*h)
  have hfour' : 4*(B*h+R*h) ≤ b := by
    simpa only [abs_of_pos hR,add_mul] using hfour
  have hΔ' : 0 < B*h := hΔ
  have hsep : r*R+2*(B*h) < b := by linarith only [hrr,hdist,hfour',hΔ']
  have hrad : r*R < b := by linarith only [hsep,hΔ']
  change y-b < l ∧ l < u ∧ u < y+b ∧ _
  refine ⟨by dsimp only [l]; linarith only [hrad], hlu, by dsimp only [u]; linarith only [hrad], ?_⟩
  intro E hfit
  rw [← hh] at hfit
  have hL := abs_le.mp (hfit (y-b) ⟨by linarith only [hbD],by linarith only [hbD,hrad,hrr]⟩)
  have hU := abs_le.mp (hfit (y+b) ⟨by linarith only [hbD,hrad,hrr],by linarith only [hbD]⟩)
  have hl := abs_le.mp (hfit l ⟨by dsimp only [l]; linarith only [hbD,hrad],
    by dsimp only [l]; linarith only [hD,hrr]⟩)
  have hu := abs_le.mp (hfit u ⟨by dsimp only [u]; linarith only [hD,hrr],
    by dsimp only [u]; linarith only [hbD,hrad]⟩)
  have hhL : E (y-b) - (y-b) ≤ B*h := hL.2
  have hhU : -(B*h) ≤ E (y+b) - (y+b) := hU.1
  have hhl : -(B*h) ≤ E l - (y-r*R) := hl.1
  have hhu : E u - (y+r*R) ≤ B*h := hu.2
  exact ⟨by linarith only [hhL,hhl,hsep],by linarith only [hhU,hhu,hsep]⟩

#print axioms eventual_mixed_cut_level_separation

end GW.LEANFULLA
