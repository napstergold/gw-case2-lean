import GW.LEANFULLA.FixedDistinct
import GW.LEANFULLA.FixedExterior
import GW.LEANFULLA.FixedOccupancy
import GW.LEANFULLA.FixedSwitch
import GW.LEANFULLA.GrowingLocalization

/-! A common mixed-schedule event supplies the two oracle-gap implications. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX LEANJ4A
open LEANG3 (Except)
open LEANSW (Observation)
open LEANG2 (GoodWindow observations)
open private ofCell from GW.LEANG2.Model
open private outside_band_of_distance from GW.LEANFULLA.FixedPrefix
open private scale_pos from GW.LEANJ2.SecondMoment

private theorem mixed_fixed_good_geometry {n : ℕ} {s : LEANG1.Sample n} {cells : CellSample n}
    (hs : LEANG1.reduce ∘ s = cells) {x y r R δ b : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hδR : δ < R) (hx : x ∈ Ioo 0 1) (hb : r*R ≤ b)
    (hremote : ∀ i v w, cells i = .inr (.inl (v,w)) →
      (v ∈ Icc (y-r*R) (y+r*R) → b ≤ |w-y|) ∧ (w ∈ Icc (y-r*R) (y+r*R) → b ≤ |v-y|))
    (hdistinct : ∀ W : Set ℝ,
      ((observations s |>.filterMap (Observation.localize W id)).map Prod.fst).Nodup)
    (hocc : (∃ i v w, cells i = .inr (.inl (v,w)) ∧ v ∈ Ioo (y-r*δ) y ∧ y+b ≤ w) ∧
      (∃ i v w, cells i = .inr (.inl (v,w)) ∧ v ∈ Ioo y (y+r*δ) ∧ y+b ≤ w)) :
    GoodWindow (observations s) ∅ x y r R δ := by
  classical
  let W := Ioo (y-r*R) (y+r*R)
  have hobs : observations s = List.ofFn (fun i => ofCell (cells i)) := by
    unfold observations
    congr 1
    funext i
    exact congrArg ofCell (congrFun hs i)
  have htag {v w : ℝ} {i : Fin n} (he : ofCell (cells i) = .middle v w) :
      cells i = .inr (.inl (v,w)) := by
    rcases hc : cells i with t | (⟨a,d⟩ | t)
    · simp [hc,ofCell] at he
    · simpa [hc,ofCell]
        using he
    · simp [hc,ofCell] at he
  have hsep := (LEANG2.cutoff_oracle_on_good (data := observations s) (truth := id) (x := x) hb
    (fun v w hm => by
      rw [hobs] at hm
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
      have h := hremote i v w (htag hi)
      exact ⟨fun hv => outside_band_of_distance (h.1 (Ioo_subset_Icc_self hv)),
        fun hw => outside_band_of_distance (h.2 (Ioo_subset_Icc_self hw))⟩)).1
  have hin (i : Fin n) {v w : ℝ} (he : cells i = .inr (.inl (v,w))) (hv : v ∈ W) :
      v ∈ ((observations s |>.filterMap (Observation.localize W id)).map Prod.fst) := by
    rw [List.map_filterMap]
    apply List.mem_filterMap.mpr
    refine ⟨.middle v w, ?_, by simp [Observation.localize,hv]⟩
    rw [hobs]
    exact List.mem_ofFn.mpr ⟨i,by rw [he]; rfl⟩
  have hinner := mul_lt_mul_of_pos_left hδR hr
  have hrad := mul_pos hr hδ
  obtain ⟨⟨i,v,w,hi,hv,_⟩,⟨j,v',w',hj,hv',_⟩⟩ := hocc
  have hvW : v ∈ W := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hvW' : v' ∈ W := ⟨by linarith [hv'.1],by linarith [hv'.2]⟩
  exact ⟨hr,hδ,hδR,hx,hsep,hdistinct W,⟨v,hin i hi hvW,Ioo_subset_Icc_self hv⟩,
    ⟨v',hin j hj hvW',Ioo_subset_Icc_self hv'⟩,by simp⟩

set_option maxHeartbeats 1200000 in
/-- First choose a large window, then a large sample size at that window.
On one measurable event both oracle-gap implications hold for every
ordinary maximizing CDF. -/
theorem eventual_mixed_fixed_switch {t₀ t₁ : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw t₀ t₁)} [IsProbabilityMeasure η]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo t₀ t₁)) (hI : MapsTo H (Ioo t₀ t₁) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J) {y : ℝ} (hy : y ∈ Ioo 0 1) (hdiag : 0 < J (y,y))
    (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let μ := transformDesign η hH hI
    ∀ᶠ R : ℕ in atTop, ∀ δ ξ : ℝ, 0 < δ → δ < (R:ℝ) → 0 < ξ → ∀ᶠ n : ℕ in atTop,
      let x := y+LEANI1.scale n*z
      Except (cellSampleLaw μ n) (ENNReal.ofReal ε) (fun cells =>
        let oracle := mixedOracleWindow y (5/12) z R n cells
        (2*ξ < sInf (oracle '' Icc (-(R:ℝ)) δ) - sInf (oracle '' Icc (-(R:ℝ)) R) →
          ∀ F ∈ maximizingFits reducedLikelihood cells, F y ≤ x) ∧
        (2*ξ < sInf (oracle '' Icc (-δ) (R:ℝ)) - sInf (oracle '' Icc (-(R:ℝ)) R) →
          ∀ F ∈ maximizingFits reducedLikelihood cells, x < F y)) := by
  let μ := transformDesign η hH hI
  have hμ := mixed_smooth_for_halving hm hH hI hd
  obtain ⟨_, hprob⟩ := mixed_cellLaw_instances hm hH hI hd
  letI : IsProbabilityMeasure (cellLaw μ) := hprob
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨_,_,_,_,hExterior⟩ := eventual_mixed_fixed_exterior hm hH hI hd hy hdiag
  obtain ⟨_,_,_,_,hExterior⟩ := hExterior e he
  have hbig := eventual_mixed_growing_two_sided hm hH hI hd hy hdiag z he
  have hclock := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [hclock.eventually hbig] with R hR
  intro δ ξ hδ hδR hξ
  have hR₀ : (0:ℝ) < R := hδ.trans hδR
  have htwo (r : ℝ) : 2*r*((1/2:ℝ)*R) = r*R := by ring
  filter_upwards [hR,hExterior (z := z) hR₀ hξ,
    eventual_mixed_retained_separation hμ hy hR₀.le he,
    eventual_mixed_fixed_occupancy hμ hy hdiag hδ he,
    LEANI1.eventually_cutoff_geometry (z := z) (R := (R:ℝ)) hy.1 hy.2
      (by norm_num : (0:ℝ) < 5/12),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1]
    with n hbound hext hsep hocc ⟨hb,hby,hby',hz,hRb⟩ hn
  let r := LEANI1.scale n
  let b := LEANI1.cutoff (5/12) n
  let a := y-r*R
  let u := y+r*R
  let x := y+r*z
  change 0 < b at hb
  change b ≤ y at hby
  change b ≤ 1-y at hby'
  have hr := scale_pos hn
  have hRb' : r*(R:ℝ) < b/2 := by simpa only [abs_of_pos hR₀] using hRb
  have hz' : |x-y| ≤ b/2 := hz
  obtain ⟨hxl,hxu⟩ := abs_le.mp hz'
  have hx : x ∈ Ioo 0 1 := by
    change 0 < y+r*z ∧ y+r*z < 1
    dsimp only [x] at hxl hxu
    exact ⟨by linarith only [hb,hby,hxl],by linarith only [hb,hby',hxu]⟩
  have hp : 0 < r*(R:ℝ) := mul_pos hr hR₀
  have ha : a ∈ Ioo 0 1 := ⟨by dsimp [a]; linarith only [hb,hby,hRb'],
    by dsimp [a]; linarith only [hy.2,hp]⟩
  have hu : u ∈ Ioo 0 1 := ⟨by dsimp [u]; linarith only [hy.1,hp],
    by dsimp [u]; linarith only [hb,hby',hRb']⟩
  have hlo : y-b < a := by dsimp [a]; linarith only [hb,hRb']
  have hhi : u < y+b := by dsimp [u]; linarith only [hb,hRb']
  have hcuts := mixed_growing_cut_exception hμ n {a,u}
  have hdistinct := Except.of_outer (le_of_eq (ae_iff.mp (ae_mixed_fixed_distinct hμ n)))
  refine ((((hbound.union hext).union hsep).union hocc).union
    (hcuts.union hdistinct)).mono ?_ ?_
  · simp only [add_zero]
    rw [← ENNReal.ofReal_add he.le he.le,← ENNReal.ofReal_add (by positivity) he.le,
      ← ENNReal.ofReal_add (by positivity) he.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp [e]; linarith)
  · rintro cells ⟨⟨⟨⟨hbound,⟨hlegal,hext⟩⟩,hsep⟩,hocc⟩,hcuts,hdistinct⟩
    obtain ⟨s,hs,hcut,_⟩ := hcuts hlegal
    have hend (i j) : (s i).1.val j ≠ a ∧ (s i).1.val j ≠ u := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hcut i j
    have hremote i v w (heq : cells i = .inr (.inl (v,w))) :
        (v ∈ Icc a u → b ≤ |w-y|) ∧ (w ∈ Icc a u → b ≤ |v-y|) := by
      have ht : (v,w) ∈ LEANG1.orderedTriangle 0 1 := by
        have hi := hlegal i
        rw [heq] at hi
        exact hi
      simpa only [a,u,mul_comm r (R:ℝ)] using hsep i (v,w) heq ht
    have hgeo := mixed_fixed_good_geometry hs hr hδ hδR hx (by linarith only [hb,hRb'])
      hremote (hdistinct s hs) hocc
    have hbound' F (hF : F ∈ maximizingFits reducedLikelihood cells) : F a < x ∧ x < F u := by
      simpa only [htwo,a,u,x] using hbound F hF
    exact mixed_fixed_switch_on_good hs hξ.le hr ha hu hlo hhi hend hremote
      hgeo hbound' (fun F hF => (hext F hF).2.2)

#print axioms eventual_mixed_fixed_switch

end GW.LEANFULLA
