import GW.LEANFULLC.CombDensity

/-! Only the three smooth cores reach the diagonal in the comb design. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace GW.LEANFULLC

private theorem comb_peak_zero_above {D : CombDesign} (h : D.allowed) (i : Fin 3)
    {x : ℝ} (hx : (3/5:ℝ) ≤ x) : D.peakAt i x = 0 := by
  obtain ⟨_,_,_,_,_,_,hν,_,_,_,_,_,_,_,_,_,_,hsupport,_⟩ := h
  have hi : ((i:ℕ):ℝ) ≤ 2 := by
    have := i.isLt
    exact_mod_cast (by omega : (i:ℕ) ≤ 2)
  have hnot : x-coreStart i ∉ tsupport D.peak := by
    intro hs
    have hh := (hsupport hs).2
    unfold coreStart at hh
    linarith only [hh,hx,hν,hi]
  change D.peak (x-coreStart i) = 0
  by_contra hn
  exact hnot (subset_closure (Function.mem_support.mpr hn))

/-- The ordered density agrees with its smooth core expression on a
strip of width seven hundredths. -/
theorem comb_density_eq_core_on_strip {D : CombDesign} (h : D.allowed) :
    EqOn D.density (fun p => D.kappa*(∑ i : Fin 3, D.bumpAt i p.1*D.bumpAt i p.2))
      (orderedStrip 0 1 (7/100)) := by
  classical
  intro p hp
  have hgap : p.2-p.1 ≤ (7/100:ℝ) := hp.2
  have hlinks (i : Fin 3) : p ∉ core i ×ˢ returnBand i := by
    intro hp'
    have hi : ((i:ℕ):ℝ) ≤ 2 := by
      have := i.isLt
      exact_mod_cast (by omega : (i:ℕ) ≤ 2)
    have ht : p.1 ≤ coreStart i+1/10 := hp'.1.2
    have hu : (68:ℝ)/100+(i:ℕ)/50 ≤ p.2 := hp'.2.1
    unfold coreStart at ht
    linarith only [hgap,ht,hu,hi]
  have hlinksz : ∑ i : Fin 3, (core i ×ˢ returnBand i).indicator (fun _ => (1:ℝ)) p = 0 :=
    Finset.sum_eq_zero fun i _ => indicator_of_not_mem (hlinks i) _
  have hret (S : Set ℝ) (hS : S ⊆ Icc (4/5 : ℝ) (69/80)) (i : Fin 3) (q : ℝ) :
      S.indicator (fun _ => q*D.peakAt i p.1) p.2 = 0 := by
    rw [indicator_apply]
    split_ifs with hu
    · rw [comb_peak_zero_above h i (by linarith only [hgap,(hS hu).1]),mul_zero]
    · rfl
  have hR := (comb_return_sets h).2.2
  have hF : ((Icc (75/100:ℝ) (87/100)) \ (D.earlyReturns ∪ D.lateReturns)).indicator
      (fun _ => D.filler*D.peakAt 0 p.1) p.2 = 0 := by
    rw [indicator_apply]
    split_ifs with hu
    · have hh : (75/100:ℝ) ≤ p.2 := hu.1.1
      rw [comb_peak_zero_above h 0 (by linarith only [hh,hgap]),mul_zero]
    · rfl
  have hout : p ∉ (((Icc (0:ℝ) (68/100) \ ⋃ i : Fin 3, core i) ∪ Icc (74/100) (75/100)) ×ˢ
      Icc (87/100:ℝ) 1) := by
    rintro ⟨hp1,hp2⟩
    have hlarge : (87/100:ℝ) ≤ p.2 := hp2.1
    rcases hp1 with ht | ht
    · have hsmall : p.1 ≤ (68/100:ℝ) := ht.1.2
      linarith only [hlarge,hsmall,hgap]
    · have hsmall : p.1 ≤ (75/100:ℝ) := ht.2
      linarith only [hlarge,hsmall,hgap]
  unfold CombDesign.density
  rw [indicator_of_mem hp.1,hlinksz,hret D.earlyReturns (subset_union_left.trans hR),
    hret D.lateReturns (subset_union_right.trans hR),hF,indicator_of_not_mem hout]
  simp only [add_zero]

/-- The diagonal strip is smooth for every allowed comb design. -/
theorem comb_density_smooth_on_strip {D : CombDesign} (h : D.allowed) :
    ContDiffOn ℝ ∞ D.density (orderedStrip 0 1 (7/100)) := by
  have heq := comb_density_eq_core_on_strip h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hb,_⟩ := h
  have hc (i : Fin 3) : ContDiff ℝ ∞ (D.bumpAt i) := hb.comp (contDiff_id.sub contDiff_const)
  have hprod (i : Fin 3) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => D.bumpAt i p.1*D.bumpAt i p.2) :=
    ((hc i).comp contDiff_fst).mul ((hc i).comp contDiff_snd)
  have hsum : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∑ i : Fin 3, D.bumpAt i p.1*D.bumpAt i p.2) := by
    simpa only [Fin.sum_univ_three] using ((hprod 0).add (hprod 1)).add (hprod 2)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      D.kappa*(∑ i : Fin 3, D.bumpAt i p.1*D.bumpAt i p.2)) := contDiff_const.mul hsum
  exact hs.contDiffOn.congr heq

/-- At the targets of Theorem 8, the middle core is flat and the two
other cores contribute zero to the diagonal. -/
theorem comb_target_diagonal {D : CombDesign} (h : D.allowed) {y : ℝ}
    (hy : y ∈ Ioo (325/1000 : ℝ) (375/1000)) : D.density (y,y) = D.kappa := by
  have heq := comb_density_eq_core_on_strip h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hSupport,_,hFlat,_⟩ := h
  have hUnit : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hyS : (y,y) ∈ orderedStrip 0 1 (7/100) := ⟨⟨hUnit,hUnit,le_rfl⟩, by norm_num⟩
  have hz (i : Fin 3) (hxi : y-coreStart i ∉ Ioo (0:ℝ) (1/10)) : D.bumpAt i y = 0 := by
    change D.bump (y-coreStart i) = 0
    by_contra hn
    exact hxi (hSupport (subset_closure (Function.mem_support.mpr hn)))
  have h₀ : D.bumpAt 0 y = 0 := hz 0 (fun hy' => by
    have hh := hy'.2
    norm_num [coreStart] at hh
    linarith only [hh,hy.1])
  have h₂ : D.bumpAt 2 y = 0 := hz 2 (fun hy' => by
    have hh := hy'.1
    norm_num [coreStart] at hh
    linarith only [hh,hy.2])
  have h₁ : D.bumpAt 1 y = 1 := by
    apply hFlat
    constructor <;> norm_num [coreStart] <;> linarith [hy.1,hy.2]
  rw [heq hyS]
  simp only [Fin.sum_univ_three,h₀,h₁,h₂,mul_zero,mul_one,zero_add,add_zero]

#print axioms comb_density_eq_core_on_strip
#print axioms comb_density_smooth_on_strip
#print axioms comb_target_diagonal

end GW.LEANFULLC
