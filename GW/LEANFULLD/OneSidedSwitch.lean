import GW.LEANFULLD.SignedComparison
import GW.LEANJ5A.Minimal

/-! Only the left boundary is needed for the upper-envelope comparison.
Any fit above the test level at the target supplies its own right boundary. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace GW.LEANFULLD

open LEANG1 LEANG2 LEANMIX LEANSW

/-- A right-hand oracle witness with a strict gap excludes a maximizing
interpolation above the test level at the target. -/
theorem comb_one_sided_likelihood_switch {n : ℕ} {row : Sample n} {F oracle : ℝ → ℝ}
    {x y r R δ ε slope bound : ℝ} (hF : F ∈ fits row) (hR : 0 ≤ R)
    (ha : y-r*R ∈ Ioo (0 : ℝ) 1) (hb : y+r*R ∈ Ioo (0 : ℝ) 1)
    (hgeom : GoodWindow (observations row) ∅ x y r R δ)
    (hboundary : F (y-r*R) < x) (hslope : slope ≤ bound)
    (hcompare : ∀ s ∈ Icc (-R) R,
      |sampleScore (observations row) F x y r R s-(oracle s+slope*(s+R))| ≤ ε)
    (hgap : ∃ q ∈ Icc 0 R, ∀ s ∈ Icc (-R) 0,
      oracle q+bound*(q+R)+2*ε < oracle s+bound*(s+R)) : F y ≤ x := by
  by_contra! hbad
  let raw := sampleScore (observations row) F x y r R
  have good : GoodWindow (observations row) {F} x y r R δ :=
    {hgeom with
      boundary := fun G hG => by
        rw [mem_singleton_iff.mp hG]
        exact ⟨hboundary,hbad.trans_le (hF.1.1 (le_add_of_nonneg_right (mul_nonneg hgeom.radius.le hR)))⟩}
  obtain ⟨_,hswitch⟩ := compact_switch_inputs_on_good (oracle := raw) (M := 0) (ξ := 0)
    (fun G hG => (mem_singleton_iff.mp hG).symm ▸ hF) ha hb good
    (fun G hG _ _ => by rw [mem_singleton_iff.mp hG]; simp [raw]) le_rfl (by simp)
  obtain ⟨h,hclose⟩ := hswitch F (mem_singleton F)
  have hsame (s : ℝ) (hs : s ∈ Icc (-R) R) :
      retainedProcess h.count h.coord h.mark x y r s = raw s :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hclose s hs) (abs_nonneg _)))
  obtain ⟨hmin,hcut,_⟩ := separated_window_switch h.mono h.radius h.window
    h.lower h.upper h.sorted h.inside h.separated h.enumerated h.positive h.positiveAtLevel h.maximal
  let k := cutCount h.count (F ∘ h.coord) x
  let s := cutLocation h.coord y r R k
  change s ∈ Icc (-R) R at hcut
  have hs₀ : s ≤ 0 := by
    by_cases hk : k = 0
    · simpa only [s,cutLocation,hk,if_true,neg_nonpos] using hR
    · have hmono : MonotoneOn (F ∘ h.coord) (Iio h.count) := h.mono.comp_monotoneOn h.sorted.monotoneOn
      have hlast : k-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hfilt : (Finset.range h.count).filter (fun j => (F ∘ h.coord) j ≤ x) = Finset.range k :=
        filter_eq_range_cutCount hmono x
      have hlev : F (h.coord (k-1)) ≤ x := by
        rw [← hfilt] at hlast
        exact (Finset.mem_filter.mp hlast).2
      have hcoord : h.coord (k-1) ≤ y := by
        by_contra! hy
        exact (not_lt_of_ge hlev) (hbad.trans_le (h.mono hy.le))
      simp only [s,cutLocation,if_neg hk]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoord) h.radius.le
  obtain ⟨q,hq,hstrict⟩ := hgap
  have hqW : q ∈ Icc (-R) R := ⟨(neg_nonpos.mpr hR).trans hq.1,hq.2⟩
  have hbetter := left_cut_excluded_by_oracle_gap (hs₀.trans hq.1) hslope
    (hcompare s hcut) (hcompare q hqW) (hstrict s ⟨hcut.1,hs₀⟩)
  have hmin' := hmin hqW
  change retainedProcess h.count h.coord h.mark x y r s ≤ _ at hmin'
  rw [hsame s hcut,hsame q hqW] at hmin'
  exact (not_lt_of_ge hmin') hbetter

#print axioms comb_one_sided_likelihood_switch

end GW.LEANFULLD
