import GW.LEANFULLA.FixedPrefix
import GW.LEANFULLA.GrowingCuts

/-! The two oracle gaps determine the threshold for every ordinary maximizer. -/

open Set
open scoped ENNReal

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG2 (GoodWindow observations sampleScore compact_switch_inputs_on_good)

set_option maxHeartbeats 1000000 in
/-- Once the occupied coordinates are distinct and both adjacent
intervals are occupied, a strict oracle gap controls every mixed fit
on the same sample. The competitor uses the finite monotone extension
from the compact-design switch. -/
theorem mixed_fixed_switch_on_good {n : ℕ} {s : LEANG1.Sample n} {cells : CellSample n}
    (hs : LEANG1.reduce ∘ s = cells) {y z R δ ξ : ℝ} (hξ : 0 ≤ ξ)
    (hr : 0 < LEANI1.scale n) :
    let r := LEANI1.scale n
    let b := LEANI1.cutoff (5/12) n
    let a := y-r*R
    let u := y+r*R
    let x := y+r*z
    let fits := maximizingFits reducedLikelihood cells
    let data := observations s
    let oracle := mixedOracleWindow y (5/12) z R n cells
    a ∈ Ioo 0 1 → u ∈ Ioo 0 1 → y-b < a → u < y+b →
    (∀ i j, (s i).1.val j ≠ a ∧ (s i).1.val j ≠ u) →
    (∀ i v w, cells i = .inr (.inl (v,w)) →
      (v ∈ Icc a u → b ≤ |w-y|) ∧ (w ∈ Icc a u → b ≤ |v-y|)) →
    GoodWindow data ∅ x y r R δ →
    (∀ F ∈ fits, F a < x ∧ x < F u) →
    (∀ F ∈ fits, ∀ p ∈ Icc (-R) R,
      |r*retainedExteriorCorrection cells y b a (y+r*p) F (fun _ => x)| ≤ ξ) →
    (2*ξ < sInf (oracle '' Icc (-R) δ) - sInf (oracle '' Icc (-R) R) →
      ∀ F ∈ fits, F y ≤ x) ∧
    (2*ξ < sInf (oracle '' Icc (-δ) R) - sInf (oracle '' Icc (-R) R) →
      ∀ F ∈ fits, x < F y) := by
  intro r b a u x fits data oracle ha hu hlo hhi hend hremote hgeo hboundary hcorr
  have hfit F (hF : F ∈ fits) : F ∈ LEANG1.fits s := by
    change F ∈ maximizingFits reducedLikelihood cells at hF
    apply (LEANFULLB.maximizingCDFs_reduce_iff_fits s (mixed_isCDF_iff.mp hF.1)).mp
    rw [hs, ← mixed_maximizingCDFs_eq]
    exact hF
  have hgood : GoodWindow data fits x y r R δ :=
    ⟨hgeo.radius,hgeo.width,hgeo.interior,hgeo.level,hgeo.separated,
      hgeo.distinct,hgeo.occupiedLeft,hgeo.occupiedRight,hboundary⟩
  have hext F (hF : F ∈ fits) p (hp : p ∈ Icc (-R) R) :
      ENNReal.ofReal |sampleScore data F x y r R p - oracle p| ≤ ENNReal.ofReal ξ := by
    have hscore := mixed_fixed_switch_score_eq (z := z) hs F hp.2 hr hlo hhi hend hremote
    change sampleScore data F x y r R p = oracle p +
      r*retainedExteriorCorrection cells y b a (y+r*p) F (fun _ => x) at hscore
    rw [hscore, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (hcorr F hF p hp)
  obtain ⟨hδ,hfits⟩ := compact_switch_inputs_on_good hfit ha hu hgood hext hξ le_rfl
  refine ⟨?_,?_⟩
  · intro hgap F hF
    obtain ⟨hw, hclose⟩ := hfits F hF
    exact (LEANINT.threshold_of_oracle_gap hw hδ hclose).1 hgap
  · intro hgap F hF
    obtain ⟨hw, hclose⟩ := hfits F hF
    exact (LEANINT.threshold_of_oracle_gap hw hδ hclose).2 hgap

#print axioms mixed_fixed_switch_on_good

end GW.LEANFULLA
