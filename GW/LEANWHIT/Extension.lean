import GW.LEANWHIT.Reflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! Extension on the closed inspection triangle, and on its horizontal edge. -/

open Set Function

namespace GW.LEANWHIT

noncomputable section

private abbrev Plane := ℝ × ℝ

/-- The closed ordered inspection triangle on the original time scale. -/
def triangle (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc a b ∧ p.1 ≤ p.2}

private def quadrant : Set Plane := Ici 0 ×ˢ Ici 0

private def simplex (d : ℝ) : Set Plane := quadrant ∩ {p | p.1 + p.2 ≤ d}

private def weight (d : ℝ) (p : Plane) : ℝ :=
  Real.smoothTransition (9 - 12 * ((p.1 + p.2) / d))

private theorem weight_contDiff (d : ℝ) : ContDiff ℝ 2 (weight d) := by
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul ((contDiff_fst.add contDiff_snd).div_const d)))

private theorem weight_one {d : ℝ} (hd : 0 < d) {p : Plane} (hp : p.1 + p.2 ≤ 2*d/3) :
    weight d p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h : (p.1 + p.2) / d ≤ 2/3 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  linarith

private theorem weight_zero {d : ℝ} (hd : 0 < d) {p : Plane} (hp : 3*d/4 ≤ p.1 + p.2) :
    weight d p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : 3/4 ≤ (p.1 + p.2) / d := by
    apply (le_div_iff₀ hd).mpr
    linarith
  linarith

private theorem extend_weighted_corner {d : ℝ} (hd : 0 < d) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f (simplex d)) :
    ∃ g, ContDiff ℝ 2 g ∧ EqOn g (fun p => weight d p * f p) (simplex d) := by
  let F (p : Plane) := weight d p * f p
  have hsum : Continuous (fun p : Plane => p.1 + p.2) :=
    continuous_fst.add continuous_snd
  have hF : ContDiffOn ℝ 2 F quadrant := by
    apply contDiffOn_of_locally_contDiffOn
    intro p _
    by_cases hp : p.1 + p.2 < d
    · refine ⟨_, isOpen_Iio.preimage hsum, hp, ?_⟩
      exact ((weight_contDiff d).contDiffOn.mul hf).mono
        (fun q hq => ⟨hq.1, (show q.1 + q.2 < d from hq.2).le⟩)
    · refine ⟨_, isOpen_Ioi.preimage hsum, show 3*d/4 < p.1 + p.2 by linarith, ?_⟩
      apply contDiffOn_const (c := (0 : ℝ)) |>.congr
      intro q hq
      have hq' : 3*d/4 < q.1 + q.2 := hq.2
      simp [F, weight_zero hd hq'.le]
  obtain ⟨G, hG, hEq⟩ := contDiffOn_extend_half_product isClosed_Ici (uniqueDiffOn_Ici _) hF
  have hswap : ContDiff ℝ 2 (Prod.swap : Plane → Plane) :=
    contDiff_snd.prodMk contDiff_fst
  have hflip : ContDiffOn ℝ 2 (G ∘ Prod.swap) (Ici 0 ×ˢ (univ : Set ℝ)) :=
    hG.comp hswap.contDiffOn (fun _ h => ⟨h.2, h.1⟩)
  obtain ⟨H, hH, hH_eq⟩ := contDiffOn_extend_half_product isClosed_univ uniqueDiffOn_univ hflip
  refine ⟨H ∘ Prod.swap, (contDiffOn_univ.mp (by simpa using hH)).comp hswap, ?_⟩
  intro p hp
  calc
    H p.swap = G p := hH_eq (show p.swap ∈ Ici 0 ×ˢ (univ : Set ℝ) from ⟨hp.1.2, trivial⟩)
    _ = F p := hEq hp.1

private theorem extend_chart {a b : ℝ} (hab : a < b) {f : Plane → ℝ}
    (hf : ContDiffOn ℝ 2 f (triangle a b)) {coord chart : Plane → Plane}
    (hcoord : ContDiff ℝ 2 coord) (hchart : ContDiff ℝ 2 chart)
    (hforward : MapsTo coord (triangle a b) (simplex (b-a)))
    (hback : MapsTo chart (simplex (b-a)) (triangle a b))
    (hinv : LeftInverse chart coord) :
    ∃ g, ContDiff ℝ 2 g ∧ EqOn g (fun p => weight (b-a) (coord p) * f p) (triangle a b) := by
  obtain ⟨H, hH, hh⟩ := extend_weighted_corner (sub_pos.mpr hab)
    (hf.comp hchart.contDiffOn hback)
  exact ⟨H ∘ coord, hH.comp hcoord, fun x hx => by
    simpa only [comp_apply, hinv x] using hh (hforward hx)⟩

/-- Every intrinsically C² density on the closed ordered triangle has a
globally C² representative agreeing with all its closed-triangle values. -/
theorem contDiff_extension_triangle {a b : ℝ} (hab : a < b) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (triangle a b)) :
    ∃ g, ContDiff ℝ 2 g ∧ EqOn g f (triangle a b) := by
  let c₁ (p : Plane) := (p.1-a, p.2-p.1)
  let c₂ (p : Plane) := (p.2-p.1, b-p.2)
  let c₃ (p : Plane) := (b-p.2, p.1-a)
  let i₁ (p : Plane) := (a+p.1, a+p.1+p.2)
  let i₂ (p : Plane) := (b-p.2-p.1, b-p.2)
  let i₃ (p : Plane) := (a+p.2, b-p.1)
  have hfwd₁ : MapsTo c₁ (triangle a b) (simplex (b-a)) := by
    intro p hp
    rcases hp with ⟨⟨ha, hb⟩, ⟨hc, hd⟩, hle⟩
    simp only [simplex, quadrant, mem_inter_iff, mem_prod, mem_Ici, mem_setOf_eq]
    dsimp [c₁]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hfwd₂ : MapsTo c₂ (triangle a b) (simplex (b-a)) := by
    intro p hp
    rcases hp with ⟨⟨ha, hb⟩, ⟨hc, hd⟩, hle⟩
    simp only [simplex, quadrant, mem_inter_iff, mem_prod, mem_Ici, mem_setOf_eq]
    dsimp [c₂]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hfwd₃ : MapsTo c₃ (triangle a b) (simplex (b-a)) := by
    intro p hp
    rcases hp with ⟨⟨ha, hb⟩, ⟨hc, hd⟩, hle⟩
    simp only [simplex, quadrant, mem_inter_iff, mem_prod, mem_Ici, mem_setOf_eq]
    dsimp [c₃]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hback₁ : MapsTo i₁ (simplex (b-a)) (triangle a b) := by
    intro p hp
    rcases hp with ⟨⟨hx, hy⟩, hs⟩
    change 0 ≤ p.1 at hx
    change 0 ≤ p.2 at hy
    change p.1 + p.2 ≤ b-a at hs
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) ∧ _
    exact ⟨⟨by dsimp [i₁]; linarith, by dsimp [i₁]; linarith⟩,
      ⟨by dsimp [i₁]; linarith, by dsimp [i₁]; linarith⟩, by dsimp [i₁]; linarith⟩
  have hback₂ : MapsTo i₂ (simplex (b-a)) (triangle a b) := by
    intro p hp
    rcases hp with ⟨⟨hx, hy⟩, hs⟩
    change 0 ≤ p.1 at hx
    change 0 ≤ p.2 at hy
    change p.1 + p.2 ≤ b-a at hs
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) ∧ _
    exact ⟨⟨by dsimp [i₂]; linarith, by dsimp [i₂]; linarith⟩,
      ⟨by dsimp [i₂]; linarith, by dsimp [i₂]; linarith⟩, by dsimp [i₂]; linarith⟩
  have hback₃ : MapsTo i₃ (simplex (b-a)) (triangle a b) := by
    intro p hp
    rcases hp with ⟨⟨hx, hy⟩, hs⟩
    change 0 ≤ p.1 at hx
    change 0 ≤ p.2 at hy
    change p.1 + p.2 ≤ b-a at hs
    change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) ∧ _
    exact ⟨⟨by dsimp [i₃]; linarith, by dsimp [i₃]; linarith⟩,
      ⟨by dsimp [i₃]; linarith, by dsimp [i₃]; linarith⟩, by dsimp [i₃]; linarith⟩
  have hc₁ : ContDiff ℝ 2 c₁ :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_fst)
  have hc₂ : ContDiff ℝ 2 c₂ :=
    (contDiff_snd.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have hc₃ : ContDiff ℝ 2 c₃ :=
    (contDiff_const.sub contDiff_snd).prodMk (contDiff_fst.sub contDiff_const)
  have hi₁ : ContDiff ℝ 2 i₁ := (contDiff_const.add contDiff_fst).prodMk
    ((contDiff_const.add contDiff_fst).add contDiff_snd)
  have hi₂ : ContDiff ℝ 2 i₂ := ((contDiff_const.sub contDiff_snd).sub contDiff_fst).prodMk
    (contDiff_const.sub contDiff_snd)
  have hi₃ : ContDiff ℝ 2 i₃ :=
    (contDiff_const.add contDiff_snd).prodMk (contDiff_const.sub contDiff_fst)
  obtain ⟨g₁, hg₁, he₁⟩ := extend_chart hab hf hc₁ hi₁ hfwd₁ hback₁
    (fun p => by apply Prod.ext <;> dsimp [i₁, c₁] <;> ring)
  obtain ⟨g₂, hg₂, he₂⟩ := extend_chart hab hf hc₂ hi₂ hfwd₂ hback₂
    (fun p => by apply Prod.ext <;> dsimp [i₂, c₂] <;> ring)
  obtain ⟨g₃, hg₃, he₃⟩ := extend_chart hab hf hc₃ hi₃ hfwd₃ hback₃
    (fun p => by apply Prod.ext <;> dsimp [i₃, c₃] <;> ring)
  let d := b-a
  let S (p : Plane) := weight d (c₁ p) + weight d (c₂ p) + weight d (c₃ p)
  have hS : ContDiff ℝ 2 S := (((weight_contDiff d).comp hc₁).add
    ((weight_contDiff d).comp hc₂)).add ((weight_contDiff d).comp hc₃)
  have hcover (p : Plane) : 1 ≤ S p := by
    have hd : 0 < d := sub_pos.mpr hab
    have h : (c₁ p).1 + (c₁ p).2 ≤ 2*d/3 ∨ (c₂ p).1 + (c₂ p).2 ≤ 2*d/3 ∨
        (c₃ p).1 + (c₃ p).2 ≤ 2*d/3 := by
      by_cases h₁ : (c₁ p).1 + (c₁ p).2 ≤ 2*d/3
      · exact Or.inl h₁
      by_cases h₂ : (c₂ p).1 + (c₂ p).2 ≤ 2*d/3
      · exact Or.inr (Or.inl h₂)
      right
      right
      dsimp [c₁, c₂, c₃, d] at *
      linarith
    have h₁ : 0 ≤ weight d (c₁ p) := Real.smoothTransition.nonneg _
    have h₂ : 0 ≤ weight d (c₂ p) := Real.smoothTransition.nonneg _
    have h₃ : 0 ≤ weight d (c₃ p) := Real.smoothTransition.nonneg _
    rcases h with h | h | h <;> dsimp [S]
    · linarith [weight_one hd h]
    · linarith [weight_one hd h]
    · linarith [weight_one hd h]
  refine ⟨fun p => (g₁ p + g₂ p + g₃ p) / S p,
    ((hg₁.add hg₂).add hg₃).div hS (fun p => by linarith [hcover p]), ?_⟩
  intro p hp
  change (g₁ p + g₂ p + g₃ p) / S p = f p
  rw [he₁ hp, he₂ hp, he₃ hp]
  apply (div_eq_iff (show S p ≠ 0 by linarith [hcover p])).2
  dsimp [S]
  ring

/-- The interval is the horizontal edge of the same triangle. Extend the
function constant in the second coordinate, then restrict to that line. -/
theorem contDiff_extension_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) : ∃ g, ContDiff ℝ 2 g ∧ EqOn g f (Icc a b) := by
  have htriangle : ContDiffOn ℝ 2 (f ∘ Prod.fst) (triangle a b) :=
    hf.comp contDiffOn_fst (fun _ h => h.1)
  obtain ⟨G, hG, heq⟩ := contDiff_extension_triangle hab htriangle
  refine ⟨fun x => G (x,b), hG.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  intro x hx
  exact heq (show (x,b) ∈ triangle a b from ⟨hx, right_mem_Icc.mpr hab.le, hx.2⟩)

#print axioms contDiff_extension_triangle
#print axioms contDiff_extension_Icc

end
end GW.LEANWHIT
