import GW.LEANL1.Centered
import GW.LEANM1.Grid
import GW.LEANM1.Brackets

/-! Product brackets for a signed score and an uncertain inclusion mask. -/

open MeasureTheory Set
open scoped ENNReal Classical

namespace GW.LEANM1

open GW.LEANPRE (bernsteinSq entropyMajorant)

noncomputable section

/-- The two output functions take the hull with zero only where inclusion
is uncertain. That region costs at most twice its marked probability
in squared Bernstein width. -/
theorem masked_bracket_width {X : Type*} [MeasurableSpace X] (P : Measure X)
    {l u : X → ℝ} (hl : Measurable l) (hu : Measurable u)
    (hlow : ∀ x, -(1/2 : ℝ) ≤ l x) (hupp : ∀ x, u x ≤ 1/2)
    {I O : Set X} (hI : MeasurableSet I) (hO : MeasurableSet O) :
    let lo := fun x => if x ∈ I then l x else if x ∈ O then min 0 (l x) else 0
    let hi := fun x => if x ∈ I then u x else if x ∈ O then max 0 (u x) else 0
    Measurable lo ∧ Measurable hi ∧
      bernsteinSq P (hi-lo) ≤ bernsteinSq P (u-l) + 2 * P (O \ I) := by
  classical
  dsimp only
  refine ⟨hl.ite hI ((measurable_const.min hl).ite hO measurable_const),
    hu.ite hI ((measurable_const.max hu).ite hO measurable_const), ?_⟩
  let φ (x : ℝ) := ENNReal.ofReal (Real.exp |x| - 1 - |x|)
  let b : X → ℝ≥0∞ := (O \ I).indicator (fun _ => 1)
  have hb : Measurable b := measurable_const.indicator (hO.diff hI)
  unfold bernsteinSq
  have hpoint (x : X) : φ
      ((if x ∈ I then u x else if x ∈ O then max 0 (u x) else 0) -
      (if x ∈ I then l x else if x ∈ O then min 0 (l x) else 0)) ≤
      φ (u x-l x) + b x := by
    by_cases hx : x ∈ I
    · simp [hx, b]
    by_cases hy : x ∈ O
    · simp only [hx, hy, if_false, if_true, b, mem_diff, not_false_eq_true, and_self,
        indicator_of_mem]
      have hn : 0 ≤ max 0 (u x) - min 0 (l x) :=
        sub_nonneg.mpr ((min_le_left _ _).trans (le_max_left _ _))
      have hm : max 0 (u x) - min 0 (l x) ≤ 1 := by
        linarith [max_le (by norm_num : (0 : ℝ) ≤ 1/2) (hupp x),
          le_min (by norm_num : -(1/2 : ℝ) ≤ 0) (hlow x)]
      refine (?_ : φ (max 0 (u x) - min 0 (l x)) ≤ 1).trans (le_add_left le_rfl)
      unfold φ
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.abs_exp_sub_one_sub_id_le (x := max 0 (u x) - min 0 (l x))
        (by simpa [abs_of_nonneg hn] using hm)
      rw [abs_of_nonneg hn]
      exact ((le_abs_self _).trans hh).trans (by nlinarith)
    · simp [hx, hy, φ]
  have hφ : Measurable (fun x => φ (u x-l x)) := by
    unfold φ
    fun_prop
  change 2 * (∫⁻ x, φ (_) ∂P) ≤ 2 * (∫⁻ x, φ (u x-l x) ∂P) + _
  refine (mul_le_mul_left' (lintegral_mono hpoint) _).trans_eq ?_
  rw [lintegral_add_left hφ, mul_add]
  congr 1
  rw [show (∫⁻ x, b x ∂P) = P (O \ I) by
    simp [b, lintegral_indicator (hO.diff hI), lintegral_const, Measure.restrict_apply_univ]]

/-- Pairing profile brackets with cut brackets multiplies their counts.
The radius charge from moving the cuts is additive in squared width. -/
theorem masked_cover {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    {m k : ℕ} {g : ι → X → ℝ} {S : ι → Set X}
    (l u : Fin m → X → ℝ) (I O : Fin k → Set X) {a b : ℝ≥0∞}
    (hprofiles : ∀ i, Measurable (l i) ∧ Measurable (u i) ∧
      (∀ x, -(1/2 : ℝ) ≤ l i x ∧ u i x ≤ 1/2) ∧
        bernsteinSq P (u i - l i) ≤ a)
    (hmasks : ∀ j, MeasurableSet (I j) ∧ MeasurableSet (O j) ∧
      2 * P (O j \ I j) ≤ b)
    (hcover : ∀ t, ∃ i j, l i ≤ g t ∧ g t ≤ u i ∧ I j ⊆ S t ∧ S t ⊆ O j) :
    ∃ lo hi : Fin (m*k) → X → ℝ,
      (∀ i, Measurable (lo i) ∧ Measurable (hi i) ∧
        bernsteinSq P (hi i - lo i) ≤ a + b) ∧
      ∀ t, ∃ j, lo j ≤ (S t).indicator (g t) ∧ (S t).indicator (g t) ≤ hi j := by
  classical
  let e : Fin (m*k) ≃ Fin m × Fin k := finProdFinEquiv.symm
  let lo (p : Fin m × Fin k) (x : X) :=
    if x ∈ I p.2 then l p.1 x else if x ∈ O p.2 then min 0 (l p.1 x) else 0
  let hi (p : Fin m × Fin k) (x : X) :=
    if x ∈ I p.2 then u p.1 x else if x ∈ O p.2 then max 0 (u p.1 x) else 0
  refine ⟨lo ∘ e, hi ∘ e, ?_, ?_⟩
  · intro j
    obtain ⟨hl, hu, hbound, hw⟩ := hprofiles (e j).1
    obtain ⟨hI, hO, hmass⟩ := hmasks (e j).2
    obtain ⟨hl', hu', h⟩ := masked_bracket_width P hl hu
      (fun x => (hbound x).1) (fun x => (hbound x).2) hI hO
    exact ⟨hl', hu', h.trans (add_le_add hw hmass)⟩
  · intro t
    obtain ⟨i, j, hl, hu, hI, hO⟩ := hcover t
    refine ⟨e.symm (i,j), ?_, ?_⟩
    · intro x
      simpa [lo, Function.comp_def, Set.indicator] using
        (GW.LEANL1.slab_mask_bracket ((hprofiles i).2.2.1 x).1 (hl x) (hu x)
          ((hprofiles i).2.2.1 x).2 (x ∈ I j) (x ∈ S t) (x ∈ O j) (fun hx => hI hx) (fun hx => hO hx)).1
    · intro x
      simpa [hi, Function.comp_def, Set.indicator] using
        (GW.LEANL1.slab_mask_bracket ((hprofiles i).2.2.1 x).1 (hl x) (hu x)
          ((hprofiles i).2.2.1 x).2 (x ∈ I j) (x ∈ S t) (x ∈ O j) (fun hx => hI hx) (fun hx => hO hx)).2.1

/-- Apply the product cover on a parent interval. Here `E` includes the
mark and partner band, so the density bound concerns only eligible rows. -/
theorem moving_slab_cover {X ι : Type*} [MeasurableSpace X] (P : Measure X)
    {E : Set X} (hE : MeasurableSet E) {v : X → ℝ} (hv : Measurable v)
    {C : ℝ≥0∞} (hdom : (P.restrict E).map v ≤ C • volume)
    {a Δ : ℝ} {N m : ℕ} (hΔ : 0 < Δ)
    {s t : ι → ℝ} (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a + N * Δ)
    {g : ι → X → ℝ} (l u : Fin m → X → ℝ) {b : ℝ≥0∞}
    (hprofiles : ∀ i, Measurable (l i) ∧ Measurable (u i) ∧
      (∀ x, -(1/2 : ℝ) ≤ l i x ∧ u i x ≤ 1/2) ∧ bernsteinSq P (u i - l i) ≤ b)
    (hcover : ∀ i, ∃ j, l j ≤ g i ∧ g i ≤ u j) :
    ∃ lo hi : Fin (m*((N+1)*(N+1))) → X → ℝ,
      (∀ j, Measurable (lo j) ∧ Measurable (hi j) ∧
        bernsteinSq P (hi j - lo j) ≤ b + 2 * (C * ENNReal.ofReal Δ + C * ENNReal.ofReal Δ)) ∧
      ∀ i, ∃ j, lo j ≤ (E ∩ v ⁻¹' Ioc (s i) (t i)).indicator (g i) ∧
        (E ∩ v ⁻¹' Ioc (s i) (t i)).indicator (g i) ≤ hi j := by
  let e : Fin ((N+1)*(N+1)) ≃ Fin (N+1) × Fin (N+1) := finProdFinEquiv.symm
  let L (j : Fin ((N+1)*(N+1))) : ℝ := a + ((e j).1 : ℕ) * Δ
  let U (j : Fin ((N+1)*(N+1))) : ℝ := a + ((e j).2 : ℕ) * Δ
  let I j := E ∩ v ⁻¹' Ioc (L j + Δ) (U j)
  let O j := E ∩ v ⁻¹' Ioc (L j) (U j + Δ)
  apply masked_cover P l u I O hprofiles
  · intro j
    refine ⟨hE.inter (hv measurableSet_Ioc), hE.inter (hv measurableSet_Ioc), ?_⟩
    apply mul_le_mul_left'
    let B := Ioc (L j) (L j + Δ) ∪ Ioc (U j) (U j + Δ)
    have hB : MeasurableSet B := measurableSet_Ioc.union measurableSet_Ioc
    have hsub : O j \ I j ⊆ v ⁻¹' B ∩ E := by
      intro x hx
      refine ⟨?_, hx.1.1⟩
      have hn : v x ∉ Ioc (L j + Δ) (U j) := fun h => hx.2 ⟨hx.1.1, h⟩
      by_cases h : v x ≤ L j + Δ
      · exact Or.inl ⟨hx.1.2.1, h⟩
      · exact Or.inr ⟨not_le.mp fun h' => hn ⟨lt_of_not_ge h, h'⟩, hx.1.2.2⟩
    refine (measure_mono hsub).trans ?_
    rw [← Measure.restrict_apply (hv hB), ← Measure.map_apply hv hB]
    exact cut_disagreement_mass _ hdom
  · intro i
    obtain ⟨k, hks, hsu, _⟩ :=
      moving_cut_grid hΔ (hcuts i).1 (hcuts i).2.1 (hcuts i).2.2
    obtain ⟨j, hl, hu⟩ := hcover i
    refine ⟨j, e.symm k, hl, hu, ?_, ?_⟩
    · intro x hx
      refine ⟨hx.1, hks ?_⟩
      simpa [L, U] using hx.2
    · intro x hx
      refine ⟨hx.1, ?_⟩
      simpa [L, U] using hsu hx.2

/-- The moving slabs on lower local visits use the marked density of
the actual observation law. The local parent is part of the eligibility mask. -/
theorem middle_moving_slab_cover (μ : Measure (LEANMIX.Schedule 1))
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hμ : μ.map LEANG1.visitPair = LEANG1.originalDesign 0 1 J)
    {D B : Set ℝ} (hD : MeasurableSet D) (hB : MeasurableSet B)
    {C : ℝ≥0∞} (hcap : ∀ p ∈ D ×ˢ B, p ∈ LEANG1.orderedTriangle 0 1 →
      ENNReal.ofReal (J p) * ENNReal.ofReal (p.2 - p.1) ≤ C)
    {ι : Type*} {a Δ : ℝ} {N m : ℕ} (hΔ : 0 < Δ)
    {s t : ι → ℝ} (hcuts : ∀ i, a ≤ s i ∧ s i ≤ t i ∧ t i ≤ a + N * Δ)
    {g : ι → LEANG1.Observation → ℝ} (l u : Fin m → LEANG1.Observation → ℝ) {b : ℝ≥0∞}
    (hprofiles : ∀ i, Measurable (l i) ∧ Measurable (u i) ∧
      (∀ x, -(1/2 : ℝ) ≤ l i x ∧ u i x ≤ 1/2) ∧
        bernsteinSq (LEANG1.observationLaw μ id) (u i - l i) ≤ b)
    (hcover : ∀ i, ∃ j, l j ≤ g i ∧ g i ≤ u j) :
    let P := LEANG1.observationLaw μ id
    let v := fun o : LEANG1.Observation => (LEANG1.visitPair o.1).1
    let E : Set LEANG1.Observation :=
      {o | o.2 = 1 ∧ v o ∈ D ∧ (LEANG1.visitPair o.1).2 ∈ B}
    let c := C * volume B * ENNReal.ofReal Δ
    ∃ lo hi : Fin (m*((N+1)*(N+1))) → LEANG1.Observation → ℝ,
      (∀ j, Measurable (lo j) ∧ Measurable (hi j) ∧
        bernsteinSq P (hi j - lo j) ≤ b + 2 * (c + c)) ∧
      ∀ i, ∃ j, lo j ≤ (E ∩ v ⁻¹' Ioc (s i) (t i)).indicator (g i) ∧
        (E ∩ v ⁻¹' Ioc (s i) (t i)).indicator (g i) ≤ hi j := by
  intro P v E c
  have hp := LEANG1.visitPair_embedding.measurable.comp
    (measurable_fst : Measurable (Prod.fst : LEANG1.Observation → _))
  have hv : Measurable v := measurable_fst.comp hp
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun measurable_snd measurable_const).inter ((hv hD).inter (hp (measurable_snd hB)))
  exact moving_slab_cover P hE hv (middle_band_local_domination μ hJ hμ hD hB hcap)
    hΔ hcuts l u hprofiles hcover

#print axioms masked_bracket_width
#print axioms masked_cover
#print axioms moving_slab_cover
#print axioms middle_moving_slab_cover

end
end GW.LEANM1
