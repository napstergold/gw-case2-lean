import GW.LEANEMP.Bernstein
import GW.LEANEMP.Mesh
import GW.LEANEMP.Chaining
import Mathlib.Data.Fin.Tuple.Sort

/-! The marked finite-mesh count inequality, including endpoint conventions. -/

open Finset MeasureTheory ProbabilityTheory Set

namespace GW.LEANEMP2

open GW.LEANEMP

/-- A marked rectangle with endpoints in the normalized design window. The
sandwich includes open, closed, half-open, and degenerate edge conventions. -/
structure TaggedRectangle (marks : ℕ) where
  tag : Fin marks
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : a ∈ Icc (0 : ℝ) 1
  hb : b ∈ Icc (0 : ℝ) 1
  hc : c ∈ Icc (0 : ℝ) 1
  hd : d ∈ Icc (0 : ℝ) 1
  region : Set (ℝ × ℝ)
  measurable_region : MeasurableSet region
  inner : Ioo a b ×ˢ Ioo c d ⊆ region
  outer : region ⊆ Icc a b ×ˢ Icc c d

def TaggedRectangle.event {marks : ℕ} (R : TaggedRectangle marks) :
    Set (Fin marks × (ℝ × ℝ)) := {R.tag} ×ˢ R.region

private noncomputable def gridValue {m : ℕ} (i : Fin (m+1)) : ℝ := (i.val : ℝ)/m

private theorem grid_edges {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ lo hi : Fin (m+1),
      gridValue lo ≤ x ∧ x ≤ gridValue hi ∧ gridValue hi - gridValue lo ≤ 2/(m:ℝ) := by
  let y := (m:ℝ)*x
  have hy₀ : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hx.1
  have hy₁ : y ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2
  have hlo : ⌊y⌋₊ < m+1 := Nat.lt_succ_of_le (by simpa using Nat.floor_mono hy₁)
  have hhi : ⌈y⌉₊ < m+1 := Nat.lt_succ_of_le (by simpa using Nat.ceil_mono hy₁)
  refine ⟨⟨⌊y⌋₊, hlo⟩, ⟨⌈y⌉₊, hhi⟩, ?_⟩
  simpa only [gridValue, natCast_floor_eq_intCast_floor hy₀,
    natCast_ceil_eq_intCast_ceil hy₀] using mesh_round_coordinate hm x

private noncomputable def markedLaw {marks : ℕ} (P : Measure (Fin marks × (ℝ × ℝ)))
    (tag : Fin marks) : Measure (ℝ × ℝ) :=
  (P.restrict (Prod.fst ⁻¹' {tag})).map Prod.snd

private theorem markedLaw_real {marks : ℕ} (P : Measure (Fin marks × (ℝ × ℝ)))
    (tag : Fin marks) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    (markedLaw P tag).real B = P.real ({tag} ×ˢ B) := by
  unfold markedLaw
  rw [Measure.real, Measure.map_apply measurable_snd hB, ← Measure.real,
    measureReal_restrict_apply (measurable_snd hB)]
  congr 1
  ext x
  exact and_comm

/-- Bernstein holds simultaneously for all marked rectangles on the unit
design window, with a polynomially small outer failure probability. -/
theorem marked_rectangle_count
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {marks n : ℕ} {P : Measure (Fin marks × (ℝ × ℝ))} [IsProbabilityMeasure P]
    {sample : Fin n → Ω → Fin marks × (ℝ × ℝ)}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (C : ℝ) (hC : 0 ≤ C) (hlarge : 8*C ≤ (n:ℝ)^3)
    (hx : ∀ (tag : Fin marks) (a b : ℝ), a ≤ b →
      P.real ({tag} ×ˢ (Icc a b ×ˢ (Set.univ : Set ℝ))) ≤ C*(b-a))
    (hy : ∀ (tag : Fin marks) (a b : ℝ), a ≤ b →
      P.real ({tag} ×ˢ ((Set.univ : Set ℝ) ×ˢ Icc a b)) ≤ C*(b-a)) :
    let u := 20*Real.log ((n:ℝ)+1)
    Q {ω | ∃ R : TaggedRectangle marks, 2*Real.sqrt (n*P.real R.event*u) + 5*u <
      |(∑ i, R.event.indicator (fun _ => (1:ℝ)) (sample i ω)) - n*P.real R.event|} ≤
      ENNReal.ofReal (4*marks/((n:ℝ)+1)^4) := by
  classical
  let u := 20*Real.log ((n:ℝ)+1)
  let m := n^4
  let I := Fin (m+1)
  let K := Bool × (Fin marks × ((I × I) × (I × I)))
  let closed (p : (I × I) × (I × I)) :=
    Icc (gridValue p.1.1) (gridValue p.1.2) ×ˢ Icc (gridValue p.2.1) (gridValue p.2.2)
  let opened (p : (I × I) × (I × I)) :=
    Ioo (gridValue p.1.1) (gridValue p.1.2) ×ˢ Ioo (gridValue p.2.1) (gridValue p.2.2)
  let A (k : K) := {k.2.1} ×ˢ (if k.1 then closed k.2.2 else opened k.2.2)
  have hAm (k : K) : MeasurableSet (A k) := by
    apply (measurableSet_singleton _).prod
    split <;> first | exact measurableSet_Icc.prod measurableSet_Icc |
      exact measurableSet_Ioo.prod measurableSet_Ioo
  have hm : 0 < m := pow_pos hn _
  have hex (R : TaggedRectangle marks) : ∃ kl kh : K,
      (A kl ⊆ R.event ∧ R.event ⊆ A kh) ∧
        (n:ℝ)*(P.real (A kh) - P.real (A kl)) ≤ 1 := by
    obtain ⟨al, au, hal, hau, ha⟩ := grid_edges hm R.ha
    obtain ⟨bl, bu, hbl, hbu, hb⟩ := grid_edges hm R.hb
    obtain ⟨cl, cu, hcl, hcu, hc⟩ := grid_edges hm R.hc
    obtain ⟨dl, du, hdl, hdu, hd⟩ := grid_edges hm R.hd
    let kl : K := (false, R.tag, (au, bl), (cu, dl))
    let kh : K := (true, R.tag, (al, bu), (cl, du))
    have hsub := rectangle_round_sandwich ⟨hal, hau⟩ ⟨hbl, hbu⟩ ⟨hcl, hcu⟩
      ⟨hdl, hdu⟩ R.inner R.outer
    refine ⟨kl, kh, ⟨prod_mono Subset.rfl hsub.1, prod_mono Subset.rfl hsub.2⟩, ?_⟩
    letI : IsFiniteMeasure (markedLaw P R.tag) := by unfold markedLaw; infer_instance
    have hgap := rectangle_round_mass (P := markedLaw P R.tag) hC
      (fun a b hab => (markedLaw_real P R.tag (measurableSet_Icc.prod MeasurableSet.univ)).trans_le (hx R.tag a b hab))
      (fun a b hab => (markedLaw_real P R.tag (MeasurableSet.univ.prod measurableSet_Icc)).trans_le (hy R.tag a b hab))
      (hal.trans hau) (hbl.trans hbu) (hcl.trans hcu) (hdl.trans hdu) ha hb hc hd
    rw [markedLaw_real P R.tag (measurableSet_Icc.prod measurableSet_Icc),
      markedLaw_real P R.tag (measurableSet_Ioo.prod measurableSet_Ioo)] at hgap
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hsize : (n:ℝ)*(4*C*(2/(m:ℝ))) ≤ 1 := by
      have hm' : (m:ℝ) = (n:ℝ)^4 := by dsimp [m]; norm_cast
      rw [hm', show (n:ℝ)*(4*C*(2/(n:ℝ)^4)) = (8*C)/(n:ℝ)^3 by field_simp; ring]
      exact (div_le_iff₀ (by positivity)).2 (by simpa using hlarge)
    exact (mul_le_mul_of_nonneg_left hgap hn'.le).trans hsize
  choose lo hi hsub hgap using hex
  have hpu : ∀ k i, Q.real (sample i ⁻¹' A k) = P.real (A k) := by
    intro k i
    change (Q (sample i ⁻¹' A k)).toReal = P.real (A k)
    rw [← Measure.map_apply (hs i) (hAm k), hlaw i]
    rfl
  have hu : 1 ≤ u := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hlog : (1/2:ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
      rw [show (1/2:ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have hlog' := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+1 by linarith)
    dsimp [u]
    linarith
  have htail := bernstein_bracketed (μ := Q) univ hs hind A hAm (fun k => P.real (A k))
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) (fun k i _ => hpu k i)
    TaggedRectangle.event (fun R => P.real R.event) lo hi hsub
    (fun R => ⟨measureReal_mono (hsub R).1, measureReal_mono (hsub R).2⟩)
    (by simpa using hgap) hu
  have hcard : (Fintype.card K : ℝ) ≤ 2*marks*((n:ℝ)+1)^16 := by
    change (Fintype.card (Bool × (Fin marks × ((I × I) × (I × I)))) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    have h := mesh_card_bound n marks
    have h' : (Fintype.card (Fin marks × ((I × I) × (I × I))) : ℝ) ≤
        marks*((n:ℝ)+1)^16 := by exact_mod_cast h
    linarith
  have hexp : Real.exp (-u) = 1/((n:ℝ)+1)^20 := by
    dsimp [u]
    rw [Real.exp_neg, show (20:ℝ) = (20:ℕ) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  have hbound : (Fintype.card K : ℝ) * (2 * Real.exp (-u)) ≤ 4*marks/((n:ℝ)+1)^4 := by
    calc
      _ ≤ (2*marks*((n:ℝ)+1)^16)*(2*Real.exp (-u)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [hexp]; field_simp; ring
  dsimp only
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  exact (by simpa only [card_univ, Fintype.card_fin] using htail.trans hbound)

open scoped Classical

private theorem lower_set_rank_cut {n : ℕ} (coord : Fin n → ℝ) (L : Set ℝ)
    (hL : IsLowerSet L) :
    ∃ c : Fin (n+1), ∀ i, coord i ∈ L ↔ ((Tuple.sort coord).symm i).val < c.val := by
  classical
  let sorted := coord ∘ Tuple.sort coord
  let selected := (univ : Finset (Fin n)).filter (fun i => sorted i ∈ L)
  let cut := selected.sup (fun i => i.val + 1)
  have hcut : cut ≤ n := Finset.sup_le fun i _ => i.isLt
  refine ⟨⟨cut, Nat.lt_succ_of_le hcut⟩, ?_⟩
  have hsort (i : Fin n) : sorted i ∈ L ↔ i.val < cut := by
    constructor
    · intro hi
      have hle : i.val + 1 ≤ cut := le_sup (f := fun j : Fin n => j.val + 1)
        (mem_filter.mpr ⟨Finset.mem_univ _, hi⟩ : i ∈ selected)
      omega
    · intro hi
      by_contra hnot
      have hle : cut ≤ i.val := by
        apply Finset.sup_le
        intro j hj
        have hmem := (mem_filter.mp hj).2
        have hjlt : j < i := lt_of_not_ge fun hij =>
          hnot (hL (Tuple.monotone_sort coord hij) hmem)
        exact hjlt
      omega
  intro i
  simpa [sorted] using hsort ((Tuple.sort coord).symm i)

/-- Stable coordinate sorting represents all interval endpoint conventions
as rank cuts, including samples with repeated coordinates. -/
theorem sample_rectangle_rank {n : ℕ} (x y : Fin n → ℝ)
    (Lx Ux Ly Uy : Set ℝ) (hLx : IsLowerSet Lx) (hUx : IsLowerSet Ux)
    (hLy : IsLowerSet Ly) (hUy : IsLowerSet Uy) :
    ∃ a b c d : Fin (n+1),
      Finset.univ.filter (fun i => (x i ∈ Ux ∧ x i ∉ Lx) ∧ (y i ∈ Uy ∧ y i ∉ Ly)) =
        rankRectangle (Tuple.sort x).symm (Tuple.sort y).symm a b c d := by
  classical
  obtain ⟨a, ha⟩ := lower_set_rank_cut x Lx hLx
  obtain ⟨b, hb⟩ := lower_set_rank_cut y Ly hLy
  obtain ⟨c, hc⟩ := lower_set_rank_cut x Ux hUx
  obtain ⟨d, hd⟩ := lower_set_rank_cut y Uy hUy
  refine ⟨a, b, c, d, ?_⟩
  ext i
  simp only [mem_filter, Finset.mem_univ, true_and, rankRectangle,
    ha i, hb i, hc i, hd i, not_lt]
  tauto

/-- The signed fixed-sample inequality in coordinate form. The same measurable
majorant works for every combination of interval endpoints. -/
theorem signed_coordinate_rectangles {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    (x y : Fin n → ℝ) (sign : Fin n → Ω → ℝ)
    (hsm : ∀ i, Measurable (sign i)) (hind : iIndepFun sign Q)
    (hsub : ∀ i, HasSubgaussianMGF (sign i) 1 Q) :
    ∃ majorant : Ω → ℝ, Measurable majorant ∧
      (∫ ω, majorant ω ∂Q) ≤ 128*Real.sqrt n ∧
      ∀ (Lx Ux Ly Uy : Set ℝ), IsLowerSet Lx → IsLowerSet Ux →
        IsLowerSet Ly → IsLowerSet Uy → ∀ ω,
        |∑ i ∈ Finset.univ.filter (fun i => (x i ∈ Ux ∧ x i ∉ Lx) ∧ (y i ∈ Uy ∧ y i ∉ Ly)), sign i ω| ≤ majorant ω := by
  classical
  let score (r : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1))) (ω : Ω) :=
    ∑ i ∈ rankRectangle (Tuple.sort x).symm (Tuple.sort y).symm r.1.1 r.1.2 r.2.1 r.2.2, sign i ω
  let M := absMax univ univ_nonempty score
  have hscore (r : (Fin (n+1) × Fin (n+1)) × (Fin (n+1) × Fin (n+1))) : Measurable (score r) :=
    Finset.measurable_sum _ (fun i _ => hsm i)
  have hm : Measurable M := by
    convert Finset.measurable_sup' univ_nonempty (fun r _ => (hscore r).abs) using 1
    ext ω
    simp [M, absMax]
  refine ⟨M, hm, integral_rankRectangle_absMax_le hn _ _ sign hsm hind hsub, ?_⟩
  intro Lx Ux Ly Uy hLx hUx hLy hUy ω
  obtain ⟨a, b, c, d, heq⟩ := sample_rectangle_rank x y Lx Ux Ly Uy hLx hUx hLy hUy
  rw [heq]
  exact Finset.le_sup' (fun r => |score r ω|) (Finset.mem_univ ((a,b),(c,d)))

end GW.LEANEMP2
