import GW.LEANG5.Midpoint
import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite joint laws for the pinned dyadic construction. -/

open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace GW.LEANH3

open GW.LEANG5

private abbrev NoiseIndex := ℕ ⊕ (ℕ × ℕ)

noncomputable def gridVariance (n : ℕ) : ℝ≥0 := (1 / 2) ^ n

theorem noise_coordinate_law (i : NoiseIndex) :
    dyadicNoiseMeasure.map (fun ω => ω i) =
      gaussianReal 0 (i.elim (fun _ => 1) (fun p => gridVariance p.1)) := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  unfold dyadicNoiseMeasure
  have he : {ω : DyadicNoise | ω i ∈ s} = Set.pi (↑({i} : Finset NoiseIndex)) (fun _ => s) := by
    ext ω
    simp [Set.mem_pi]
  change (Measure.infinitePi _ : Measure DyadicNoise) {ω | ω i ∈ s} = _
  rw [he, Measure.infinitePi_pi _ (fun _ _ => hs), Finset.prod_singleton]
  cases i <;> rfl

private def past (n : ℕ) : Set NoiseIndex
  | .inl _ => True
  | .inr (j, _) => j < n

private abbrev coordinates (S : Set NoiseIndex) : MeasurableSpace DyadicNoise :=
  ⨆ i ∈ S, (borel ℝ).comap (fun ω => ω i)

private theorem measurable_coordinate {S : Set NoiseIndex} {i : NoiseIndex} (hi : i ∈ S) :
    @Measurable DyadicNoise ℝ (coordinates S) (borel ℝ) (fun ω => ω i) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup (fun _ : i ∈ S => (borel ℝ).comap (fun ω : DyadicNoise => ω i)) hi))

private theorem measurable_increment_past (n k : ℕ) :
    @Measurable DyadicNoise ℝ (coordinates (past n)) (borel ℝ) (dyadicIncrement n k) := by
  induction n generalizing k with
  | zero => exact measurable_coordinate (show Sum.inl k ∈ past 0 from trivial)
  | succ n ih =>
    have hp : coordinates (past n) ≤ coordinates (past (n + 1)) :=
      iSup₂_mono' fun i hi => ⟨i, by
        cases i with
        | inl j => trivial
        | inr p => exact Nat.lt_succ_of_lt hi, le_rfl⟩
    have hm := (ih (k / 2)).mono hp le_rfl
    have hz := measurable_coordinate
      (show Sum.inr (n, k / 2) ∈ past (n + 1) from Nat.lt_succ_self n)
    by_cases hk : k % 2 = 0
    · simpa only [dyadicIncrement, hk, if_true] using (hm.add hz).div_const (2 : ℝ)
    · simpa only [dyadicIncrement, hk, if_false] using (hm.add hz.neg).div_const (2 : ℝ)

private theorem independent_fresh_row (n m : ℕ) :
    IndepFun (fun ω (i : Fin m) => dyadicIncrement n i ω)
      (fun ω (i : Fin m) => ω (.inr (n, i))) dyadicNoiseMeasure := by
  let fresh : Set NoiseIndex := Set.range (fun i : ℕ => Sum.inr (n, i))
  have hd : Disjoint (past n) fresh := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hi ⟨k, rfl⟩
    exact (Nat.lt_irrefl n) hi
  have h := indep_iSup_of_disjoint
    (fun i : NoiseIndex => measurable_iff_comap_le.mp (measurable_pi_apply i))
    dyadicNoise_independent hd
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s t hs ht
  have hst : @MeasurableSet DyadicNoise (coordinates (past n))
      ((fun ω (i : Fin m) => dyadicIncrement n i ω) ⁻¹' s) := by
    letI := coordinates (past n)
    exact (measurable_pi_lambda _ (fun i : Fin m => measurable_increment_past n i)) hs
  have htt : @MeasurableSet DyadicNoise (coordinates fresh)
      ((fun ω (i : Fin m) => ω (.inr (n, i))) ⁻¹' t) := by
    letI := coordinates fresh
    exact (measurable_pi_lambda _ (fun i : Fin m =>
      measurable_coordinate (S := fresh) ⟨i, rfl⟩)) ht
  exact (h.indepSet_of_measurableSet hst htt).measure_inter_eq_mul

private theorem map_noise_vector {ι : Type*} [Fintype ι] (f : ι → NoiseIndex)
    (hf : Function.Injective f) :
    dyadicNoiseMeasure.map (fun ω i => ω (f i)) =
      Measure.pi (fun i => gaussianReal 0 ((f i).elim (fun _ => 1) (fun p => gridVariance p.1))) := by
  simpa only [noise_coordinate_law] using
    (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (measurable_pi_apply (f i)).aemeasurable)).mp
      (dyadicNoise_independent.precomp hf)

private def flatten {m : ℕ} (p : Fin m → ℝ × ℝ) (j : Fin (m * 2)) : ℝ :=
  if (j : ℕ) % 2 = 0 then (p j.divNat).1 else (p j.divNat).2

private theorem measurable_flatten (m : ℕ) : Measurable (@flatten m) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : (j : ℕ) % 2 = 0
  · simpa [flatten, h] using measurable_fst.comp (measurable_pi_apply j.divNat)
  · simpa [flatten, h] using measurable_snd.comp (measurable_pi_apply j.divNat)

private theorem map_flatten (m : ℕ) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v))).map flatten =
      Measure.pi (fun _ : Fin (m * 2) => gaussianReal 0 v) := by
  symm
  apply Measure.pi_eq
  intro s hs
  let e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
  have h0 (p : Fin m → ℝ × ℝ) (i : Fin m) : flatten p (e (i, 0)) = (p i).1 := by
    simp [flatten, e, finProdFinEquiv, Fin.divNat, Nat.mul_comm]
  have h1 (p : Fin m → ℝ × ℝ) (i : Fin m) : flatten p (e (i, 1)) = (p i).2 := by
    simp [flatten, e, finProdFinEquiv, Fin.divNat, Nat.mul_comm]
    have hi : (⟨(1 + (i : ℕ) * 2) / 2, by omega⟩ : Fin m) = i :=
      Fin.ext (by change (1 + (i : ℕ) * 2) / 2 = i; omega)
    rw [hi]
  have hpre : flatten ⁻¹' univ.pi s =
      univ.pi (fun i : Fin m => s (e (i, 0)) ×ˢ s (e (i, 1))) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    have he := e.surjective.forall (p := fun j => flatten p j ∈ s j)
    rw [he]
    simp only [Prod.forall, Fin.forall_fin_two, h0, h1]
  rw [Measure.map_apply (measurable_flatten m) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp only [Measure.prod_prod]
  calc
    _ = ∏ i : Fin m, ∏ j : Fin 2, gaussianReal 0 v (s (e (i, j))) := by
      simp only [Fin.prod_univ_two]
    _ = ∏ ij : Fin m × Fin 2, gaussianReal 0 v (s (e ij)) := (Fintype.prod_prod_type (fun ij => gaussianReal 0 v (s (e ij)))).symm
    _ = _ := e.prod_comp (fun j => gaussianReal 0 v (s j))

private theorem map_pairs {m : ℕ} {X Y : DyadicNoise → Fin m → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y dyadicNoiseMeasure)
    (v : ℝ≥0)
    (hXlaw : dyadicNoiseMeasure.map X = Measure.pi (fun _ : Fin m => gaussianReal 0 v))
    (hYlaw : dyadicNoiseMeasure.map Y = Measure.pi (fun _ : Fin m => gaussianReal 0 v)) :
    dyadicNoiseMeasure.map (fun ω i => (X ω i, Y ω i)) =
      Measure.pi (fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)
  have h := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hi
  have hprod : (Measure.pi (fun _ : Fin m => (gaussianReal 0 v).prod (gaussianReal 0 v))).map e =
      (Measure.pi (fun _ : Fin m => gaussianReal 0 v)).prod
        (Measure.pi (fun _ : Fin m => gaussianReal 0 v)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun _ => gaussianReal 0 v) (fun _ => gaussianReal 0 v)).map_eq
  rw [hXlaw, hYlaw, ← hprod] at h
  have he := congrArg (Measure.map e.symm) h
  change (dyadicNoiseMeasure.map (fun ω => (X ω, Y ω))).map e.symm =
    ((Measure.pi _).map e).map e.symm at he
  rw [Measure.map_map e.symm.measurable (hX.prodMk hY),
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at he
  exact he

private theorem map_prefix {m M : ℕ} (hm : m ≤ M) (v : ℝ≥0) :
    (Measure.pi (fun _ : Fin M => gaussianReal 0 v)).map
      (fun f (i : Fin m) => f (Fin.castLE hm i)) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 v) := by
  symm
  apply Measure.pi_eq
  intro s hs
  let e : Fin m → Fin M := Fin.castLE hm
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
  let t : Fin M → Set ℝ := fun j => if hj : (j : ℕ) < m then s ⟨j, hj⟩ else univ
  have hpre : (fun f (i : Fin m) => f (e i)) ⁻¹' univ.pi s = univ.pi t := by
    ext f
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun ha j => by
      by_cases hj : (j : ℕ) < m
      · simpa [t, hj, e] using ha ⟨j, hj⟩
      · simp [t, hj],
      fun ha i => by simpa [t, e, i.is_lt] using ha (e i)⟩
  change (Measure.pi (fun _ : Fin M => gaussianReal 0 v)).map
    (fun (f : Fin M → ℝ) (i : Fin m) => f (e i)) (univ.pi s) = _
  have hm' : Measurable (fun (f : Fin M → ℝ) (i : Fin m) => f (e i)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  rw [Measure.map_apply hm' (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  symm
  exact Finset.prod_bij_ne_one (fun i _ _ => e i)
    (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => he h)
    (fun j _ hj => by
      by_cases hjm : (j : ℕ) < m
      · exact ⟨⟨j, hjm⟩, Finset.mem_univ _, by simpa [t, hjm] using hj, rfl⟩
      · exact (hj (by simp [t, hjm])).elim)
    (fun i _ _ => by simp [t, e, i.is_lt])

/-- Every finite prefix of the level grid has the product law of centered
Gaussians with variance equal to the grid spacing. -/
theorem dyadic_prefix_law (n m : ℕ) :
    dyadicNoiseMeasure.map (fun ω (i : Fin m) => dyadicIncrement n i ω) =
      Measure.pi (fun _ : Fin m => gaussianReal 0 (gridVariance n)) := by
  induction n generalizing m with
  | zero =>
    simpa [dyadicIncrement, gridVariance] using
      (map_noise_vector (fun i : Fin m => Sum.inl i) (fun i j h => Fin.ext (Sum.inl.inj h)))
  | succ n ih =>
    let X (ω : DyadicNoise) (i : Fin m) := dyadicIncrement n i ω
    let Y (ω : DyadicNoise) (i : Fin m) := ω (.inr (n, i))
    let P (ω : DyadicNoise) (i : Fin m) := (X ω i, Y ω i)
    let S (p : Fin m → ℝ × ℝ) (i : Fin m) :=
      (((p i).1 + (p i).2) / 2, ((p i).1 - (p i).2) / 2)
    have hX : Measurable X := measurable_pi_lambda _ fun i => dyadicIncrement_measurable n i
    have hY : Measurable Y := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hP : Measurable P := measurable_pi_lambda _ fun i =>
      (dyadicIncrement_measurable n i).prodMk (measurable_pi_apply _)
    have hS : Measurable S := by
      apply measurable_pi_lambda
      intro i
      exact (((measurable_fst.add measurable_snd).div_const (2 : ℝ)).prodMk
        ((measurable_fst.sub measurable_snd).div_const (2 : ℝ))).comp (measurable_pi_apply i)
    have hYlaw := map_noise_vector (fun i : Fin m => Sum.inr (n, i))
      (fun i j h => Fin.ext (congrArg Prod.snd (Sum.inr.inj h)))
    have hPmap := map_pairs hX hY (independent_fresh_row n m) (gridVariance n) (ih m) hYlaw
    have hfull : dyadicNoiseMeasure.map (fun ω (i : Fin (m * 2)) =>
        dyadicIncrement (n + 1) i ω) = Measure.pi (fun _ : Fin (m * 2) =>
          gaussianReal 0 (gridVariance (n + 1))) := by
      have hcomp : (fun ω (i : Fin (m * 2)) => dyadicIncrement (n + 1) i ω) =
          flatten ∘ S ∘ P := by
        funext ω i
        by_cases he : (i : ℕ) % 2 = 0 <;>
          simp [Function.comp_def, dyadicIncrement, flatten, P, S, X, Y, he, sub_eq_add_neg]
      rw [hcomp, ← Measure.map_map (measurable_flatten m) (hS.comp hP),
        ← Measure.map_map hS hP, hPmap]
      change ((Measure.pi _).map (fun (p : Fin m → ℝ × ℝ) i => (((p i).1 + (p i).2) / 2,
        ((p i).1 - (p i).2) / 2))).map flatten = _
      rw [gaussian_grid_split, map_flatten]
      simp only [gridVariance, pow_succ, div_eq_mul_inv, one_mul]
    have hm : m ≤ m * 2 := by omega
    let restrict (f : Fin (m * 2) → ℝ) (i : Fin m) := f (Fin.castLE hm i)
    have hr : Measurable restrict := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have h := congrArg (Measure.map restrict) hfull
    change (_ : Measure (Fin (m * 2) → ℝ)).map restrict =
      (Measure.pi _).map restrict at h
    rw [Measure.map_map hr (measurable_pi_lambda _ fun i =>
      dyadicIncrement_measurable (n + 1) i)] at h
    dsimp only [restrict] at h
    rw [map_prefix hm] at h
    exact h

#print axioms noise_coordinate_law
#print axioms dyadic_prefix_law

end GW.LEANH3
