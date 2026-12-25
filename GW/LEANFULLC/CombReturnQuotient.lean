import GW.LEANFULLC.CombLinkIntegrals
import GW.LEANFULLC.CombTestProduct
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivatives of the separated return test in (S10.7). -/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace GW.LEANFULLC

noncomputable section

private def returnMoment (i : Fin 3) (a : ℝ → ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  ∫ x, (-1 : ℝ)^j * (j.factorial : ℝ) * a x * ((u-x)⁻¹)^(j+1) ∂combCoreLaw i

private def momentBound (j : ℕ) (B : ℝ) : ℝ := (j.factorial : ℝ) * B * 20^(j+1)

private theorem return_moment_bound {i : Fin 3} {a : ℝ → ℝ} {B x u : ℝ} {j : ℕ}
    (hx : x ∈ core i) (hu : (65/100 : ℝ) < u) (ha : |a x| ≤ B) :
    ‖(-1 : ℝ)^j * (j.factorial : ℝ) * a x * ((u-x)⁻¹)^(j+1)‖ ≤ momentBound j B := by
  have hg : (1/20 : ℝ) ≤ u-x := by linarith only [hu,(comb_core_range hx).2]
  have hg₀ : 0 < u-x := lt_of_lt_of_le (by norm_num) hg
  have hinv : (u-x)⁻¹ ≤ 20 := by
    calc
      (u-x)⁻¹ ≤ (1/20 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hg
      _ = 20 := by norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_pos (inv_pos.mpr hg₀)]
  have hB : 0 ≤ B := (abs_nonneg _).trans ha
  unfold momentBound
  gcongr

private theorem return_moment_kernel_deriv (a x u : ℝ) (j : ℕ) (h : u-x ≠ 0) :
    HasDerivAt (fun y : ℝ => (-1 : ℝ)^j * (j.factorial : ℝ) * a * ((y-x)⁻¹)^(j+1))
      ((-1 : ℝ)^(j+1) * ((j+1).factorial : ℝ) * a * ((u-x)⁻¹)^(j+1+1)) u := by
  have h₀ : HasDerivAt (fun y : ℝ => y-x) 1 u :=
    (hasDerivAt_id u).sub_const x
  convert ((h₀.inv h).pow (j+1)).const_mul ((-1 : ℝ)^j * (j.factorial : ℝ) * a) using 1
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ), pow_succ' _ (j+1),
    pow_succ' _ j, div_eq_mul_inv, ← inv_pow]
  simp only [Nat.add_sub_cancel]
  ring

private theorem return_moment_deriv (i : Fin 3) {a : ℝ → ℝ} {B : ℝ}
    (ha : Measurable a) (hB : ∀ x ∈ core i, |a x| ≤ B)
    (j : ℕ) {u : ℝ} (hu : (65/100 : ℝ) < u) :
    HasDerivAt (returnMoment i a j) (returnMoment i a (j+1) u) u := by
  let K (k : ℕ) (y x : ℝ) := (-1 : ℝ)^k * (k.factorial : ℝ) * a x * ((y-x)⁻¹)^(k+1)
  have hm (k : ℕ) (y : ℝ) : AEStronglyMeasurable (K k y) (combCoreLaw i) :=
    (((measurable_const.mul ha).mul
      ((measurable_const.sub measurable_id).inv.pow_const _))).aestronglyMeasurable
  have hbound (k : ℕ) {y : ℝ} (hy : (65/100 : ℝ) < y) :
      ∀ᵐ x ∂combCoreLaw i, ‖K k y x‖ ≤ momentBound k B :=
    (comb_core_ae i).mono fun x hx => return_moment_bound hx hy (hB x hx)
  have hball (y : ℝ) (hy : y ∈ ball u (u-65/100)) : (65/100 : ℝ) < y := by
    rw [mem_ball, Real.dist_eq] at hy
    linarith only [(abs_lt.mp hy).1]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K j) (F' := K (j+1)) (bound := fun _ => momentBound (j+1) B)
    (ε := u-65/100) (sub_pos.mpr hu) (Eventually.of_forall (hm j))
    ((integrable_const _).mono' (hm j u) (hbound j hu)) (hm (j+1) u)
    ((comb_core_ae i).mono fun x hx y hy =>
      return_moment_bound hx (hball y hy) (hB x hx)) (integrable_const _)
    ((comb_core_ae i).mono fun x hx y hy =>
      return_moment_kernel_deriv (a x) x y j (by linarith only [hball y hy,(comb_core_range hx).2]))).2

private theorem return_moment_smooth (i : Fin 3) {a : ℝ → ℝ} {B : ℝ}
    (ha : Measurable a) (hB : ∀ x ∈ core i, |a x| ≤ B) (n j : ℕ) :
    ContDiffOn ℝ n (returnMoment i a j) (Ioi (65/100 : ℝ)) := by
  induction n generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun u hu => (return_moment_deriv i ha hB j hu).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun u hu => (return_moment_deriv i ha hB j hu).differentiableAt.differentiableWithinAt,
      by simp, (ih (j+1)).congr ?_⟩
    exact fun u hu => (return_moment_deriv i ha hB j hu).deriv

private theorem return_moment_iterated (i : Fin 3) {a : ℝ → ℝ} {B : ℝ}
    (ha : Measurable a) (hB : ∀ x ∈ core i, |a x| ≤ B) (j : ℕ) {u : ℝ}
    (hu : (65/100 : ℝ) < u) :
    iteratedDeriv j (returnMoment i a 0) u = returnMoment i a j u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hnear : ∀ᶠ y : ℝ in 𝓝 u, y ∈ Ioi (65/100 : ℝ) := isOpen_Ioi.mem_nhds hu
    have heq : iteratedDeriv j (returnMoment i a 0) =ᶠ[𝓝 u] returnMoment i a j :=
      hnear.mono fun _ hy => ih hy
    rw [heq.deriv_eq, (return_moment_deriv i ha hB j hu).deriv]

private theorem return_moment_integral_bound (i : Fin 3) {a : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x ∈ core i, |a x| ≤ B) (j : ℕ) {u : ℝ} (hu : (65/100 : ℝ) < u) :
    |returnMoment i a j u| ≤ (combCoreLaw i).real univ * momentBound j B := by
  rw [returnMoment, ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (integrable_const (μ := combCoreLaw i) (momentBound j B))
    ((comb_core_ae i).mono fun x hx => return_moment_bound hx hu (hB x hx))
  simpa only [integral_const, smul_eq_mul] using h

/-- A fixed gap gives three uniformly bounded derivatives of the
return numerator from a bound on its core input alone. -/
theorem comb_return_numerator (i : Fin 3) {p v : ℝ → ℝ} {P V : ℝ}
    (hp : Measurable p) (hv : Measurable v) (hP : 0 ≤ P)
    (hpB : ∀ x ∈ core i, |p x| ≤ P) (hvB : ∀ x ∈ core i, |v x| ≤ V) :
    ContDiffOn ℝ 3 (combLinkTest (combCoreLaw i) p v) (Ioi (65/100 : ℝ)) ∧
      ∀ j ≤ 3, ∀ u : ℝ, (65/100 : ℝ) < u →
        |iteratedDeriv j (combLinkTest (combCoreLaw i) p v) u| ≤
          (combCoreLaw i).real univ * ((j.factorial : ℝ) * (P*V) * 20^(j+1)) := by
  have hb (x : ℝ) (hx : x ∈ core i) : |p x*v x| ≤ P*V := by
    rw [abs_mul]
    exact mul_le_mul (hpB x hx) (hvB x hx) (abs_nonneg _) hP
  have heq : combLinkTest (combCoreLaw i) p v = returnMoment i (fun x => p x*v x) 0 := by
    funext u
    simp [combLinkTest, returnMoment, div_eq_mul_inv]
  rw [heq]
  refine ⟨return_moment_smooth i (hp.mul hv) hb 3 0, ?_⟩
  intro j _ u hu
  rw [return_moment_iterated i (hp.mul hv) hb j hu]
  exact return_moment_integral_bound i hb j hu

#print axioms comb_return_numerator

private theorem return_diagonal_pos (i : Fin 3) {p : ℝ → ℝ}
    (hp : ∀ x ∈ core i, 0 ≤ p x) {u : ℝ} (hu : u ∈ Ioo (65/100 : ℝ) (95/100)) :
    0 < combLinkDiagonal i p u := by
  have htest : 0 ≤ combLinkTest (combCoreLaw i) p 1 u :=
    integral_nonneg_of_ae ((comb_core_ae i).mono fun x hx =>
      div_nonneg (by simpa using hp x hx)
        (by linarith only [(comb_core_range hx).2,hu.1]))
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr (by linarith only [hu.2])) htest

private theorem return_bound_on_compact {U K : Set ℝ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f U) :
    ∃ A ≥ (0 : ℝ), ∀ k ≤ 3, ∀ u ∈ K, |iteratedDeriv k f u| ≤ A := by
  have h (k : ℕ) (hk : k ≤ 3) :
      ∃ A, ∀ u ∈ K, ‖iteratedDeriv k f u‖ ≤ A := by
    apply hK.exists_bound_of_continuousOn
    have heq : EqOn (iteratedDeriv k f) (iteratedDerivWithin k f U) U := fun x hx => by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedFDerivWithin_of_isOpen k hU hx,
        iteratedDeriv_eq_iteratedFDeriv]
    exact ((hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) hU.uniqueDiffOn).congr
      heq).mono hKU
  choose C hC using fun k : Fin 4 => h k (by omega)
  let A := ∑ k : Fin 4, max 0 (C k)
  refine ⟨A, Finset.sum_nonneg (fun k _ => le_max_left _ _), ?_⟩
  intro k hk u hu
  let l : Fin 4 := ⟨k, by omega⟩
  rw [← Real.norm_eq_abs]
  exact (hC l u hu).trans ((le_max_right 0 (C l)).trans
    (Finset.single_le_sum (fun z _ => le_max_left 0 (C z)) (Finset.mem_univ l)))

/-- Both return formulas use the same height bound for the smoothed
core test. The quotient is smooth on an open interval containing
the supports enlarged by up to a hundredth. -/
theorem comb_return_quotient (i : Fin 3) {p : ℝ → ℝ} {P : ℝ}
    (hp : Measurable p) (hP : 0 ≤ P) (hpB : ∀ x ∈ core i, p x ∈ Icc 0 P) :
    ∃ A ≥ (0 : ℝ), ∀ {v : ℝ → ℝ} {V : ℝ}, Measurable v → 0 ≤ V →
      (∀ x ∈ core i, |v x| ≤ V) →
      let q := fun u => combLinkTest (combCoreLaw i) p v u / combLinkDiagonal i p u
      ContDiffOn ℝ 3 q (Ioo (65/100 : ℝ) (95/100)) ∧
        ∀ j ≤ 3, ∀ u ∈ Icc (67/100 : ℝ) (88/100), |iteratedDeriv j q u| ≤ A*V := by
  let U := Ioo (65/100 : ℝ) (95/100)
  let K := Icc (67/100 : ℝ) (88/100)
  have hU : IsOpen U := isOpen_Ioo
  have hKU : K ⊆ U := fun _ hu =>
    ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hUI : U ⊆ Ioi (65/100 : ℝ) := fun _ hu => hu.1
  have habs (x : ℝ) (hx : x ∈ core i) : |p x| ≤ P := by
    rw [abs_of_nonneg (hpB x hx).1]
    exact (hpB x hx).2
  have hd : ContDiffOn ℝ 3 (fun u => (combLinkDiagonal i p u)⁻¹) U := by
    have h₁ : ContDiffOn ℝ 3 (fun u : ℝ => 1-u) U :=
      (contDiff_const.sub contDiff_id).contDiffOn
    have hi := h₁.inv (fun u hu => by linarith only [hu.2])
    have hn := (comb_return_numerator i hp (measurable_const (a := (1:ℝ))) hP habs
      (V := 1) (fun _ _ => by simp)).1.mono hUI
    exact (hi.add hn).inv fun _ hu => (return_diagonal_pos i (fun x hx => (hpB x hx).1) hu).ne'
  obtain ⟨D,hD,hDB⟩ := return_bound_on_compact hU (isCompact_Icc (α := ℝ)) hKU hd
  let N := (combCoreLaw i).real univ * P * 960000
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨8*N*D, by positivity, ?_⟩
  intro v V hv hV hvB q
  obtain ⟨hn,hnb⟩ := comb_return_numerator i hp hv hP habs hvB
  refine ⟨?_, ?_⟩
  · simpa only [q, div_eq_mul_inv] using (hn.mono hUI).mul hd
  · intro j hj u hu
    have hb (k : ℕ) (hk : k ≤ 3) :
        |iteratedDeriv k (combLinkTest (combCoreLaw i) p v) u| ≤ N*V := by
      refine (hnb k hk u (hUI (hKU hu))).trans ?_
      have hc : (k.factorial : ℝ) * 20^(k+1) ≤ 960000 := by
        interval_cases k <;> norm_num [Nat.factorial]
      dsimp [N]
      calc
        _ = ((combCoreLaw i).real univ * P * V) * ((k.factorial : ℝ) * 20^(k+1)) := by ring
        _ ≤ ((combCoreLaw i).real univ * P * V) * 960000 := by gcongr
        _ = _ := by ring
    have hprod := comb_test_product_bound hU (hn.mono hUI) hd (hKU hu)
      (mul_nonneg hN hV) hD (R := 1) le_rfl
      (fun k hk => by simpa only [one_pow, mul_one] using hb k hk)
      (fun k hk => by simpa only [one_pow, mul_one] using hDB k hk u hu) hj
    simpa only [q, div_eq_mul_inv, one_pow, mul_one,
      show 8*(N*V)*D = 8*N*D*V by ring] using hprod

#print axioms comb_return_quotient

end

end GW.LEANFULLC
