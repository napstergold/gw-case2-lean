import GW.LEANEMP2.Shell
import GW.LEANEMP.Peeling
import GW.LEANPRE.Axioms
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A shell bound directly from the Bernstein-width and entropy interface. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace GW.LEANEMP2

open GW.LEANEMP
open GW.LEANPRE (bernsteinSq entropyMajorant)

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

private theorem expRemainder_nonneg (x : ℝ) : 0 ≤ expRemainder x := by
  unfold expRemainder
  linarith [Real.add_one_le_exp x]

private theorem measurable_expRemainder_abs {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => expRemainder |f x|) := by
  have ha : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  exact (ha.exp.sub_const 1).sub ha

omit [IsProbabilityMeasure P] in
private theorem moment_of_bernsteinSq {f : X → ℝ} (hf : Measurable f) {r : ℝ}
    (hr : bernsteinSq P f ≤ ENNReal.ofReal (r^2)) :
    Integrable (fun x => expRemainder |f x|) P ∧
      (∫ x, expRemainder |f x| ∂P) ≤ r^2 / 2 := by
  let g x := expRemainder |f x|
  have hm : Measurable g := measurable_expRemainder_abs hf
  have h0 x : 0 ≤ g x := expRemainder_nonneg _
  change 2 * (∫⁻ x, ENNReal.ofReal (g x) ∂P) ≤ ENNReal.ofReal (r^2) at hr
  have hfin : (∫⁻ x, ENNReal.ofReal (g x) ∂P) ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top (by norm_num)] at hr
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hr)
  have hI : Integrable g P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (h0 _)]
    exact lt_top_iff_ne_top.mpr hfin
  refine ⟨hI, ?_⟩
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hm.aestronglyMeasurable] at hbound
  norm_num at hbound
  linarith

private theorem width_moments {w : X → ℝ} (hw : Measurable w) {r : ℝ} (hr : 0 < r)
    (hρ : bernsteinSq P w ≤ ENNReal.ofReal (r^2)) (h0 : ∀ x, 0 ≤ w x) :
    Integrable w P ∧ Integrable (fun x => (w x)^2) P ∧
      (∫ x, w x ∂P) ≤ r ∧ (∫ x, (w x)^2 ∂P) ≤ r^2 := by
  obtain ⟨hI, hM⟩ := moment_of_bernsteinSq hw hρ
  have hsq (x : X) : w x ^ 2 ≤ 2 * expRemainder |w x| := by
    simpa only [abs_of_nonneg (h0 x)] using sq_le_two_expRemainder (h0 x)
  have hsI : Integrable (fun x => (w x)^2) P :=
    (hI.const_mul 2).mono' (hw.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq x)
  have hwI : Integrable w P :=
    (hsI.add (integrable_const (1 : ℝ))).mono' hw.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; dsimp; nlinarith [sq_nonneg (w x - 1)])
  have hsM : (∫ x, w x ^ 2 ∂P) ≤ r^2 := by
    have h := integral_mono hsI (hI.const_mul 2) hsq
    rw [integral_const_mul] at h
    linarith
  refine ⟨hwI, hsI, ?_, hsM⟩
  have hpt (x : X) : 2 * r * w x ≤ w x ^ 2 + r^2 := by nlinarith [sq_nonneg (w x - r)]
  have h := integral_mono (hwI.const_mul (2*r)) (hsI.add (integrable_const (r^2))) hpt
  change (∫ x, (2*r) * w x ∂P) ≤ (∫ x, w x ^ 2 + r^2 ∂P) at h
  rw [integral_const_mul, integral_add hsI (integrable_const (r^2)), integral_const] at h
  simp [Measure.real] at h
  apply (mul_le_mul_left (show 0 < 2*r by positivity)).mp
  linarith

private theorem expRemainder_mono_nonnegative {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    expRemainder a ≤ expRemainder b := by
  have h₁ : 1 ≤ Real.exp a := by simpa using Real.exp_le_exp.mpr ha
  have h₂ := Real.add_one_le_exp (b - a)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at h₃
  unfold expRemainder
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h₁)]

private theorem expRemainder_midpoint (a b : ℝ) :
    expRemainder ((a + b) / 2) ≤ (expRemainder a + expRemainder b) / 2 := by
  have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  simp only [smul_eq_mul, show (1/2 : ℝ)*a + (1/2)*b = (a+b)/2 by ring] at h
  unfold expRemainder
  linarith

omit [IsProbabilityMeasure P] in
private theorem scaled_edge_moment {g w u : X → ℝ} (hg : Measurable g)
    (hw : Measurable w) (hu : Measurable u) {R : ℝ}
    (hgR : bernsteinSq P g ≤ ENNReal.ofReal (R^2))
    (hwR : bernsteinSq P w ≤ ENNReal.ofReal (R^2))
    (habs : ∀ x, |u x| ≤ |g x| + |w x|) :
    Integrable (fun x => expRemainder |u x / 2|) P ∧
      (∫ x, expRemainder |u x / 2| ∂P) ≤ R^2 / 2 := by
  obtain ⟨hgI, hgM⟩ := moment_of_bernsteinSq hg hgR
  obtain ⟨hwI, hwM⟩ := moment_of_bernsteinSq hw hwR
  have hpt x : expRemainder |u x / 2| ≤
      (expRemainder |g x| + expRemainder |w x|) / 2 := by
    apply le_trans _ (expRemainder_midpoint _ _)
    apply expRemainder_mono_nonnegative (abs_nonneg _)
    simpa [abs_div] using div_le_div_of_nonneg_right (habs x) (by norm_num : (0 : ℝ) ≤ 2)
  have hsum := (hgI.add hwI).div_const 2
  have hI : Integrable (fun x => expRemainder |u x / 2|) P :=
    hsum.mono' (measurable_expRemainder_abs (hu.div_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (expRemainder_nonneg _)]; exact hpt x)
  have h := integral_mono hI hsum hpt
  change (∫ x, expRemainder |u x / 2| ∂P) ≤
    (∫ x, (expRemainder |g x| + expRemainder |w x|) / 2 ∂P) at h
  rw [integral_div, integral_add hgI hwI] at h
  exact ⟨hI, by linarith⟩

variable {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {n : ℕ} {sample : Fin n → Ω → X}

/-- The manuscript's Bernstein-ball and entropy-majorant hypotheses imply
a one-sided finite-scale shell bound. The half-scaling of the chain lets
its initial edge use the same exponential moment as the ball and width. -/
theorem bernstein_entropy_shell
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P)
    (g : ι → X → ℝ) (H : ℝ → ℝ) (r : ℕ → ℝ) (J : ℕ)
    (cutoff confidence : ℕ → ℝ) (y t : ℝ)
    (hr : ∀ j, 0 < r j)
    (hball : ∀ k, Measurable (g k) ∧ Integrable (g k) P ∧
      bernsteinSq P (g k) ≤ ENNReal.ofReal ((r 0)^2))
    (hent : entropyMajorant P g H)
    (hb : ∀ j, 0 < cutoff j) (hc : ∀ j, 0 < confidence j)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let variance j := (r j / 2)^2
    let budget j := 2 * Real.sqrt (n * variance j * confidence j) +
      2 * cutoff j * confidence j
    let threshold := 2 * (y + (∑ j ∈ range J, budget j) +
      n * (r J / 2 + ∑ j ∈ range J, variance j / cutoff j))
    Q {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      ENNReal.ofReal (Real.exp (H (r 0) -t * y + t^2 * (n * ((r 0)^2 / 2))) +
        ∑ j ∈ range J, 2 * Real.exp ((∑ i : Fin (j + 2), H (r i)) - confidence j)) := by
  classical
  dsimp only
  choose size hsize hbr using fun j => hent (r j) (hr j)
  choose lower upper hm hcover using hbr
  choose select hselect using fun (k : ι) (j : ℕ) => hcover j k
  let w k j := upper j (select k j) - lower j (select k j)
  have hw k j x : 0 ≤ w k j x :=
    sub_nonneg.mpr (((hselect k j).1 x).trans ((hselect k j).2 x))
  have hwm k j : Measurable (w k j) :=
    (hm j (select k j)).2.1.sub (hm j (select k j)).1
  have hwmom k j := width_moments (hwm k j) (hr j) (hm j (select k j)).2.2 (hw k j)
  have huabs k j x : |upper j (select k j) x| ≤ |g k x| + w k j x := by
    have hlo := (hselect k j).1 x
    have hhi := (hselect k j).2 x
    rw [abs_le]
    change _ ∧ upper j (select k j) x ≤ |g k x| + (upper j (select k j) x - lower j (select k j) x)
    have hw' := hw k j x
    constructor <;> simp only [w, Pi.sub_apply] at * <;>
      linarith [le_abs_self (g k x), neg_abs_le (g k x)]
  have huI k j : Integrable (upper j (select k j)) P :=
    ((hball k).2.1.abs.add (hwmom k j).1).mono' (hm j (select k j)).2.1.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact huabs k j x)
  let g' k x := g k x / 2
  let lo j a x := lower j a x / 2
  let hi j a x := upper j a x / 2
  have hw_eq k j : hi j (select k j) - lo j (select k j) = fun x => w k j x / 2 := by
    funext x
    simp [hi, lo, w, sub_div]
  have hsquare k j : (fun x => (hi j (select k j) x - lo j (select k j) x)^2) =
      fun x => (w k j x)^2 / 4 := by
    funext x
    dsimp [hi, lo, w]
    ring
  have htail := bracket_shell_tail hs hind hlaw g' size lo hi select J cutoff
    (fun j => (r j / 2)^2) confidence (r J / 2) ((r 0)^2 / 2) y t
    (fun k => (hball k).2.1.div_const 2)
    (fun k j => ⟨(hm j (select k j)).2.1.div_const 2, (huI k j).div_const 2⟩)
    (fun k j => (hm j (select k j)).1.div_const 2)
    (fun k j => by
      rw [hw_eq k j, hsquare k j]
      exact ⟨(hwmom k j).1.div_const 2, (hwmom k j).2.1.div_const 4⟩)
    (fun k j x => ⟨by dsimp [lo, g']; linarith [(hselect k j).1 x],
      by dsimp [hi, g']; linarith [(hselect k j).2 x]⟩)
    hb (fun _ => sq_nonneg _) hc
    (fun k => by
      have heq := hw_eq k J
      change (∫ x, (hi J (select k J) - lo J (select k J)) x ∂P) ≤ _
      rw [heq, integral_div]
      linarith [(hwmom k J).2.2.1])
    (fun k j => by
      rw [hsquare k j, integral_div]
      linarith [(hwmom k j).2.2.2])
    (fun k => scaled_edge_moment (hball k).1 (hwm k 0) (hm 0 (select k 0)).2.1
      (hball k).2.2 (hm 0 (select k 0)).2.2 (fun x => by rw [abs_of_nonneg (hw k 0 x)]; exact huabs k 0 x))
    ht ht'
  dsimp only at htail
  have hscale (k : ι) (ω : Ω) :
      centeredCount P (fun i => sample i ω) (g' k) =
        centeredCount P (fun i => sample i ω) (g k) / 2 := by
    simp only [centeredCount, g', integral_div]
    rw [← sum_div]
    ring
  simp_rw [hscale, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at htail
  let a := -t * y + t^2 * (n * ((r 0)^2 / 2))
  have hbase : size 0 * Real.exp a ≤ Real.exp (H (r 0) - t*y + t^2 * (n * ((r 0)^2 / 2))) := by
    calc
      _ ≤ Real.exp (H (r 0)) * Real.exp a :=
        mul_le_mul_of_nonneg_right (hsize 0) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [a]; ring
  have hstep (j : ℕ) : (∏ i : Fin (j + 2), (size i : ℝ)) *
      (2 * Real.exp (-confidence j)) ≤
        2 * Real.exp ((∑ i : Fin (j + 2), H (r i)) - confidence j) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_sum]
    have hprod := prod_le_prod (s := (univ : Finset (Fin (j + 2))))
      (fun i _ => Nat.cast_nonneg (α := ℝ) (size i)) (fun i _ => hsize i)
    calc
      _ ≤ (∏ i : Fin (j + 2), Real.exp (H (r i))) * (2 * Real.exp (-confidence j)) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = _ := by ring
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (le_of_eq (congrArg (fun s => Q.real s) ?_)).trans
    (htail.trans (add_le_add hbase (sum_le_sum fun j _ => hstep j)))
  ext ω
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith only [hk]⟩

/-- Allocate the failure probability geometrically across the scales and
balance each increment's Bernstein threshold against its truncation charge. -/
theorem bernstein_entropy_shell_exponential
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : ι → X → ℝ) (H : ℝ → ℝ) (r : ℕ → ℝ) (J : ℕ) (z : ℝ)
    (hz : 0 < z) (hr : ∀ j, 0 < r j) (hH : ∀ j, 0 ≤ H (r j))
    (hball : ∀ k, Measurable (g k) ∧ Integrable (g k) P ∧
      bernsteinSq P (g k) ≤ ENNReal.ofReal ((r 0)^2))
    (hent : entropyMajorant P g H) :
    let q := z + H (r 0)
    let confidence j := z + (∑ i : Fin (j + 2), H (r i)) + (j + 1 : ℕ) * Real.log 2
    let threshold := 4 * Real.sqrt (n * ((r 0)^2 / 2) * q) + 4*q + n*r J +
      10 * ∑ j ∈ range J, Real.sqrt (n * (r j / 2)^2 * confidence j)
    Q {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      ENNReal.ofReal (3 * Real.exp (-z)) := by
  let q := z + H (r 0)
  let confidence j := z + (∑ i : Fin (j + 2), H (r i)) + (j + 1 : ℕ) * Real.log 2
  let v j := (r j / 2)^2
  let V := n * ((r 0)^2 / 2)
  let a := Real.sqrt (V * q)
  let t := q / (a + q)
  let y := 2 * (a + q)
  let s j := Real.sqrt (n * v j * confidence j)
  let cutoff j := s j / confidence j
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := add_pos_of_pos_of_nonneg hz (hH 0)
  have hV : 0 < V := mul_pos hn' (div_pos (sq_pos_of_pos (hr 0)) (by norm_num))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hD : 0 < a + q := by positivity
  have ht : 0 ≤ t := (div_pos hq hD).le
  have ht' : t ≤ 1 := (div_le_iff₀ hD).2 (by linarith)
  have hty : t*y = 2*q := by dsimp [t, y]; field_simp; ring
  have htv : t^2 * V ≤ q := by
    have ha2 : a^2 = V*q := Real.sq_sqrt (by positivity)
    dsimp [t]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hD)]
    nlinarith only [ha2, sq_nonneg q, mul_nonneg ha hq.le,
      mul_nonneg hq.le (mul_nonneg ha hq.le), mul_nonneg hq.le (sq_nonneg q),
      congrArg (fun x : ℝ => q*x) ha2]
  have hc j : 0 < confidence j := by
    dsimp [confidence]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hz
      (sum_nonneg (fun i _ => hH i))) (by positivity)
  have hv j : 0 < v j := sq_pos_of_pos (div_pos (hr j) (by norm_num))
  have hsq j : s j ^ 2 = n * v j * confidence j :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hn'.le (hv j).le) (hc j).le)
  have hs' j : 0 < s j := Real.sqrt_pos.2 (mul_pos (mul_pos hn' (hv j)) (hc j))
  have hb j : 0 < cutoff j := div_pos (hs' j) (hc j)
  have hbc j : cutoff j * confidence j = s j := div_mul_cancel₀ _ (hc j).ne'
  have hcharge j : n * (v j / cutoff j) = s j := by
    apply (mul_right_cancel₀ (ne_of_gt (hb j)))
    rw [mul_assoc, div_mul_cancel₀ _ (hb j).ne']
    dsimp [cutoff]
    rw [← mul_div_assoc, ← pow_two, hsq, mul_div_cancel_right₀ _ (hc j).ne']
  have htail := bernstein_entropy_shell hs hind hlaw g H r J cutoff confidence y t hr
    hball hent hb hc ht ht'
  dsimp only at htail ⊢
  change Q {ω | ∃ k, 4*a + 4*q + n*r J + 10 * ∑ j ∈ range J, s j <
      centeredCount P (fun i => sample i ω) (g k)} ≤ _
  have heq : 2 * (y + (∑ j ∈ range J, (2*s j + 2*cutoff j*confidence j)) +
      n * (r J / 2 + ∑ j ∈ range J, v j / cutoff j)) =
      4*a + 4*q + n*r J + 10 * ∑ j ∈ range J, s j := by
    have hsum : (∑ j ∈ range J, (2*s j + 2*cutoff j*confidence j)) =
        4 * ∑ j ∈ range J, s j := by
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by rw [mul_assoc 2, hbc]; ring)
    have hterminal : (n : ℝ) * (r J / 2 + ∑ j ∈ range J, v j / cutoff j) =
        n * (r J / 2) + ∑ j ∈ range J, s j := by
      rw [mul_add, mul_sum]
      simp_rw [hcharge]
    rw [hsum, hterminal]
    dsimp [y]
    ring
  have htail' : Q {ω | ∃ k, 4*a + 4*q + n*r J + 10 * ∑ j ∈ range J, s j <
      centeredCount P (fun i => sample i ω) (g k)} ≤
        ENNReal.ofReal (Real.exp (H (r 0) -t*y + t^2*V) +
          ∑ j ∈ range J, 2 * Real.exp ((∑ i : Fin (j + 2), H (r i)) - confidence j)) := by
    change Q {ω | ∃ k, (2 * (y + (∑ j ∈ range J, (2*s j + 2*cutoff j*confidence j)) +
      n * (r J / 2 + ∑ j ∈ range J, v j / cutoff j))) <
        centeredCount P (fun i => sample i ω) (g k)} ≤ _ at htail
    rwa [heq] at htail
  refine htail'.trans (ENNReal.ofReal_le_ofReal ?_)
  have h₀ : Real.exp (H (r 0) - t*y + t^2*V) ≤ Real.exp (-z) := by
    apply Real.exp_le_exp.2
    rw [hty]
    dsimp [q] at htv ⊢
    linarith
  have hstep j : 2 * Real.exp ((∑ i : Fin (j + 2), H (r i)) - confidence j) =
      Real.exp (-z) * (1/2 : ℝ)^j := by
    rw [show (∑ i : Fin (j + 2), H (r i)) - confidence j =
        -z + (-((j + 1 : ℕ) : ℝ) * Real.log 2) by dsimp [confidence]; ring,
      Real.exp_add, neg_mul]
    simp only [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
      inv_pow, pow_succ, one_div]
    ring
  calc
    _ ≤ Real.exp (-z) + ∑ j ∈ range J, Real.exp (-z) * (1/2 : ℝ)^j := by
      exact add_le_add h₀ (sum_le_sum (fun j _ => (hstep j).le))
    _ ≤ 3 * Real.exp (-z) := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (Real.exp_nonneg (-z))]

/-- A dyadic majorant whose growth is at most 3 per level yields a threshold
uniform in the terminal depth. The terminal depth is chosen in the proof. -/
theorem bernstein_entropy_shell_dyadic
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : ι → X → ℝ) (H : ℝ → ℝ) (R E z : ℝ)
    (hR : 0 < R) (hE : 0 ≤ E) (hz : 0 < z)
    (hH : ∀ j : ℕ, 0 ≤ H (R*(1/2)^j) ∧ H (R*(1/2)^j) ≤ E*3^j)
    (hball : ∀ k, Measurable (g k) ∧ Integrable (g k) P ∧
      bernsteinSq P (g k) ≤ ENNReal.ofReal (R^2))
    (hent : entropyMajorant P g H) :
    let threshold := 45 * Real.sqrt (n * R^2 * (z + 9*E + 1)) + 4*(z+E)
    Q {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      ENNReal.ofReal (3 * Real.exp (-z)) := by
  let r (j : ℕ) := R*(1/2)^j
  let D := Real.sqrt (n * R^2 * (z + 9*E + 1))
  let S j := ∑ i : Fin (j + 2), H (r i)
  let c j := z + S j + (j + 1 : ℕ) * Real.log 2
  have hr j : 0 < r j := by dsimp [r]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < D := Real.sqrt_pos.2 (by positivity)
  have hDp : D^2 = n * R^2 * (z + 9*E + 1) := Real.sq_sqrt (by positivity)
  have hR₀ : r 0 = R := by simp [r]
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos hD (mul_pos hn' hR)) (by norm_num : (1/2 : ℝ) < 1)
  have hterm : n*r J ≤ D := by
    have h := (lt_div_iff₀ (mul_pos hn' hR)).1 hJ
    simpa [r, mul_assoc, mul_comm, mul_left_comm] using h.le
  have hgeom (j : ℕ) : ∑ i ∈ range j, (3 : ℝ)^i ≤ 3^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) j]
  have hcount (j : ℕ) : (j : ℝ) + 1 ≤ 3^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ, pow_succ]
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
  have hS j : S j ≤ 9*E*3^j := by
    dsimp [S]
    rw [Fin.sum_univ_eq_sum_range (fun i => H (r i))]
    calc
      _ ≤ ∑ i ∈ range (j+2), E*3^i := sum_le_sum fun i _ => (hH i).2
      _ = E * (∑ i ∈ range (j+2), (3:ℝ)^i) := by rw [mul_sum]
      _ ≤ E*3^(j+2) := mul_le_mul_of_nonneg_left (hgeom (j+2)) hE
      _ = _ := by rw [pow_add]; ring
  have hc j : c j ≤ (z + 9*E + 1)*3^j := by
    have hlog : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hzpow : z ≤ z * 3^j := le_mul_of_one_le_right hz.le (by
      have := hcount j
      linarith [Nat.cast_nonneg (α := ℝ) j])
    have hjlog : ((j+1 : ℕ) : ℝ)*Real.log 2 ≤ 3^j := by
      refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans ?_
      simpa [Nat.cast_succ] using hcount j
    dsimp [c]
    linarith only [hS j, hzpow, hjlog]
  have hstep j : Real.sqrt (n * (r j / 2)^2 * c j) ≤ D/2 * (7/8)^j := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      _ ≤ n * (r j / 2)^2 * ((z + 9*E + 1)*3^j) :=
        mul_le_mul_of_nonneg_left (hc j) (by positivity)
      _ = D^2/4 * (3/4)^j := by
        have hrad : (r j / 2)^2 = (R^2/4) * (1/4)^j := by
          rw [show r j / 2 = (R/2)*(1/2)^j by dsimp [r]; ring, mul_pow, div_pow,
            ← pow_mul, Nat.mul_comm j 2, pow_mul]
          norm_num
        rw [hDp, hrad, ← show (1/4 : ℝ)^j * 3^j = (3/4)^j by rw [← mul_pow]; norm_num]
        ring
      _ ≤ D^2/4 * ((7/8)^2)^j := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)
      _ = (D/2 * (7/8)^j)^2 := by
        rw [mul_pow (D/2), div_pow D, ← pow_mul (7/8 : ℝ) 2 j,
          ← pow_mul (7/8 : ℝ) j 2, Nat.mul_comm 2 j]
        norm_num
  have hseries : ∑ j ∈ range J, (7/8 : ℝ)^j ≤ 8 := by
    have hn0 : (0 : ℝ) ≤ 7/8 := by norm_num
    have hn1 : (7/8 : ℝ) < 1 := by norm_num
    calc
      _ ≤ ∑' j : ℕ, (7/8 : ℝ)^j :=
        (summable_geometric_of_lt_one hn0 hn1).sum_le_tsum _ (fun j _ => by positivity)
      _ = 8 := by rw [tsum_geometric_of_lt_one hn0 hn1]; norm_num
  have hsteps : (∑ j ∈ range J, Real.sqrt (n * (r j/2)^2 * c j)) ≤ 4*D := by
    calc
      _ ≤ ∑ j ∈ range J, D/2 * (7/8)^j := sum_le_sum fun j _ => hstep j
      _ ≤ _ := by rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left hseries (show 0 ≤ D/2 by positivity)]
  have hH₀ : H (r 0) ≤ E := by rw [hR₀]; simpa using (hH 0).2
  have hstart : Real.sqrt (n * ((r 0)^2/2) * (z + H (r 0))) ≤ D := by
    dsimp [D]
    apply Real.sqrt_le_sqrt
    rw [hR₀]
    have hq : (z + H R)/2 ≤ z + 9*E + 1 := by rw [hR₀] at hH₀; linarith
    convert mul_le_mul_of_nonneg_left hq (show 0 ≤ (n:ℝ)*R^2 by positivity) using 1; ring
  have htail := bernstein_entropy_shell_exponential hs hind hlaw hn g H r J z hz hr
    (fun j => (hH j).1) (by simpa only [hR₀] using hball) hent
  refine (measure_mono ?_).trans htail
  intro ω hω
  obtain ⟨k, hk⟩ := hω
  refine ⟨k, ?_⟩
  dsimp only at hk ⊢
  change 45*D + 4*(z+E) < _ at hk
  change 4 * Real.sqrt (n * ((r 0)^2 / 2) * (z + H (r 0))) + 4*(z + H (r 0)) +
    n*r J + 10 * ∑ j ∈ range J, Real.sqrt (n * (r j / 2)^2 * c j) < _
  linarith only [hk, hstart, hH₀, hsteps, hterm]

private theorem log_entropy_growth (H : ℝ → ℝ) {R C A : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hA : 2*R ≤ A)
    (hH : ∀ u, 0 < u → u ≤ R → 0 ≤ H u ∧ H u ≤ C/u * Real.sqrt (Real.log (A/u)))
    (j : ℕ) :
    let r := R*(1/2)^j
    0 ≤ H r ∧ H r ≤ (C/R * Real.sqrt (Real.log (A/R))) * 3^j := by
  let r := R*(1/2)^j
  let L := Real.log (A/R)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hratio : 2 ≤ A/R := (le_div_iff₀ hR).2 hA
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hratio
  have hL₀ : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
  have hA₀ : 0 < A := by linarith
  have hr_div : r = R / 2^j := by simp [r, one_div, inv_pow, div_eq_mul_inv]
  have hlog : Real.log (A/r) = L + j * Real.log 2 := by
    rw [hr_div, div_div_eq_mul_div, ← div_mul_eq_mul_div,
      Real.log_mul (ne_of_gt (div_pos hA₀ hR)) (by positivity), Real.log_pow]
  have hcount (i : ℕ) : (i : ℝ) + 1 ≤ (9/4)^i := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsqrt : Real.sqrt (Real.log (A/r)) ≤ Real.sqrt L * (3/2)^j := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [hlog, mul_pow, Real.sq_sqrt hL₀, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
    calc
      _ ≤ L + j*L := add_le_add_left (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) _
      _ = L * ((j:ℝ)+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcount j) hL₀
  refine ⟨(hH r hr hrR).1, (hH r hr hrR).2.trans ?_⟩
  calc
    _ ≤ C/r * (Real.sqrt L * (3/2)^j) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := by
      rw [hr_div, div_div_eq_mul_div, ← div_mul_eq_mul_div,
        ← show (2:ℝ)^j * (3/2)^j = 3^j by rw [← mul_pow]; norm_num]
      ring

/-- Log-root bracketing entropy of the form used in the midpoint likelihood. -/
theorem log_entropy_shell
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : ι → X → ℝ) (H : ℝ → ℝ) (R C A z : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (hA : 2*R ≤ A) (hz : 0 < z)
    (hH : ∀ u, 0 < u → u ≤ R → 0 ≤ H u ∧ H u ≤ C/u * Real.sqrt (Real.log (A/u)))
    (hball : ∀ k, Measurable (g k) ∧ Integrable (g k) P ∧
      bernsteinSq P (g k) ≤ ENNReal.ofReal (R^2))
    (hent : entropyMajorant P g H) :
    let E := C/R * Real.sqrt (Real.log (A/R))
    let threshold := 45 * Real.sqrt (n * R^2 * (z + 9*E + 1)) + 4*(z+E)
    Q {ω | ∃ k, threshold < centeredCount P (fun i => sample i ω) (g k)} ≤
      ENNReal.ofReal (3 * Real.exp (-z)) :=
  bernstein_entropy_shell_dyadic hs hind hlaw hn g H R _
    z hR (by positivity) hz (log_entropy_growth H hR hC hA hH) hball hent

/-- For each localization radius multiplier, the peeling confidence can
be fixed independently of the sample size and shell. -/
theorem exists_midpoint_confidence {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ 45*c*Real.sqrt (11*ε) + 8*ε ≤ 1/4 := by
  let a := 360*c
  have ha : 0 < a := by dsimp [a]; positivity
  let ε := min (1/64 : ℝ) (1/(11*a^2))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨ε, hε, ?_⟩
  have hε₁ : ε ≤ 1/64 := min_le_left _ _
  have hε₂ : ε ≤ 1/(11*a^2) := min_le_right _ _
  have hroot : Real.sqrt (11*ε) ≤ 1/a := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      _ ≤ 11*(1/(11*a^2)) := mul_le_mul_of_nonneg_left hε₂ (by norm_num)
      _ = (1/a)^2 := by field_simp
  have h := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 45*c by positivity)
  have heq : 45*c*(1/a) = 1/8 := by dsimp [a]; field_simp; ring
  linarith only [h, hε₁, heq]

private theorem midpoint_budget {N c ε E : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hε : 0 < ε) (hlarge : 1 ≤ ε*N) (hE : E ≤ ε*N)
    (hsmall : 45*c*Real.sqrt (11*ε) + 8*ε ≤ 1/4) :
    45*Real.sqrt (c^2*N*(ε*N+9*E+1)) + 4*(ε*N+E) ≤ N/4 := by
  have hrad : Real.sqrt (c^2*N*(ε*N+9*E+1)) ≤ c*N*Real.sqrt (11*ε) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
    calc
      _ ≤ c^2*N*(11*ε*N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have htot := mul_le_mul_of_nonneg_right hsmall hN.le
  linarith only [mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ) ≤ 45), hE, htot]

/-- One-sided likelihood peeling for the manuscript's entropy profile.
The hypotheses concern the deterministic entropy, radius, and event
cover. The stochastic shell estimates are derived from the iid law. -/
theorem midpoint_likelihood_peeling {α : ℕ → Type*}
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : (j : ℕ) → α j → X → ℝ) (H : ℝ → ℝ) (c b C A ε : ℝ)
    (hc : 0 < c) (hb : 0 < b) (hC : 0 ≤ C) (hA : 4*c ≤ A) (hε : 0 < ε)
    (hsmall : 45*c*Real.sqrt (11*ε) + 8*ε ≤ 1/4)
    (hlarge : 1 ≤ ε * ((n : ℝ)*b^2))
    (hbase : C/(c*b)*Real.sqrt (Real.log (A/(c*b))) ≤ ε * (n*b^2))
    (hH : ∀ u, 0 < u → u ≤ 2*c → 0 ≤ H u ∧ H u ≤ C/u * Real.sqrt (Real.log (A/u)))
    (hball : ∀ j, let d := (2:ℝ)^j*b; d ≤ 2 →
      ∀ k, Measurable (g j k) ∧ Integrable (g j k) P ∧
        bernsteinSq P (g j k) ≤ ENNReal.ofReal ((c*d)^2))
    (hent : ∀ j, entropyMajorant P (g j) H)
    (bad : Set Ω)
    (hcover : bad ⊆ ⋃ j : ℕ, let d := (2:ℝ)^j*b; if d ≤ 2 then
      {ω | ∃ k, n*d^2/4 < centeredCount P (fun i => sample i ω) (g j k)} else ∅) :
    Q bad ≤ ENNReal.ofReal (6*Real.exp (-(ε*(n*b^2)))) := by
  classical
  have hlog : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [show (6:ℝ) = 2*3 by norm_num]
  apply GW.LEANPRE.geometric_shell_sum Q bad _ (by norm_num : (0:ℝ) ≤ 3)
    (hlog.trans hlarge) hcover
  intro j
  let d := (2:ℝ)^j*b
  let N := n*d^2
  let z := ε*N
  let E := C/(c*d)*Real.sqrt (Real.log (A/(c*d)))
  change Q (if d ≤ 2 then
      {ω | ∃ k, n*d^2/4 < centeredCount P (fun i => sample i ω) (g j k)} else ∅) ≤ _
  by_cases hj : d ≤ 2
  · rw [if_pos hj]
    have hd : 0 < d := by dsimp [d]; positivity
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hN : 0 < N := by dsimp [N]; positivity
    have hcd : 0 < c*d := mul_pos hc hd
    have hcb : 0 < c*b := mul_pos hc hb
    have hbd : b ≤ d := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
    have hNd : (n:ℝ)*b^2 ≤ N := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbd 2) hn'.le
    have hzlarge : 1 ≤ z := hlarge.trans (mul_le_mul_of_nonneg_left hNd hε.le)
    have hcdb : c*b ≤ c*d := mul_le_mul_of_nonneg_left hbd hc.le
    have hcdmax : c*d ≤ 2*c := by nlinarith [mul_le_mul_of_nonneg_left hj hc.le]
    have hA' : 2*(c*d) ≤ A := by linarith
    have hratio : 2 ≤ A/(c*d) := (le_div_iff₀ hcd).2 hA'
    have hratios : A/(c*d) ≤ A/(c*b) :=
      div_le_div_of_nonneg_left (by linarith : 0 ≤ A) hcb hcdb
    have hlogs : Real.log (A/(c*d)) ≤ Real.log (A/(c*b)) :=
      Real.log_le_log (by linarith) hratios
    have hE : E ≤ z := by
      calc
        _ ≤ C/(c*b)*Real.sqrt (Real.log (A/(c*b))) := mul_le_mul
          (div_le_div_of_nonneg_left hC hcb hcdb) (Real.sqrt_le_sqrt hlogs)
          (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := hbase.trans (mul_le_mul_of_nonneg_left hNd hε.le)
    have hbudget := midpoint_budget hN hc hε hzlarge hE hsmall
    have hscale : (n:ℝ)*(c*d)^2 = c^2*N := by dsimp [N]; ring
    have htail := log_entropy_shell hs hind hlaw hn (g j) H (c*d) C A z hcd hC hA'
      (mul_pos hε hN) (fun u hu hur => hH u hu (hur.trans hcdmax)) (hball j hj) (hent j)
    have hcover' :
        {ω | ∃ k, n*d^2/4 < centeredCount P (fun i => sample i ω) (g j k)} ⊆
        {ω | ∃ k, 45*Real.sqrt (n*(c*d)^2*(z+9*E+1)) + 4*(z+E) <
          centeredCount P (fun i => sample i ω) (g j k)} := by
      rintro ω ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hscale]
      exact lt_of_le_of_lt hbudget hk
    have hz_eq : z = (4:ℝ)^j*(ε*(n*b^2)) := by
      dsimp [z, N, d]
      rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
      norm_num
      ring
    exact ((measure_mono hcover').trans htail).trans_eq (by rw [hz_eq, neg_mul])
  · rw [if_neg hj, measure_empty]
    exact zero_le _

/-- Outer-probability version of the midpoint superlevel step. Pointwise
bracket covers and a finite exceptional event at each shell allow the original
fit class itself to index the deviation. -/
theorem midpoint_superlevel_outer
    (hs : ∀ i, Measurable (sample i)) (hind : iIndepFun sample Q)
    (hlaw : ∀ i, Measure.map (sample i) Q = P) (hn : 0 < n)
    (g : ι → X → ℝ) (distance : ι → ℝ) (H : ℝ → ℝ) (c b C A ε : ℝ)
    (hc : 3 ≤ c) (hb : 0 < b) (hC : 0 ≤ C) (hA : 4*c ≤ A) (hε : 0 < ε)
    (hsmall : 45*c*Real.sqrt (11*ε) + 8*ε ≤ 1/4)
    (hlarge : 1 ≤ ε * ((n : ℝ)*b^2))
    (hbase : C/(c*b)*Real.sqrt (Real.log (A/(c*b))) ≤ ε * (n*b^2))
    (hH : ∀ u, 0 < u → u ≤ 2*c → 0 ≤ H u ∧ H u ≤ C/u * Real.sqrt (Real.log (A/u)))
    (hdist : ∀ f, 0 ≤ distance f ∧ distance f ≤ 2)
    (hmean : ∀ f, (∫ x, g f x ∂P) ≤ -(distance f)^2/2)
    (hball : ∀ f, Measurable (g f) ∧ Integrable (g f) P ∧
      bernsteinSq P (g f) ≤ ENNReal.ofReal (2*(distance f)^2))
    (hent : entropyMajorant P g H) :
    Q {ω | ∃ f, b < distance f ∧ 0 ≤ ∑ i, g f (sample i ω)} ≤
      ENNReal.ofReal (6*Real.exp (-(ε*(n*b^2)))) := by
  let d (j : ℕ) := (2:ℝ)^j*b
  let α (j : ℕ) := {f : ι // distance f ≤ 2*d j}
  let shell (j : ℕ) (k : α j) := g k.val
  have hc' : 0 < c := by linarith
  have hsubBall (j : ℕ) (k : α j) :
      Measurable (shell j k) ∧ Integrable (shell j k) P ∧
      bernsteinSq P (shell j k) ≤ ENNReal.ofReal ((c*d j)^2) := by
    have hd : 0 < d j := by dsimp [d]; positivity
    have hsq := pow_le_pow_left₀ (hdist k.val).1 k.property 2
    have hcsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hc 2
    have hh := mul_le_mul_of_nonneg_right hcsq (sq_nonneg (d j))
    refine ⟨(hball k.val).1, (hball k.val).2.1,
      (hball k.val).2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    nlinarith only [hsq, hh, sq_nonneg (d j)]
  have hsubEnt (j : ℕ) : entropyMajorant P (shell j) H := by
    intro u hu
    obtain ⟨m, hm, lo, hi, hwidth, hcover⟩ := hent u hu
    exact ⟨m, hm, lo, hi, hwidth, fun k => hcover k.val⟩
  refine midpoint_likelihood_peeling hs hind hlaw hn shell H c b C A ε hc' hb hC hA hε
    hsmall hlarge hbase hH (fun j _ k => hsubBall j k) hsubEnt _ ?_
  rintro ω ⟨f, hf, hsample⟩
  obtain ⟨j, hj, hj'⟩ := exists_dyadic_shell hb hf
  have hj₁ : d j < distance f := by simpa [d, mul_comm] using hj
  have hj₂ : distance f ≤ 2*d j := by simpa [d, mul_comm b] using hj'
  have hvalid : d j ≤ 2 := hj₁.le.trans (hdist f).2
  apply Set.mem_iUnion.2
  refine ⟨j, ?_⟩
  change ω ∈ (if d j ≤ 2 then
    {ω | ∃ k : α j, n*(d j)^2/4 < centeredCount P (fun i => sample i ω) (shell j k)}
      else ∅)
  rw [if_pos hvalid]
  refine ⟨⟨f, hj₂⟩, ?_⟩
  change n*(d j)^2/4 < centeredCount P (fun i => sample i ω) (g f)
  have hd : 0 < d j := by dsimp [d]; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hsq := pow_le_pow_left₀ hd.le hj₁.le 2
  unfold centeredCount
  linarith only [hsample, mul_le_mul_of_nonneg_left (hmean f) hn'.le,
    mul_le_mul_of_nonneg_left hsq hn'.le,
    mul_pos hn' (sq_pos_of_pos hd)]

/-- The deterministic shell requirements hold at the manuscript's initial
radius once the multiplier is large and the sample size passes the displayed
lower bound. The last conjunct also controls the exponential decay. -/
theorem midpoint_scale_conditions {n B c C A ε : ℝ}
    (hn : Real.exp 1 ≤ n) (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C)
    (hA : 0 < A) (hε : 0 < ε) (hAB : A ≤ c*B) (hCB : C ≤ ε*c*B^3)
    (hsize : 1 ≤ ε*B^2*n^(1/3:ℝ)) :
    let b := B*n^(-(1/3):ℝ)*(Real.log n)^(1/6:ℝ)
    0 < b ∧ 1 ≤ ε*(n*b^2) ∧
      C/(c*b) * Real.sqrt (Real.log (A/(c*b))) ≤ ε*(n*b^2) ∧
      B^2*n^(1/3:ℝ) ≤ n*b^2 := by
  let L := Real.log n
  let b := B*n^(-(1/3):ℝ)*L^(1/6:ℝ)
  have hn₀ : 0 < n := (Real.exp_pos _).trans_le hn
  have hn₁ : 1 ≤ n := by simpa using (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 1)).trans hn
  have hL : 1 ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb : 0 < b := by dsimp [b]; positivity
  have hpower (k : ℕ) :
      n*b^k = B^k*n^(1-(k:ℝ)/3)*L^((k:ℝ)/6) := by
    calc
      _ = B^k * ((n^(-(1/3):ℝ))^k*n) * (L^(1/6:ℝ))^k := by
        dsimp [b]
        simp only [mul_pow]
        ring
      _ = _ := by
        rw [← Real.rpow_natCast (n^(-(1/3):ℝ)) k, ← Real.rpow_natCast (L^(1/6:ℝ)) k,
          ← Real.rpow_mul hn₀.le, ← Real.rpow_mul hL₀.le, ← Real.rpow_add_one hn₀.ne',
          show -(1/3:ℝ)*k + 1 = 1-(k:ℝ)/3 by ring,
          show (1/6:ℝ)*k = (k:ℝ)/6 by ring]
  have hnb : B ≤ n*b := by
    have h := hpower 1
    norm_num at h
    rw [h]
    exact (le_mul_of_one_le_right hB.le (Real.one_le_rpow hn₁ (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by norm_num)))
  have hnb₂ : B^2*n^(1/3:ℝ) ≤ n*b^2 := by
    have h := hpower 2
    norm_num at h
    rw [h]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL (by norm_num))
  have hnb₃ : n*b^3 = B^3*Real.sqrt L := by
    have h := hpower 3
    norm_num at h
    rw [h, Real.sqrt_eq_rpow]
  change 0 < b ∧ 1 ≤ ε*(n*b^2) ∧
    C/(c*b) * Real.sqrt (Real.log (A/(c*b))) ≤ ε*(n*b^2) ∧
    B^2*n^(1/3:ℝ) ≤ n*b^2
  refine ⟨hb, hsize.trans ?_, ?_, hnb₂⟩
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnb₂ hε.le
  have hratio : A/(c*b) ≤ n := by
    apply (div_le_iff₀ (mul_pos hc hb)).2
    have h := hAB.trans (mul_le_mul_of_nonneg_left hnb hc.le)
    linarith only [h]
  have hsqrt : Real.sqrt (Real.log (A/(c*b))) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) hratio)
  apply (mul_le_mul_right (mul_pos hc hb)).mp
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (mul_pos hc hb).ne']
  calc
    _ ≤ C*Real.sqrt L := mul_le_mul_of_nonneg_left hsqrt hC
    _ ≤ (ε*c*B^3)*Real.sqrt L := mul_le_mul_of_nonneg_right hCB (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc (ε*c), ← hnb₃]; ring

end GW.LEANEMP2
