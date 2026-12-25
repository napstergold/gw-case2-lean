import GW.LEANFULLA.ExteriorTerminalCounts
import GW.LEANFULLA.ExteriorDiscarded
import GW.LEANTERM.PreliminaryScale

/-! The terminal likelihood budget on the mixed rectangle event. -/

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

noncomputable section

namespace GW.LEANFULLA

open LEANG1 LEANMIX LEANJ4C LEANFBALL LEANFBALL2 LEANPEEL2 LEANJ6 LEANTERM
open private boundaryMark_mem from GW.LEANPEEL2.Buckets
open private preliminary_gap_le_envelope from GW.LEANTERM.Preliminary

/-- The unweighted inverse-square gap sum actually occurring in the
preliminary penalty, for every maximizing fit on the prescribed ball. -/
theorem mixed_preliminary_gap_sum
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} (K : ℕ) {cells : CellSample n} {s : LEANG1.Sample n} (hs : reduce ∘ s = cells) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d)
    (hK : 1 < b*(2:ℝ)^K)
    (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Set.Ioo 0 1, s₀ x ≤ M) (hs₁ : ∀ x ∈ Set.Ioo 0 1, s₁ x ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hrect : RectangleCounts μ cells) :
    let U := 20 * Real.log ((n:ℝ)+1)
    (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
        (reduce (s i))).map fun (t,_) => (comparisonGap s F y Δ b i t ^ 2)⁻¹).getD 0) ≤
      Real.exp (25*Δ/16) * ((q^2)⁻¹*(39*n*M*Δ+12*U) +
        ((D/2)^2)⁻¹*(78*K*n*M*Δ+48*U/b^2)) := by
  intro U
  have hU : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n]))
  let l := y-Δ/8
  let a := y-Δ/4
  let u := y+3*Δ
  let W := comparisonWindow y Δ
  let B := comparisonBand y b
  let H := rowEnvelope y b D q
  have hb₀ : 0 < b := by linarith
  have hD₀ := hb₀.trans_le (hbd.trans hdD)
  have hlu : a ≤ u := by dsimp [a,u]; linarith
  have hW : W ⊆ Set.Ioo (y-b) (y+b) := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hA : Set.Icc a u ⊆ Set.Icc (y-b) (y+b) := by
    intro t ht
    change y-Δ/4 ≤ t ∧ t ≤ y+3*Δ at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcover (t : ℝ) (ht : t ∈ W) :
      ∃ j ∈ range 1, t ∈ Set.Ioo a u ∧ l+j*(1:ℝ) ≤ t := by
    have htl : l ≤ t := ht.1
    have hta : a < t := by dsimp [a,l] at *; linarith
    exact ⟨0,mem_range.mpr (by decide),⟨hta,ht.2⟩,by simpa only [Nat.cast_zero,zero_mul,add_zero] using htl⟩
  have hrow := row_damping_le (m := 1) (K := K) (W := W) (l := l) (x := u) (r := 1)
    (q := q) s (fun _ => a) (fun _ => u) zero_lt_one hb₀ hD₀ hy hW hK hcover
  have htail := mixed_terminal_tail_energy hbase hM hs₀ hs₁ hJM hs hlu hrect
  have hpartner := mixed_terminal_partner_energy hJ hbase K hs hM hJM hlu hb₀ hA hrect
  have hlin : (∑ i, ENNReal.ofReal (retainedPayoff W B H (s i))) ≤
      ENNReal.ofReal (Real.exp (25*Δ/16) * ((q^2)⁻¹*(39*n*M*Δ+12*U) +
        ((D/2)^2)⁻¹*(78*K*n*M*Δ+48*U/b^2))) := by
    refine (sum_le_sum ?_).trans (hrow.trans ?_)
    · intro i _
      apply ENNReal.ofReal_le_ofReal
      change retainedPayoff W B H (s i) ≤ retainedPayoff W B _ (s i)
      unfold retainedPayoff
      cases he : boundaryMark id W B (reduce (s i)) with
      | none => exact le_rfl
      | some tm =>
        obtain ⟨t,mark⟩ := tm
        have ht := boundaryMark_mem he
        have hx : 1 ≤ Real.exp (-(t-u)/(2*1)) :=
          Real.one_le_exp_iff.mpr (by dsimp [u]; linarith [ht.2])
        change H (s i) t ≤ (1:ℝ)^2 * H (s i) t * Real.exp (-(t-u)/(2*1))
        simpa only [one_pow, one_mul] using
          le_mul_of_one_le_right (show 0 ≤ H (s i) t by unfold H rowEnvelope; positivity) hx
    · simp only [dampedEnergy, sum_range_one, pow_zero, one_pow, one_mul, mul_one]
      refine (mul_le_mul_left' (add_le_add (mul_le_mul_left' htail _)
        (mul_le_mul_left' hpartner _)) _).trans_eq ?_
      have hwidth : u - a = 13*Δ/4 := by dsimp [a,u]; ring
      have hexp : -(l-u)/2 = 25*Δ/16 := by dsimp [l,u]; ring
      have hw := sub_nonneg.mpr hlu
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
        hexp, hwidth]
      congr 1
      ring
  have hnonneg (i : Fin n) : 0 ≤ retainedPayoff W B H (s i) := by
    unfold retainedPayoff
    cases boundaryMark id W B (reduce (s i)) with
    | none => exact le_rfl
    | some tm =>
      obtain ⟨t,mark⟩ := tm
      change 0 ≤ (rowGap y b D q (s i)^2)⁻¹
      positivity
  have hresult := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i),
    ENNReal.toReal_ofReal (sum_nonneg (fun i _ => hnonneg i)), ENNReal.toReal_ofReal (by positivity)] at hresult
  exact (preliminary_gap_le_envelope s hF hΔ hb hbd hdD hD hq hy hqy hqy' hball hcoarse hbuf).trans hresult

/-- At the preliminary cubic floor, the dyadic gap energy is
(O(n\Delta L)) with a uniform constant for the entire lattice. -/
theorem mixed_preliminary_gap_lattice
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n} (hs : reduce ∘ s = cells) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M Λ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d)
    (hL : 1 ≤ Real.log ((n:ℝ)+1)) (hlog : Real.log (1/b) ≤ Λ*Real.log ((n:ℝ)+1))
    (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Set.Ioo 0 1, s₀ x ≤ M) (hs₁ : ∀ x ∈ Set.Ioo 0 1, s₁ x ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hrect : RectangleCounts μ cells) :
    let L := Real.log ((n:ℝ)+1)
    (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
        (reduce (s i))).map fun (t,_) => (comparisonGap s F y Δ b i t ^ 2)⁻¹).getD 0) ≤
      Real.exp (25/16) * ((q^2)⁻¹*(39*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960)) * ((n:ℝ)*Δ*L) := by
  intro L
  let K := bandCount b
  let Q := Λ/Real.log 2+2
  let N := (n:ℝ)*Δ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hb₀ : 0 < b := by linarith
  have hb₁ := hbd.trans (hdD.trans hD)
  have hΔ₁ : Δ ≤ 1 := by linarith
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hK : (K:ℝ) ≤ Q*L := bandCount_le_log hb₀ hb₁ hL hlog
  have hΔb : Δ ≤ b := by linarith
  have hp (c : ℝ) (hc : Δ ≤ c) : 1 ≤ N*c^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ.le hc 2) hN
    have he : (n:ℝ)*Δ^3 = N*Δ^2 := by dsimp [N]; ring
    rw [he] at hcubic
    exact hcubic.trans h
  have hN₁ : 1 ≤ N := by simpa using hp 1 hΔ₁
  have hshort : 20*L/b^2 ≤ 20*(N*L) := by
    apply (div_le_iff₀ (sq_pos_of_pos hb₀)).2
    nlinarith only [mul_le_mul_of_nonneg_left (hp b hΔb) (show 0 ≤ 20*L by positivity)]
  have hT : 39*n*M*Δ+12*(20*L) ≤ (39*M+240)*(N*L) := by
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 39*M*N by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hN₁ (show 0 ≤ 240*L by positivity)
    dsimp [N] at *
    nlinarith only [h₁,h₂]
  have hP : 78*(K:ℝ)*n*M*Δ+48*(20*L)/b^2 ≤ (78*Q*M+960)*(N*L) := by
    have h₁ := mul_le_mul_of_nonneg_right hK (show 0 ≤ 78*M*N by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hshort (show 0 ≤ (48:ℝ) by norm_num)
    calc
      _ = (K:ℝ)*(78*M*N)+48*(20*L/b^2) := by dsimp [N]; ring
      _ ≤ Q*L*(78*M*N)+48*(20*(N*L)) := add_le_add h₁ h₂
      _ = _ := by ring
  have hG := mixed_preliminary_gap_sum hJ hbase K hs hF hΔ hb hbd hdD hD hq hy hqy hqy' hball hcoarse hbuf
    (bandCount_covers hb₀) hM hs₀ hs₁ hJM hrect
  refine hG.trans ?_
  have hcore := add_le_add (mul_le_mul_of_nonneg_left hT (show 0 ≤ (q^2)⁻¹ by positivity))
    (mul_le_mul_of_nonneg_left hP (show 0 ≤ ((D/2)^2)⁻¹ by positivity))
  refine (mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le).trans ?_
  have he : Real.exp (25*Δ/16) ≤ Real.exp (25/16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbase : 0 ≤ (q^2)⁻¹*((39*M+240)*(N*L)) +
      ((D/2)^2)⁻¹*((78*Q*M+960)*(N*L)) := by
    apply le_trans _ hcore
    positivity
  refine (mul_le_mul_of_nonneg_right he hbase).trans_eq ?_
  dsimp [N]
  ring

/-- The retained part of the exact penalty has the required small
prefactor at `ρ = ε*Δ`. The common rectangle bound for discarded rows
is shown separately in the same inequality. -/
theorem mixed_preliminary_terminal_lattice
    {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    {n : ℕ} {cells : CellSample n} {s : LEANG1.Sample n} (hs : reduce ∘ s = cells) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M Λ ε η : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d) (hε : 0 < ε) (hη : 0 ≤ η)
    (hL : 1 ≤ Real.log ((n:ℝ)+1)) (hlog : Real.log (1/b) ≤ Λ*Real.log ((n:ℝ)+1))
    (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hs₀ : ∀ x ∈ Set.Ioo 0 1, s₀ x ≤ M) (hs₁ : ∀ x ∈ Set.Ioo 0 1, s₁ x ≤ M)
    (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M) (hrect : RectangleCounts μ cells) :
    let L := Real.log ((n:ℝ)+1)
    let C := Real.exp (25/16) * ((q^2)⁻¹*(39*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960))
    let S := 13*n*M*Δ*b^2 + 2*Real.sqrt (13*n*M*Δ*b^2*(20*L)) + 5*(20*L)
    boundaryPenalty s F (comparisonLevel y Δ) (comparisonWindow y Δ)
      (comparisonBand y b) (fun i t => (comparisonGap s F y Δ b i t ^ 2)⁻¹)
        (y-Δ/4) (ε*Δ) η ≤
      C * (ε*Real.exp (-1/(16*ε))) * ((n:ℝ)*Δ^2*L) + (η/(ε*Δ))*S := by
  intro L C S
  have hρ := mul_pos hε hΔ
  have hg := mixed_preliminary_gap_lattice hJ hbase hs hF hΔ hb hbd hdD hD hq hy hqy hqy'
    hball hcoarse hbuf hL hlog hcubic hM hs₀ hs₁ hJM hrect
  have he : -(Δ/16)/(ε*Δ) = -1/(16*ε) := by field_simp [hΔ.ne',hε.ne']; ring
  have hs' := mixed_shortCount_le_on_rectangles hJ hbase hM hJM hs (y := y) hrect hΔ hb
  refine (preliminary_penalty_le s F (y := y) (b := b) (Δ := Δ) (η := η) hρ).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left hs' (by positivity))).trans_eq ?_)
  rw [he]
  dsimp [C,S]
  ring

#print axioms mixed_preliminary_gap_sum
#print axioms mixed_preliminary_gap_lattice
#print axioms mixed_preliminary_terminal_lattice

end GW.LEANFULLA
