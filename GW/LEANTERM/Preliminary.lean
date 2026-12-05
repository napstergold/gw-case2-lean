import GW.LEANTERM.Counts
import GW.LEANTERM.Lattice
import GW.LEANFBALL2.Exterior

/-! The actual preliminary comparison gap and penalty on the common
two-orientation rectangle event. -/

open Set MeasureTheory Finset
open scoped ENNReal BigOperators

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANJ4A LEANJ4C LEANFBALL LEANFBALL2 LEANPEEL2 LEANJ6 FG_GWC4 LEANH4
open private boundaryMark_mem from GW.LEANPEEL2.Buckets

noncomputable section

private theorem preliminary_gap_le_envelope {n : ℕ} (s : Sample n) {F : ℝ → ℝ}
    (hF : Monotone F) {y Δ b d D m q : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q) (hy : y ∈ Icc (0:ℝ) 1)
    (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d) :
    (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
      (reduce (s i))).map fun (t,_) => (comparisonGap s F y Δ b i t ^ 2)⁻¹).getD 0) ≤
      ∑ i, retainedPayoff (comparisonWindow y Δ) (comparisonBand y b)
        (rowEnvelope y b D q) (s i) := by
  have hb₀ : 0 < b := by linarith
  have hW : comparisonWindow y Δ ⊆ Ioo (y-b) (y+b) := fun _ h =>
    ⟨by linarith [h.1],by linarith [h.2]⟩
  apply sum_le_sum
  intro i _
  let o := s i
  let W := comparisonWindow y Δ
  let B := comparisonBand y b
  change ((boundaryMark F W B (reduce o)).map _).getD 0 ≤
    retainedPayoff W B (rowEnvelope y b D q) o
  have heq : (boundaryMark F W B (reduce o)).map Prod.fst =
      (boundaryMark id W B (reduce o)).map Prod.fst := by
    classical
    generalize reduce o = cell
    rcases cell with t | (⟨t,v⟩ | t)
    · by_cases ht : t ∈ W <;> simp [boundaryMark, ht]
    · by_cases ht : t ∈ W ∧ v ∉ B <;> by_cases hv : v ∈ W ∧ t ∉ B <;>
        simp [boundaryMark, ht, hv]
    · by_cases ht : t ∈ W <;> simp [boundaryMark, ht]
  cases h : boundaryMark F W B (reduce o) with
  | none =>
    rw [h] at heq
    unfold retainedPayoff
    cases h' : boundaryMark id W B (reduce o) <;> simp_all
  | some tm =>
    obtain ⟨t,mark⟩ := tm
    have ht := boundaryMark_mem h
    have ht' : t ∈ Icc (y-b) (y+b) := Ioo_subset_Icc_self (hW ht)
    have htD : |t-y| ≤ d :=
      (abs_le.mpr ⟨by linarith [ht'.1],by linarith [ht'.2]⟩).trans hbd
    have hf := abs_le.mp (hball t htD)
    have hzt (z : ℝ) (hz : z ∈ Icc (y-4*Δ) (y+4*Δ)) :
        |z-y| ≤ 4*Δ ∧ z ∈ Icc q (1-q) :=
      ⟨abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩,
        ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
    have hw : comparisonLevel y Δ t ∈ Icc (y-4*Δ) (y+4*Δ) := by
      unfold comparisonLevel
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hFt : F t ∈ Icc (y-4*Δ) (y+4*Δ) :=
      ⟨by linarith [ht.1,hf.1],by linarith [ht.2,hf.2]⟩
    have hcut (w e : ℝ) (he : e ∈ Icc b D) (hw : |w-y| = e) : 4*Δ+|F w-w| ≤ e/2 := by
      by_cases h : e ≤ d
      · have hf := hball w (by rwa [hw])
        linarith [he.1]
      · have hf := hcoarse w (by rw [hw]; exact he.2)
        linarith [le_of_not_ge h]
    have hup (e : ℝ) (he : e ∈ Icc b D) : 4*Δ+|F (y+e)-(y+e)| ≤ e/2 :=
      hcut (y+e) e he (by rw [add_sub_cancel_left,abs_of_nonneg (hb₀.le.trans he.1)])
    have hdown (e : ℝ) (he : e ∈ Icc b D) : 4*Δ+|F (y-e)-(y-e)| ≤ e/2 :=
      hcut (y-e) e he (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (hb₀.le.trans he.1)])
    have hg₁ := retained_row_gap_of_buffers hF hy hb₀ (hbd.trans hdD) hD hq hW hup hdown h
      (hzt _ hw).1 (hzt _ hw).2
    have hg₂ := retained_row_gap_of_buffers hF hy hb₀ (hbd.trans hdD) hD hq hW hup hdown h
      (hzt _ hFt).1 (hzt _ hFt).2
    have hmin := le_min hg₁.2 hg₂.2
    have hgap : comparisonGap s F y Δ b i t =
        min (mark.gap (comparisonLevel y Δ t)) (mark.gap (F t)) := by
      unfold comparisonGap
      change ((boundaryMark F W B (reduce o)).map _).getD _ = _
      rw [h]
      rfl
    simp only [Option.map_some, Option.getD_some, hgap]
    have hInv := inv_anti₀ (sq_pos_of_pos hg₁.1) (pow_le_pow_left₀ hg₁.1.le hmin 2)
    rw [h] at heq
    unfold retainedPayoff
    cases h' : boundaryMark id W B (reduce o) with
    | none => simp [h'] at heq
    | some tm =>
      obtain ⟨t',mark'⟩ := tm
      simp only [h', Option.map_some, Option.some.injEq] at heq
      simpa [rowEnvelope, hgap] using hInv

/-- The unweighted inverse-square gap sum actually occurring in the
preliminary penalty, for every maximizing fit on the prescribed ball. -/
theorem preliminary_gap_sum (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (K : ℕ) (s : Sample n) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M U : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d)
    (hK : 1 < b*(2:ℝ)^K)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hrect : RectangleCounts (observationLaw μ id) s U) :
    (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
        (reduce (s i))).map fun (t,_) => (comparisonGap s F y Δ b i t ^ 2)⁻¹).getD 0) ≤
      Real.exp (25*Δ/16) * ((q^2)⁻¹*(13*n*M*Δ+12*U) +
        ((D/2)^2)⁻¹*(78*K*n*M*Δ+48*U/b^2)) := by
  let l := y-Δ/8
  let a := y-Δ/4
  let u := y+3*Δ
  let W := comparisonWindow y Δ
  let B := comparisonBand y b
  let H := rowEnvelope y b D q
  have hb₀ : 0 < b := by linarith
  have hD₀ := hb₀.trans_le (hbd.trans hdD)
  have hlu : a ≤ u := by dsimp [a,u]; linarith
  have hW : W ⊆ Ioo (y-b) (y+b) := fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hA : Icc a u ⊆ Icc (y-b) (y+b) := by
    intro t ht
    change y-Δ/4 ≤ t ∧ t ≤ y+3*Δ at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hcover (t : ℝ) (ht : t ∈ W) :
      ∃ j ∈ range 1, t ∈ Ioo a u ∧ l+j*(1:ℝ) ≤ t := by
    have htl : l ≤ t := ht.1
    have hta : a < t := by dsimp [a,l] at *; linarith
    exact ⟨0,mem_range.mpr (by decide),⟨hta,ht.2⟩,by simpa only [Nat.cast_zero,zero_mul,add_zero] using htl⟩
  have hrow := row_damping_le (m := 1) (K := K) (W := W) (l := l) (x := u) (r := 1)
    (q := q) s (fun _ => a) (fun _ => u) zero_lt_one hb₀ hD₀ hy hW hK hcover
  have htail := tail_count_of_rectangles μ hJ hμ hU hM hJM hlu hrect
  have hpartner := partner_energy_of_rectangles μ hJ hμ K hU hM hJM hlu hb₀ hA hrect
  have hlin : (∑ i, ENNReal.ofReal (retainedPayoff W B H (s i))) ≤
      ENNReal.ofReal (Real.exp (25*Δ/16) * ((q^2)⁻¹*(13*n*M*Δ+12*U) +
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
theorem preliminary_gap_lattice (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (s : Sample n) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M L Λ : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d)
    (hL : 1 ≤ L) (hlog : Real.log (1/b) ≤ Λ*L) (hcubic : 1 ≤ (n:ℝ)*Δ^3)
    (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hrect : RectangleCounts (observationLaw μ id) s (20*L)) :
    (∑ i, ((boundaryMark F (comparisonWindow y Δ) (comparisonBand y b)
        (reduce (s i))).map fun (t,_) => (comparisonGap s F y Δ b i t ^ 2)⁻¹).getD 0) ≤
      Real.exp (25/16) * ((q^2)⁻¹*(13*M+240) +
        ((D/2)^2)⁻¹*(78*(Λ/Real.log 2+2)*M+960)) * ((n:ℝ)*Δ*L) := by
  let K := bandCount b
  let Q := Λ/Real.log 2+2
  let N := (n:ℝ)*Δ
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hb₀ : 0 < b := by linarith
  have hb₁ := hbd.trans (hdD.trans hD)
  have hΔ₁ : Δ ≤ 1 := by linarith
  have hL₀ : 0 ≤ L := by linarith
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
  have hT : 13*n*M*Δ+12*(20*L) ≤ (13*M+240)*(N*L) := by
    have h₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 13*M*N by positivity)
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
  have hG := preliminary_gap_sum μ hJ hμ K s hF hΔ hb hbd hdD hD hq hy hqy hqy' hball hcoarse hbuf
    (bandCount_covers hb₀) (show 0 ≤ 20*L by positivity) hM hJM hrect
  refine hG.trans ?_
  have hcore := add_le_add (mul_le_mul_of_nonneg_left hT (show 0 ≤ (q^2)⁻¹ by positivity))
    (mul_le_mul_of_nonneg_left hP (show 0 ≤ ((D/2)^2)⁻¹ by positivity))
  refine (mul_le_mul_of_nonneg_left hcore (Real.exp_pos _).le).trans ?_
  have he : Real.exp (25*Δ/16) ≤ Real.exp (25/16) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbase : 0 ≤ (q^2)⁻¹*((13*M+240)*(N*L)) +
      ((D/2)^2)⁻¹*((78*Q*M+960)*(N*L)) := by
    apply le_trans _ hcore
    positivity
  refine (mul_le_mul_of_nonneg_right he hbase).trans_eq ?_
  dsimp [N]
  ring

/-- The actual preliminary terminal penalty, including the clipped
short count, on the same rectangle event as the signed prefix. -/
theorem preliminary_terminal_penalty (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {n : ℕ} (s : Sample n) {F : ℝ → ℝ} (hF : Monotone F)
    {y Δ b d D m q M U ρ η : ℝ} (hΔ : 0 < Δ) (hb : 10*Δ ≤ b)
    (hbd : b ≤ d) (hdD : d ≤ D) (hD : D ≤ 1) (hq : 0 < q)
    (hy : y ∈ Icc (0:ℝ) 1) (hqy : q+4*Δ ≤ y) (hqy' : q+4*Δ ≤ 1-y)
    (hball : ∀ z, |z-y| ≤ d → |F z-z| ≤ Δ)
    (hcoarse : ∀ z, |z-y| ≤ D → |F z-z| ≤ m)
    (hbuf : 2*(4*Δ+m) ≤ d) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    (hrect : RectangleCounts (observationLaw μ id) s U) :
    let K := bandCount b
    let G := Real.exp (25*Δ/16) * ((q^2)⁻¹*(13*n*M*Δ+12*U) +
      ((D/2)^2)⁻¹*(78*K*n*M*Δ+48*U/b^2))
    let S := 13*n*M*Δ*b^2 + 2*Real.sqrt (13*n*M*Δ*b^2*U) + 5*U
    boundaryPenalty s F (comparisonLevel y Δ) (comparisonWindow y Δ)
      (comparisonBand y b) (fun i t => (comparisonGap s F y Δ b i t ^ 2)⁻¹)
        (y-Δ/4) ρ η ≤ (ρ * Real.exp (-(Δ/16)/ρ))*G + (η/ρ)*S := by
  intro K G S
  have hb₀ : 0 < b := by linarith
  have hg := preliminary_gap_sum μ hJ hμ K s hF hΔ hb hbd hdD hD hq hy hqy hqy' hball hcoarse hbuf
    (bandCount_covers hb₀) hU hM hJM hrect
  have hrect' : EligibleCounts (observationLaw μ id) s U := fun upper X Y hX hY =>
    eligible_count_of_rectangles (observationLaw μ id) s hrect upper hX hY
  have hs := shortCount_le_on_rectangles μ hJ hμ (y := y) hM hJM hU hrect' hΔ hb
  exact (preliminary_penalty_le s F (y := y) (b := b) (Δ := Δ) (η := η) hρ).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity)))

/-- The two instances of the common rectangle event give simultaneous
certificates at all preliminary lattice centres and levels. -/
theorem terminal_rectangles_two_orientations (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    {M : ℝ} (hM : 0 ≤ M) (hJM : ∀ p ∈ orderedTriangle 0 1, J p ≤ M)
    {n : ℕ} (hn : 0 < n) (hlarge : 8*M ≤ (n:ℝ)^3) :
    let μ' := μ.map LEANJ5B.reverseVisits
    let U := 20*Real.log ((n:ℝ)+1)
    let β := ENNReal.ofReal (12/((n:ℝ)+1)^4)
    LEANG3.Except (sampleLaw μ id n) (β+β)
      (fun s => RectangleCounts (observationLaw μ id) s U ∧
        RectangleCounts (observationLaw μ' id) (reflectSample s) U) := by
  intro μ' U β
  letI : IsProbabilityMeasure μ' :=
    isProbabilityMeasure_map LEANJ5B.measurable_reverseVisits.aemeasurable
  have hJ' : Measurable (fun p : ℝ × ℝ => J (1-p.2,1-p.1)) :=
    hJ.comp ((measurable_const.sub measurable_snd).prodMk (measurable_const.sub measurable_fst))
  have hJM' (p : ℝ × ℝ) (hp : p ∈ orderedTriangle 0 1) : J (1-p.2,1-p.1) ≤ M := by
    apply hJM
    change (0 < 1-p.2 ∧ 1-p.2 < 1) ∧ (0 < 1-p.1 ∧ 1-p.1 < 1) ∧ 1-p.2 < 1-p.1
    exact ⟨⟨by linarith [hp.2.1.2],by linarith [hp.2.1.1]⟩,
      ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,by linarith [hp.2.2]⟩
  exact except_two_orientations μ (compact_rectangle_exception μ hJ hμ hM hJM hn hlarge)
    (compact_rectangle_exception μ' hJ' (LEANJ5B.reflect_compact_design μ hJ hμ)
      hM hJM' hn hlarge)

#print axioms preliminary_gap_sum
#print axioms preliminary_gap_lattice
#print axioms preliminary_terminal_penalty
#print axioms terminal_rectangles_two_orientations

end
end GW.LEANTERM
