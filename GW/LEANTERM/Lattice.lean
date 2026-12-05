import GW.LEANTERM.Growing

/-! Concrete terminal bands and the Chernoff-scale normalization. -/

open Set MeasureTheory
open scoped ENNReal

namespace GW.LEANTERM

open LEANG1 LEANMIX LEANJ4C LEANJ6

noncomputable section

/-- Include one extra dyadic band so that a distance equal to the unit
diameter is covered even when the cutoff is an exact power of two. -/
def bandCount (b : ℝ) : ℕ := ⌈Real.log (1/b) / Real.log 2⌉₊ + 1

theorem bandCount_covers {b : ℝ} (hb : 0 < b) : 1 < b*(2:ℝ)^bandCount b := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : Real.log (1/b) / Real.log 2 < (bandCount b : ℝ) :=
    (Nat.le_ceil _).trans_lt (by simp [bandCount])
  have h := (div_lt_iff₀ h₂).mp hK
  apply (Real.log_lt_log_iff zero_lt_one (by positivity)).mp
  rw [Real.log_one, Real.log_mul hb.ne' (by positivity), Real.log_pow]
  rw [Real.log_div one_ne_zero hb.ne', Real.log_one] at h
  linarith

theorem bandCount_le_log {b L Λ : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hL : 1 ≤ L) (hlog : Real.log (1/b) ≤ Λ*L) :
    (bandCount b : ℝ) ≤ (Λ/Real.log 2 + 2)*L := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ : 0 ≤ Real.log (1/b)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hb).mpr (by simpa using hb₁))) h₂.le
  have hK := Nat.ceil_lt_add_one h₀
  have hh : Real.log (1/b)/Real.log 2 ≤ (Λ/Real.log 2)*L :=
    (div_le_div_of_nonneg_right hlog h₂.le).trans_eq (by ring)
  unfold bandCount
  push_cast
  linarith

/-- Instantiate the terminal penalty on the unit-spaced lattice after
rescaling by the Chernoff radius. The discarded-count term stays explicit. -/
theorem growing_terminal_lattice (μ : Measure (Schedule 1)) [IsProbabilityMeasure μ]
    {J : ℝ × ℝ → ℝ} (hJ : Measurable J) (hμ : μ.map visitPair = originalDesign 0 1 J)
    (n : ℕ) {l u x r y b D q M η L Λ : ℝ}
    (hr : 0 < r) (hb : 0 < b) (hb₁ : b ≤ 1) (hD : 0 < D) (hq : 0 < q) (hη : 0 ≤ η)
    (hM : 0 ≤ M) (hJM : ∀ p, J p ≤ M) (hy : y ∈ Icc (0 : ℝ) 1)
    (hlu : l ≤ u) (hlo : y-b < l) (hhi : u ≤ y+b)
    (hL : 1 ≤ L) (hlog : Real.log (1/b) ≤ Λ*L) (hnorm : (n:ℝ)*r^3*L = 1) :
    let H := rowEnvelope y b D q
    let w (t : ℝ) := (x+t)/2
    (∫ s : Sample n, r * boundaryPenalty s id w (Ico l u) (Ioo (y-b) (y+b))
      (fun i => H (s i)) x r η ∂sampleLaw μ id n) ≤
      (4*(q^2)⁻¹ + 24*(Λ/Real.log 2+2)*((D/2)^2)⁻¹) * M *
        Real.exp (-(l-x)/(2*r)) / (1-Real.exp (-(1/2 : ℝ))) +
        η * (4*n*M*(u-l)*b^2) := by
  let m := ⌈(u-l)/r⌉₊
  have hm : u ≤ l+m*r := by
    have h := (div_le_iff₀ hr).mp (Nat.le_ceil ((u-l)/r))
    linarith
  exact (growing_terminal_mean μ hJ hμ n m (bandCount b) hr hb hD hq hη hM hJM hy hlu hlo hhi
    hm (bandCount_covers hb)).trans
    (add_le_add_right (normalized_damping_mean hL (by positivity) (by positivity) hM
      (bandCount_le_log hb hb₁ hL hlog) hnorm) _)

#print axioms bandCount_covers
#print axioms bandCount_le_log
#print axioms growing_terminal_lattice

end
end GW.LEANTERM
