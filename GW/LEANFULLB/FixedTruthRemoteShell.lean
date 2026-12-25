import GW.LEANFULLB.FixedTruthShellMass

/-! Uniform discrepancy on the remote shells used in ESM S15.3. -/

open MeasureTheory Set

namespace GW.LEANFULLB

open LEANMIX
open LEANG1 (orderedTriangle)
open LEANFULLA (RectangleCounts taggedCell cellLaw)
open LEANEMP2 (TaggedRectangle)

/-- Every middle-mark subrectangle of a remote shell has the parent
shell's discrepancy bound. In particular, a prefix can have either
endpoint convention and need not use the full width of the parent. -/
theorem fixed_truth_remote_shell_prefix_discrepancy {μ : Design}
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : MixedSmooth μ s₀ s₁ J)
    {n : ℕ} {row : Rows Cell n} (hrect : RectangleCounts μ row)
    {y K ρ ℓ D : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hD : 0 ≤ D)
    (hremote : ρ ≤ 5*D)
    (hdensity : ∀ p ∈ closedTriangle 0 1,
      J p ≤ K*(|p.1-y|+(p.2-p.1)) ∧ J p ≤ K*(|p.2-y|+(p.2-p.1)))
    (P R : TaggedRectangle 3) (hsub : R.region ⊆ P.region) (htag : R.tag = 1)
    (upper : Bool)
    (hsizes : if upper then P.b-P.a ≤ D ∧ P.d-P.c ≤ ℓ else P.b-P.a ≤ ℓ ∧ P.d-P.c ≤ D)
    (hanchor : ∀ p ∈ P.region ∩ orderedTriangle 0 1,
      |(if upper then p.2 else p.1)-y| ≤ ρ)
    (hgap : ∀ p ∈ P.region ∩ orderedTriangle 0 1, p.2-p.1 ≤ 3*D) :
    let u := 20*Real.log ((n : ℝ)+1)
    let mass := ((cellLaw μ).map taggedCell).real R.event
    mass ≤ 24*K*ℓ*D^3 ∧
      |(∑ i, R.event.indicator (fun _ => (1 : ℝ)) (taggedCell (row i))) - n*mass| ≤
        2*Real.sqrt (n*(24*K*ℓ*D^3)*u)+5*u := by
  dsimp only
  have hmass : ((cellLaw μ).map taggedCell).real R.event ≤ 24*K*ℓ*D^3 := by
    change ((cellLaw μ).map taggedCell).real ({R.tag} ×ˢ R.region) ≤ _
    rw [htag]
    have h := fixed_truth_shell_mass hμ hK hρ hℓ hD hdensity R.measurable_region
      (hsub.trans P.outer) upper hsizes
      (fun p hp => hanchor p ⟨hsub hp.1,hp.2⟩)
      (fun p hp => hgap p ⟨hsub hp.1,hp.2⟩)
    calc
      _ ≤ 3*K*ℓ*D^2*(ρ+3*D) := h
      _ ≤ 3*K*ℓ*D^2*(8*D) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨hmass,(hrect R).trans ?_⟩
  have hu : 0 ≤ 20*Real.log ((n : ℝ)+1) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg n)) hu)) (by norm_num)) _

#print axioms fixed_truth_remote_shell_prefix_discrepancy

end GW.LEANFULLB
