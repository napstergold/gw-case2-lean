import GW.LEANANN3.Variation

open Set

namespace GW.LEANANN3

/-- The unused coordinate can have the entire unit fitted range. Its edge
and mixed derivative vanish, so the constant is independent of that width. -/
noncomputable def unaryFittedParent {P : LEANEMP2.TaggedRectangle 3}
    {F u du : ℝ → ℝ} {a b c e s A K : ℝ} (first : Bool)
    (hs : 0 < s) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hab : a ≤ b) (hce : c ≤ e)
    (hx : b-a ≤ (if first then A*s else 1)) (hy : e-c ≤ (if first then 1 else A*s))
    (hr : ∀ p ∈ P.event, F p.2.1 ∈ Icc a b ∧ F p.2.2 ∈ Icc c e)
    (hc : ContinuousOn du (if first then Icc a b else Icc c e)) (hm : Measurable du)
    (hderiv : ∀ t ∈ (if first then Icc a b else Icc c e), HasDerivAt u (du t) t)
    (hval : ∀ t ∈ (if first then Icc a b else Icc c e), |u t| ≤ K)
    (hbound : ∀ t ∈ (if first then Icc a b else Icc c e), |du t| ≤ K/s) :
    LEANANN.FittedParent P F F ((1+A+1+A*1)*K) := by
  cases first with
  | true =>
    have hcont : ContinuousOn (fun p : ℝ × ℝ => du p.1) (Icc a b ×ˢ Icc c e) :=
      (by simpa using hc : ContinuousOn du (Icc a b)).comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have h := LEANANN.fittedParentOfPartials hs (by norm_num : 0 < (1 : ℝ)) hA hK
      hab hce (by simpa using hx) (by simpa using hy : e-c ≤ (1 : ℝ)*1) hr
      (w := fun x _ => u x) (wx := fun x _ => du x) (wy := fun _ _ => 0) (wxy := fun _ => 0)
      hcont continuousOn_const continuousOn_const hm measurable_const measurable_const
      (fun x hx' _ _ => hderiv x (by simpa using hx')) (fun _ _ y _ => hasDerivAt_const y _)
      (fun _ _ y _ => hasDerivAt_const y _)
      (by simpa using hval a (by simpa using (show a ∈ Icc a b from ⟨le_rfl,hab⟩)))
      (fun x hx' => by simpa using hbound x (by simpa using hx'))
      (fun _ _ => by simpa using hK) (fun _ _ _ _ => by simpa using div_nonneg hK hs.le)
    exact increaseBudget h (by rw [div_one])
  | false =>
    have hcont : ContinuousOn (fun p : ℝ × ℝ => du p.2) (Icc a b ×ˢ Icc c e) :=
      (by simpa using hc : ContinuousOn du (Icc c e)).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    let B := K*s
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hB₀ : B/s = K := by dsimp [B]; field_simp
    have hB₁ : B/s^2 = K/s := by dsimp [B]; field_simp; ring
    let T := LEANANN.fittedParentOfPartials (by norm_num : 0 < (1 : ℝ)) hs zero_le_one hB
      hab hce (by simpa using hx) (by simpa using hy) hr
      (w := fun _ y => u y) (wx := fun _ _ => 0) (wy := fun _ y => du y) (wxy := fun _ => 0)
      continuousOn_const hcont continuousOn_const measurable_const hm measurable_const
      (fun x _ _ _ => hasDerivAt_const x _) (fun _ _ y hy' => hderiv y (by simpa using hy'))
      (fun _ _ y _ => hasDerivAt_const y _)
      (by rw [hB₀]; exact hval c (by simpa using (show c ∈ Icc c e from ⟨le_rfl,hce⟩)))
      (fun _ _ => by rw [one_mul,hB₀]; simpa using hK)
      (fun y hy' => by rw [hB₁]; exact hbound y (by simpa using hy'))
      (fun _ _ _ _ => by rw [one_mul,hB₁]; simpa using div_nonneg hK hs.le)
    have heq : (1+1+A+1*A)*B/s = (1+A+1+A*1)*K := by
      rw [mul_div_assoc,hB₀]
      ring
    exact increaseBudget T heq.le

#print axioms unaryFittedParent

end GW.LEANANN3
