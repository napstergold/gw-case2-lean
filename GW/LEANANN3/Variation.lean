import GW.LEANANN2.Parents

open Set MeasureTheory

namespace GW.LEANANN3

/-- Averages of bump derivatives give continuous functions of both fitted
levels, even on the diagonal. -/
theorem continuous_affine_average {q c : ℝ → ℝ} (hq : Continuous q)
    (hc : Continuous c) :
    Continuous (fun p : ℝ × ℝ => ∫ t in Icc (0 : ℝ) 1,
      c t * q ((1 - t) * p.1 + t * p.2)) :=
  continuous_parametric_integral_of_continuous (by
    fun_prop) isCompact_Icc

/-- Scaled derivative bounds give the concrete corner certificate on any
near rectangle whose two fitted intervals have width at most `A*s`. -/
noncomputable def nearFittedParent {P : LEANEMP2.TaggedRectangle 3}
    {F ψ ψ₁ ψ₂ : ℝ → ℝ} {a b c e s A K : ℝ}
    (hs : 0 < s) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hab : a ≤ b) (hce : c ≤ e) (hx : b-a ≤ A*s) (hy : e-c ≤ A*s)
    (hr : ∀ p ∈ P.event, F p.2.1 ∈ Icc a b ∧ F p.2.2 ∈ Icc c e)
    (hψ : ∀ u, HasDerivAt ψ (ψ₁ u) u) (hψ₁ : ∀ u, HasDerivAt ψ₁ (ψ₂ u) u)
    (hc₂ : Continuous ψ₂)
    (h₀ : ∀ u, |ψ u| ≤ K/s) (h₁ : ∀ u, |ψ₁ u| ≤ K/(s*s))
    (h₂ : ∀ u, |ψ₂ u| ≤ K/(s*s^2)) :
    LEANANN.FittedParent P F F ((1+A+A+A*A)*K/s) := by
  let wx (x y : ℝ) := ∫ t in Icc (0 : ℝ) 1, (1-t)*ψ₁ ((1-t)*x+t*y)
  let wy (x y : ℝ) := ∫ t in Icc (0 : ℝ) 1, t*ψ₁ ((1-t)*x+t*y)
  let wxy (p : ℝ × ℝ) := ∫ t in Icc (0 : ℝ) 1, ((1-t)*t)*ψ₂ ((1-t)*p.1+t*p.2)
  have hc₁ : Continuous ψ₁ := continuous_iff_continuousAt.mpr fun u => (hψ₁ u).continuousAt
  have hcx : Continuous (fun p : ℝ × ℝ => wx p.1 p.2) :=
    continuous_affine_average hc₁ (continuous_const.sub continuous_id)
  have hcy : Continuous (fun p : ℝ × ℝ => wy p.1 p.2) :=
    continuous_affine_average hc₁ continuous_id
  have hcxy : Continuous wxy :=
    continuous_affine_average hc₂ ((continuous_const.sub continuous_id).mul continuous_id)
  have hp (x y : ℝ) := LEANL6.near_weight_partials (x := x) (y := y) hψ hψ₁ hc₂ h₀ h₁ h₂
  have hb (x y : ℝ) := LEANL6.near_weight_envelopes (x := x) (y := y) h₀ h₁ h₂
  exact LEANANN.fittedParentOfPartials hs hs hA hK hab hce hx hy hr
    (w := LEANTILT2.score ψ) (wx := wx) (wy := wy) (wxy := wxy)
    hcx.continuousOn hcy.continuousOn hcxy.continuousOn
    (hcx.comp (continuous_id.prodMk continuous_const)).measurable
    (hcy.comp (continuous_const.prodMk continuous_id)).measurable hcxy.measurable
    (fun x _ y _ => (hp x y).1) (fun x _ y _ => (hp x y).2.1)
    (fun x _ y _ => (hp x y).2.2) (hb a c).1 (fun x _ => (hb x c).2.1)
    (fun y _ => by simpa only [pow_two] using (hb a y).2.2.1) (fun x _ y _ => (hb x y).2.2.2)

#print axioms continuous_affine_average
#print axioms nearFittedParent


/-- Change the numerical variation budget without changing the weight or box. -/
noncomputable def increaseBudget {P : LEANEMP2.TaggedRectangle 3} {F : ℝ → ℝ} {V V' : ℝ}
    (A : LEANANN.FittedParent P F F V) (h : V ≤ V') : LEANANN.FittedParent P F F V' :=
  { A with variation := A.variation.trans h }

/-- Substitute the mathematical score for a local formula that agrees on the
box. The certificate only uses this agreement on the box, including corners. -/
noncomputable def withWeight {P : LEANEMP2.TaggedRectangle 3} {F : ℝ → ℝ} {V : ℝ}
    (A : LEANANN.FittedParent P F F V) (w : ℝ → ℝ → ℝ)
    (hw : ∀ x ∈ Icc A.a A.b, ∀ y ∈ Icc A.c A.e, w x y = A.weight x y) :
    LEANANN.FittedParent P F F V :=
  { A with weight := w, expansion := fun x hx y hy => (hw x hx y hy).trans (A.expansion x hx y hy) }

theorem score_quotient {φ ψ : ℝ → ℝ} {x y : ℝ}
    (hφ : ∀ u, HasDerivAt φ (ψ u) u) (hc : Continuous ψ) (hg : y-x ≠ 0) :
    LEANTILT2.score ψ x y = (φ y-φ x)/(y-x) := by
  exact (eq_div_iff hg).2 (by rw [mul_comm, LEANTILT2.gap_mul_score hφ hc])

/-- The left and right split rectangles use the same signed-gap estimate.
`d` is a fitted gap lower bound, which may be a fixed fraction of the nominal
radius. Both choices agree with the same full divided difference. -/
noncomputable def separatedFittedParent {P : LEANEMP2.TaggedRectangle 3}
    {F φ ψ : ℝ → ℝ} {a b c e s d A K : ℝ} (localFirst : Bool)
    (hs : 0 < s) (hsd : s ≤ d) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hab : a ≤ b) (hce : c ≤ e)
    (hx : b-a ≤ A*(if localFirst then s else d))
    (hy : e-c ≤ A*(if localFirst then d else s))
    (hr : ∀ p ∈ P.event, F p.2.1 ∈ Icc a b ∧ F p.2.2 ∈ Icc c e)
    (hg : d ≤ c-b) (hφ : ∀ u, HasDerivAt φ (ψ u) u) (hψ : Continuous ψ)
    (h₀ : ∀ u, |φ u| ≤ K) (h₁ : ∀ u, |ψ u| ≤ K/s)
    (hz : ∀ u ∈ (if localFirst then Icc c e else Icc a b), φ u = 0) :
    LEANANN.FittedParent P F F ((1+A+A+A*A)*(3*K)/d) := by
  have hd := hs.trans_le hsd
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hφ u).continuousAt
  have hgap (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) : d ≤ y-x := by
    linarith only [hx'.2,hy'.1,hg]
  have hpos (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) : 0 < y-x :=
    hd.trans_le (hgap x hx' y hy')
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hc : c ∈ Icc c e := ⟨le_rfl, hce⟩
  cases localFirst with
  | true =>
    let w (x y : ℝ) := -(φ x/(y-x))
    let wx (x y : ℝ) := -(ψ x/(y-x) + φ x/(y-x)^2)
    let wy (x y : ℝ) := -(-φ x/(y-x)^2)
    let wxy (p : ℝ × ℝ) := -(-ψ p.1/(p.2-p.1)^2 - 2*φ p.1/(p.2-p.1)^3)
    have hp (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) :=
      LEANL6.remote_weight_partials (hφ x) (hpos x hx' y hy').ne'
    have hbnd (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) :=
      LEANL6.remote_weight_envelope hs hsd (hgap x hx' y hy') hK (h₀ x) (h₁ x)
    have hne : ∀ p ∈ Icc a b ×ˢ Icc c e, (p : ℝ × ℝ).2-p.1 ≠ 0 :=
      fun p hp => (hpos p.1 hp.1 p.2 hp.2).ne'
    have hbase : ContinuousOn (fun p : ℝ × ℝ => p.2-p.1) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hφx : ContinuousOn (fun p : ℝ × ℝ => φ p.1) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hψx : ContinuousOn (fun p : ℝ × ℝ => ψ p.1) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hcx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (Icc a b ×ˢ Icc c e) :=
      ((hψx.div hbase hne).add (hφx.div (hbase.pow 2) fun p hp => pow_ne_zero _ (hne p hp))).neg
    have hcy : ContinuousOn (fun p : ℝ × ℝ => wy p.1 p.2) (Icc a b ×ˢ Icc c e) :=
      (hφx.neg.div (hbase.pow 2) fun p hp => pow_ne_zero _ (hne p hp)).neg
    have hcxy : ContinuousOn wxy (Icc a b ×ˢ Icc c e) :=
      ((hψx.neg.div (hbase.pow 2) fun p hp => pow_ne_zero _ (hne p hp)).sub
        ((continuousOn_const.mul hφx).div (hbase.pow 3) fun p hp => pow_ne_zero _ (hne p hp))).neg
    let T := LEANANN.fittedParentOfPartials hs hd hA (show 0 ≤ 3*K by positivity) hab hce
      (by simpa using hx) (by simpa using hy) hr (w := w) (wx := wx) (wy := wy) (wxy := wxy)
      hcx hcy hcxy (by dsimp [wx]; fun_prop) (by dsimp [wy]; fun_prop) (by dsimp [wxy]; fun_prop)
      (fun x hx' y hy' => (hp x hx' y hy').1.neg)
      (fun x hx' y hy' => (hp x hx' y hy').2.1.neg)
      (fun x hx' y hy' => (hp x hx' y hy').2.2.neg)
      (by simpa only [w,abs_neg] using (hbnd a ha c hc).1)
      (fun x hx' => by simpa only [wx,abs_neg] using (hbnd x hx' c hc).2.1)
      (fun y hy' => by simpa only [wy,abs_neg] using (hbnd a ha y hy').2.2.1)
      (fun x hx' y hy' => by simpa only [wxy,abs_neg] using (hbnd x hx' y hy').2.2.2)
    exact withWeight T (LEANTILT2.score ψ) (fun x hx' y hy' => by
      change x ∈ Icc a b at hx'
      change y ∈ Icc c e at hy'
      change LEANTILT2.score ψ x y = w x y
      rw [score_quotient hφ hψ (hpos x hx' y hy').ne', hz y (by simpa using hy')]
      simp [w, neg_div])
  | false =>
    let w (x y : ℝ) := -(φ y/(x-y))
    let wx (x y : ℝ) := -(-φ y/(x-y)^2)
    let wy (x y : ℝ) := -(ψ y/(x-y) + φ y/(x-y)^2)
    let wxy (p : ℝ × ℝ) := -(-ψ p.2/(p.1-p.2)^2 - 2*φ p.2/(p.1-p.2)^3)
    have hp (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) : x-y ≠ 0 := by
      linarith only [hpos x hx' y hy']
    have hbnd (x) (hx' : x ∈ Icc a b) (y) (hy' : y ∈ Icc c e) :=
      LEANL6.signed_remote_weight_envelope hs hsd
        ((hgap x hx' y hy').trans (by simpa only [neg_sub] using neg_le_abs (x-y))) hK (h₀ y) (h₁ y)
    have hne : ∀ p ∈ Icc a b ×ˢ Icc c e, (p : ℝ × ℝ).1-p.2 ≠ 0 :=
      fun p q => hp p.1 q.1 p.2 q.2
    have hbase : ContinuousOn (fun p : ℝ × ℝ => p.1-p.2) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hφy : ContinuousOn (fun p : ℝ × ℝ => φ p.2) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hψy : ContinuousOn (fun p : ℝ × ℝ => ψ p.2) (Icc a b ×ˢ Icc c e) := by fun_prop
    have hcx : ContinuousOn (fun p : ℝ × ℝ => wx p.1 p.2) (Icc a b ×ˢ Icc c e) :=
      (hφy.neg.div (hbase.pow 2) fun p q => pow_ne_zero _ (hne p q)).neg
    have hcy : ContinuousOn (fun p : ℝ × ℝ => wy p.1 p.2) (Icc a b ×ˢ Icc c e) :=
      ((hψy.div hbase hne).add (hφy.div (hbase.pow 2) fun p q => pow_ne_zero _ (hne p q))).neg
    have hcxy : ContinuousOn wxy (Icc a b ×ˢ Icc c e) :=
      ((hψy.neg.div (hbase.pow 2) fun p q => pow_ne_zero _ (hne p q)).sub
        ((continuousOn_const.mul hφy).div (hbase.pow 3) fun p q => pow_ne_zero _ (hne p q))).neg
    let B := 3*K*s/d
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hB₀ : B/s = 3*K/d := by dsimp [B]; field_simp; ring
    have hB₁ : B/(d*s) = 3*K/d^2 := by dsimp [B]; field_simp; ring
    have hB₂ : B/s^2 = 3*K/(s*d) := by dsimp [B]; field_simp; ring
    have hB₁₂ : B/(d*s^2) = 3*K/(s*d^2) := by dsimp [B]; field_simp; ring
    let T := LEANANN.fittedParentOfPartials hd hs hA hB hab hce
      (by simpa using hx) (by simpa using hy) hr (w := w) (wx := wx) (wy := wy) (wxy := wxy)
      hcx hcy hcxy (by dsimp [wx]; fun_prop) (by dsimp [wy]; fun_prop) (by dsimp [wxy]; fun_prop)
      (fun x hx' y hy' => (LEANL6.remote_weight_partials (hφ y) (hp x hx' y hy')).2.1.neg)
      (fun x hx' y hy' => (LEANL6.remote_weight_partials (hφ y) (hp x hx' y hy')).1.neg)
      (by
        intro x hx' y hy'
        have hden := ((hasDerivAt_id y).const_sub x).pow 2
        have h := (hφ y).div hden (pow_ne_zero 2 (hp x hx' y hy'))
        convert h using 1
        · ext v
          simp [wx, neg_div]
        · simp only [wxy, id_eq, Nat.cast_ofNat, Nat.reduceSubDiff]
          field_simp [hp x hx' y hy']
          ring)
      (by rw [hB₀]; simpa only [w,abs_neg] using (hbnd a ha c hc).1)
      (fun x hx' => by rw [hB₁]; simpa only [wx,abs_neg] using (hbnd x hx' c hc).2.2.1)
      (fun y hy' => by rw [hB₂]; simpa only [wy,abs_neg] using (hbnd a ha y hy').2.1)
      (fun x hx' y hy' => by rw [hB₁₂]; simpa only [wxy,abs_neg] using (hbnd x hx' y hy').2.2.2)
    have eq : (1+A+A+A*A)*B/s = (1+A+A+A*A)*(3*K)/d := by
      rw [mul_div_assoc, hB₀]
      ring
    exact increaseBudget (withWeight T (LEANTILT2.score ψ) (fun x hx' y hy' => by
      change x ∈ Icc a b at hx'
      change y ∈ Icc c e at hy'
      change LEANTILT2.score ψ x y = w x y
      rw [score_quotient hφ hψ (hpos x hx' y hy').ne', hz x (by simpa using hx')]
      rw [sub_zero]
      change φ y/(y-x) = -(φ y/(x-y))
      calc
        _ = φ y/(-(x-y)) := by rw [neg_sub]
        _ = _ := div_neg _)) eq.le

#print axioms increaseBudget
#print axioms withWeight
#print axioms score_quotient
#print axioms separatedFittedParent

end GW.LEANANN3
