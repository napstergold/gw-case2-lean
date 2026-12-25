import GW.LEANFULLA.ProfileBrownianBands

/-! Spatial and level changes of variables in the whole-line gap. -/

open Filter MeasureTheory Set
open scoped Topology

open private profile_tilt_bddBelow from GW.LEANFULLA.ProfileBrownianBands

noncomputable section

namespace GW.LEANFULLA

/-- Positive changes of scale preserve the sign of the tested level and
carry each constrained spatial domain to itself. -/
theorem profile_whole_gap_rescale {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {f V : ℝ → ℝ} (hV : ∀ t, f (a*t) = b*V t)
    (hzB : ∀ v, BddBelow (range fun t => V t-v*t)) (z : ℝ) :
    profileWholeGap f c z = b*profileWholeGap V 1 ((c*a/b)*z) := by
  let v := (c*a/b)*z
  let S (x : ℝ) := f x-z*(c*x)
  let T (x : ℝ) := V x-v*x
  let e : ℝ ≃o ℝ := OrderIso.mulLeft₀ a ha
  let j : ℝ ≃o ℝ := OrderIso.mulLeft₀ b hb
  have hd : 0 < c*a/b := by positivity
  have hv : v < 0 ↔ z < 0 := by
    change (c*a/b)*z < 0 ↔ z < 0
    simpa only [mul_zero] using (mul_lt_mul_left hd : (c*a/b)*z < (c*a/b)*0 ↔ z < 0)
  have hdom : profileHalfLine z = profileHalfLine v := by
    simp only [profileHalfLine,hv]
  have hES (D : Set ℝ) (hD : e '' D = D) :
      S '' D = j '' (T '' D) := by
    calc
      S '' D = S '' (e '' D) := by rw [hD]
      _ = j '' (T '' D) := by
        simp only [image_image]
        apply congrArg (fun F : ℝ → ℝ => F '' D)
        funext t
        change f (a*t)-z*(c*(a*t)) = b*(V t-((c*a/b)*z)*t)
        rw [hV]
        field_simp [hb.ne']
        ring
  have hE0 : e 0 = 0 := mul_zero a
  have hH : e '' profileHalfLine v = profileHalfLine v := by
    unfold profileHalfLine
    split
    · rw [e.image_Iic,hE0]
    · rw [e.image_Ici,hE0]
  have hU : e '' univ = univ := by rw [image_univ]; exact e.surjective.range_eq
  have h0 : 0 ∈ profileHalfLine v := by
    unfold profileHalfLine
    split
    · exact mem_Iic.mpr le_rfl
    · exact mem_Ici.mpr le_rfl
  have hBdd (D : Set ℝ) : BddBelow (T '' D) := (hzB v).mono (image_subset_range _ _)
  have hInf (D : Set ℝ) (hD : e '' D = D) (hN : D.Nonempty) :
      sInf (S '' D) = b*sInf (T '' D) := by
    rw [hES D hD,← j.map_csInf' (hN.image _) (hBdd D)]
    rfl
  change sInf (S '' profileHalfLine z) - sInf (S '' univ) =
    b*(sInf ((fun x => V x-v*(1*x)) '' profileHalfLine v) -
      sInf ((fun x => V x-v*(1*x)) '' univ))
  rw [hdom,hInf _ hH ⟨0,h0⟩,hInf _ hU univ_nonempty]
  simp only [one_mul]
  exact (mul_sub _ _ _).symm

/-- The positive level Jacobian cancels the vertical prefactor when it
equals that prefactor. -/
theorem profile_whole_gap_integral_rescale {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hJac : c*a/b = b)
    {f V : ℝ → ℝ} (hV : ∀ t, f (a*t) = b*V t)
    (hzB : ∀ v, BddBelow (range fun t => V t-v*t)) :
    2 * (∫ z, profileWholeGap f c z) = 2 * (∫ v, profileWholeGap V 1 v) := by
  have hgap : profileWholeGap f c = fun z => b*profileWholeGap V 1 (b*z) := by
    funext z
    rw [profile_whole_gap_rescale ha hb hc hV hzB,hJac]
  rw [hgap,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hb),smul_eq_mul]
  field_simp [hb.ne']

/-- The same spatial factor normalizes the quadratic drift and cancels the
Jacobian of the trial level. -/
theorem profile_brownian_scale_identities {c : ℝ} (hc : 0 < c) :
    let σ := Real.sqrt c
    let a := (2/σ) ^ (2/3 : ℝ)
    let b := σ*Real.sqrt a
    0 < a ∧ 0 < b ∧ c*a/b = b ∧ c/2*a^2 = b := by
  intro σ a b
  have hσ : 0 < σ := Real.sqrt_pos.2 hc
  have hσ₂ : σ^2 = c := Real.sq_sqrt hc.le
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos two_pos hσ) _
  have hb : 0 < b := mul_pos hσ (Real.sqrt_pos.2 ha)
  have ha₃ : a^3 = (2/σ)^2 := by
    dsimp only [a]
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg two_pos.le hσ.le)]
    norm_num
  have hb₂ : b^2 = c*a := by
    dsimp only [b]
    rw [mul_pow,hσ₂,Real.sq_sqrt ha.le]
  have hJac : c*a/b = b := (div_eq_iff hb.ne').2 (by nlinarith only [hb₂])
  have hab : b*a = 2 := by
    have heq : (b*a)^2 = 2^2 := calc
      (b*a)^2 = c*a^3 := by rw [mul_pow,hb₂]; ring
      _ = 2^2 := by rw [ha₃,div_pow,← hσ₂]; field_simp [hσ.ne']
    have hn := mul_nonneg hb.le ha.le
    have h₀ : (b*a-2)*(b*a+2) = 0 := by nlinarith only [heq]
    rcases mul_eq_zero.mp h₀ with h | h
    · linarith only [h]
    · linarith only [h,hn]
  have hdrift : c/2*a^2 = b := by
    calc
      c/2*a^2 = b*(b*a)/2 := by linear_combination (a/2)*(-hb₂)
      _ = b := by rw [hab]; ring
  exact ⟨ha,hb,hJac,hdrift⟩

def profileScaledBrownianPath (a : ℝ) (ω : LEANI1.BrownianPair) (x : ℝ) : ℝ :=
  (Real.sqrt a)⁻¹ * LEANBM.twoSided LEANH3.continuousDyadic (a*x) ω + x^2

/-- Before invoking Brownian scaling in law, the pathwise change of variables
already removes the design coefficient from the drift and the integral. -/
theorem ae_profile_brownian_gap_rescale_with_geometry {c : ℝ} (hc : 0 < c) :
    let a := (2/Real.sqrt c) ^ (2/3 : ℝ)
    ∀ᵐ ω ∂(LEANI1.brownianProbability : Measure LEANI1.BrownianPair),
      Continuous (profileScaledBrownianPath a ω) ∧
      (∀ v, BddBelow (range fun x => profileScaledBrownianPath a ω x-v*x)) ∧
      profileBrownianWholeGapIntegral c ω =
        2 * ∫ z, profileWholeGap (profileScaledBrownianPath a ω) 1 z := by
  intro a
  let b := Real.sqrt c * Real.sqrt a
  obtain ⟨ha,hb,hJac,hdrift⟩ := profile_brownian_scale_identities hc
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  filter_upwards [ae_profile_brownian_coercive hc] with ω hω
  let f := profileBrownianScore c ω
  let V := profileScaledBrownianPath a ω
  have hV (x : ℝ) : f (a*x) = b*V x := by
    simp only [f,V,profileBrownianScore,LEANG5.oracleScore,sub_zero,Real.sq_sqrt hc.le,
      profileScaledBrownianPath,b,mul_add,mul_pow]
    have hnoise (w : ℝ) : Real.sqrt c * Real.sqrt a * ((Real.sqrt a)⁻¹*w) = Real.sqrt c*w := by
      rw [mul_assoc (Real.sqrt c),← mul_assoc (Real.sqrt a),mul_inv_cancel₀ hs.ne',one_mul]
    have hquad : c/2*a^2 = Real.sqrt c*Real.sqrt a := hdrift
    rw [hnoise,← mul_assoc (c/2),hquad]
  have hbelow (v : ℝ) : BddBelow (range fun x => V x-v*x) := by
    let z := v/b
    obtain ⟨L,hL⟩ := profile_tilt_bddBelow hω.1 hω.2 z
    refine ⟨L/b,?_⟩
    rintro _ ⟨x,rfl⟩
    have hbound := hL (show f (a*x)-z*(c*(a*x)) ∈ _ from ⟨a*x,rfl⟩)
    have he : z*(c*(a*x)) = b*(v*x) := by
      have hJac' := (div_eq_iff hb.ne').mp hJac
      dsimp only [z]
      field_simp [hb.ne']
      linear_combination (v*x)*hJac'
    rw [hV,he] at hbound
    apply (div_le_iff₀ hb).2
    change L ≤ (V x-v*x)*b
    rw [mul_comm _ b,mul_sub]
    exact hbound
  have hVcont : Continuous V := by
    have hW := LEANBM.continuous_twoSided (LEANH3.continuous_continuousDyadic ω.1)
      (LEANH3.continuous_continuousDyadic ω.2)
    unfold V profileScaledBrownianPath
    fun_prop
  exact ⟨hVcont,hbelow,profile_whole_gap_integral_rescale ha hb hc hJac hV hbelow⟩

#print axioms profile_brownian_scale_identities
#print axioms ae_profile_brownian_gap_rescale_with_geometry
#print axioms profile_whole_gap_rescale
#print axioms profile_whole_gap_integral_rescale

end GW.LEANFULLA
