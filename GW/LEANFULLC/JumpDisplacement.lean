import GW.LEANFULLC.CutoffTranslation
import GW.LEANFULLC.TrimmedDisplacement
import GW.LEANFULLC.JumpSmoothingError

/-! The change in the jump coefficients in (R7), with the test and the
regularized denominator held fixed. -/

open Set MeasureTheory
open scoped NNReal

namespace GW.LEANFULLC

open LEANANC (rowMeasure ae_mem_interval integral_inv_distance_le)
private abbrev I := LEANANC.unitInterval
open private cutoffDisplacement_bounds from GW.LEANFULLC.CutoffTranslation
open private jump_row_integrable from GW.LEANFULLC.JumpSmoothingError
open private continuous_reflectUnit from GW.LEANFULLC.ReflectedSmoothing
open private bounded_row_integrable from GW.LEANFULLC.CoefficientTranslation

private theorem visit_q_bounds {v : ℝ} (hv : v ∈ I) : GW.q v ∈ I := by
  unfold GW.q
  exact ⟨mul_nonneg hv.1 (sub_nonneg.mpr hv.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr hv.2) hv.2).trans (by linarith [hv.1])⟩

private theorem visit_q_measurable : Measurable GW.q :=
  measurable_id.mul (measurable_const.sub measurable_id)

noncomputable def roughJump (K : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ v, (K (x,v) * GW.q v) * ((f x-f v)/(|x-v| + ε)) ∂rowMeasure

theorem roughJump_measurable {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ} (hK : Measurable K)
    (hf : Measurable f) (ε : ℝ) : Measurable (roughJump K f ε) := by
  have hm : Measurable (fun p : ℝ × ℝ => (K p * GW.q p.2) *
      ((f p.1-f p.2)/(|p.1-p.2| + ε))) :=
    (hK.mul (visit_q_measurable.comp measurable_snd)).mul
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
        ((measurable_fst.sub measurable_snd).abs.add_const ε))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := rowMeasure)).measurable

private theorem roughJump_congr_sub {K B : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {ε x M : ℝ}
    {L : ℝ≥0} (hK : Measurable K) (hB : Measurable B) (hf : LipschitzWith L f)
    (hε : 0 ≤ ε) (hx : x ∈ I)
    (hKb : ∀ p ∈ I ×ˢ I, |K p| ≤ M) (hBb : ∀ p ∈ I ×ˢ I, |B p| ≤ M) :
    roughJump K f ε x - roughJump B f ε x =
      roughJump (fun p => K p-B p) f ε x := by
  have hi {k : ℝ × ℝ → ℝ} (hm : Measurable k) (hb : ∀ p ∈ I ×ˢ I, |k p| ≤ M) :
      Integrable (fun v => k (x,v)*GW.q v*((f x-f v)/(|x-v| + ε))) rowMeasure := by
    refine jump_row_integrable (x := x) (ε := ε) (W := M)
      ((hm.comp (measurable_const.prodMk measurable_id)).mul visit_q_measurable) ?_ hf hε
    intro v hv
    rw [abs_mul, abs_of_nonneg (visit_q_bounds hv).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (visit_q_bounds hv).2).trans (hb _ ⟨hx,hv⟩)
  unfold roughJump
  rw [← integral_sub (hi hK hKb) (hi hB hBb)]
  congr 1
  funext v
  ring

private noncomputable def smoothedVisits (δ : ℝ) (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  reflectedSmooth δ (fun z => K (z,p.2)) p.1

private theorem smoothedVisits_bounds {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    {M δ : ℝ} (hM : ∀ p ∈ I ×ˢ I, K p ∈ Icc 0 M) (hδ : 0 < δ)
    {x v : ℝ} (hv : v ∈ I) : smoothedVisits δ K (x,v) ∈ Icc 0 M := by
  have hm := hK.comp (measurable_id.prodMk (measurable_const (a := v)))
  have hb (z : ℝ) (hz : z ∈ I) : |K (z,v)| ≤ M :=
    (abs_of_nonneg (hM _ ⟨hz,hv⟩).1).trans_le (hM _ ⟨hz,hv⟩).2
  have hM₀ : 0 ≤ M := (hM (0,v) ⟨by simp [LEANANC.unitInterval],hv⟩).1.trans
    (hM (0,v) ⟨by simp [LEANANC.unitInterval],hv⟩).2
  have hlo := reflectedSmooth_mono (x := x) (b := fun _ => 0) (c := fun z => K (z,v))
    (B := 0) hδ measurable_const hm (by simp) hb
    (fun z _ => (hM _ ⟨reflectUnit_mem _,hv⟩).1)
  have hhi := reflectedSmooth_mono (x := x) (b := fun z => K (z,v)) (c := fun _ => M)
    (C := M) hδ hm measurable_const hb (by simp [abs_of_nonneg hM₀])
    (fun z _ => (hM _ ⟨reflectUnit_mem _,hv⟩).2)
  rw [reflectedSmooth_const hδ] at hlo hhi
  exact ⟨hlo,hhi⟩

private theorem smoothedVisits_measurable {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (δ : ℝ) : Measurable (smoothedVisits δ K) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      roughMollifier δ p.2 * K (reflectUnit (p.1.1-p.2),p.1.2)) :=
    ((roughMollifier_smooth (δ := δ) (n := 0)).continuous.measurable.comp measurable_snd).mul
      (hK.comp ((continuous_reflectUnit.measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

set_option maxHeartbeats 800000 in
/-- The first two terms in this square-integral bound come from the
regular strip. The last term uses the integrated absolute row increment. -/
theorem roughJump_coefficient_integral_sq {J : ℝ × ℝ → ℝ} (hJ : Measurable J)
    {f : ℝ → ℝ} {M A C γ δ τ ε d F : ℝ} {L : ℝ≥0}
    (hM₀ : 0 ≤ M) (hM : ∀ p ∈ I ×ˢ I, J p ∈ Icc 0 M)
    (hsym : ∀ x v, J (x,v) = J (v,x)) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hτ : 0 < τ)
    (hd : 0 < d) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδd : δ ≤ d)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hshift : ∀ t : ℝ, 0 < t → t < 1 →
      (∫ x in Icc 0 (1-t), visitRowIncrement J (x+t,x)) ≤ A*t^γ)
    (hreg : ∀ x ∈ I, ∀ z ∈ I, ∀ v ∈ I, |x-v| ≤ 2*d → |z-v| ≤ 2*d →
      |J (x,v)-J (z,v)| ≤ C* |x-z| ^ γ)
    (hF : 0 ≤ F) (hf : LipschitzWith L f) (hfb : ∀ x ∈ I, |f x| ≤ F) :
    let K := trimmedVisits J τ
    let Kδ := smoothedVisits δ K
    let R := fun x => roughJump K f ε x - roughJump Kδ f ε x
    let H := Real.log (2/ε)
    MemLp R 2 rowMeasure ∧
    (∫ x, R x ^ 2 ∂rowMeasure) ≤
      3*((4*F*H*C*δ^γ)^2 +
        (4*F*H*M)^2*((2*A/τ+1)*δ^γ) +
        (2*F/d)^2*(M*(((1+2*M/τ)*A+M)*δ^γ))) := by
  intro K Kδ R H
  let a := cutoffDisplacement δ τ J
  let Δ (p : ℝ × ℝ) := |Kδ p-K p|
  let b (x : ℝ) := ∫ v, Δ (x,v) ∂rowMeasure
  have hK := trimmedVisits_measurable hJ τ
  have hKδ : Measurable Kδ := smoothedVisits_measurable hK δ
  have hΔ : Measurable Δ := (hKδ.sub hK).abs
  have hb : Measurable b := (hΔ.stronglyMeasurable.integral_prod_right' (ν := rowMeasure)).measurable
  have hR : Measurable R := (roughJump_measurable hK hf.continuous.measurable ε).sub
    (roughJump_measurable hKδ hf.continuous.measurable ε)
  have hKb (p) (hp : p ∈ I ×ˢ I) : K p ∈ Icc 0 M := by
    have h := trimmedVisits_bounds τ (hM p hp).1
    exact ⟨h.1,h.2.trans (hM p hp).2⟩
  have hKδb (p) (hp : p ∈ I ×ˢ I) : Kδ p ∈ Icc 0 M :=
    smoothedVisits_bounds hK hKb hδ hp.2
  have hΔb (p) (hp : p ∈ I ×ˢ I) : Δ p ≤ M := by
    have h := hKb p hp
    have h' := hKδb p hp
    exact abs_le.mpr ⟨by linarith [h.2,h'.1],by linarith [h.1,h'.2]⟩
  have hΔi (x) (hx : x ∈ I) : Integrable (fun v => Δ (x,v)) rowMeasure :=
    bounded_row_integrable (hΔ.comp (measurable_const.prodMk measurable_id))
      (fun v hv => (abs_abs _).trans_le (hΔb _ ⟨hx,hv⟩))
  have hunit (c : ℝ) : (∫ _ : ℝ, c ∂rowMeasure) = c := by
    simp [rowMeasure, LEANANC.unitInterval, Real.volume_Icc]
  have hbn (x : ℝ) : 0 ≤ b x := integral_nonneg fun _ => abs_nonneg _
  have hbb (x : ℝ) (hx : x ∈ I) : b x ≤ M := by
    rw [← hunit M]
    exact integral_mono_ae (hΔi x hx) (integrable_const M)
      (ae_mem_interval.mono fun v hv => hΔb _ ⟨hx,hv⟩)
  have hbLp : MemLp b 2 rowMeasure := MemLp.of_bound hb.aestronglyMeasurable M
    (ae_mem_interval.mono fun x hx => (Real.norm_of_nonneg (hbn x)).trans_le (hbb x hx))
  have hb2 : (∫ x, b x ^ 2 ∂rowMeasure) ≤ M*(((1+2*M/τ)*A+M)*δ^γ) := by
    calc
      _ ≤ ∫ x, M*b x ∂rowMeasure := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((hbLp.integrable (by norm_num)).const_mul _)
        exact ae_mem_interval.mono fun x hx => (pow_two _).trans_le
          (mul_le_mul_of_nonneg_right (hbb x hx) (hbn x))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (trimmedVisits_reflected_l1 hJ hM₀ hM hsym hA hγ₀ hγ₁ hδ hδ₁ hτ hshift) hM₀
  have hH : 0 ≤ H := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  let N := 4*F*H*C*δ^γ
  let U := 4*F*H*M
  let W := 2*F/d
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpoint (x) (hx : x ∈ I) : |R x| ≤ N+U*a x+W*b x := by
    rw [show R x = roughJump K f ε x - roughJump Kδ f ε x from rfl,
      roughJump_congr_sub hK hKδ hf hε.le hx
        (fun p hp => (abs_of_nonneg (hKb p hp).1).trans_le (hKb p hp).2)
        (fun p hp => (abs_of_nonneg (hKδb p hp).1).trans_le (hKδb p hp).2)]
    let invD (v : ℝ) := (|x-v| + ε)⁻¹
    let cap := 2*F*(C*δ^γ+M*a x)
    have ha := cutoffDisplacement_bounds hJ (τ := τ) hδ x
    have ha₀ : 0 ≤ a x := ha.1
    have hcap : 0 ≤ cap := by dsimp [cap]; positivity
    have hi : Integrable invD rowMeasure := by
      have hc : Continuous invD :=
        (((continuous_const.sub continuous_id).abs).add continuous_const).inv₀
          (fun v => (add_pos_of_nonneg_of_pos (abs_nonneg (x-v)) hε).ne')
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    have hdom := (hi.const_mul cap).add ((hΔi x hx).const_mul W)
    refine abs_integral_le_integral_abs.trans ?_
    calc
      _ ≤ ∫ v, cap*invD v+W*Δ (x,v) ∂rowMeasure := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom
        refine ae_mem_interval.mono fun v hv => ?_
        have hden : 0 < |x-v| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
        have hq := visit_q_bounds hv
        have hnum : |f x-f v| ≤ 2*F := calc
          _ ≤ |f x-0| + |0-f v| := abs_sub_le (f x) 0 (f v)
          _ = |f x| + |f v| := by rw [sub_zero, zero_sub, abs_neg]
          _ ≤ _ := by linarith [hfb x hx,hfb v hv]
        have hb' : |f x-f v| * GW.q v ≤ 2*F :=
          (mul_le_of_le_one_right (abs_nonneg _) hq.2).trans hnum
        change |((K (x,v)-Kδ (x,v))*GW.q v)*((f x-f v)/(|x-v| + ε))| ≤ _
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hq.1, abs_of_nonneg hden.le,
          abs_sub_comm (K (x,v))]
        have hle : Δ (x,v)*GW.q v*(|f x-f v| / (|x-v| + ε)) ≤
            (2*F*Δ (x,v))/(|x-v| + ε) := by
          rw [← mul_div_assoc, mul_comm (2*F) (Δ (x,v))]
          apply div_le_div_of_nonneg_right _ hden.le
          rw [mul_assoc, mul_comm (GW.q v)]
          exact mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
        change Δ (x,v)*GW.q v*(|f x-f v| / (|x-v| + ε)) ≤ _
        apply hle.trans
        by_cases hnear : |x-v| ≤ d
        · have h := trimmedVisits_reflected_near hJ (τ := τ) hM hC hγ₀ hδ hδ₁ hreg hx hv
            (show |x-v| + δ ≤ 2*d by linarith)
          calc
            _ ≤ (2*F*(C*δ^γ+M*a x))/(|x-v| + ε) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hden.le
            _ = cap*invD v := by rw [div_eq_mul_inv]
            _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hW (abs_nonneg _))
        · have h' : d ≤ |x-v| + ε := by linarith
          have he := div_le_div_of_nonneg_left (mul_nonneg (by positivity : 0 ≤ 2*F)
            (abs_nonneg (Kδ (x,v)-K (x,v)))) hd h'
          change (2*F*Δ (x,v))/(|x-v| + ε) ≤ (2*F*Δ (x,v))/d at he
          have he' : (2*F*Δ (x,v))/(|x-v| + ε) ≤ W*Δ (x,v) :=
            he.trans_eq (by dsimp [W]; ring)
          exact he'.trans (le_add_of_nonneg_left (mul_nonneg hcap (inv_nonneg.mpr hden.le)))
      _ = cap*(∫ v, invD v ∂rowMeasure)+W*b x := by
        rw [integral_add (hi.const_mul cap) ((hΔi x hx).const_mul W), integral_const_mul, integral_const_mul]
      _ ≤ cap*(2*H)+W*b x := add_le_add_right
        (mul_le_mul_of_nonneg_left (integral_inv_distance_le hε hε₁ hx) hcap) _
      _ = _ := by dsimp [cap,N,U]; ring
  have hRLp : MemLp R 2 rowMeasure := by
    apply MemLp.of_bound hR.aestronglyMeasurable (N+U+W*M)
    refine ae_mem_interval.mono fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact (hpoint x hx).trans (add_le_add
      (add_le_add_left (mul_le_of_le_one_right hU (cutoffDisplacement_bounds hJ (τ := τ) hδ x).2) _)
      (mul_le_mul_of_nonneg_left (hbb x hx) hW))
  refine ⟨hRLp,?_⟩
  obtain ⟨hai,ha2⟩ := cutoffDisplacement_integral_sq hJ hM hsym hA hγ₀ hγ₁ hδ hδ₁ hτ hshift
  have ha2i : Integrable (fun x => a x ^ 2) rowMeasure := by
    apply hai.mono' (by
      simpa only [pow_two] using hai.aestronglyMeasurable.mul hai.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      have h := cutoffDisplacement_bounds hJ (τ := τ) hδ x
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_of_le_one_right h.1 h.2
  have hb2i := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).mp hbLp
  calc
    _ ≤ ∫ x, 3*(N^2+U^2*(a x)^2+W^2*(b x)^2) ∂rowMeasure := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (((integrable_const (N^2)).add (ha2i.const_mul (U^2))).add (hb2i.const_mul (W^2)) |>.const_mul 3)
      refine ae_mem_interval.mono fun x hx => ?_
      have h := hpoint x hx
      change R x ^ 2 ≤ 3*(N^2+U^2*(a x)^2+W^2*(b x)^2)
      rw [← sq_abs (R x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by
        nlinarith [sq_nonneg (N-U*a x),sq_nonneg (N-W*b x),sq_nonneg (U*a x-W*b x)])
    _ = 3*(N^2+U^2*(∫ x, (a x)^2 ∂rowMeasure)+W^2*(∫ x, (b x)^2 ∂rowMeasure)) := by
      have hNa : Integrable (fun x => N^2+U^2*(a x)^2) rowMeasure :=
        (integrable_const (N^2)).add (ha2i.const_mul (U^2))
      rw [integral_const_mul, integral_add hNa (hb2i.const_mul (W^2)),
        integral_add (integrable_const (N^2)) (ha2i.const_mul (U^2)),
        integral_const_mul, integral_const_mul, hunit]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_left ha2 (sq_nonneg U)) (N^2))
      (mul_le_mul_of_nonneg_left hb2 (sq_nonneg W))) (by norm_num)

#print axioms roughJump_measurable
#print axioms roughJump_coefficient_integral_sq

end GW.LEANFULLC
