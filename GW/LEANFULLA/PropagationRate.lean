import GW.LEANFULLA.Propagation

/-! The population bound is little-o of the local error times the log
sample size throughout the preliminary fitting range. -/

open Filter MeasureTheory Set
open scoped Topology

namespace GW.LEANFULLA

open LEANANCH (fitScale)
open LEANJ4A (coarseRadius preliminaryRadius)
open LEANMIX (cellBase reducedLikelihood)
open LEANFBALL (weightedError)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)

/-- Divide the propagated bound by the varying local scale, before the
halving argument improves the local fitting radius. -/
theorem mixed_propagation_rate {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ Δ ≥ fitScale n, ∀ E ≤ preliminaryRadius B n,
        C*(Δ+E)+C*Δ*Real.log (Real.log n) ≤ ε*(Δ*Real.log n) := by
  let R (l : ℝ) := C*(l^(-1 : ℝ)+B*l^(-5/6 : ℝ)+l^(-1 : ℝ)*Real.log l)
  have h₁ : Tendsto (fun l : ℝ => l^(-1 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have h₂ : Tendsto (fun l : ℝ => l^(-5/6 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/6))
  have h₃ : Tendsto (fun l : ℝ => l^(-1 : ℝ)*Real.log l) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (LeanHalv.power_log_vanishes (by norm_num : (-1 : ℝ) < 0) 1)
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa only [R, mul_zero, add_zero] using ((h₁.add (h₂.const_mul B)).add h₃).const_mul C
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  intro ε hε
  filter_upwards [(hR.comp hlog).eventually_le_const hε, hlog.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with n hεn hL hn
  intro Δ hΔ E hE
  let L := Real.log n
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hΔ₀ : 0 ≤ Δ := (Real.rpow_nonneg hn₀.le _).trans hΔ
  have hE' : E ≤ Δ*(B*L^(1/6 : ℝ)) := by
    have heq : preliminaryRadius B n = fitScale n*(B*L^(1/6 : ℝ)) := by
      simp only [preliminaryRadius, fitScale, L, neg_div]
      ring
    rw [heq] at hE
    exact hE.trans (mul_le_mul_of_nonneg_right hΔ (by positivity))
  have hp₁ : L^(-1 : ℝ)*L = 1 := by
    rw [show L^(-1 : ℝ)*L = L^(-1 : ℝ)*L^(1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hL₀]
    norm_num
  have hp₂ : L^(-5/6 : ℝ)*L = L^(1/6 : ℝ) := by
    rw [show L^(-5/6 : ℝ)*L = L^(-5/6 : ℝ)*L^(1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hL₀]
    norm_num
  calc
    _ ≤ C*(Δ+Δ*(B*L^(1/6 : ℝ)))+C*Δ*Real.log L :=
      add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hE' _) hC) _
    _ = R L*(Δ*L) := by
      symm
      calc
        R L*(Δ*L) =
            C*(Δ*(L^(-1 : ℝ)*L)+Δ*(B*(L^(-5/6 : ℝ)*L))+Δ*(L^(-1 : ℝ)*L)*Real.log L) := by
          dsimp only [R]
          ring
        _ = _ := by rw [hp₁, hp₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hεn (mul_nonneg hΔ₀ hL₀.le)

/-- The retained population score is uniformly little-o of `Δ log n`
over the full preliminary fitting range in (S.11). -/
theorem mixed_signed_propagation_small {a z : ℝ} {H : ℝ → ℝ}
    {η : Measure (ScheduleDraw a z)} {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ}
    (hm : Measurable H) (hH : StrictMonoOn H (Ioo a z)) (hI : MapsTo H (Ioo a z) (Ioo 0 1))
    (hd : SmoothMixedDesign η H s₀ s₁ J)
    [IsFiniteMeasure (cellBase (transformDesign η hH hI))]
    [IsProbabilityMeasure (cellLaw (transformDesign η hH hI))]
    {y₀ D κ c : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hc : 0 < c)
    (hlo : 0 < y₀-4*D) (hhi : y₀+4*D < 1)
    (hpositive : ∀ x v, |x-y₀| ≤ 4*D → |v-y₀| ≤ 4*D → κ ≤ symmetricRow J x v)
    {B : ℝ} (hB : 0 ≤ B) :
    let μ := transformDesign η hH hI
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ y, |y-y₀| ≤ D → ∀ row : CellSample n,
      (∀ i, row i ∈ legalCells) → RectangleCounts μ row →
      ∀ F ∈ maximizingFits reducedLikelihood row, weightedError μ F ≤ preliminaryRadius B n →
      let L := Real.log n
      let b := c/L
      let δ := coarseRadius n
      ∀ Δ ∈ Icc (fitScale n) (2*δ),
        (∀ t, |t-y| ≤ b → |F t-t| ≤ Δ) →
        (∀ t, |t-y| ∈ Ioc b D → |F t-t| ≤ δ) →
        ∀ r ∈ Icc (Δ/L) (Δ*L^6),
          |radialTilt (foldedRow (symmetricRow J) F y) D r| ≤ ε*(Δ*L) := by
  obtain ⟨C, hC, hprop⟩ := mixed_signed_propagation hm hH hI hd hD hκ hc hlo hhi hpositive B
  dsimp only
  intro ε hε
  filter_upwards [hprop, mixed_propagation_rate hB hC ε hε] with n hn hr
  intro y hy row hlegal hrect F hF hfit Δ hΔ hlocal hcoarse r hret
  exact (hn y hy row hlegal hrect F hF hfit Δ hΔ hlocal hcoarse r hret).trans
    (hr Δ hΔ.1 _ hfit)

#print axioms mixed_propagation_rate
#print axioms mixed_signed_propagation_small

end GW.LEANFULLA
