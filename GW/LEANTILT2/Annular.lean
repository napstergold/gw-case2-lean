import GW.LEANL6.NearWeight
import GW.LEANMIX.Schedule
import GW.LEANTILT.Population

open Set MeasureTheory
open scoped BigOperators NNReal Interval

namespace GW.LEANTILT2

/-- Divided difference extended to equal fitted levels by averaging the derivative. -/
noncomputable def score (ψ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ψ ((1 - t) * a + t * b)

theorem gap_mul_score {φ ψ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : Continuous ψ) (a b : ℝ) : (b - a) * score ψ a b = φ b - φ a :=
  LEANL6.near_weight_identity hφ hψ

private theorem strictMono_transport {φ : ℝ → ℝ} {K : ℝ≥0} {t : ℝ}
    (hLip : LipschitzWith K φ) (ht : |t| * (K : ℝ) < 1) :
    StrictMono (fun x => x + t * φ x) := by
  intro a b hab
  have h := hLip.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] at h
  have hdiff : |t * (φ a - φ b)| < b - a := by
    rw [abs_mul]
    calc
      _ ≤ |t| * ((K : ℝ) * (b - a)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = (|t| * (K : ℝ)) * (b - a) := by ring
      _ < 1 * (b - a) := mul_lt_mul_of_pos_right ht (sub_pos.mpr hab)
      _ = _ := one_mul _
  change a + t * φ a < b + t * φ b
  nlinarith only [le_abs_self (t * (φ a - φ b)), hdiff]

open LEANMIX (Cell ValidCDF cellMass)

/-- Fitted endpoints of an observed cell, using 0 and 1 as probability
levels for the two sentinels. -/
def cellLevels (F : ℝ → ℝ) : Cell → ℝ × ℝ
  | .inl x => (0, F x)
  | .inr (.inl (x, y)) => (F x, F y)
  | .inr (.inr y) => (F y, 1)

private theorem cellMass_eq_gap (F : ℝ → ℝ) (c : Cell) :
    cellMass F c = (cellLevels F c).2 - (cellLevels F c).1 := by
  rcases c with x | ⟨x, y⟩ | y <;> simp [cellMass, cellLevels]

private theorem transport_levels {φ F : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (t : ℝ) (c : Cell) :
    cellLevels (fun x => F x + t * φ (F x)) c =
      (cellLevels F c).map (fun x => x + t * φ x) (fun x => x + t * φ x) := by
  rcases c with x | ⟨x, y⟩ | y <;> simp [cellLevels, hφ0, hφ1]

/-- Score of the occupied cell, including zero fitted gaps in the
population integral. -/
noncomputable def cellScore (ψ F : ℝ → ℝ) (c : Cell) : ℝ :=
  score ψ (cellLevels F c).1 (cellLevels F c).2

/-- The empirical score vanishes at every maximizing fit. The comparison
class requires positive probabilities only for the observed cells.
Transport preserves this condition by strict monotonicity in fitted levels. -/
theorem maximizing_fit_score_zero {ι : Type*} (rows : Finset ι)
    {cells : ι → Cell} {F φ ψ : ℝ → ℝ} {K : ℝ≥0}
    (hF : ValidCDF F) (hφ : ∀ x, HasDerivAt φ (ψ x) x) (hψ : Continuous ψ)
    (hLip : LipschitzWith K φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hgap : ∀ i ∈ rows, 0 < cellMass F (cells i))
    (hmax : ∀ G : ℝ → ℝ, ValidCDF G → (∀ i ∈ rows, 0 < cellMass G (cells i)) →
      (∑ i ∈ rows, Real.log (cellMass G (cells i))) ≤
        ∑ i ∈ rows, Real.log (cellMass F (cells i))) :
    ∑ i ∈ rows, cellScore ψ F (cells i) = 0 := by
  let G (t x : ℝ) := F x + t * φ (F x)
  let objective (t : ℝ) := ∑ i ∈ rows, Real.log (cellMass (G t) (cells i))
  have hderiv (i : ι) (hi : i ∈ rows) :
      HasDerivAt (fun t => Real.log (cellMass (G t) (cells i))) (cellScore ψ F (cells i)) 0 := by
    let a := (cellLevels F (cells i)).1
    let b := (cellLevels F (cells i)).2
    have hg : 0 < b - a := by simpa only [cellMass_eq_gap] using hgap i hi
    have heq (t : ℝ) : cellMass (G t) (cells i) = (b + t * φ b) - (a + t * φ a) := by
      rw [cellMass_eq_gap, transport_levels hφ0 hφ1]
      rfl
    simp_rw [heq]
    have hd (x : ℝ) : HasDerivAt (fun t => x + t * φ x) (φ x) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (φ x)).const_add x)
    have h := ((hd b).sub (hd a)).log (by simpa using hg.ne')
    simpa only [zero_mul, add_zero, ← gap_mul_score hφ hψ a b,
      mul_div_cancel_left₀ _ hg.ne'] using h
  have hobj : HasDerivAt objective (∑ i ∈ rows, cellScore ψ F (cells i)) 0 :=
    HasDerivAt.sum hderiv
  have hloc : IsLocalMax objective 0 := by
    have hs : ∀ᶠ t : ℝ in nhds 0, |t| * (K : ℝ) < 1 := by
      apply ContinuousAt.eventually_lt (continuous_abs.mul continuous_const).continuousAt
        continuousAt_const
      simp
    filter_upwards [hs] with t ht
    have hm := strictMono_transport hLip ht
    have hGt : ValidCDF (G t) := by
      refine ⟨hm.monotone.comp hF.1, fun x hx => ⟨?_, ?_⟩⟩
      · simpa only [G, hφ0, mul_zero, add_zero] using hm.monotone (hF.2 x hx).1
      · simpa only [G, hφ1, mul_zero, add_zero] using hm.monotone (hF.2 x hx).2
    have hpositive (i : ι) (hi : i ∈ rows) : 0 < cellMass (G t) (cells i) := by
      rw [cellMass_eq_gap, transport_levels hφ0 hφ1]
      exact sub_pos.mpr (hm (sub_pos.mp (by simpa only [cellMass_eq_gap] using hgap i hi)))
    simpa only [objective, G, zero_mul, add_zero] using hmax (G t) hGt hpositive
  rw [← hobj.deriv, hloc.deriv_eq_zero]

/-- Telescoping is valid even for empty fitted cells. This is the signed
conditional population identity underlying equation (6). -/
theorem signed_three_cell_score {φ ψ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (ψ x) x)
    (hψ : Continuous ψ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (t v f g : ℝ) :
    -(t * score ψ 0 f + (v - t) * score ψ f g + (1 - v) * score ψ g 1) =
      (f - t) * score ψ 0 f + ((g - v) - (f - t)) * score ψ f g -
        (g - v) * score ψ g 1 := by
  have h₁ := gap_mul_score hφ hψ 0 f
  have h₂ := gap_mul_score hφ hψ f g
  have h₃ := gap_mul_score hφ hψ g 1
  rw [sub_zero, hφ0, sub_zero] at h₁
  rw [hφ1] at h₃
  linarith only [h₁, h₂, h₃]

/-- Both orientations give the same signed numerator on a remote pair. Their
sum therefore factors into a local average and a signed exterior integral. -/
theorem frozen_remote_score {window remote : Set ℝ} {e φ k : ℝ → ℝ} {s : ℝ}
    (hφ : IntegrableOn φ window) (heφ : IntegrableOn (fun t => e t * φ t) window)
    (hk : IntegrableOn k remote) (hke : IntegrableOn (fun v => k v * e v) remote)
    (hnorm : ∫ t in window, φ t = s) :
    (∫ t in window, ∫ v in remote, k v * (e t - e v) * φ t) / s =
      ((∫ t in window, e t * φ t) / s) * (∫ v in remote, k v) -
        (∫ v in remote, k v * e v) * (s / s) := by
  have hinner (t : ℝ) :
      (∫ v in remote, k v * (e t - e v) * φ t) =
        (∫ v in remote, k v) * (e t * φ t) -
          (∫ v in remote, k v * e v) * φ t := by
    calc
      _ = ∫ v in remote, k v * (e t * φ t) - (k v * e v) * φ t := by
        congr 1
        funext v
        ring
      _ = _ := by
        rw [integral_sub (hk.mul_const _) (hke.mul_const _), integral_mul_const, integral_mul_const]
  simp_rw [hinner]
  rw [integral_sub (heφ.const_mul _) (hφ.const_mul _), integral_const_mul, integral_const_mul, hnorm]
  ring

/-- Freezing the sum of the two kernel orientations gives the logarithmic
coefficient in (10), with an explicit bounded cutoff remainder. -/
theorem frozen_log_coefficient {k : ℝ → ℝ} {j s D A : ℝ}
    (hs : 0 < s) (hD : 8 * s ≤ D)
    (hk : IntervalIntegrable (fun d => k d / d) volume (8 * s) D)
    (hrow : ∀ d ∈ Icc (8 * s) D, |k d - 2 * j| ≤ A * d) :
    |LEANTILT.radialTilt k D (8 * s) - 2 * j * Real.log (1 / s)| ≤
      A * (D - 8 * s) + |2 * j * Real.log (D / 8)| := by
  have hs₈ : 0 < 8 * s := by positivity
  have hD₀ : 0 < D := hs₈.trans_le hD
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) [[8 * s, D]] := by
    apply continuousOn_id.inv₀
    intro d hd
    rw [uIcc_of_le hD] at hd
    exact (hs₈.trans_le hd.1).ne'
  have hconstant : IntervalIntegrable (fun d : ℝ => 2 * j * d⁻¹) volume (8 * s) D :=
    (hc.intervalIntegrable (μ := volume)).const_mul (2 * j)
  have hnorm : |∫ d in (8 * s)..D, k d / d - 2 * j * d⁻¹| ≤ A * (D - 8 * s) := by
    rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hD)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro d hd
    rw [uIoc_of_le hD] at hd
    have hd₀ : 0 < d := hs₈.trans hd.1
    rw [Real.norm_eq_abs, show k d / d - 2 * j * d⁻¹ = (k d - 2 * j) / d by ring,
      abs_div, abs_of_pos hd₀]
    exact (div_le_iff₀ hd₀).mpr (hrow d ⟨hd.1.le, hd.2⟩)
  have hlog : Real.log (D / (8 * s)) = Real.log (D / 8) + Real.log (1 / s) := by
    rw [show D / (8 * s) = (D / 8) * (1 / s) by ring]
    exact Real.log_mul (by positivity : D / 8 ≠ 0) (by positivity : 1 / s ≠ 0)
  have hsplit : LEANTILT.radialTilt k D (8 * s) - 2 * j * Real.log (1 / s) =
      (∫ d in (8 * s)..D, k d / d - 2 * j * d⁻¹) + 2 * j * Real.log (D / 8) := by
    rw [intervalIntegral.integral_sub hk hconstant, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hs₈ hD₀, hlog]
    unfold LEANTILT.radialTilt
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add_right hnorm _)

/-- Separate the fitted bump and inverse-gap replacements on a remote
pair. The same estimate handles both orientations after the signed
numerator is written with the local endpoint first. -/
theorem remote_score_replacement
    {a b gFit gTrue M δ η E : ℝ}
    (hFit : 0 < gFit) (hTrue : 0 < gTrue)
    (hb : |b| ≤ M) (hδ : |a - b| ≤ δ)
    (hη : |gFit - gTrue| ≤ η) (hE : 0 ≤ E) :
    |E * (a / gFit - b / gTrue)| ≤ E * (δ / gFit + M * η / (gFit * gTrue)) := by
  have hsplit : a / gFit - b / gTrue =
      (a - b) / gFit + b * ((gTrue - gFit) / (gFit * gTrue)) := by
    field_simp [hFit.ne', hTrue.ne']
    ring
  have hpart₁ : |(a - b) / gFit| ≤ δ / gFit := by
    rw [abs_div, abs_of_pos hFit]
    exact div_le_div_of_nonneg_right hδ hFit.le
  have hpart₂ : |b * ((gTrue - gFit) / (gFit * gTrue))| ≤ M * η / (gFit * gTrue) := by
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hFit hTrue), abs_sub_comm gTrue gFit, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hb hη (abs_nonneg _) ((abs_nonneg _).trans hb)) (mul_nonneg hFit.le hTrue.le)
  rw [abs_mul, abs_of_nonneg hE, hsplit]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hpart₁ hpart₂)) hE

/-- Moving the lower edge from 8s to s changes the signed sharp moment
by at most the local row envelope times log 8. -/
theorem annular_cutoff_error {q : ℝ → ℝ} {s D M : ℝ}
    (hs : 0 < s)
    (hnear : IntervalIntegrable (fun d => q d / d) volume s (8 * s))
    (hfar : IntervalIntegrable (fun d => q d / d) volume (8 * s) D)
    (hM : ∀ d ∈ Icc s (8 * s), |q d| ≤ M) :
    |LEANTILT.radialTilt q D (8 * s) - LEANTILT.radialTilt q D s| ≤ M * Real.log 8 := by
  have hs₈ : 0 < 8 * s := by positivity
  have hss : s ≤ 8 * s := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hnear hfar
  unfold LEANTILT.radialTilt
  rw [show (∫ d in (8 * s)..D, q d / d) - (∫ d in s..D, q d / d) =
    -(∫ d in s..(8 * s), q d / d) by linarith only [hsplit], abs_neg, ← Real.norm_eq_abs]
  have hc : ContinuousOn (fun d : ℝ => d⁻¹) [[s, 8 * s]] := by
    apply continuousOn_id.inv₀
    intro d hd
    rw [uIcc_of_le hss] at hd
    exact (hs.trans_le hd.1).ne'
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun d => q d / d) (g := fun d => M * d⁻¹)
    (μ := volume) (a := s) (b := 8 * s)
    (by
      rw [uIoc_of_le hss]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with d hd
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs.trans hd.1), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM d ⟨hd.1.le, hd.2⟩)
        (inv_nonneg.mpr (hs.trans hd.1).le))
    ((hc.intervalIntegrable (μ := volume)).const_mul M)
  have hratio : 8 * s / s = 8 := by field_simp [hs.ne']
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs hs₈, hratio,
    abs_of_nonneg (mul_nonneg ((abs_nonneg _).trans (hM s ⟨le_rfl, hss⟩))
      (Real.log_nonneg (by norm_num)))] at hnorm
  exact hnorm

/-- Radius-wise assembly of (10). The empirical score is zero by
maximizing_fit_score_zero. The centered and replacement terms are kept
as separate bounds to match the simultaneous rectangle event. -/
theorem annular_relation_of_score
    {scoreSample scorePopulation avg kMoment cutMoment moment j s Δ C E R H : ℝ}
    (hzero : scoreSample = 0) (hcenter : |scorePopulation - scoreSample| ≤ E)
    (hreplacement : |avg * kMoment - cutMoment - scorePopulation| ≤ R)
    (hcoeff : |kMoment - 2 * j * Real.log (1 / s)| ≤ C)
    (havg : |avg| ≤ Δ) (hC : 0 ≤ C)
    (hcut : |cutMoment - moment| ≤ H) :
    |2 * j * Real.log (1 / s) * avg - moment| ≤ E + R + C * Δ + H := by
  have hpop : |scorePopulation| ≤ E := by simpa only [hzero, sub_zero] using hcenter
  have hcoef : |(2 * j * Real.log (1 / s) - kMoment) * avg| ≤ C * Δ := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul hcoeff havg (abs_nonneg _) hC
  rw [show 2 * j * Real.log (1 / s) * avg - moment =
    ((scorePopulation + (avg * kMoment - cutMoment - scorePopulation)) +
      (2 * j * Real.log (1 / s) - kMoment) * avg) + (cutMoment - moment) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hpop hreplacement)) hcoef)) hcut)

#print axioms gap_mul_score
#print axioms maximizing_fit_score_zero
#print axioms signed_three_cell_score
#print axioms frozen_remote_score
#print axioms frozen_log_coefficient
#print axioms remote_score_replacement
#print axioms annular_cutoff_error
#print axioms annular_relation_of_score

end GW.LEANTILT2
