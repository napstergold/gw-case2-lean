import GW.LEANFULLA.ExteriorGrowingModel
import GW.LEANFULLA.ExteriorGrowingRates
import GW.LEANUNIF.Oracle

/-! Apply the model estimates to all clipped blocks of the growing window. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open LEANUNIF (crossingParent crossing_parent_geometry)

set_option maxHeartbeats 1000000 in
/-- On the fitting balls, the scaled retained exterior error is smaller
than any fixed quadratic allowance simultaneously on the growing prefixes.
The signed tilt adds a term proportional to the length of the prefix. -/
theorem mixed_retained_exterior_growing {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y D K M B BLoc BLevel BDist : ℝ} (hD : 0 < D) (hL : 0 < y-D) (hR : y+D < 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hB : 0 ≤ B) (hBLoc : 0 < BLoc)
    (hBLevel : 0 ≤ BLevel) (hBDist : 0 ≤ BDist)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ {n : ℕ}, 1 < n → ∀ {a l P τ θ : ℝ}, 1 ≤ a → a ≤ P → 0 < τ →
        let L := Real.log n
        let r := LEANI1.scale n
        let h := r*L^(1/3 : ℝ)
        let b := LEANI1.cutoff (5/12) n
        0 ≤ l → l+r*P ≤ 1 → b ≤ D → 4*(BLevel*h) ≤ b → BLoc*h ≤ b →
        BLoc*h ≤ D/6 → BDist*h < b →
        (∀ t ∈ Icc l (l+r*P), |t-y| ≤ BDist*h) →
        LEANG3.Except (cellSampleLaw μ n) (ENNReal.ofReal (4*ε n/(τ*a)))
          (fun s => ∀ F w : ℝ → ℝ, (∀ j, s j ∈ legalCells) → LEANFULLB.IsCDF F →
            (∀ v, |v-y| ≤ D → |F v-v| ≤ BLoc*h) →
            (∀ t ∈ Icc l (l+r*P), |w t-y|+BLoc*h ≤ BLevel*h) →
            LEANFBALL.weightedError μ F ≤ B*r*L^(1/2 : ℝ) →
            |radialTilt (foldedRow (symmetricRow J) F y) D b / (r*L)| ≤ θ →
            ∀ p ∈ Icc a P, |r*retainedExteriorCorrection s y b l (l+r*p) F w| <
              τ*p^2+θ*p) := by
  obtain ⟨C,hC,hparent⟩ :=
    mixed_retained_exterior_parent hμ hJ hbase hmass₀ hmassTop hD hL hR hK hM hJ₀ hJM hJreg
  let α := (5/12 : ℝ)
  let A := C*BLoc*BLevel+2*(K+M)*BDist*BLoc
  let ε (n : ℕ) := A*(Real.log n)^(-(1/3+α)) +
    (C*Real.sqrt BLoc)*(Real.log n)^(-(1/3+α/2)) +
    (C+C*B)*(Real.log n)^(-(1/2 : ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hε : Tendsto ε atTop (𝓝 0) := LEANP13.exterior_rate_tendsto hlog (by norm_num [α])
  refine ⟨ε,hε,?_⟩
  intro n hn a l P τ θ ha hP hτ L r h b hlo hhi hbD hbuf hmb hmD hδb hwin
  have hL₀ : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (zero_lt_one.trans hn)
  have hr : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hn₀ hL₀) _)
  have hnorm : (n:ℝ)*r^3*L = 1 := LEANG4.cube_root_normalization hn₀ hL₀
  have hh : 0 < h := by dsimp only [h]; positivity
  have hb : 0 < b := (mul_pos hBLoc hh).trans_le hmb
  have ha₀ := zero_lt_one.trans_le ha
  have hP₀ : 0 < P := ha₀.trans_le hP
  let u := crossingParent l r a P
  let q (j : ℕ) := 2*(a*(2:ℝ)^j)
  have hu (j : ℕ) : l < u j := by
    change l < l+r*min (q j) P
    exact lt_add_of_pos_right _ (mul_pos hr (lt_min (by dsimp [q]; positivity) hP₀))
  have hu' (j : ℕ) := (crossing_parent_geometry (l := l) hr ha hP₀.le j).2.1
  have hsub (j : ℕ) : Icc l (u j) ⊆ Icc l (l+r*P) := Icc_subset_Icc_right (hu' j)
  have hex (j : ℕ) := hparent n hlo (hu j) ((hu' j).trans hhi) (mul_pos hBLoc hh)
    hmb hbD hbuf (mul_nonneg hBLevel hh.le) (mul_nonneg hBDist hh.le) hmD
    (fun t ht => ⟨(hwin t (hsub j ht)).trans_lt hδb, hwin t (hsub j ht)⟩)
  choose V hV hVI hV₀ hbound hVm using hex
  let E := B*r*L^(1/2 : ℝ)
  let W (j : ℕ) (s : CellSample n) :=
    r*(V j s + (n:ℝ)*(2*(u j-l)*((K+M)*(BDist*h)*(BLoc*h)/b)) +
      C*n*(u j-l)*E)
  have hW (j : ℕ) : Measurable (W j) :=
    measurable_const.mul (((hV j).add measurable_const).add measurable_const)
  have hWI (j : ℕ) : Integrable (W j) (cellSampleLaw μ n) :=
    (((hVI j).add (integrable_const _)).add (integrable_const _)).const_mul _
  have hlen₀ (j : ℕ) : 0 ≤ u j-l := sub_nonneg.mpr (hu j).le
  have hW₀ (j : ℕ) (s : CellSample n) : 0 ≤ W j s := by
    dsimp only [W]
    have hv := hV₀ j s
    have hlen := hlen₀ j
    positivity
  have hε₀ : 0 ≤ ε n := by dsimp only [ε,A,α]; positivity
  have hbudget (j : ℕ) : (∫⁻ s, ENNReal.ofReal (W j s) ∂cellSampleLaw μ n) ≤
      ENNReal.ofReal ((2*ε n)*(a*(2:ℝ)^j)) := by
    have hq : 1 ≤ q j := by
      have h : 1 ≤ a*(2:ℝ)^j := ha.trans
        (le_mul_of_one_le_right ha₀.le (one_le_pow₀ (by norm_num)))
      dsimp only [q]
      linarith
    have hlen := (div_le_iff₀ hr).mp
      (crossing_parent_geometry (l := l) hr ha hP₀.le j).2.2.1
    rw [← ofReal_integral_eq_lintegral_ofReal (hWI j) (ae_of_all _ (hW₀ j))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ s, r*(V j s + (n:ℝ)*(2*(u j-l)*((K+M)*(BDist*h)*(BLoc*h)/b)) +
      C*n*(u j-l)*E) ∂cellSampleLaw μ n) ≤ _
    rw [integral_const_mul]
    let Q := (n:ℝ)*(2*(u j-l)*((K+M)*(BDist*h)*(BLoc*h)/b))
    let R := C*(n:ℝ)*(u j-l)*E
    have hiQ : Integrable (fun _ : CellSample n => Q) (cellSampleLaw μ n) := integrable_const Q
    have hiR : Integrable (fun _ : CellSample n => R) (cellSampleLaw μ n) := integrable_const R
    have hIQ : (∫ s, V j s + Q ∂cellSampleLaw μ n) =
        (∫ s, V j s ∂cellSampleLaw μ n) + (∫ _ : CellSample n, Q ∂cellSampleLaw μ n) :=
      integral_add (hVI j) hiQ
    have hIR : (∫ s, V j s + Q + R ∂cellSampleLaw μ n) =
        (∫ s, V j s + Q ∂cellSampleLaw μ n) + (∫ _ : CellSample n, R ∂cellSampleLaw μ n) :=
      integral_add ((hVI j).add hiQ) hiR
    change r*(∫ s, V j s + Q + R ∂cellSampleLaw μ n) ≤ _
    rw [hIR,hIQ]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add_right (hVm j) _) _) hr.le).trans ?_
    have hscale := mixed_exterior_scale_budget (α := α) (B := B) (M := BLoc)
      (G := BLevel) (Δ := BDist) hr hL₀ hn₀.le hnorm hlen (zero_le_one.trans hq)
      hC.le (add_nonneg hK hM) hB hBLoc.le hBLevel hBDist
    have hlin' := mixed_exterior_dyadic_scale (α := α) (A := A) hL₀ hq
      (mul_nonneg hC.le (Real.sqrt_nonneg BLoc)) hC.le
    have htarget : ε n*q j = (2*ε n)*(a*(2:ℝ)^j) := by dsimp only [q]; ring
    refine hscale.trans (le_trans ?_ htarget.le)
    refine le_trans ?_ (le_trans (add_le_add_right hlin' (C*B*q j*L^(-(1/2:ℝ)))) ?_)
    · dsimp only [A]
      exact le_of_eq (by ring)
    · exact le_of_eq (by dsimp only [ε,L]; ring)
  let fit (s : CellSample n) (fw : (ℝ → ℝ) × (ℝ → ℝ)) :=
    (∀ j, s j ∈ legalCells) ∧ LEANFULLB.IsCDF fw.1 ∧
    (∀ v, |v-y| ≤ D → |fw.1 v-v| ≤ BLoc*h) ∧
    (∀ t ∈ Icc l (l+r*P), |fw.2 t-y|+BLoc*h ≤ BLevel*h) ∧
    LEANFBALL.weightedError μ fw.1 ≤ E ∧
    |radialTilt (foldedRow (symmetricRow J) fw.1 y) D b/(r*L)| ≤ θ
  let err (s : CellSample n) (fw : (ℝ → ℝ) × (ℝ → ℝ)) (p : ℝ) :=
    r*retainedExteriorCorrection s y b l (l+r*p) fw.1 fw.2
  have hpos (j : ℕ) : 0 ≤ C*(n:ℝ)*(u j-l) := by
    have hlen := hlen₀ j
    positivity
  have hevent := mixed_exterior_all_prefixes (a := a) (A := P) (τ := τ) (θ := θ)
    (cellSampleLaw μ n) ha (mul_nonneg (by norm_num) hε₀) hτ W hW hbudget fit err
  refine (hevent ?_).mono (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) ?_
  · rintro j s ⟨F,w⟩ ⟨hs,hF,hfit,hw,hwe,htilt⟩ p hp
    have hp₀ := hp.1
    have hc : l+r*p ∈ Icc l (u j) :=
      ⟨le_add_of_nonneg_right (mul_nonneg hr.le hp₀),
        (crossing_parent_geometry (l := l) hr ha hP₀.le j).2.2.2 p hp.2⟩
    let T := radialTilt (foldedRow (symmetricRow J) F y) D b
    let drift := (n:ℝ)*(l+r*p-l)*T
    have hv := hbound j s (l+r*p) F w hs hc hF hfit (fun t ht => hw t (hsub j ht))
    have hdens := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_right hc.2 l) (by norm_num : (0:ℝ) ≤ 2))
        (show 0 ≤ (K+M)*(BDist*h)*(BLoc*h)/b by positivity)) hn₀.le
    have hraw : |retainedExteriorCorrection s y b l (l+r*p) F w - drift| ≤
        V j s + (n:ℝ)*(2*(u j-l)*((K+M)*(BDist*h)*(BLoc*h)/b)) + C*n*(u j-l)*E :=
      hv.trans (add_le_add (add_le_add_left hdens _) (mul_le_mul_of_nonneg_left hwe (hpos j)))
    have htilt₀ : |r*drift| ≤ θ*p := by
      have heq : r*drift = p*(T/(r*L)) := by
        have hmul : n*r^2*(r*L) = 1 := by linear_combination hnorm
        calc
          _ = p*T*(n*r^2) := by dsimp [drift]; ring
          _ = p*(T/(r*L)) := by
            have hinv : (n:ℝ)*r^2 = 1/(r*L) := (eq_div_iff (mul_pos hr hL₀).ne').mpr hmul
            rw [hinv]
            ring
      rw [heq, abs_mul, abs_of_nonneg hp₀]
      exact (mul_le_mul_of_nonneg_left htilt hp₀).trans_eq (mul_comm p θ)
    change |r*retainedExteriorCorrection s y b l (l+r*p) F w| ≤ _
    rw [show r*retainedExteriorCorrection s y b l (l+r*p) F w =
      r*(retainedExteriorCorrection s y b l (l+r*p) F w-drift)+r*drift by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ htilt₀)
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hraw hr.le
  · intro s hs F w hlegal hF hfit hw hweight htilt p hp
    exact hs (F,w) ⟨hlegal,hF,hfit,hw,hweight,htilt⟩ p hp

#print axioms mixed_retained_exterior_growing

end GW.LEANFULLA
