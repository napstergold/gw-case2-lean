import GW.LEANFULLA.ExteriorAnnularTilt
import GW.LEANFULLA.ExteriorRemotePartners
import GW.LEANFULLA.Brackets
import GW.FG_GWC2.Tube

/-! Join the annular and remote exterior bounds for the retained score. -/

open MeasureTheory Set

noncomputable section

namespace GW.LEANFULLA

open LEANMIX
open LEANG1 (orderedTriangle originalDesign)
open LEANPEEL (partnerDistance)
open LEANQR (symmetricRow)
open LEANTILT (foldedRow radialTilt)
open private validCDF_of_isCDF from GW.LEANFULLB.ScoreCentering

def retainedExteriorCorrection {n : ℕ} (s : CellSample n) (y b a c : ℝ)
    (F w : ℝ → ℝ) : ℝ :=
  let score (upper : Bool) := exteriorScoreCorrection s upper (Ioc a c)
    (partnerDistance upper y ⁻¹' Ici b) F w
  score false + score true

private theorem exterior_correction_split {n : ℕ} {s : CellSample n}
    (hs : ∀ j, s j ∈ legalCells) (upper : Bool) (S : Set ℝ)
    {y b D : ℝ} (hbD : b ≤ D) (F w : ℝ → ℝ) :
    exteriorScoreCorrection s upper S (partnerDistance upper y ⁻¹' Ici b) F w =
      exteriorScoreCorrection s upper S (partnerDistance upper y ⁻¹' Ico b D) F w +
      exteriorScoreCorrection s upper S (Ioc 0 1 ∩ partnerDistance upper y ⁻¹' Ici D) F w := by
  classical
  unfold exteriorScoreCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let t := s j
  let mark := (Prod.fst ∘ taggedCell) ⁻¹' ({1} : Set (Fin 3)) ∩ exteriorLocalVisit upper ⁻¹' S
  let v := exteriorPartnerVisit upper t
  have hinside : t ∈ mark → v ∈ Ioc 0 1 := by
    have ht := hs j
    change t ∈ legalCells at ht
    intro hm
    rcases t with x | p | x
    · simp [mark, taggedCell] at hm
    · have hp : p ∈ orderedTriangle 0 1 := ht
      cases upper
      · exact ⟨hp.2.1.1, hp.2.1.2.le⟩
      · exact ⟨hp.1.1, hp.1.2.le⟩
    · simp [mark, taggedCell] at hm
  let d := partnerDistance upper y v
  change (mark ∩ exteriorPartnerVisit upper ⁻¹' (partnerDistance upper y ⁻¹' Ici b)).indicator _ t = _
  by_cases hm : t ∈ mark
  · have hi := hinside hm
    change _ = (mark ∩ exteriorPartnerVisit upper ⁻¹' (partnerDistance upper y ⁻¹' Ico b D)).indicator _ t +
      (mark ∩ exteriorPartnerVisit upper ⁻¹' (Ioc 0 1 ∩ partnerDistance upper y ⁻¹' Ici D)).indicator _ t
    by_cases hd : D ≤ d
    · have hb := hbD.trans hd
      rw [indicator_of_mem (show t ∈ mark ∩ exteriorPartnerVisit upper ⁻¹'
          (partnerDistance upper y ⁻¹' Ici b) from ⟨hm,hb⟩),
        indicator_of_not_mem (fun ht => (not_lt_of_ge hd) ht.2.2),
        indicator_of_mem (show t ∈ mark ∩ exteriorPartnerVisit upper ⁻¹'
          (Ioc 0 1 ∩ partnerDistance upper y ⁻¹' Ici D) from ⟨hm,hi,hd⟩),
        zero_add]
    · by_cases hb : b ≤ d
      · rw [indicator_of_mem (show t ∈ mark ∩ exteriorPartnerVisit upper ⁻¹'
          (partnerDistance upper y ⁻¹' Ici b) from ⟨hm,hb⟩),
          indicator_of_mem (show t ∈ mark ∩ exteriorPartnerVisit upper ⁻¹'
            (partnerDistance upper y ⁻¹' Ico b D) from ⟨hm,hb,lt_of_not_ge hd⟩),
          indicator_of_not_mem (fun ht => hd ht.2.2), add_zero]
      · rw [indicator_of_not_mem (fun ht => hb ht.2),
          indicator_of_not_mem (fun ht => hb ht.2.1),
          indicator_of_not_mem (fun ht => hd ht.2.2), add_zero]
  · rw [indicator_of_not_mem (fun ht => hm ht.1),
      indicator_of_not_mem (fun ht => hm ht.1),
      indicator_of_not_mem (fun ht => hm ht.1), add_zero]

set_option maxHeartbeats 1000000 in
/-- The combined stochastic envelope has a bound uniform over the fitting
balls. The deterministic density error uses the actual prefix length. -/
theorem mixed_retained_exterior_parent {μ : Design} [IsProbabilityMeasure (cellLaw μ)]
    {s₀ s₁ : ℝ → ℝ} {J : ℝ × ℝ → ℝ} (hμ : LEANFULLB.MixedSmooth μ s₀ s₁ J) (hJ : Measurable J)
    (hbase : cellBase μ = (tailDensity s₀).map Sum.inl +
      (originalDesign 0 1 J).map (fun p => Sum.inr (Sum.inl p)) +
      (tailDensity s₁).map (fun x => Sum.inr (Sum.inr x)))
    (hmass₀ : originalDesign 0 1 J univ ≠ 0) (hmassTop : originalDesign 0 1 J univ ≠ ⊤)
    {y D K M : ℝ} (hD₀ : 0 < D) (hL : 0 < y-D) (hR : y+D < 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hJ₀ : ∀ p ∈ orderedTriangle 0 1, 0 ≤ J p)
    (hJM : ∀ p ∈ orderedTriangle 0 1, |J p| ≤ M)
    (hJreg : ∀ p ∈ orderedTriangle 0 1, ∀ q ∈ orderedTriangle 0 1, |J p-J q| ≤ K * dist p q) :
    ∃ C > 0, ∀ (n : ℕ) {a u b m G δ : ℝ}, 0 ≤ a → a < u → u ≤ 1 →
      0 < m → m ≤ b → b ≤ D → 4*G ≤ b → 0 ≤ G → 0 ≤ δ → m ≤ D/6 →
      (∀ t ∈ Icc a u, |t-y| < b ∧ |t-y| ≤ δ) →
      ∃ V : CellSample n → ℝ, Measurable V ∧ Integrable V (cellSampleLaw μ n) ∧
        (∀ s, 0 ≤ V s) ∧
        (∀ s c F w, (∀ j, s j ∈ legalCells) → c ∈ Icc a u → LEANFULLB.IsCDF F →
          (∀ v, |v-y| ≤ D → |F v-v| ≤ m) → (∀ t ∈ Icc a u, |w t-y|+m ≤ G) →
          |retainedExteriorCorrection s y b a c F w -
            n*(c-a)*radialTilt (foldedRow (symmetricRow J) F y) D b| ≤
            V s + n*(2*(c-a)*((K+M)*δ*m/b)) +
              C*n*(u-a)*LEANFBALL.weightedError μ F) ∧
        (∫ s, V s ∂cellSampleLaw μ n) ≤
          C*(Real.sqrt (n*(u-a)*m/b) + n*(u-a)*m*G/b + Real.sqrt (n*(u-a))) := by
  let κ := ((D/12)^2)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hcap p hp := (le_abs_self _).trans (hJM p hp)
  obtain ⟨B,hB,hremote⟩ := mixed_fixed_remote_score_expectation hμ hJ hbase hM hcap
  let A := 2*(384 * Real.sqrt (3*M) / (1 - (2 : ℝ) ^ (-(1/2 : ℝ))))
  let Q := 72*M
  let R := 2*κ*256*Real.sqrt M
  have hd : 0 < 1 - (2 : ℝ) ^ (-(1/2 : ℝ)) := by
    have hh := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
      (by norm_num : (-(1/2 : ℝ)) < 0)
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := 1 + A + Q + R + κ*B/2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hκB : 0 ≤ κ*B/2 := by positivity
  have hCq : Q ≤ C := by dsimp only [C]; linarith
  have hCa : A ≤ C := by dsimp only [C]; linarith
  have hCr : R ≤ C := by dsimp only [C]; linarith
  have hCb : κ*B/2 ≤ C := by dsimp only [C]; linarith
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C,hC,?_⟩
  intro n a u b m G δ ha hau hu hm hmb hbD hbuf hG hδ hmD hloc
  have hb := hm.trans_le hmb
  obtain ⟨N,hN⟩ := FG_GWC2.exists_dyad_ge hb D
  obtain ⟨V,hV,hVI,hV₀,hVdom,hVm⟩ :=
    mixed_annular_score_vs_tilt_expectation n hμ hJ hbase hmass₀ hmassTop
      hau.le hm hmb hbD hδ hK hM hG hbuf hL hR hJ₀ hJM hJreg hloc N hN
  obtain ⟨L,hLmeas,hLI,hL₀,hLdom,hLm⟩ := hremote n false ha hau hu hD₀
  obtain ⟨U,hUmeas,hUI,hU₀,hUdom,hUm⟩ := hremote n true ha hau hu hD₀
  refine ⟨fun s => V s+L s+U s, (hV.add hLmeas).add hUmeas, (hVI.add hLI).add hUI,
    (fun s => add_nonneg (add_nonneg (hV₀ s) (hL₀ s)) (hU₀ s)), ?_, ?_⟩
  · intro s c F w hs hc hF hfit hw
    have hleft := (abs_le.mp (hfit (y-D/2) (abs_le.mpr ⟨by linarith, by linarith⟩))).2
    have hright := (abs_le.mp (hfit (y+D/2) (abs_le.mpr ⟨by linarith, by linarith⟩))).1
    have hlevel t (ht : t ∈ Ioc a u) : |w t-y| ≤ D/4 := by
      have hh := hw t (Ioc_subset_Icc_self ht)
      linarith only [hh,hbuf,hbD,hm]
    let far (upper : Bool) := Ioc (0:ℝ) 1 ∩ partnerDistance upper y ⁻¹' Ici D
    have hf := hLdom s (Ioc a c) (far false) F w hF (fun _ hv => hv.1)
      (fun v hv => show y+D ≤ v by
        have hh : D ≤ v-y := hv.2
        linarith only [hh]) (show y+D/3 ≤ F (y+D/2) by linarith only [hright,hmD]) hlevel
    have ht := hUdom s (Ioc a c) (far true) F w hF (fun _ hv => hv.1)
      (fun v hv => show v ≤ y-D by
        have hh : D ≤ y-v := hv.2
        linarith only [hh]) (show F (y-D/2) ≤ y-D/3 by linarith only [hleft,hmD]) hlevel
    have hS : Ioc a u ∩ Ioc a c = Ioc a c :=
      inter_eq_right.mpr (Ioc_subset_Ioc_right hc.2)
    rw [hS] at hf ht
    have hann := hVdom s c F w hc (validCDF_of_isCDF hF).1 hfit hw
    let ann (upper : Bool) := exteriorScoreCorrection s upper (Ioc a c)
      (partnerDistance upper y ⁻¹' Ico b D) F w
    let rem (upper : Bool) := exteriorScoreCorrection s upper (Ioc a c) (far upper) F w
    let mean := (n:ℝ)*(c-a)*radialTilt (foldedRow (symmetricRow J) F y) D b
    change |ann false + ann true - mean| ≤ _ at hann
    change |rem false| ≤ _ at hf
    change |rem true| ≤ _ at ht
    change |retainedExteriorCorrection s y b a c F w - mean| ≤ _
    rw [show retainedExteriorCorrection s y b a c F w - mean =
      ((ann false + ann true - mean) + rem false) + rem true by
      change exteriorScoreCorrection s false (Ioc a c) (partnerDistance false y ⁻¹' Ici b) F w +
        exteriorScoreCorrection s true (Ioc a c) (partnerDistance true y ⁻¹' Ici b) F w - mean = _
      rw [exterior_correction_split hs false _ hbD, exterior_correction_split hs true _ hbD]
      change ((ann false + rem false) + (ann true + rem true) - mean) = _
      ring]
    have hsum := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hann hf)) ht)
    refine hsum.trans ?_
    have hE : 0 ≤ LEANFBALL.weightedError μ F :=
      Real.sqrt_nonneg _
    have hcost := mul_le_mul_of_nonneg_right hCb
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hau.le)) hE)
    dsimp [κ] at hcost
    linarith only [hcost, show 2*(((D/12)^2)⁻¹*(n*(B*((u-a)/4)*LEANFBALL.weightedError μ F))) =
      (((D/12)^2)⁻¹*B/2)*((n:ℝ)*(u-a)*LEANFBALL.weightedError μ F) by ring]
  · change (∫ s, (V + L) s + U s ∂cellSampleLaw μ n) ≤ _
    rw [integral_add (hVI.add hLI) hUI]
    change (∫ s, V s + L s ∂cellSampleLaw μ n) + _ ≤ _
    rw [integral_add hVI hLI]
    have hs₁ : Real.sqrt (n*(3*M)*(u-a)*m/b) =
        Real.sqrt (3*M)*Real.sqrt (n*(u-a)*m/b) := by
      rw [← Real.sqrt_mul (show 0 ≤ 3*M by positivity)]
      congr 1
      ring
    have hs₂ : Real.sqrt (n*M*(u-a)) = Real.sqrt M*Real.sqrt (n*(u-a)) := by
      rw [← Real.sqrt_mul hM]
      congr 1
      ring
    rw [hs₁] at hVm
    rw [hs₂] at hLm hUm
    have hsum := add_le_add (add_le_add hVm hLm) hUm
    refine hsum.trans ?_
    have hlen : 0 ≤ u-a := sub_nonneg.mpr hau.le
    have hsum' := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hCa (Real.sqrt_nonneg ((n:ℝ)*(u-a)*m/b)))
        (mul_le_mul_of_nonneg_right hCq (show 0 ≤ (n:ℝ)*(u-a)*m*G/b by positivity)))
      (mul_le_mul_of_nonneg_right hCr (Real.sqrt_nonneg ((n:ℝ)*(u-a))))
    convert hsum' using 1 <;> dsimp [A,Q,R,κ] <;> ring

#print axioms mixed_retained_exterior_parent

end GW.LEANFULLA
