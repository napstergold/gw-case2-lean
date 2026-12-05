import GW.LEANJ6.Damping
import GW.LEANJ4C.Prefix
import GW.LEANP11.Bracketing

/-! Data-only damping bounds for the actual finite boundary comparison. -/

open Set MeasureTheory Finset
open scoped ENNReal

namespace GW.LEANJ6

open LEANG1 LEANMIX LEANJ4B LEANJ4C LEANSW

private noncomputable def hit (i : Fin 3) (A : Set (ℝ × ℝ)) (o : LEANG1.Observation) : ℝ≥0∞ :=
  (LEANH1.marked i A).indicator (fun _ => 1) o

private theorem hit_one {i : Fin 3} {A : Set (ℝ × ℝ)} {o : LEANG1.Observation}
    (hi : o.2 = i) (hA : visitPair o.1 ∈ A) : hit i A o = 1 :=
  indicator_of_mem (show o ∈ LEANH1.marked i A from ⟨hi,hA⟩) _

private noncomputable def tailCharge (A : Set ℝ) (o : LEANG1.Observation) : ℝ≥0∞ :=
  hit 0 (A ×ˢ Set.Ioo (0 : ℝ) 1) o + hit 2 (Set.Ioo (0 : ℝ) 1 ×ˢ A) o

private noncomputable def partnerCharge (A : Set ℝ) (y d : ℝ) (o : LEANG1.Observation) : ℝ≥0∞ :=
  let P := Set.Icc (y+d) (y+2*d)
  let N := Set.Icc (y-2*d) (y-d)
  hit 1 ((A ×ˢ P) ∪ (P ×ˢ A)) o + hit 1 ((A ×ˢ N) ∪ (N ×ˢ A)) o

private theorem partnerCharge_ge {A : Set ℝ} {y d : ℝ} {o : LEANG1.Observation}
    (hm : o.2 = 1) {t v : ℝ} (hp : visitPair o.1 = (t,v) ∨ visitPair o.1 = (v,t))
    (ht : t ∈ A) (hlo : d ≤ |v-y|) (hhi : |v-y| ≤ 2*d) : 1 ≤ partnerCharge A y d o := by
  by_cases h : y ≤ v
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
    have hv : v ∈ Set.Icc (y+d) (y+2*d) := ⟨by linarith, by linarith⟩
    dsimp only [partnerCharge]
    have hA : visitPair o.1 ∈ (A ×ˢ Set.Icc (y+d) (y+2*d)) ∪ (Set.Icc (y+d) (y+2*d) ×ˢ A) := by
      rcases hp with he | he
      · rw [he]; exact Or.inl ⟨ht,hv⟩
      · rw [he]; exact Or.inr ⟨hv,ht⟩
    rw [hit_one hm hA]
    exact le_self_add
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hlo hhi
    have hv : v ∈ Set.Icc (y-2*d) (y-d) := ⟨by linarith, by linarith⟩
    dsimp only [partnerCharge]
    have hA : visitPair o.1 ∈ (A ×ˢ Set.Icc (y-2*d) (y-d)) ∪ (Set.Icc (y-2*d) (y-d) ×ˢ A) := by
      rcases hp with he | he
      · rw [he]; exact Or.inl ⟨ht,hv⟩
      · rw [he]; exact Or.inr ⟨hv,ht⟩
    rw [hit_one hm hA]
    exact le_add_self

private theorem local_weight_le {l x r t : ℝ} (hr : 0 < r)
    (j : ℕ) (ht : l + j*r ≤ t) :
    r^2 * Real.exp (-(t-x)/(2*r)) ≤
      r^2 * Real.exp (-(l-x)/(2*r)) * (Real.exp (-(1/2 : ℝ)))^j := by
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (sq_nonneg _)
  apply (div_le_iff₀ (show 0 < 2*r by positivity)).mpr
  calc
    -(t-x) ≤ -(l + (j : ℝ)*r - x) := by linarith
    _ = (-(l-x)/(2*r) + (j : ℝ)* (-(1/2))) * (2*r) := by field_simp; ring

private theorem retained_charge {F : ℝ → ℝ} {W B A : Set ℝ}
    (o : LEANG1.Observation) {t : ℝ} {m : Mark}
    (h : boundaryMark F W B (reduce o) = some (t,m)) (ht : t ∈ A) :
    (m = .leftTail ∨ m = .rightTail) ∧ 1 ≤ tailCharge A o ∨
    ∃ v, (m = .upperPartner (F v) ∨ m = .lowerPartner (F v)) ∧
      v ∉ B ∧ o.2 = 1 ∧ (visitPair o.1 = (t,v) ∨ visitPair o.1 = (v,t)) := by
  classical
  obtain ⟨z,i⟩ := o
  fin_cases i
  · change boundaryMark F W B (.inl (z.val 0)) = _ at h
    by_cases hW : z.val 0 ∈ W
    · simp [boundaryMark, hW] at h
      obtain ⟨rfl,rfl⟩ := h
      refine Or.inl ⟨Or.inl rfl,?_⟩
      unfold tailCharge
      change 1 ≤ hit 0 (A ×ˢ Set.Ioo (0 : ℝ) 1) (z,0) +
        hit 2 (Set.Ioo (0 : ℝ) 1 ×ˢ A) (z,0)
      rw [hit_one (i := 0) (o := (z, (0 : Fin 3))) rfl (show visitPair z ∈ A ×ˢ Set.Ioo (0 : ℝ) 1 from
        ⟨ht,z.property.2 1⟩)]
      exact le_self_add
    · simp [boundaryMark,hW] at h
  · erw [show reduce (z, (1 : Fin 3)) = .inr (.inl (z.val 0,z.val 1)) from
      occupied_middle z (0 : Fin 1)] at h
    by_cases h₁ : z.val 0 ∈ W ∧ z.val 1 ∉ B
    · simp [boundaryMark,h₁] at h
      obtain ⟨rfl,rfl⟩ := h
      exact Or.inr ⟨_, Or.inl rfl, h₁.2, rfl, Or.inl rfl⟩
    · by_cases h₂ : z.val 1 ∈ W ∧ z.val 0 ∉ B
      · simp [boundaryMark,h₁,h₂] at h
        obtain ⟨rfl,rfl⟩ := h
        exact Or.inr ⟨_, Or.inr rfl, h₂.2, rfl, Or.inr rfl⟩
      · simp [boundaryMark,h₁,h₂] at h
  · erw [show reduce (z, (2 : Fin 3)) = .inr (.inr (z.val 1)) from occupied_last z] at h
    by_cases hW : z.val 1 ∈ W
    · simp [boundaryMark,hW] at h
      obtain ⟨rfl,rfl⟩ := h
      refine Or.inl ⟨Or.inr rfl,?_⟩
      unfold tailCharge
      change 1 ≤ hit 0 (A ×ˢ Set.Ioo (0 : ℝ) 1) (z,2) +
        hit 2 (Set.Ioo (0 : ℝ) 1 ×ˢ A) (z,2)
      rw [hit_one (i := 2) (o := (z, (2 : Fin 3))) rfl (show visitPair z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ A from
        ⟨z.property.2 0,ht⟩)]
      exact le_add_self
    · simp [boundaryMark,hW] at h

private theorem sum_partnerCharge {n K : ℕ} (s : Sample n) (a b y c : ℝ) :
    (∑ k ∈ range K, ENNReal.ofReal (1 / (c*(2:ℝ)^k)^2) *
      ∑ i, partnerCharge (Ioo a b) y (c*(2:ℝ)^k) (s i)) =
      partnerEnergy K a b y c s := by
  unfold partnerEnergy
  apply sum_congr rfl
  intro k _
  congr 1
  unfold partnerCharge shortCount hit
  rw [sum_add_distrib]

/-- With a local slice cover and a dyadic partner cover, every retained
mark is charged to one term of a fit-independent, measurable count sum.
The comparison only uses inverse-square bounds on the gaps. -/
theorem retained_damping_le {n : ℕ} (s : Sample n) (F : ℝ → ℝ) (W B : Set ℝ)
    (m K : ℕ) (a b : ℕ → ℝ) {l x r y c H G : ℝ} (hr : 0 < r) (hc : 0 < c)
    (gap : Fin n → ℝ → ℝ)
    (hcover : ∀ i t mark, boundaryMark F W B (reduce (s i)) = some (t,mark) →
      ∃ j ∈ range m, t ∈ Ioo (a j) (b j) ∧ l + j*r ≤ t)
    (hpartner : ∀ v ∈ Set.Ioo (0 : ℝ) 1, v ∉ B →
      ∃ k ∈ range K, c*(2:ℝ)^k ≤ |v-y| ∧ |v-y| ≤ 2*(c*(2:ℝ)^k))
    (htail : ∀ i t mark, boundaryMark F W B (reduce (s i)) = some (t,mark) →
      (mark = .leftTail ∨ mark = .rightTail) → (gap i t ^ 2)⁻¹ ≤ H)
    (hmiddle : ∀ i t mark v, boundaryMark F W B (reduce (s i)) = some (t,mark) →
      (mark = .upperPartner (F v) ∨ mark = .lowerPartner (F v)) → v ∉ B →
      (gap i t ^ 2)⁻¹ ≤ G / |v-y|^2) (hG : 0 ≤ G) :
    (∑ i, ((boundaryMark F W B (reduce (s i))).map fun (t,_) =>
      ENNReal.ofReal (r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r)))).getD 0) ≤
      dampedEnergy m K a b l x r y c H G s := by
  classical
  let q (j : ℕ) := ENNReal.ofReal (r^2 * Real.exp (-(l-x)/(2*r)) * Real.exp (-(1/2 : ℝ))^j)
  let A (j : ℕ) := Ioo (a j) (b j)
  let d (k : ℕ) := c * (2 : ℝ)^k
  let e (k : ℕ) := ENNReal.ofReal (1 / d k^2)
  let charge (j : ℕ) (i : Fin n) := ENNReal.ofReal H * tailCharge (A j) (s i) +
    ENNReal.ofReal G * ∑ k ∈ range K, e k * partnerCharge (A j) y (d k) (s i)
  have henergy : dampedEnergy m K a b l x r y c H G s =
      ∑ j ∈ range m, ∑ i, q j * charge j i := by
    unfold dampedEnergy
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    congr 1
    dsimp only [charge, A]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    simp_rw [← mul_sum]
    rw [sum_partnerCharge]
    rfl
  rw [henergy, sum_comm]
  apply sum_le_sum
  intro i _
  cases h : boundaryMark F W B (reduce (s i)) with
  | none => simp
  | some tm =>
    obtain ⟨t,mark⟩ := tm
    obtain ⟨j,hj,ht,hjt⟩ := hcover i t mark h
    have hscale : ENNReal.ofReal (r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r))) ≤
        q j * ENNReal.ofReal ((gap i t ^ 2)⁻¹) := by
      rw [show r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r)) =
        (r^2 * Real.exp (-(t-x)/(2*r))) * (gap i t ^ 2)⁻¹ by ring,
        ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (local_weight_le hr j hjt)) _
    refine (hscale.trans (mul_le_mul_left' ?_ _)).trans
      (single_le_sum (f := fun j => q j * charge j i) (fun _ _ => zero_le _) hj)
    rcases retained_charge (s i) h ht with ⟨hm,hcharge⟩ | ⟨v,hm,hv,hi,hpair⟩
    · exact ((ENNReal.ofReal_le_ofReal (htail i t mark h hm)).trans
        (le_mul_of_one_le_right' hcharge)).trans le_self_add
    · have hv' : v ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases hpair with hp | hp
        · have he := congrArg Prod.snd hp
          change (s i).1.val 1 = v at he
          exact he ▸ (s i).1.property.2 1
        · have he := congrArg Prod.fst hp
          change (s i).1.val 0 = v at he
          exact he ▸ (s i).1.property.2 0
      obtain ⟨k,hk,hlo,hhi⟩ := hpartner v hv' hv
      have hd : 0 < d k := by dsimp [d]; positivity
      have hs : (gap i t ^ 2)⁻¹ ≤ G * (1 / d k^2) := by
        rw [← div_eq_mul_one_div]
        exact (hmiddle i t mark v h hm hv).trans
          (div_le_div_of_nonneg_left hG (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hlo _))
      have hP := partnerCharge_ge hi hpair ht hlo hhi
      refine ((ENNReal.ofReal_le_ofReal hs).trans_eq (ENNReal.ofReal_mul hG)).trans ?_
      apply le_add_of_nonneg_of_le (zero_le _)
      apply mul_le_mul_left'
      exact (le_mul_of_one_le_right' hP).trans
        (single_le_sum (f := fun k => e k * partnerCharge (A j) y (d k) (s i))
          (fun _ _ => zero_le _) hk)

/-- Monotonicity transports the buffered local fit estimate to partners
outside the neighborhood. Clipping the partner before using the fit
estimate keeps the gap proportional to its full distance on the unit interval. -/
theorem clipped_partner_gaps {F : ℝ → ℝ} (hF : Monotone F)
    {y D c v z : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hc : 0 < c) (hcD : c ≤ D) (hD : D ≤ 1)
    (hfit : ∀ t ∈ Set.Icc (y-D) (y+D), |F t-t| ≤ c/4)
    (hz : z ∈ Set.Icc (y-c/4) (y+c/4)) :
    (y+c ≤ v → D/2 * |v-y| ≤ F v-z) ∧
    (v ≤ y-c → D/2 * |v-y| ≤ z-F v) := by
  have hD₀ : 0 ≤ D := hc.le.trans hcD
  constructor
  · intro h
    let t := min v (y+D)
    have hyt : y+c ≤ t := le_min h (by linarith)
    have ht : t ∈ Set.Icc (y-D) (y+D) :=
      ⟨by linarith, min_le_right _ _⟩
    have hlocal := (abs_le.mp (hfit t ht)).1
    have hmono := hF (show t ≤ v from min_le_left _ _)
    have hdist : D * (v-y) ≤ t-y := by
      rcases le_total v (y+D) with hp | hp
      · rw [show t = v from min_eq_left hp]
        exact mul_le_of_le_one_left (by linarith) hD
      · rw [show t = y+D from min_eq_right hp]
        linarith only [mul_le_of_le_one_right hD₀ (show v-y ≤ 1 by linarith [hv.2,hy.1])]
    rw [abs_of_nonneg (by linarith)]
    linarith [hz.2]
  · intro h
    let t := max v (y-D)
    have hyt : t ≤ y-c := max_le h (by linarith)
    have ht : t ∈ Set.Icc (y-D) (y+D) :=
      ⟨le_max_right _ _, by linarith⟩
    have hlocal := (abs_le.mp (hfit t ht)).2
    have hmono := hF (show v ≤ t from le_max_left _ _)
    have hdist : D * (y-v) ≤ y-t := by
      rcases le_total v (y-D) with hp | hp
      · rw [show t = y-D from max_eq_right hp]
        linarith only [mul_le_of_le_one_right hD₀ (show y-v ≤ 1 by linarith [hy.2,hv.1])]
      · rw [show t = v from max_eq_left hp]
        exact mul_le_of_le_one_left (by linarith) hD
    rw [abs_of_nonpos (by linarith)]
    linarith [hz.1]

private theorem short_hit {W B A : Set ℝ} (hWA : W ⊆ A) (o : LEANG1.Observation) {t : ℝ}
    (h : boundaryShort W B (reduce o) = some t) :
    hit 1 ((A ×ˢ B) ∪ (B ×ˢ A)) o = 1 := by
  classical
  obtain ⟨z,i⟩ := o
  fin_cases i
  · change boundaryShort W B (.inl (z.val 0)) = _ at h
    simp [boundaryShort] at h
  · erw [show reduce (z, (1 : Fin 3)) = .inr (.inl (z.val 0,z.val 1)) from
      occupied_middle z (0 : Fin 1)] at h
    by_cases hm : z.val 0 ∈ W ∧ z.val 1 ∈ B
    · exact hit_one (o := (z, (1 : Fin 3))) rfl (Or.inl ⟨hWA hm.1, hm.2⟩)
    · simp [boundaryShort,hm] at h
  · erw [show reduce (z, (2 : Fin 3)) = .inr (.inr (z.val 1)) from occupied_last z] at h
    simp [boundaryShort] at h

/-- Attach the clipped short-count component to a bound for the retained
damping terms. The count window can be enlarged to contain the half-open
comparison interval. -/
theorem scaled_boundaryPenalty_le {n : ℕ} (s : Sample n) (F : ℝ → ℝ)
    {W B A : Set ℝ} (hWA : W ⊆ A) {x r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η)
    (gap : Fin n → ℝ → ℝ) {U : ℝ≥0∞}
    (hU : (∑ i, ((boundaryMark F W B (reduce (s i))).map fun (t,_) =>
      ENNReal.ofReal (r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r)))).getD 0) ≤ U) :
    ENNReal.ofReal (r * boundaryPenalty s F (fun t => (x+t)/2) W B
        (fun i t => (gap i t ^ 2)⁻¹) x r η) ≤
      U + ENNReal.ofReal η * shortCount A B s := by
  let V (i : Fin n) := (boundaryMark F W B (reduce (s i))).map fun (t,_) =>
    r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r))
  let S (i : Fin n) := (boundaryShort W B (reduce (s i))).map fun _ => η
  have hV (i : Fin n) : 0 ≤ (V i).getD 0 := by
    cases h : boundaryMark F W B (reduce (s i)) with
    | none => simp [V,h]
    | some tm => simpa [V,h] using
        (show 0 ≤ r^2 * (gap i tm.1 ^ 2)⁻¹ * Real.exp (-(tm.1-x)/(2*r)) by positivity)
  have hS (i : Fin n) : 0 ≤ (S i).getD 0 := by
    cases h : boundaryShort W B (reduce (s i)) <;> simp [S,h,hη]
  have he : r * boundaryPenalty s F (fun t => (x+t)/2) W B
      (fun i t => (gap i t ^ 2)⁻¹) x r η = (∑ i, (V i).getD 0) + ∑ i, (S i).getD 0 := by
    unfold boundaryPenalty
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_add]
    congr 1
    · cases h : boundaryMark F W B (reduce (s i)) with
      | none => simp [V,h]
      | some tm =>
        obtain ⟨t,m⟩ := tm
        change r * (r * (gap i t ^ 2)⁻¹ * Real.exp (-((x+t)/2-x)/r)) = (V i).getD 0
        rw [show (V i).getD 0 = r^2 * (gap i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r)) by simp [V,h]]
        have he : -((x+t)/2-x)/r = -(t-x)/(2*r) := by field_simp; ring
        rw [he]
        ring
    · cases h : boundaryShort W B (reduce (s i)) with
      | none => simp [S,h]
      | some t => simp [S,h]; field_simp
  rw [he, ENNReal.ofReal_add (sum_nonneg fun i _ => hV i) (sum_nonneg fun i _ => hS i),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hV i), ENNReal.ofReal_sum_of_nonneg (fun i _ => hS i)]
  apply add_le_add _ _
  · refine (le_of_eq ?_).trans hU
    apply sum_congr rfl
    intro i _
    cases h : boundaryMark F W B (reduce (s i)) <;> simp [V,h]
  · unfold shortCount
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    cases h : boundaryShort W B (reduce (s i)) with
    | none => simp [S,h]
    | some t =>
        change ENNReal.ofReal ((S i).getD 0) ≤ ENNReal.ofReal η * hit 1 ((A ×ˢ B) ∪ (B ×ˢ A)) (s i)
        simp [S,h,short_hit hWA (s i) h]

/-- Transfer dyadic probability budgets directly to the closed prefixes
of LEANJ4C. The normalized length is measured from the start of the
local window, so a cut between sampled visits poses no special case. -/
theorem sample_prefix_margin {n : ℕ} (P : Measure (Sample n)) [IsFiniteMeasure P]
    (onBalls : Sample n → (ℝ → ℝ) → Prop)
    {l u r a κ C δ : ℝ} (hr : 0 < r) (ha : 1 ≤ a) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (B : Set ℝ) (w : ℝ → ℝ)
    (tilt : (ℝ → ℝ) → ℝ) (H : ℕ → Sample n → ℝ)
    (hmeas : ∀ j, Measurable (H j)) (hint : ∀ j, Integrable (H j) P)
    (hH₀ : ∀ j s, 0 ≤ H j s)
    (hmean : ∀ j : ℕ, let v := a * 2^j
      (∫ s, H j s ∂P) ≤ C * Real.sqrt v + δ * (v + Real.sqrt v))
    (htilt : ∀ s F, F ∈ fits s → onBalls s F → |tilt F| ≤ κ*a)
    (hcomparison : ∀ s F, F ∈ fits s → onBalls s F →
      ∀ (j : ℕ) (p : ℝ), a*2^j ≤ p → p ≤ min (2*(a*2^j)) ((u-l)/r) →
      3*κ*(p*(2*a+p)) - p*|tilt F| - H j s ≤
        r * boundaryPrefix s F w (Ico l u) B r (l+r*p)) :
    LEANG3.Except P (ENNReal.ofReal (2 * (C / (κ*a*Real.sqrt a) + 2*δ / (κ*a))))
      (fun s => ∀ F ∈ fits s, onBalls s F →
        ∀ c ∈ Set.Icc (l+r*a) u, (3*κ*a^2)/r ≤ boundaryPrefix s F w (Ico l u) B r c) := by
  let bad := ⋃ j : ℕ, {s | κ * (a*2^j)^2 ≤ H j s}
  refine ⟨bad, MeasurableSet.iUnion (fun j => measurableSet_le measurable_const (hmeas j)),
    ?_, LEANP11.dyadic_markov P ha hκ hC hδ H hint hH₀ hmean⟩
  intro s hs F hF hb c hcu
  let p := (c-l)/r
  have hp : a ≤ p := (le_div_iff₀ hr).mpr (by linarith [hcu.1])
  have hpP : p ≤ (u-l)/r := div_le_div_of_nonneg_right (sub_le_sub_right hcu.2 _) hr.le
  have hgood (j : ℕ) : H j s < κ*(a*2^j)^2 :=
    lt_of_not_ge fun hj => hs (mem_iUnion.mpr ⟨j,hj⟩)
  have h := LEANP11.prefix_drift (show 0 < a by linarith) hκ (htilt s F hF hb) hgood
    (hcomparison s F hF hb) hp hpP
  have hc : l + r*p = c := by dsimp [p]; field_simp
  rw [hc] at h
  apply (div_le_iff₀ hr).mpr
  have ha₀ : 0 ≤ a := by linarith
  have hp₀ := ha₀.trans hp
  calc
    3*κ*a^2 = κ * (a * (2*a+a)) := by ring
    _ ≤ κ * (p * (2*a+p)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hp (add_le_add_left hp _) (by positivity) hp₀) hκ.le
    _ ≤ _ := by simpa [mul_comm r] using h

/-- The overlapping open slices of width `2*r` cover the entire comparison
interval, including its left endpoint and grid ties. -/
theorem local_slice_cover {l u r : ℝ} (hr : 0 < r) (m : ℕ) (hu : u ≤ l + m*r)
    {t : ℝ} (ht : t ∈ Ico l u) :
    ∃ j ∈ range m, t ∈ Ioo (l+((j : ℝ)-1)*r) (l+((j : ℝ)+1)*r) ∧ l+j*r ≤ t := by
  let z := (t-l)/r
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr ht.1) hr.le
  have hzm : z < m := (div_lt_iff₀ hr).mpr (by linarith [ht.2.trans_le hu])
  let j := ⌊z⌋₊
  have hj := Nat.floor_le hz
  have hj' := Nat.lt_floor_add_one z
  have hjm : j < m := by exact_mod_cast hj.trans_lt hzm
  have hlo : l + j*r ≤ t := by
    have hh := (le_div_iff₀ hr).mp (by simpa only [z,j] using hj : (j : ℝ) ≤ (t-l)/r)
    linarith
  have hhi : t < l+((j : ℝ)+1)*r := by
    have hh := (div_lt_iff₀ hr).mp (by simpa only [z,j] using hj' : (t-l)/r < (j : ℝ)+1)
    linarith
  refine ⟨j, mem_range.mpr hjm, ⟨?_,hhi⟩, hlo⟩
  nlinarith only [hlo,hr]

/-- A finite set of dyadic bands covers all distances from the cutoff
up to the last upper endpoint. -/
theorem finite_partner_cover {c d : ℝ} (hd : c ≤ d)
    (K : ℕ) (hK : d < c*(2:ℝ)^K) :
    ∃ k ∈ range K, c*(2:ℝ)^k ≤ d ∧ d ≤ 2*(c*(2:ℝ)^k) := by
  induction K with
  | zero => simp at hK; exact (not_lt_of_ge hd hK).elim
  | succ k ih =>
    by_cases h : d < c*(2:ℝ)^k
    · obtain ⟨j,hj,ha,hb⟩ := ih h
      exact ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)),ha,hb⟩
    · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),le_of_not_gt h,by rw [pow_succ] at hK; linarith⟩

/-- Combine a closed-prefix exception with the verified count majorant for
the terminal cost. The gap and clipping inputs are local geometric bounds
on the same fitting balls used for the prefix comparison. -/
theorem strict_right_of_count_margins {n : ℕ} (P : Measure (Sample n))
    (onBalls : Sample n → (ℝ → ℝ) → Prop) {E₁ E₂ : ℝ≥0∞}
    {l e u x r η D : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (heu : e ≤ u)
    {A B : Set ℝ} (hWA : Ico l u ⊆ A) (hWB : Ico l u ⊆ B)
    (gap : Sample n → (ℝ → ℝ) → Fin n → ℝ → ℝ)
    (U : Sample n → ℝ≥0∞)
    (hprefix : LEANG3.Except P E₁ (fun s => ∀ F ∈ fits s, onBalls s F →
      ∀ c ∈ Set.Icc e u, D ≤ boundaryPrefix s F (fun t => (x+t)/2) (Ico l u) B r c))
    (hcost : LEANG3.Except P E₂ (fun s =>
      U s + ENNReal.ofReal η * shortCount A B s < ENNReal.ofReal (r*((1-η)*D))))
    (hmajor : ∀ s F, F ∈ fits s → onBalls s F →
      (∑ i, ((boundaryMark F (Ico l u) B (reduce (s i))).map fun (t,_) =>
        ENNReal.ofReal (r^2 * (gap s F i t ^ 2)⁻¹ * Real.exp (-(t-x)/(2*r)))).getD 0) ≤ U s)
    (hone : LeanHalv.psi x r η 1 = 0)
    (hgeo : ∀ s F, F ∈ fits s → onBalls s F →
      LeanHalv.psi x r η (F u) = 0 ∧
      ∀ i t mark, boundaryMark F (Ico l u) B (reduce (s i)) = some (t,mark) →
        x < (x+t)/2 ∧ 0 < gap s F i t ∧
          ∀ v ∈ uIcc ((x+t)/2) (F t), gap s F i t ≤ mark.gap v) :
    LEANG3.Except P (E₁+E₂) (fun s => ∀ F ∈ fits s, onBalls s F → x < F e) := by
  refine (hprefix.union hcost).mono le_rfl ?_
  intro s hs F hF hb
  obtain ⟨hstop,hgap⟩ := hgeo s F hF hb
  refine strict_right_of_sample_prefix hF heu hr hη₁ hone hstop hWB (fun t => (x+t)/2)
    (fun i t => (gap s F i t ^ 2)⁻¹) ?_ (hs.1 F hF hb) ?_
  · intro i t mark hm
    obtain ⟨hx,hγ,hγv⟩ := hgap i t mark hm
    exact retained_score_of_gap mark hr hη hx hγ hγv
  · have h := (scaled_boundaryPenalty_le s F hWA hr hη (gap s F) (hmajor s F hF hb)).trans_lt hs.2
    exact lt_of_mul_lt_mul_left (lt_of_not_ge fun hle =>
      (not_le_of_gt h) (ENNReal.ofReal_le_ofReal hle)) hr.le

#print axioms local_slice_cover
#print axioms finite_partner_cover
#print axioms strict_right_of_count_margins
#print axioms scaled_boundaryPenalty_le
#print axioms sample_prefix_margin
#print axioms retained_damping_le
#print axioms clipped_partner_gaps

end GW.LEANJ6
