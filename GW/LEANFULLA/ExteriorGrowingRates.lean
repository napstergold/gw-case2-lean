import GW.LEANFULLA.ExteriorGrowing

/-! Normalize the annular and remote terms at the comparison scale. -/

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace GW.LEANFULLA

/-- The normalized random and deterministic costs of a parent of
length at most `q * r`. The weighted fitting term uses the global ball
and the population density error uses the local ball. -/
theorem mixed_exterior_scale_budget {n r L q len α C K B M G Δ : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hn : 0 ≤ n) (hnorm : n*r^3*L = 1)
    (hlenq : len ≤ q*r) (hq : 0 ≤ q)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hG : 0 ≤ G) (hΔ : 0 ≤ Δ) :
    let h := r*L^(1/3 : ℝ)
    let b := r*L^α
    let E := B*r*L^(1/2 : ℝ)
    r*(C*(Real.sqrt (n*len*(M*h)/b) + n*len*(M*h)*(G*h)/b + Real.sqrt (n*len)) +
      n*(2*len*(K*(Δ*h)*(M*h)/b)) + C*n*len*E) ≤
      (C*M*G+2*K*Δ*M)*q*L^(-(1/3+α)) +
      C*Real.sqrt M*Real.sqrt q*L^(-(1/3+α/2)) +
      (C*Real.sqrt q+C*B*q)*L^(-(1/2 : ℝ)) := by
  dsimp only
  let h := r*L^(1/3 : ℝ)
  let b := r*L^α
  let E := B*r*L^(1/2 : ℝ)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hnq : n*len ≤ n*(q*r) := mul_le_mul_of_nonneg_left hlenq hn
  have hmono₁ : Real.sqrt (n*len*(M*h)/b) ≤ Real.sqrt (n*(q*r)*(M*h)/b) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnq (mul_nonneg hM hh)) hb.le)
  have hmono₂ : n*len*(M*h)*(G*h)/b ≤ n*(q*r)*(M*h)*(G*h)/b :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnq (by positivity))
        (show 0 ≤ G*h by positivity)) hb.le
  have hmono₃ := Real.sqrt_le_sqrt hnq
  have hmono₄ : n*(2*len*(K*(Δ*h)*(M*h)/b)) ≤ n*(2*(q*r)*(K*(Δ*h)*(M*h)/b)) := by
    gcongr
  have hmono₅ : C*n*len*E ≤ C*n*(q*r)*E := by gcongr
  change r*(C*(Real.sqrt (n*len*(M*h)/b) + n*len*(M*h)*(G*h)/b + Real.sqrt (n*len)) +
      n*(2*len*(K*(Δ*h)*(M*h)/b)) + C*n*len*E) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmono₁ hmono₂) hmono₃) hC)
      hmono₄) hmono₅) hr.le).trans ?_
  obtain ⟨hquad,hlin,hrem⟩ := LEANP13.exterior_rate_scaling (α := α) hr hL hq hnorm
  change n*r*(q*r)*h^2/b = _ at hquad
  change r*Real.sqrt (n*(q*r)*h/b) = _ at hlin
  have hlin' : r*Real.sqrt (n*(q*r)*(M*h)/b) =
      Real.sqrt M*(Real.sqrt q*L^(-(1/3+α/2))) := by
    rw [show n*(q*r)*(M*h)/b = M*(n*(q*r)*h/b) by ring,
      Real.sqrt_mul hM, ← hlin]
    ring
  have hquad' : r*(n*(q*r)*(M*h)*(G*h)/b) =
      M*G*(q*L^(-(1/3+α))) := by rw [← hquad]; ring
  have hdens : r*(n*(2*(q*r)*(K*(Δ*h)*(M*h)/b))) =
      (2*K*Δ*M)*(q*L^(-(1/3+α))) := by rw [← hquad]; ring
  have hremote : r*(C*n*(q*r)*E) = C*B*q*L^(-(1/2 : ℝ)) := by
    have hn' := (eq_div_iff hL.ne').mpr hnorm
    calc
      _ = C*B*q*((n*r^3)*L^(1/2 : ℝ)) := by dsimp [E]; ring
      _ = C*B*q*(L^(1/2 : ℝ)/L) := by rw [hn']; ring
      _ = _ := by
        rw [show L^(1/2 : ℝ)/L = L^((1/2 : ℝ)-1) by rw [Real.rpow_sub hL, Real.rpow_one]]
        norm_num
  calc
    _ = C*(r*Real.sqrt (n*(q*r)*(M*h)/b) + r*(n*(q*r)*(M*h)*(G*h)/b) +
        r*Real.sqrt (n*(q*r))) + r*(n*(2*(q*r)*(K*(Δ*h)*(M*h)/b))) +
        r*(C*n*(q*r)*E) := by ring
    _ ≤ _ := le_of_eq (by rw [hlin',hquad',hrem,hdens,hremote]; ring)

/-- The scale budget can be taken linear in a block length of at least
one. The coefficient is independent of the length and tends to zero. -/
theorem mixed_exterior_dyadic_scale {L q α A B C : ℝ}
    (hL : 0 < L) (hq : 1 ≤ q) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    A*q*L^(-(1/3+α)) + B*Real.sqrt q*L^(-(1/3+α/2)) +
      C*Real.sqrt q*L^(-(1/2 : ℝ)) ≤
      (A*L^(-(1/3+α)) + B*L^(-(1/3+α/2)) + C*L^(-(1/2 : ℝ)))*q := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hsq : Real.sqrt q ≤ q := by
    have hh : q ≤ q^2 := by
      nlinarith only [mul_nonneg hq₀ (sub_nonneg.mpr hq)]
    simpa only [Real.sqrt_sq hq₀] using Real.sqrt_le_sqrt hh
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hB)
    (Real.rpow_nonneg hL.le (-(1/3+α/2)))
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC)
    (Real.rpow_nonneg hL.le (-(1/2 : ℝ)))
  linarith only [hb,hc]

#print axioms mixed_exterior_scale_budget
#print axioms mixed_exterior_dyadic_scale

end GW.LEANFULLA
