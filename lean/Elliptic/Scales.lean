module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Stopped
@[expose] public section
noncomputable section
namespace Elliptic

namespace Scales

/-- All three accumulated errors fit at once. The full blocks cover at most
L divided by the minimum drift scale b λ, where b is the energy times one period. -/
theorem budget {b l L C : ℝ} (hb : 0 < b) (hl : 0 < l) (hle : l ≤ 1)
    (hc : 0 ≤ C) (hsmall : C*b*(2+L) ≤ l^2/8)
    {m : ℕ} (hm : (m:ℝ)*(b*l) ≤ L) : C*b + m*(C*b^2) + C*b ≤ l/8 := by
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = C*b*(2*l + m*(b*l)) := by ring
    _ ≤ C*b*(2+L) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc hb.le)
    _ ≤ l^2/8 := hsmall
    _ = _ := by ring

/-- Quantitative decay used with λ = exp(-Dq). -/
theorem decay {D : ℝ} (hd : 0 < D) (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ q ≥ N, C * q * Real.exp (-D*(q:ℝ)) ^ 2 < 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C / D^2)
  refine ⟨N,fun q hq => ?_⟩
  have hn : C / D^2 < q := hN.trans_le (Nat.cast_le.mpr hq)
  have hq0 : (0:ℝ) < q := lt_trans (by positivity) hn
  have hqC := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hn
  have e := Real.add_one_le_exp (D*q)
  rw [neg_mul, Real.exp_neg, inv_pow, ← div_eq_mul_inv]
  apply (div_lt_one (by positivity : 0 < Real.exp (D*q)^2)).mpr
  calc
    _ < (D*q)^2 := by linarith [mul_lt_mul_of_pos_right hqC hq0]
    _ ≤ _ := by gcongr; linarith

/-- Smallness conditions for all large denominators, including the
rounding error when the horizon is not a whole number of turns. -/
theorem eventually_small {D C F L u : ℝ} (hd : 0 < D) (hc : 0 < C) (hf : 0 < F)
    (hL : 0 < L) (hu : 0 < u) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      let l := Real.exp (-D*q)
      let b := l^4 * (F*q)
      8 ≤ q ∧ 1 ≤ F*q ∧ l ≤ 1 ∧ C*b*(2+L) ≤ l^2/8 ∧ C*b^2 ≤ b*l ∧
        C*b < u/2 ∧ C*b + b*l < 1 := by
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (1/F)
  let M := 8*C*F*(2+L) + 2*C*F/u + (C+1)*F
  obtain ⟨N₂,hN₂⟩ := decay hd M (by unfold M; positivity)
  refine ⟨max 8 (max N₁ N₂), ?_⟩
  intro q hq
  obtain ⟨h8,hq₁,hq₂⟩ := (show 8 ≤ q ∧ N₁ ≤ q ∧ N₂ ≤ q by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hF : 1 ≤ F*q := by
    have := (div_lt_iff₀ hf).mp (hN₁.trans_le (Nat.cast_le.mpr hq₁))
    linarith
  let l := Real.exp (-D*q)
  have hl : 0 < l := Real.exp_pos _
  have hle : l ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hd.le) hq0.le)
  have hm (A : ℝ) (ha : A ≤ M) : A * q * l^2 < 1 :=
    lt_of_le_of_lt (by gcongr) (hN₂ q hq₂)
  have h1 := hm (8*C*F*(2+L)) (by
    unfold M; linarith [show 0 < 2*C*F/u by positivity,show 0 < (C+1)*F by positivity])
  have h2 := hm (2*C*F/u) (by
    unfold M; linarith [show 0 < 8*C*F*(2+L) by positivity,show 0 < (C+1)*F by positivity])
  have h3 := hm ((C+1)*F) (by
    unfold M; linarith [show 0 < 8*C*F*(2+L) by positivity,show 0 < 2*C*F/u by positivity])
  have h4 : l^2 ≤ l := by nlinarith
  have h5 : l^4 ≤ l^2 := by nlinarith [sq_le_sq₀ (sq_nonneg l) hl.le |>.mpr h4]
  have hc1 : C*(l^4*(F*q)) ≤ l := by
    have : C*F*q*l^2 < 1 := by linarith only [h3,show 0 < F*q*l^2 by positivity]
    nlinarith only [mul_lt_mul_of_pos_right this (sq_pos_of_pos hl),h4]
  refine ⟨h8,hF,hle,?_,?_,?_,?_⟩
  · change C * (l^4*(F*q)) * (2+L) ≤ l^2/8
    linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hl)]
  · change C * (l^4*(F*q))^2 ≤ l^4*(F*q)*l
    linarith only [mul_le_mul_of_nonneg_left hc1 (show 0 ≤ l^4*(F*q) by positivity)]
  · change C * (l^4*(F*q)) < u/2
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hu] at h2
    linarith only [h2,mul_le_mul_of_nonneg_left h5 (show 0 ≤ C*F*q by positivity)]
  · change C * (l^4*(F*q)) + l^4*(F*q)*l < 1
    linarith only [h3,mul_le_mul_of_nonneg_left h5 (show 0 ≤ (C+1)*F*q by positivity),
      mul_le_mul_of_nonneg_left hle (show 0 ≤ l^4*(F*q) by positivity)]

end Scales
end Elliptic
