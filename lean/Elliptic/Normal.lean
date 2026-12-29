-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

/-!
# Low-order normal forms for the elliptic examples in §§2–3

* `bracket` uses real partial derivatives in action-angle variables.
* `lieSix_eq` and `mean_lieSix` give the full sextic expression and its integral.
* `normalized_coeffs` extracts orders two, four and six after two formal Lie transforms.
* `lie_series_nondegenerate` needs only the quadratic and averaged sextic data.
* `det_hessian_mean_three` computes the determinant from the scaled three-action model.

In two degrees of freedom, δ is zero for the degree-ten example and one for
the complete example. The algebra and means hold for arbitrary real δ.
In three degrees, b, c, d stand for the positive frequencies ν₁, ν₂, ν₃,
and w is the signed third frequency.
-/

namespace Elliptic.Normal

open Real

/-! ## The action-angle bracket in two degrees of freedom

The variables are the two actions `x, y`, followed by the angles `u, v`.
One unit of action degree corresponds to two units of Cartesian degree.
-/

abbrev Hamiltonian := ℝ → ℝ → ℝ → ℝ → ℝ

def bracket (P Q : Hamiltonian) (x y u v : ℝ) : ℝ :=
  deriv (fun t => P x y t v) u * deriv (fun t => Q t y u v) x -
  deriv (fun t => P t y u v) x * deriv (fun t => Q x y t v) u +
  deriv (fun t => P x y u t) v * deriv (fun t => Q x t u v) y -
  deriv (fun t => P x t u v) y * deriv (fun t => Q x y u t) v

def L (a x y : ℝ) : ℝ := a * x - y

def H2 (a : ℝ) : Hamiltonian := fun x y _ _ => L a x y

def F : Hamiltonian := fun x y u v => 2 * (x * sin (2*u) + y * sin (2*v))

def G (a : ℝ) : Hamiltonian :=
  fun x y u v => x / a * cos (2*u) - y * cos (2*v)

def B4 : Hamiltonian := fun x y u v =>
  2 * x^2 * (1 + cos (2*u)) + 2 * y^2 * (1 + cos (2*v)) +
  4 * x * y * sin (2*u) * sin (2*v)

def LF (a : ℝ) : Hamiltonian := fun x y u v => L a x y * F x y u v

def Lsq (a : ℝ) : Hamiltonian := fun x y _ _ => L a x y ^ 2

def H4 (a δ : ℝ) : Hamiltonian :=
  fun x y u v => LF a x y u v + δ * L a x y ^ 2

def H6 (a δ : ℝ) : Hamiltonian := fun x y u v =>
  L a x y * B4 x y u v + 7 * δ * L a x y ^ 2 * (a*x + y)

def chi (a : ℝ) : Hamiltonian := fun x y u v => L a x y * G a x y u v

variable {a : ℝ}

theorem bracket_G_L (ha : 0 < a) (x y u v : ℝ) :
    bracket (G a) (H2 a) x y u v = -F x y u v := by
  simp (disch := fun_prop) [bracket, G, H2, L, F, div_eq_mul_inv]
  field_simp
  ring

theorem bracket_L_F (a x y u v : ℝ) :
    bracket (H2 a) F x y u v = -4 * (a*x*cos (2*u) - y*cos (2*v)) := by
  simp (disch := fun_prop) [bracket, H2, L, F]
  ring

theorem bracket_G_F (a x y u v : ℝ) :
    bracket (G a) F x y u v = -4 * (x/a - y) := by
  simp (disch := fun_prop) [bracket, G, F, div_eq_mul_inv]
  linear_combination -4*x*a⁻¹ * Real.sin_sq_add_cos_sq (2*u) +
    4*y * Real.sin_sq_add_cos_sq (2*v)

theorem bracket_chi_L (ha : 0 < a) (x y u v : ℝ) :
    bracket (chi a) (H2 a) x y u v = -LF a x y u v := by
  simp (disch := fun_prop) [bracket, chi, G, H2, L, LF, F, div_eq_mul_inv]
  field_simp
  ring

theorem bracket_chi_Lsq (ha : 0 < a) (x y u v : ℝ) :
    bracket (chi a) (Lsq a) x y u v = -2 * L a x y ^ 2 * F x y u v := by
  simp (disch := fun_prop) [bracket, chi, G, Lsq, L, F, div_eq_mul_inv]
  field_simp
  ring

theorem bracket_chi_LF (a x y u v : ℝ) :
    bracket (chi a) (LF a) x y u v =
      L a x y ^ 2 * bracket (G a) F x y u v +
      L a x y * (G a x y u v * bracket (H2 a) F x y u v +
        F x y u v * bracket (G a) (H2 a) x y u v) := by
  simp (disch := fun_prop) [bracket, chi, G, LF, F, H2, L, div_eq_mul_inv]
  ring

theorem bracket_chi_H4 (a δ x y u v : ℝ) :
    bracket (chi a) (H4 a δ) x y u v =
      bracket (chi a) (LF a) x y u v + δ * bracket (chi a) (Lsq a) x y u v := by
  simp (disch := fun_prop) [bracket, chi, G, LF, F, H4, Lsq, L, div_eq_mul_inv]
  ring

theorem bracket_chi_chi_L (ha : 0 < a) (x y u v : ℝ) :
    bracket (chi a) (bracket (chi a) (H2 a)) x y u v =
      -bracket (chi a) (LF a) x y u v := by
  have h : bracket (chi a) (H2 a) = fun i j s t => -LF a i j s t :=
    funext fun i => funext fun j => funext fun s => funext fun t => bracket_chi_L ha i j s t
  rw [h]
  simp [bracket]
  ring

/-- The quartic term of the Lie series. -/
theorem lie_four (ha : 0 < a) (δ x y u v : ℝ) :
    H4 a δ x y u v + bracket (chi a) (H2 a) x y u v = δ * L a x y ^ 2 := by
  rw [bracket_chi_L ha]
  unfold H4
  ring

/-- All contributions to degree six, including the second Lie bracket. -/
def lieSix (a δ : ℝ) : Hamiltonian := fun x y u v =>
  H6 a δ x y u v + bracket (chi a) (H4 a δ) x y u v +
  (1/2) * bracket (chi a) (bracket (chi a) (H2 a)) x y u v

theorem lieSix_reduced (ha : 0 < a) (δ x y u v : ℝ) :
    lieSix a δ x y u v = H6 a δ x y u v +
      (1/2) * bracket (chi a) (LF a) x y u v +
      δ * bracket (chi a) (Lsq a) x y u v := by
  rw [lieSix, bracket_chi_H4, bracket_chi_chi_L ha]
  ring

/-- The linear factor of the normal sextic, for either choice of δ. -/
def M (a δ x y : ℝ) : ℝ := -2 * (x/a - y) + 7 * δ * (a*x + y)

def Z6 (a δ x y : ℝ) : ℝ := L a x y ^ 2 * M a δ x y

/-- After cancellation, just first harmonics in the doubled angles and a mixed mode remain. -/
def oscillation (a δ : ℝ) : Hamiltonian := fun x y u v =>
  2 * L a x y * (x^2 * cos (2*u) + y^2 * cos (2*v) +
    x*y*(a + 1/a) * cos (2*u) * cos (2*v)) -
  2 * δ * L a x y ^ 2 * F x y u v

theorem lieSix_eq (ha : 0 < a) (δ x y u v : ℝ) :
    lieSix a δ x y u v = Z6 a δ x y + oscillation a δ x y u v := by
  rw [lieSix_reduced ha, bracket_chi_LF, bracket_G_F, bracket_L_F, bracket_G_L ha,
    bracket_chi_Lsq ha]
  unfold H6 B4 G F Z6 M oscillation F
  field_simp
  linear_combination -4*a*L a x y*x^2 * Real.sin_sq_add_cos_sq (2*u) -
    4*a*L a x y*y^2 * Real.sin_sq_add_cos_sq (2*v)

/-- Sextic solution of the homological equation. The mixed term has divisors
`a-1` and `a+1`. No nonresonance assumption is needed to compute the mean. -/
def eta (a δ : ℝ) : Hamiltonian := fun x y u v =>
  -L a x y * (x^2/a * sin (2*u) - y^2 * sin (2*v) +
    x*y*(a + 1/a)/(a^2 - 1) *
      (a * sin (2*u) * cos (2*v) + cos (2*u) * sin (2*v))) -
  2 * δ * L a x y ^ 2 * G a x y u v

theorem bracket_right_H2 (P : Hamiltonian) (a x y u v : ℝ) :
    bracket P (H2 a) x y u v = a * deriv (fun t => P x y t v) u -
      deriv (fun t => P x y u t) v := by
  simp (disch := fun_prop) [bracket, H2, L]
  ring

theorem bracket_eta_L (ha : 0 < a) (hres : a^2 ≠ 1) (δ x y u v : ℝ) :
    bracket (eta a δ) (H2 a) x y u v = -oscillation a δ x y u v := by
  rw [bracket_right_H2]
  simp (disch := fun_prop) [eta, oscillation, G, F, div_eq_mul_inv]
  have hn := sub_ne_zero.mpr hres
  field_simp
  ring

/-- No oscillatory term remains after the sextic homological correction. -/
theorem normalized_six (ha : 0 < a) (hres : a^2 ≠ 1) (δ x y u v : ℝ) :
    lieSix a δ x y u v + bracket (eta a δ) (H2 a) x y u v = Z6 a δ x y := by
  rw [lieSix_eq ha, bracket_eta_L ha hres]
  ring

/-! ## Angular means as normalized integrals -/

def mean (f : ℝ → ℝ) : ℝ := (∫ t in (0:ℝ)..2*π, f t) / (2*π)

def angleMean (f : ℝ → ℝ → ℝ) : ℝ := mean fun u => mean fun v => f u v

theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  simp [mean, Real.pi_ne_zero]

theorem mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t + g t) = mean f + mean g := by
  unfold mean
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..), add_div]

theorem mean_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t - g t) = mean f - mean g := by
  unfold mean
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..), sub_div]

theorem mean_mul (c : ℝ) (f : ℝ → ℝ) : mean (fun t => c * f t) = c * mean f := by
  rw [mean, mean, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem mean_mul_right (f : ℝ → ℝ) (c : ℝ) : mean (fun t => f t * c) = mean f * c := by
  rw [mean, mean, intervalIntegral.integral_mul_const]
  ring

theorem mean_sin : mean (fun t => sin (2*t)) = 0 := by
  rw [mean, intervalIntegral.integral_comp_mul_left sin two_ne_zero, integral_sin]
  norm_num [Real.cos_two_mul]

theorem mean_cos : mean (fun t => cos (2*t)) = 0 := by
  rw [mean, intervalIntegral.integral_comp_mul_left cos two_ne_zero, integral_cos]
  simp [Real.sin_two_mul]

theorem mean_sin_sq : mean (fun t => sin (2*t)^2) = 1/2 := by
  rw [mean, intervalIntegral.integral_comp_mul_left (fun t => sin t ^ 2) two_ne_zero,
    integral_sin_sq]
  simp [Real.sin_two_mul]
  field_simp

theorem mean_cos_sq : mean (fun t => cos (2*t)^2) = 1/2 := by
  rw [mean, intervalIntegral.integral_comp_mul_left (fun t => cos t ^ 2) two_ne_zero,
    integral_cos_sq]
  simp [Real.sin_two_mul]
  field_simp

theorem mean_B4 (x y : ℝ) :
    angleMean (B4 x y) = 2 * (x^2 + y^2) := by
  simp (disch := fun_prop) [angleMean, B4, mean_add, mean_mul, mean_const, mean_sin, mean_cos]
  ring

theorem mean_lieSix (ha : 0 < a) (δ x y : ℝ) :
    angleMean (lieSix a δ x y) = Z6 a δ x y := by
  have h : lieSix a δ x y = fun u v => Z6 a δ x y + oscillation a δ x y u v :=
    funext fun u => funext fun v => lieSix_eq ha δ x y u v
  rw [h]
  simp (disch := fun_prop) [angleMean, oscillation, F, mean_add, mean_sub, mean_mul,
    mean_const, mean_sin, mean_cos]

theorem mean_F (x y : ℝ) : angleMean (F x y) = 0 := by
  simp (disch := fun_prop) [angleMean, F, mean_add, mean_mul, mean_const, mean_sin]

theorem mean_F_sq (x y : ℝ) :
    angleMean (fun u v => F x y u v ^ 2) = 2 * (x^2 + y^2) := by
  simp (disch := fun_prop) [angleMean, F, mul_pow, add_sq, mean_add, mean_mul, mean_const,
    mean_sin, mean_sin_sq]
  ring

theorem mean_neg (f : ℝ → ℝ) : mean (fun t => -f t) = -mean f := by
  rw [mean, mean, intervalIntegral.integral_neg, neg_div]

theorem mean_F_bracket_G_L (ha : 0 < a) (x y : ℝ) :
    angleMean (fun u v => F x y u v * bracket (G a) (H2 a) x y u v) =
      -(2 * (x^2 + y^2)) := by
  simp_rw [bracket_G_L ha, mul_neg, ← sq]
  simpa only [angleMean, mean_neg] using congrArg Neg.neg (mean_F_sq x y)

theorem mean_G_bracket_L_F (ha : 0 < a) (x y : ℝ) :
    angleMean (fun u v => G a x y u v * bracket (H2 a) F x y u v) =
      -(2 * (x^2 + y^2)) := by
  have h (u v : ℝ) : G a x y u v * bracket (H2 a) F x y u v =
      -4 * (x^2 * cos (2*u)^2 + y^2 * cos (2*v)^2 -
        x*y*(a + 1/a) * cos (2*u) * cos (2*v)) := by
    rw [bracket_L_F, G]
    field_simp
    ring
  simp_rw [h]
  simp (disch := fun_prop) only [angleMean, mean_add, mean_sub, mean_mul, mean_const,
    mean_cos, mean_cos_sq, mul_zero]
  ring

theorem mean_bracket_chi_Lsq (ha : 0 < a) (x y : ℝ) :
    angleMean (bracket (chi a) (Lsq a) x y) = 0 := by
  simp (disch := fun_prop) only [angleMean, bracket_chi_Lsq ha, F, mean_add, mean_mul, mean_const,
    mean_sin]
  ring

theorem mean_H4 (a δ x y : ℝ) :
    angleMean (H4 a δ x y) = δ * L a x y ^ 2 := by
  simp (disch := fun_prop) [angleMean, H4, LF, F, mean_add, mean_mul, mean_const, mean_sin]

theorem mean_H6 (a δ x y : ℝ) :
    angleMean (H6 a δ x y) =
      L a x y * (2 * (x^2 + y^2)) + 7 * δ * L a x y ^ 2 * (a*x + y) := by
  simp (disch := fun_prop) only [angleMean, H6, B4, mean_add, mean_mul, mean_const,
    mean_cos, mean_sin, mul_zero]
  ring

/-- Explicit bracket, with the pure second harmonics of the doubled angles cancelled. -/
theorem bracket_chi_LF_eq (ha : 0 < a) (x y u v : ℝ) :
    bracket (chi a) (LF a) x y u v =
      -4 * L a x y ^ 2 * (x/a - y) +
      4 * L a x y * (x*y*(a + 1/a) * cos (2*u) * cos (2*v) -
        (x^2 + y^2) - 2*x*y*sin (2*u)*sin (2*v)) := by
  have h := lieSix_eq ha 0 x y u v
  rw [lieSix_reduced ha] at h
  unfold H6 B4 Z6 M oscillation at h
  linear_combination 2*h

theorem mean_bracket_chi_LF (ha : 0 < a) (x y : ℝ) :
    angleMean (bracket (chi a) (LF a) x y) =
      -4 * L a x y ^ 2 * (x/a - y) - 4 * L a x y * (x^2 + y^2) := by
  simp (disch := fun_prop) only [angleMean, bracket_chi_LF_eq ha, mean_add, mean_sub, mean_mul,
    mean_const, mean_cos, mean_sin, mul_zero]
  ring

theorem mean_bracket_chi_H4 (ha : 0 < a) (δ x y : ℝ) :
    angleMean (bracket (chi a) (H4 a δ) x y) =
      -4 * L a x y ^ 2 * (x/a - y) - 4 * L a x y * (x^2 + y^2) := by
  simp (disch := fun_prop) only [angleMean, bracket_chi_H4, bracket_chi_LF_eq ha,
    bracket_chi_Lsq ha, F, mean_add, mean_sub, mean_mul, mean_const, mean_cos, mean_sin, mul_zero]
  ring

theorem mean_bracket_chi_chi_L (ha : 0 < a) (x y : ℝ) :
    angleMean (bracket (chi a) (bracket (chi a) (H2 a)) x y) =
      4 * L a x y ^ 2 * (x/a - y) + 4 * L a x y * (x^2 + y^2) := by
  have h := mean_bracket_chi_LF ha x y
  simp only [angleMean, bracket_chi_chi_L ha, mean_neg]
  unfold angleMean at h
  rw [h]
  ring

theorem mean_lieSix_degree_ten (ha : 0 < a) (x y : ℝ) :
    angleMean (lieSix a 0 x y) = -2 * (a*x-y)^2 * (x/a-y) := by
  rw [mean_lieSix ha, Z6, M, L]
  ring

theorem mean_lieSix_complete (ha : 0 < a) (x y : ℝ) :
    angleMean (lieSix a 1 x y) = (a*x-y)^2 * (-2*(x/a-y) + 7*(a*x+y)) := by
  rw [mean_lieSix ha, Z6, M, L]
  ring

/-! ## The frequency map through sextic order -/

/-- Pair a constant vector with the gradient in the actions. -/
def frequencyPair (f : ℝ → ℝ → ℝ) (p q x y : ℝ) : ℝ :=
  p * deriv (fun t => f t y) x + q * deriv (fun t => f x t) y

def normalForm (a δ x y : ℝ) : ℝ :=
  L a x y + δ * L a x y ^ 2 + Z6 a δ x y

theorem frequencyPair_L (a p q x y : ℝ) :
    frequencyPair (L a) p q x y = L a p q := by
  simp (disch := fun_prop) [frequencyPair, L]
  ring

theorem frequencyPair_Z6 (a δ p q x y : ℝ) :
    frequencyPair (Z6 a δ) p q x y =
      2 * L a x y * M a δ x y * L a p q + L a x y ^ 2 * M a δ p q := by
  simp (disch := fun_prop) [frequencyPair, Z6, M, L, div_eq_mul_inv]
  ring

theorem frequencyPair_normalForm (a δ p q x y : ℝ) :
    frequencyPair (normalForm a δ) p q x y =
      (1 + 2 * δ * L a x y + 2 * L a x y * M a δ x y) * L a p q +
        L a x y ^ 2 * M a δ p q := by
  simp (disch := fun_prop) [frequencyPair, normalForm, Z6, M, L, div_eq_mul_inv]
  ring

/-- Determinant of the coefficients of the two linear forms. -/
theorem LM_det (ha : 0 < a) (δ : ℝ) :
    (!![L a 1 0, L a 0 1; M a δ 1 0, M a δ 0 1] : Matrix (Fin 2) (Fin 2) ℝ).det =
      2 * (a^2 * (1 + 7*δ) - 1) / a := by
  simp [Matrix.det_fin_two, L, M]
  field_simp
  ring

theorem LM_independent {δ p q : ℝ} (ha : 0 < a) (hne : a^2 ≠ 1/(1+7*δ))
    (hL : L a p q = 0) (hM : M a δ p q = 0) : p = 0 ∧ q = 0 := by
  have hd : a^2 * (1+7*δ) - 1 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hn : 1+7*δ ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at he
      exact zero_ne_one he
    exact hne ((eq_div_iff hn).mpr he)
  have h : (a^2 * (1+7*δ) - 1) * p = 0 := by
    have h' : 2 * ((a^2 * (1+7*δ) - 1) * p) =
        a * (M a δ p q + (2+7*δ) * L a p q) := by
      unfold M L
      field_simp
      ring
    rw [hM, hL, mul_zero, add_zero, mul_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left two_ne_zero
  have hp := (mul_eq_zero.mp h).resolve_left hd
  exact ⟨hp, by simpa [L, hp] using hL⟩

/-- No constant vector annihilates the gradient of the truncated normal form. -/
theorem normalForm_nondegenerate {δ p q : ℝ} (ha : 0 < a) (hne : a^2 ≠ 1/(1+7*δ))
    (h : ∀ x y, frequencyPair (normalForm a δ) p q x y = 0) :
    p = 0 ∧ q = 0 := by
  have hL : L a p q = 0 := by
    simpa [frequencyPair_normalForm, L] using h 0 0
  apply LM_independent ha hne hL
  simpa [frequencyPair_normalForm, hL, show L a 0 1 = -1 by simp [L]] using h 0 1

/-- Coefficientwise version for a formal normal form indexed by action degree.
Only degrees one and three of the Hamiltonian are needed. -/
theorem formal_nondegenerate {δ p q : ℝ} (ha : 0 < a) (hne : a^2 ≠ 1/(1+7*δ))
    (K : ℕ → ℝ → ℝ → ℝ) (h₁ : K 1 = L a) (h₃ : K 3 = Z6 a δ)
    (h : ∀ n x y, frequencyPair (K n) p q x y = 0) : p = 0 ∧ q = 0 := by
  have hL : L a p q = 0 := by simpa only [h₁, frequencyPair_L] using h 1 0 0
  apply LM_independent ha hne hL
  simpa [h₃, frequencyPair_Z6, hL, show L a 0 1 = -1 by simp [L]] using h 3 0 1

/-- Use the actual computed angular mean for the degree-three coefficient. -/
theorem mean_lieSix_nondegenerate {δ p q : ℝ} (ha : 0 < a) (hne : a^2 ≠ 1/(1+7*δ))
    (h₂ : frequencyPair (L a) p q 0 0 = 0)
    (h₆ : frequencyPair (fun x y => angleMean (lieSix a δ x y)) p q 0 1 = 0) :
    p = 0 ∧ q = 0 := by
  rw [frequencyPair_L] at h₂
  apply LM_independent ha hne h₂
  have h : (fun x y => angleMean (lieSix a δ x y)) = Z6 a δ :=
    funext fun x => funext fun y => mean_lieSix ha δ x y
  rw [h, frequencyPair_Z6, h₂] at h₆
  simpa [show L a 0 1 = -1 by simp [L]] using h₆

/-! ## Three actions (§2) -/

abbrev Actions3 := ℝ → ℝ → ℝ → ℝ

/-- Angular average of the quartic part in both three-degree examples. -/
def quartic3 (b c d : ℝ) : Actions3 := fun x y z => b*d*x*z + (b*x - c*y)^2

def H4three (b c d x y z : ℝ) (u v : ℝ) : ℝ :=
  quartic3 b c d x y z + (b*x - c*y) * F x y u v

theorem mean_H4three (b c d x y z : ℝ) :
    angleMean (H4three b c d x y z) = quartic3 b c d x y z := by
  simp (disch := fun_prop) [angleMean, H4three, F, mean_add, mean_mul, mean_const, mean_sin]

/-- The quartic generator for §2, independent of the third angle. -/
def chiThree (b c : ℝ) : Hamiltonian := fun x y u v =>
  (b*x - c*y) * (x/b * cos (2*u) - y/c * cos (2*v))

/-- With both third-angle derivatives zero the full bracket is the active bracket.
The parameter w is the signed third frequency. -/
theorem normalized_four_three {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (d w x y z u v : ℝ) :
    H4three b c d x y z u v +
      bracket (chiThree b c) (fun i j _ _ => b*i - c*j + w*z) x y u v =
      quartic3 b c d x y z := by
  simp (disch := fun_prop) [bracket, chiThree, H4three, F, div_eq_mul_inv]
  field_simp
  ring

def dx (f : Actions3) : Actions3 := fun x y z => deriv (fun t => f t y z) x
def dy (f : Actions3) : Actions3 := fun x y z => deriv (fun t => f x t z) y
def dz (f : Actions3) : Actions3 := fun x y z => deriv (fun t => f x y t) z

/-- Matrix of second partial derivatives in the three actions. -/
def hessian3 (f : Actions3) (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![dx (dx f) x y z, dy (dx f) x y z, dz (dx f) x y z;
     dx (dy f) x y z, dy (dy f) x y z, dz (dy f) x y z;
     dx (dz f) x y z, dy (dz f) x y z, dz (dz f) x y z]

theorem hessian_quartic3 (b c d x y z : ℝ) :
    hessian3 (quartic3 b c d) x y z =
      !![2*b^2, -2*b*c, b*d; -2*b*c, 2*c^2, 0; b*d, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [hessian3, dx, dy, dz, quartic3] <;> ring

theorem det_hessian_quartic3 (b c d x y z : ℝ) :
    (hessian3 (quartic3 b c d) x y z).det = -2 * c^2 * (b*d)^2 := by
  rw [hessian_quartic3, Matrix.det_fin_three]
  simp
  ring

theorem det_hessian_quartic3_ne_zero {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (x y z : ℝ) : (hessian3 (quartic3 b c d) x y z).det ≠ 0 := by
  rw [det_hessian_quartic3]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)

theorem quartic3_no_annihilator {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {w : Fin 3 → ℝ} (hw : (hessian3 (quartic3 b c d) 0 0 0).mulVec w = 0) : w = 0 := by
  apply Matrix.mulVec_injective_of_det_ne_zero (det_hessian_quartic3_ne_zero hb hc hd 0 0 0)
  simpa using hw

def frequencyPair3 (f : Actions3) (p q r x y z : ℝ) : ℝ :=
  p * dx f x y z + q * dy f x y z + r * dz f x y z

theorem frequencyPair3_quartic (b c d p q r x y z : ℝ) :
    frequencyPair3 (quartic3 b c d) p q r x y z =
      2 * (b*x - c*y) * (b*p - c*q) + b*d * (p*z + r*x) := by
  simp (disch := fun_prop) [frequencyPair3, dx, dy, dz, quartic3]
  ring

/-- The action-degree-two coefficient alone excludes a formal annihilator in §2. -/
theorem formal_nondegenerate_three {b c d p q r : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (K : ℕ → Actions3) (h₂ : K 2 = quartic3 b c d)
    (h : ∀ n x y z, frequencyPair3 (K n) p q r x y z = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hp : p = 0 := by
    simpa [h₂, frequencyPair3_quartic, hb.ne', hd.ne'] using h 2 0 0 1
  have hq : q = 0 := by
    simpa [h₂, frequencyPair3_quartic, hp, hc.ne'] using h 2 0 1 0
  refine ⟨hp, hq, ?_⟩
  simpa [h₂, frequencyPair3_quartic, hp, hq, hb.ne', hd.ne'] using h 2 1 0 0

/-! ## Extraction of the homogeneous terms

The indeterminate `X` scales every action, at fixed angles. Substituting `t^2`
for it corresponds to simultaneous scaling of all Cartesian coordinates by `t`.
-/

section Scaling

open Polynomial

/-- A single factor of B after scaling the actions. -/
def scaledFactor (x u : ℝ) : ℝ[X] :=
  1 + C (2*x*sin (2*u)) * X + C (2*x^2*(1+cos (2*u))) * X^2

def factor (x u : ℝ) : ℝ :=
  1 + 2*x^2 + 2*x*sin (2*u) + 2*x^2*cos (2*u)

theorem eval_scaledFactor (x u t : ℝ) :
    (scaledFactor x u).eval t = factor (t*x) u := by
  simp [scaledFactor, factor]
  ring

private theorem mul_coeff_two (p q : ℝ[X]) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp [Finset.sum_range_succ]
  rfl

theorem scaledB_coeffs (x y u v : ℝ) :
    let B := scaledFactor x u * scaledFactor y v
    B.coeff 0 = 1 ∧ B.coeff 1 = F x y u v ∧ B.coeff 2 = B4 x y u v := by
  dsimp
  norm_num [scaledFactor, mul_coeff_two, mul_coeff_one, coeff_X_pow, coeff_X, coeff_one,
    F, B4, -map_add, -map_mul, -map_pow]
  constructor <;> ring

/-- Both two-degree Hamiltonians, with δ equal to zero or one. -/
def original (a δ : ℝ) : Hamiltonian := fun x y u v =>
  L a x y * (factor x u * factor y v) + δ * L a x y ^ 2 * (1 + a*x + y)^7

def scaledTwo (a δ x y u v : ℝ) : ℝ[X] :=
  X * (C (L a x y) * (scaledFactor x u * scaledFactor y v)) +
  X^2 * (C (δ * L a x y ^ 2) * (1 + C (a*x + y) * X)^7)

theorem eval_scaledTwo (a δ x y u v t : ℝ) :
    (scaledTwo a δ x y u v).eval t = original a δ (t*x) (t*y) u v := by
  simp only [scaledTwo, eval_add, eval_mul, eval_X, eval_C, eval_pow, eval_one,
    eval_scaledFactor, original, L]
  rw [show 1 + a * (t*x) + t*y = 1 + (a*x+y)*t by ring]
  ring

private theorem seven_coeff_zero (r : ℝ) : ((1 + C r * X)^7).coeff 0 = 1 := by
  simp [pow_succ]

private theorem seven_coeff_one (r : ℝ) : ((1 + C r * X)^7).coeff 1 = 7*r := by
  norm_num [pow_succ, mul_coeff_one, coeff_one, coeff_X]
  ring

theorem scaledTwo_coeffs (a δ x y u v : ℝ) :
    let P := scaledTwo a δ x y u v
    P.coeff 0 = 0 ∧ P.coeff 1 = H2 a x y u v ∧
      P.coeff 2 = H4 a δ x y u v ∧ P.coeff 3 = H6 a δ x y u v := by
  obtain ⟨h₀, h₁, h₂⟩ := scaledB_coeffs x y u v
  dsimp only [scaledTwo]
  norm_num [coeff_X_pow_mul', coeff_X_mul, h₀, h₁, h₂, seven_coeff_zero, seven_coeff_one,
    H2, H4, LF, H6, -map_add, -map_mul, -map_pow]
  ring

/-- The linear part and the s-dependent correction in §2 scale differently.
Here `γ = 0` gives the original model and `γ = 1` the complete model. -/
def scaledThree (b c d w γ x y z u v : ℝ) : ℝ[X] :=
  let A := C (b*x - c*y) * X + C (b*d*x*z) * X^2
  C (w*z) * X + A * (scaledFactor x u * scaledFactor y v) +
    A^2 * (1 + C (γ * (b*x+c*y)) * X)^7

def originalThree (b c d w γ x y z u v : ℝ) : ℝ :=
  let A := (1+d*z)*b*x - c*y
  w*z + A * (factor x u * factor y v) + A^2 * (1 + γ * (b*x+c*y))^7

theorem eval_scaledThree (b c d w γ x y z u v t : ℝ) :
    (scaledThree b c d w γ x y z u v).eval t =
      originalThree b c d w γ (t*x) (t*y) (t*z) u v := by
  simp only [scaledThree, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one,
    eval_scaledFactor, originalThree]
  rw [show (1+d*(t*z))*b*(t*x)-c*(t*y) = (b*x-c*y)*t + b*d*x*z*t^2 by ring,
    show 1+γ*(b*(t*x)+c*(t*y)) = 1+γ*(b*x+c*y)*t by ring, mul_left_comm w t z,
    mul_comm t (w*z)]

theorem scaledThree_coeffs (b c d w γ x y z u v : ℝ) :
    let P := scaledThree b c d w γ x y z u v
    P.coeff 0 = 0 ∧ P.coeff 1 = b*x - c*y + w*z ∧ P.coeff 2 = H4three b c d x y z u v := by
  obtain ⟨h₀, h₁, _⟩ := scaledB_coeffs x y u v
  dsimp only [scaledThree]
  norm_num [mul_coeff_two, mul_coeff_one, coeff_X, h₀, h₁, seven_coeff_zero,
    H4three, quartic3, sq, -map_add, -map_mul, -map_sub]
  constructor <;> ring

/-- Replace the scaling parameter by its square for Cartesian degree. -/
def cartesian (P : ℝ[X]) : ℝ[X] := expand ℝ 2 P

theorem cartesian_eval (P : ℝ[X]) (r : ℝ) :
    (cartesian P).eval r = P.eval (r^2) := expand_eval 2 P r

theorem cartesian_even (P : ℝ[X]) (n : ℕ) :
    (cartesian P).coeff (2*n) = P.coeff n :=
  coeff_expand_mul' (by decide : 0 < 2) P n

theorem cartesian_odd (P : ℝ[X]) (n : ℕ) :
    (cartesian P).coeff (2*n+1) = 0 := by
  rw [cartesian, coeff_expand (by decide : 0 < 2), ite_eq_right (by omega)]

def homogeneous (a δ : ℝ) (n : ℕ) : Hamiltonian := fun x y u v =>
  (cartesian (scaledTwo a δ x y u v)).coeff n

theorem homogeneous_two (a δ : ℝ) :
    homogeneous a δ 2 = H2 a ∧ homogeneous a δ 4 = H4 a δ ∧
      homogeneous a δ 6 = H6 a δ ∧ (∀ n, homogeneous a δ (2*n+1) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x y u v
    exact (cartesian_even _ 1).trans (scaledTwo_coeffs a δ x y u v).2.1
  · funext x y u v
    exact (cartesian_even _ 2).trans (scaledTwo_coeffs a δ x y u v).2.2.1
  · funext x y u v
    exact (cartesian_even _ 3).trans (scaledTwo_coeffs a δ x y u v).2.2.2
  · intro n
    funext x y u v
    exact cartesian_odd _ n

/-- The degree-six Lie coefficient applied to the actual Cartesian degree components. -/
def transformedSix (a δ : ℝ) : Hamiltonian := fun x y u v =>
  homogeneous a δ 6 x y u v +
    bracket (chi a) (homogeneous a δ 4) x y u v +
    (1/2) * bracket (chi a) (bracket (chi a) (homogeneous a δ 2)) x y u v

theorem transformedSix_eq (a δ : ℝ) : transformedSix a δ = lieSix a δ := by
  obtain ⟨h₂, h₄, h₆, _⟩ := homogeneous_two a δ
  unfold transformedSix
  rw [h₂, h₄, h₆]
  rfl

theorem homogeneous_normal_form (ha : 0 < a) (δ x y u v : ℝ) :
    homogeneous a δ 2 x y u v = L a x y ∧
    homogeneous a δ 4 x y u v + bracket (chi a) (homogeneous a δ 2) x y u v =
      δ * L a x y ^ 2 ∧
    angleMean (transformedSix a δ x y) =
      L a x y ^ 2 * (-2*(x/a-y) + 7*δ*(a*x+y)) := by
  obtain ⟨h₂, h₄, _, _⟩ := homogeneous_two a δ
  rw [h₂, h₄, transformedSix_eq]
  exact ⟨rfl, lie_four ha δ x y u v, mean_lieSix ha δ x y⟩

/-- Hessian of the angular mean of the actual Cartesian quartic coefficient. -/
theorem det_hessian_mean_three (b c d w γ : ℝ) :
    (hessian3 (fun x y z => angleMean fun u v =>
      (cartesian (scaledThree b c d w γ x y z u v)).coeff 4) 0 0 0).det =
        -2 * c^2 * (b*d)^2 := by
  have he (x y z u v : ℝ) :
      (cartesian (scaledThree b c d w γ x y z u v)).coeff 4 = H4three b c d x y z u v :=
    (cartesian_even _ 2).trans (scaledThree_coeffs b c d w γ x y z u v).2.2
  have hm (x y z : ℝ) : angleMean (fun u v =>
      (cartesian (scaledThree b c d w γ x y z u v)).coeff 4) = quartic3 b c d x y z := by
    simp_rw [he]
    exact mean_H4three b c d x y z
  simp_rw [hm]
  exact det_hessian_quartic3 b c d 0 0 0

/-! ## Coefficients of the formal Lie series

Index terms by action degree minus one. The bracket then adds indices.
In particular the quartic generator raises the index by one, the sextic
generator by two. The formal exponential has a finite sum at each index.
-/

def Scales (n : ℕ) (P : Hamiltonian) : Prop :=
  ∀ c : ℝ, c ≠ 0 → ∀ x y u v, P (c*x) (c*y) u v = c^n * P x y u v

def Graded (K : ℕ → Hamiltonian) : Prop := ∀ n, Scales (n+1) (K n)

private theorem deriv_scaling {c : ℝ} (hc : c ≠ 0) (n : ℕ) (f g : ℝ → ℝ)
    (h : ∀ t, f (c*t) = c^(n+1) * g t) (x : ℝ) :
    deriv f (c*x) = c^n * deriv g x := by
  have hd : deriv (fun t => f (c*t)) x = deriv (fun t => c^(n+1) * g t) x :=
    congrArg (fun k : ℝ → ℝ => deriv k x) (funext h)
  rw [deriv_comp_mul_left, smul_eq_mul, deriv_const_mul_field, pow_succ, mul_comm (c^n),
    mul_assoc] at hd
  exact mul_left_cancel₀ hc hd

theorem Scales.bracket {m n : ℕ} {P Q : Hamiltonian}
    (hP : Scales (m+1) P) (hQ : Scales (n+1) Q) :
    Scales (m+n+1) (bracket P Q) := by
  intro c hc x y u v
  have act (R : Hamiltonian) (j : ℕ) (hR : Scales (j+1) R) :
      deriv (fun t => R t (c*y) u v) (c*x) = c^j * deriv (fun t => R t y u v) x ∧
      deriv (fun t => R (c*x) t u v) (c*y) = c^j * deriv (fun t => R x t u v) y :=
    ⟨deriv_scaling hc j _ _ (fun t => hR c hc t y u v) x,
     deriv_scaling hc j _ _ (fun t => hR c hc x t u v) y⟩
  obtain ⟨hp₁,hp₂⟩ := act P m hP
  obtain ⟨hq₁,hq₂⟩ := act Q n hQ
  unfold Elliptic.Normal.bracket
  rw [hp₁, hp₂, hq₁, hq₂]
  simp only [hP c hc, hQ c hc, deriv_const_mul_field]
  ring

theorem scales_chi (a : ℝ) : Scales 2 (chi a) := by
  intro c _ x y u v
  unfold chi L G
  ring

theorem scales_eta (a δ : ℝ) : Scales 3 (eta a δ) := by
  intro c _ x y u v
  unfold eta L G
  ring

def actionParts (a δ : ℝ) (n : ℕ) : Hamiltonian := homogeneous a δ (2*(n+1))

private theorem coeff_rescale (P : ℝ[X]) (c : ℝ) (n : ℕ) :
    (P.comp (C c * X)).coeff n = c^n * P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial k b =>
    rw [← C_mul_X_pow_eq_monomial, C_mul_comp, X_pow_comp, mul_pow, ← map_pow,
      coeff_C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split <;> simp_all [mul_comm]

theorem actionParts_graded (a δ : ℝ) : Graded (actionParts a δ) := by
  intro n c _ x y u v
  have he : scaledTwo a δ (c*x) (c*y) u v =
      (scaledTwo a δ x y u v).comp (C c * X) := by
    apply Polynomial.funext
    intro t
    rw [eval_scaledTwo, eval_comp, eval_mul, eval_C, eval_X, eval_scaledTwo]
    rw [mul_comm c t, mul_assoc t c x, mul_assoc t c y]
  unfold actionParts homogeneous
  rw [cartesian_even, cartesian_even, he, coeff_rescale]

def adIter (U P : Hamiltonian) : ℕ → Hamiltonian
  | 0 => P
  | k+1 => bracket U (adIter U P k)

theorem scales_adIter {d n : ℕ} {U P : Hamiltonian} (hU : Scales (d+1) U)
    (hP : Scales (n+1) P) (k : ℕ) : Scales (k*d+n+1) (adIter U P k) := by
  induction k with
  | zero => simpa [adIter] using hP
  | succ k ih =>
    rw [adIter, Nat.succ_mul, show k*d+d+n+1 = d+(k*d+n)+1 by omega]
    exact hU.bracket ih

/-- For a generator of action degree d+1, d positive. -/
def expAd (d : ℕ) (U : Hamiltonian) (K : ℕ → Hamiltonian) (n : ℕ) : Hamiltonian :=
  fun x y u v => ∑ k ∈ Finset.range (n/d+1),
    adIter U (K (n-k*d)) k x y u v / (k.factorial : ℝ)

theorem expAd_graded {d : ℕ} {U : Hamiltonian} {K : ℕ → Hamiltonian}
    (hd : 0 < d) (hU : Scales (d+1) U) (hK : Graded K) : Graded (expAd d U K) := by
  intro n c hc x y u v
  unfold expAd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd : k*d ≤ n := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [scales_adIter hU (hK (n-k*d)) k c hc, Nat.add_sub_of_le hkd, mul_div_assoc]

theorem expAd_zero (d : ℕ) (U : Hamiltonian) (K : ℕ → Hamiltonian) :
    expAd d U K 0 = K 0 := by
  funext x y u v
  simp [expAd, adIter]

theorem expAd_one_four (U : Hamiltonian) (K : ℕ → Hamiltonian) (x y u v : ℝ) :
    expAd 1 U K 1 x y u v = K 1 x y u v + bracket U (K 0) x y u v := by
  norm_num [expAd, Finset.sum_range_succ, adIter, Nat.factorial]

theorem expAd_chi_six (a δ : ℝ) :
    expAd 1 (chi a) (actionParts a δ) 2 = lieSix a δ := by
  rw [← transformedSix_eq]
  funext x y u v
  norm_num [expAd, Finset.sum_range_succ, adIter, Nat.factorial, actionParts, transformedSix]
  ring

theorem expAd_two_four (U : Hamiltonian) (K : ℕ → Hamiltonian) :
    expAd 2 U K 1 = K 1 := by
  funext x y u v
  norm_num [expAd, adIter]

theorem expAd_two_six (U : Hamiltonian) (K : ℕ → Hamiltonian) (x y u v : ℝ) :
    expAd 2 U K 2 x y u v = K 2 x y u v + bracket U (K 0) x y u v := by
  norm_num [expAd, Finset.sum_range_succ, adIter, Nat.factorial]

/-- Successive quartic and sextic Lie transformations of the actual input coefficients. -/
def normalized (a δ : ℝ) : ℕ → Hamiltonian :=
  expAd 2 (eta a δ) (expAd 1 (chi a) (actionParts a δ))

theorem normalized_graded (a δ : ℝ) : Graded (normalized a δ) :=
  expAd_graded (by decide : 0 < 2) (scales_eta a δ)
    (expAd_graded (by decide : 0 < 1) (scales_chi a) (actionParts_graded a δ))

theorem normalized_coeffs (ha : 0 < a) (hres : a^2 ≠ 1) (δ : ℝ) :
    normalized a δ 0 = H2 a ∧ normalized a δ 1 = (fun x y _ _ => δ * L a x y ^ 2) ∧
      normalized a δ 2 = (fun x y _ _ => Z6 a δ x y) := by
  obtain ⟨h₂, h₄, _, _⟩ := homogeneous_two a δ
  have h₀ : actionParts a δ 0 = H2 a := h₂
  have h₁ : actionParts a δ 1 = H4 a δ := h₄
  unfold normalized
  refine ⟨by rw [expAd_zero, expAd_zero, h₀], ?_, ?_⟩
  · funext x y u v
    rw [expAd_two_four, expAd_one_four, h₀, h₁]
    exact lie_four ha δ x y u v
  · funext x y u v
    rw [expAd_two_six, expAd_zero, expAd_chi_six, h₀]
    exact normalized_six ha hres δ x y u v

/-- Later transformations of Cartesian degree at least eight leave the
three computed coefficients unchanged. -/
theorem expAd_of_lt {d n : ℕ} (h : n < d) (U : Hamiltonian) (K : ℕ → Hamiltonian) :
    expAd d U K n = K n := by
  funext x y u v
  simp [expAd, Nat.div_eq_of_lt h, adIter]

/-- Test the degree-one and degree-three terms of a formal normal form
against the computed coefficients. All higher terms are free. -/
theorem lie_series_nondegenerate {δ p q : ℝ} (ha : 0 < a) (hne : a^2 ≠ 1/(1+7*δ))
    (K : ℕ → ℝ → ℝ → ℝ)
    (h₁ : ∀ x y, K 1 x y = angleMean (actionParts a δ 0 x y))
    (h₃ : ∀ x y, K 3 x y = angleMean (expAd 1 (chi a) (actionParts a δ) 2 x y))
    (h : ∀ n x y, frequencyPair (K n) p q x y = 0) : p = 0 ∧ q = 0 := by
  refine formal_nondegenerate ha hne K ?_ ?_ h
  · have h₀ : actionParts a δ 0 = H2 a := (homogeneous_two a δ).1
    funext x y
    rw [h₁, h₀]
    simp only [angleMean, H2, mean_const]
  · funext x y
    rw [h₃, expAd_chi_six, mean_lieSix ha]

end Scaling

/-! ## Cartesian realizations

For each degree of freedom the two Boolean indices specify q and p, respectively.
The three quadratic polynomials evaluate to I, I sin(2θ), I cos(2θ).
No division by an action is involved, even on the axes.
-/

open MvPolynomial

abbrev Coord := Fin 2 × Bool
abbrev CartPoly := MvPolynomial Coord ℝ

def polar (r θ : Fin 2 → ℝ) (k : Coord) : ℝ :=
  if k.2 then -(r k.1 * sin (θ k.1)) else r k.1 * cos (θ k.1)

def actionPoly (j : Fin 2) : CartPoly :=
  C (1/2 : ℝ) * (X (j, false)^2 + X (j, true)^2)

def sinPoly (j : Fin 2) : CartPoly := -X (j, false) * X (j, true)

def cosPoly (j : Fin 2) : CartPoly :=
  C (1/2 : ℝ) * (X (j, false)^2 - X (j, true)^2)

theorem eval_actionPoly (r θ : Fin 2 → ℝ) (j : Fin 2) :
    eval (polar r θ) (actionPoly j) = r j ^ 2 / 2 := by
  simp [actionPoly, polar]
  linear_combination (r j ^ 2 / 2) * Real.sin_sq_add_cos_sq (θ j)

theorem eval_sinPoly (r θ : Fin 2 → ℝ) (j : Fin 2) :
    eval (polar r θ) (sinPoly j) = (r j ^ 2 / 2) * sin (2 * θ j) := by
  simp [sinPoly, polar, Real.sin_two_mul]
  ring

theorem eval_cosPoly (r θ : Fin 2 → ℝ) (j : Fin 2) :
    eval (polar r θ) (cosPoly j) = (r j ^ 2 / 2) * cos (2 * θ j) := by
  simp [cosPoly, polar, Real.cos_two_mul]
  linear_combination -(r j ^ 2 / 2) * Real.sin_sq_add_cos_sq (θ j)

def factorPoly (j : Fin 2) : CartPoly :=
  1 + 2 * actionPoly j ^ 2 + 2 * sinPoly j + 2 * actionPoly j * cosPoly j

theorem eval_factorPoly (r θ : Fin 2 → ℝ) (j : Fin 2) :
    eval (polar r θ) (factorPoly j) = factor (r j ^ 2 / 2) (θ j) := by
  simp [factorPoly, eval_actionPoly, eval_sinPoly, eval_cosPoly, factor]
  ring

/-- Cartesian formula in §2 with z = q - ip. -/
theorem factorPoly_eq (s : Coord → ℝ) (j : Fin 2) :
    let z : ℂ := (s (j, false) : ℂ) - Complex.I * s (j, true)
    let I := (s (j, false)^2 + s (j, true)^2) / 2
    eval s (factorPoly j) = 1 + 2*I^2 + (z^2).im + I * (z^2).re := by
  simp [factorPoly, actionPoly, sinPoly, cosPoly, sq]
  ring

def LPoly (a : ℝ) : CartPoly := C a * actionPoly 0 - actionPoly 1

theorem eval_LPoly (r θ : Fin 2 → ℝ) (a : ℝ) :
    eval (polar r θ) (LPoly a) = L a (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) := by
  simp [LPoly, L, eval_actionPoly]

def originalPoly (a δ : ℝ) : CartPoly :=
  LPoly a * (factorPoly 0 * factorPoly 1) +
    C δ * LPoly a ^ 2 * (1 + C a * actionPoly 0 + actionPoly 1)^7

theorem eval_originalPoly (r θ : Fin 2 → ℝ) (a δ : ℝ) :
    eval (polar r θ) (originalPoly a δ) =
      original a δ (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  simp [originalPoly, eval_LPoly, eval_factorPoly, eval_actionPoly, original]

def GPoly (a : ℝ) : CartPoly := C (1/a) * cosPoly 0 - cosPoly 1

theorem eval_GPoly (r θ : Fin 2 → ℝ) (a : ℝ) :
    eval (polar r θ) (GPoly a) = G a (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  simp [GPoly, eval_cosPoly, G, div_eq_mul_inv]
  ring

def chiPoly (a : ℝ) : CartPoly := LPoly a * GPoly a

theorem eval_chiPoly (r θ : Fin 2 → ℝ) (a : ℝ) :
    eval (polar r θ) (chiPoly a) = chi a (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  simp [chiPoly, eval_LPoly, eval_GPoly, chi]

def etaPoly (a δ : ℝ) : CartPoly :=
  -LPoly a * (C (1/a) * actionPoly 0 * sinPoly 0 - actionPoly 1 * sinPoly 1 +
    C ((a + 1/a) / (a^2-1)) *
      (C a * sinPoly 0 * cosPoly 1 + cosPoly 0 * sinPoly 1)) -
  C (2*δ) * LPoly a ^ 2 * GPoly a

theorem eval_etaPoly (r θ : Fin 2 → ℝ) (a δ : ℝ) :
    eval (polar r θ) (etaPoly a δ) = eta a δ (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  simp only [etaPoly, map_sub, map_mul, map_add, map_pow, map_neg, eval_C, eval_LPoly,
    eval_GPoly, eval_actionPoly, eval_sinPoly, eval_cosPoly, eta, div_eq_mul_inv]
  ring

/-- The scale used for coefficient extraction is precisely joint Cartesian scaling. -/
theorem eval_scaled_cartesian (r θ : Fin 2 → ℝ) (a δ t : ℝ) :
    eval (fun k => t * polar r θ k) (originalPoly a δ) =
      (cartesian (scaledTwo a δ (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1))).eval t := by
  have hs : (fun k => t * polar r θ k) = polar (fun i => t * r i) θ := by
    funext k
    unfold polar
    split <;> ring
  rw [hs, eval_originalPoly, cartesian_eval, eval_scaledTwo,
    show (t * r 0)^2 / 2 = t^2 * (r 0 ^ 2 / 2) by ring,
    show (t * r 1)^2 / 2 = t^2 * (r 1 ^ 2 / 2) by ring]

theorem actionPoly_homogeneous (j : Fin 2) : (actionPoly j).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (R := ℝ) (j, false) 2).add (isHomogeneous_X_pow (j, true) 2)).C_mul _

theorem sinPoly_homogeneous (j : Fin 2) : (sinPoly j).IsHomogeneous 2 :=
  (isHomogeneous_X ℝ (j, false)).neg.mul (isHomogeneous_X ℝ (j, true))

theorem cosPoly_homogeneous (j : Fin 2) : (cosPoly j).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (R := ℝ) (j, false) 2).sub (isHomogeneous_X_pow (j, true) 2)).C_mul _

theorem LPoly_homogeneous (a : ℝ) : (LPoly a).IsHomogeneous 2 :=
  ((actionPoly_homogeneous 0).C_mul a).sub (actionPoly_homogeneous 1)

theorem GPoly_homogeneous (a : ℝ) : (GPoly a).IsHomogeneous 2 :=
  ((cosPoly_homogeneous 0).C_mul (1/a)).sub (cosPoly_homogeneous 1)

theorem chiPoly_homogeneous (a : ℝ) : (chiPoly a).IsHomogeneous 4 :=
  (LPoly_homogeneous a).mul (GPoly_homogeneous a)

theorem etaPoly_homogeneous (a δ : ℝ) : (etaPoly a δ).IsHomogeneous 6 := by
  have hs := (((actionPoly_homogeneous 0).C_mul (1/a)).mul (sinPoly_homogeneous 0)).sub
    ((actionPoly_homogeneous 1).mul (sinPoly_homogeneous 1))
  have hm := (((sinPoly_homogeneous 0).C_mul a).mul (cosPoly_homogeneous 1)).add
    ((cosPoly_homogeneous 0).mul (sinPoly_homogeneous 1))
  exact ((LPoly_homogeneous a).neg.mul (hs.add (hm.C_mul ((a + 1/a)/(a^2-1))))).sub
    ((((LPoly_homogeneous a).pow 2).C_mul (2*δ)).mul (GPoly_homogeneous a))

end Elliptic.Normal
