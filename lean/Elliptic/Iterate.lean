module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
@[expose] public section
noncomputable section
namespace Elliptic

theorem iterate_estimate (m : ℕ) (x y : ℕ → ℂ) (a : ℂ) (F : ℂ → ℂ)
    (h E K : ℝ) (hh : 0 < h) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hy : ∀ n < m, ‖y (n+1) - y n‖ ≤ E*h^3)
    (hx : ∀ n < m, ‖x (n+1) - x n - a - (h : ℂ)^2 * F (y n)‖ ≤ E*h^3)
    (hf : ∀ n < m, ‖F (y n) - F (y 0)‖ ≤ K * ‖y n - y 0‖)
    (hm : |(m:ℝ)*h^2 - 1| ≤ h^2) (hu : h ≤ 1) :
    ‖y m - y 0‖ ≤ 2*E*h ∧
    ‖x m - x 0 - (m:ℂ)*a - F (y 0)‖ ≤
      (2*E + 4*K*E + ‖F (y 0)‖)*h := by
  have hmh : (m:ℝ)*h^2 ≤ 2 := by nlinarith [(abs_le.mp hm).2]
  have hm3 : (m:ℝ)*h^3 ≤ 2*h := by nlinarith [mul_le_mul_of_nonneg_right hmh hh.le]
  have yd (n : ℕ) (hn : n ≤ m) : ‖y n - y 0‖ ≤ n * (E*h^3) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have tri := dist_triangle (y (n+1)) (y n) (y 0)
      simp only [dist_eq_norm] at tri
      linarith [hy n hn, ih (by omega)]
  have yu (n : ℕ) (hn : n ≤ m) : ‖y n - y 0‖ ≤ 2*E*h := by
    calc
      _ ≤ n * (E*h^3) := yd n hn
      _ ≤ m * (E*h^3) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hm3 hE]
  let A := a + (h : ℂ)^2 * F (y 0)
  let B := E+2*K*E
  have hB : 0 ≤ B := by unfold B; positivity
  have xs (n : ℕ) (hn : n < m) : ‖x (n+1) - x n - A‖ ≤ B*h^3 := by
    have hfk := (hf n hn).trans (mul_le_mul_of_nonneg_left (yu n hn.le) hK)
    calc
      _ = ‖(x (n+1) - x n - a - (h : ℂ)^2 * F (y n)) +
          (h : ℂ)^2 * (F (y n) - F (y 0))‖ := by unfold A; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ E*h^3 + h^2 * (K*(2*E*h)) := by
        rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        exact add_le_add (hx _ hn) (mul_le_mul_of_nonneg_left hfk (sq_nonneg _))
      _ = _ := by unfold B; ring
  have xd (n : ℕ) (hn : n ≤ m) : ‖x n - x 0 - (n:ℂ)*A‖ ≤ n * (B*h^3) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      calc
        _ = ‖(x n - x 0 - (n:ℂ)*A) + (x (n+1) - x n - A)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by linarith [ih (by omega),xs n hn]
  refine ⟨yu m le_rfl,?_⟩
  calc
    _ = ‖(x m - x 0 - (m:ℂ)*A) +
        (((m:ℝ)*h^2-1 : ℝ) : ℂ)*F (y 0)‖ := by unfold A; push_cast; congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ m*(B*h^3) + h^2*‖F (y 0)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add (xd m le_rfl) (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    _ ≤ 2*h*B + h*‖F (y 0)‖ := by
      have hsq : h^2 ≤ h := by nlinarith
      linarith [mul_le_mul_of_nonneg_right hm3 hB,
        mul_le_mul_of_nonneg_right hsq (norm_nonneg (F (y 0)))]
    _ = _ := by unfold B; ring

theorem ceiling_bound {h : ℝ} (hh : 0 < h) :
    |(⌈(h^2)⁻¹⌉₊ : ℝ)*h^2 - 1| ≤ h^2 := by
  have hd : 0 < h^2 := by positivity
  have hl := mul_le_mul_of_nonneg_right (Nat.le_ceil (h^2)⁻¹) hd.le
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hd.le)) hd
  rw [inv_mul_cancel₀ hd.ne'] at hl
  rw [add_mul,inv_mul_cancel₀ hd.ne'] at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Elliptic
