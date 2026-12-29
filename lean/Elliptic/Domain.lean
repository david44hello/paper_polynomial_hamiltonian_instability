module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Iterate
@[expose] public section
noncomputable section
namespace Elliptic

/-- One-turn estimates are used only while the orbit is in the larger complex
box. The initial point has half the available margin in each coordinate. -/
theorem iterate_in_domain (m : ℕ) (x y : ℕ → ℂ) (v : ℂ) (a : ℝ) (F : ℂ → ℂ)
    (h E d r : ℝ) (hh : 0 < h) (hE : 0 ≤ E) (hd : 0 < d) (_hr : 0 < r)
    (hm : (m:ℝ)*h^2 ≤ 2) (he : 2*E*h < min (d/4) (r/2))
    (h0 : |(x 0).im| < d/2) (h1 : ‖y 0 - v‖ < r/2)
    (hf : ∀ w : ℂ, ‖w - v‖ < r → |(F w).im| ≤ d/8)
    (turn : ∀ n < m, |(x n).im| < d → ‖y n - v‖ < r →
      ‖y (n+1) - y n‖ ≤ E*h^3 ∧
      ‖x (n+1) - x n - (a:ℂ) - (h:ℂ)^2 * F (y n)‖ ≤ E*h^3) :
    ∀ n ≤ m, |(x n).im| < d ∧ ‖y n - v‖ < r := by
  let B := E*h^3
  have bound (n : ℕ) (hn : n ≤ m) :
      (n:ℝ)*B ≤ 2*E*h ∧ (n:ℝ)*h^2 ≤ 2 := by
    have hn' : (n:ℝ)*h^2 ≤ 2 := (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hn) (sq_nonneg h)).trans hm
    refine ⟨?_,hn'⟩
    unfold B
    linarith [mul_le_mul_of_nonneg_right hn' (mul_nonneg hE hh.le)]
  have inside (n : ℕ) (hn : n ≤ m)
      (hxn : |(x n).im| ≤ |(x 0).im| + n*(B+h^2*(d/8)))
      (hyn : ‖y n - v‖ ≤ ‖y 0 - v‖ + n*B) :
      |(x n).im| < d ∧ ‖y n - v‖ < r := by
    obtain ⟨b₁,b₂⟩ := bound n hn
    obtain ⟨e₁,e₂⟩ := lt_min_iff.mp he
    constructor
    · linarith [mul_le_mul_of_nonneg_right b₂ hd.le]
    · linarith
  have estimates (n : ℕ) (hn : n ≤ m) :
      |(x n).im| ≤ |(x 0).im| + n*(B+h^2*(d/8)) ∧
      ‖y n - v‖ ≤ ‖y 0 - v‖ + n*B := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ex,ey⟩ := ih (by omega)
      obtain ⟨hx,hy⟩ := inside n (by omega) ex ey
      obtain ⟨ty,tx⟩ := turn n hn hx hy
      push_cast
      constructor
      · have him := (Complex.abs_im_le_norm _).trans tx
        rw [← Complex.ofReal_pow] at him
        simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero] at him
        obtain ⟨l,u⟩ := abs_le.mp him
        have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hf _ hy)).1 (sq_nonneg h)
        have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hf _ hy)).2 (sq_nonneg h)
        unfold B at *
        exact abs_le.mpr ⟨by linarith [(abs_le.mp ex).1],by linarith [(abs_le.mp ex).2]⟩
      · have tri := dist_triangle (y (n+1)) (y n) v
        simp only [dist_eq_norm] at tri
        change ‖y (n+1) - y n‖ ≤ B at ty
        linarith
  intro n hn
  exact inside n hn (estimates n hn).1 (estimates n hn).2

end Elliptic
