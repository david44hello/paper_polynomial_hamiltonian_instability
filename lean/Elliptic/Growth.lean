module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Basic
@[expose] public section
noncomputable section
namespace Elliptic

namespace Growth

/-- The quadratic energy controls the product of the linear action form and
any derivative bounded by a fourth power of the weighted action. -/
theorem action_speed_bound {R b L h d M : ℝ} (hr : 1 ≤ R) (hm : 1 ≤ M)
    (hb : 0 < b) (hbu : b ≤ M * R^4)
    (he : L*b + R^7*L^2 = h) (he' : |h| ≤ M)
    (hd : |d| ≤ M * R^4) :
    |L*d| ≤ 2*M^2 * R := by
  have hr0 : 0 < R := by linarith
  have hm0 : 0 < M := by linarith
  let X := |L| * R^3
  have hx : X^2 ≤ M + M*X := by
    apply le_of_mul_le_mul_right _ hr0
    calc
      X^2 * R = R^7 * L^2 := by unfold X; rw [mul_pow,sq_abs]; ring
      _ = h - L*b := by linarith
      _ ≤ |h| + |L| * b := by
        have := neg_le_abs (L*b)
        rw [abs_mul, abs_of_pos hb] at this
        linarith [le_abs_self h]
      _ ≤ M*R + |L| * (M*R^4) := by
        gcongr
        exact he'.trans (le_mul_of_one_le_right hm0.le hr)
      _ = (M + M*X)*R := by unfold X; ring
  have hxl : X ≤ 2*M := by
    by_contra! hu
    nlinarith [mul_pos (show 0 < X - 2*M by linarith) (show 0 < X by linarith)]
  rw [abs_mul]
  calc
    _ ≤ |L| * (M*R^4) := mul_le_mul_of_nonneg_left hd (abs_nonneg L)
    _ = X * (M*R) := by unfold X; ring
    _ ≤ 2*M * (M*R) := by gcongr
    _ = _ := by ring

/-- The derivative of a single factor along the action's rotation. -/
def turn (x : ℝ × ℝ) : ℝ :=
  2*(x.2^2-x.1^2) - 4*act x*x.1*x.2

theorem one_factor {S : ℝ} (hs : 1 ≤ S) (x : ℝ × ℝ) (hx : act x ≤ S) :
    factor x ≤ 8*S^2 ∧ |turn x| ≤ 8*S^2 := by
  have h1 : |x.1 * x.2| ≤ act x := by
    rw [abs_le]; unfold act
    constructor <;> nlinarith [sq_nonneg (x.1-x.2), sq_nonneg (x.1+x.2)]
  have h2 : |x.2^2 - x.1^2| ≤ 2*act x := by
    rw [abs_le]; unfold act
    constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  have h3 := act_nonneg x
  obtain ⟨lo,hi⟩ := abs_le.mp h1
  obtain ⟨lo',hi'⟩ := abs_le.mp h2
  have hm := mul_le_mul_of_nonneg_left hi h3
  have hm' := mul_le_mul_of_nonneg_left lo h3
  have ht := mul_le_mul_of_nonneg_left lo' h3
  unfold factor turn
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

def angular (x y : ℝ × ℝ) : ℝ := 2*(turn x * factor y + factor x * turn y)

theorem two_factors {S : ℝ} (hs : 1 ≤ S) (x y : ℝ × ℝ) (hx : act x ≤ S) (hy : act y ≤ S) :
    factor x * factor y ≤ 256*S^4 ∧ |angular x y| ≤ 256*S^4 := by
  obtain ⟨x₁,x₂⟩ := one_factor hs x hx
  obtain ⟨y₁,y₂⟩ := one_factor hs y hy
  have xp := factor_pos x
  have yp := factor_pos y
  constructor
  · calc
      _ ≤ (8*S^2)*(8*S^2) := by gcongr
      _ = 64*S^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  · unfold angular
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*(|turn x * factor y| + |factor x * turn y|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ 2*((8*S^2)*(8*S^2) + (8*S^2)*(8*S^2)) := by
        rw [abs_mul,abs_mul,abs_of_pos xp,abs_of_pos yp]
        gcongr
      _ = _ := by ring

/-- A single constant works on the whole energy surface, regardless of L. -/
theorem uniform {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x y : ℝ × ℝ) (L : ℝ),
      L * (factor x * factor y) + (1 + a * act x + b * act y)^7 * L^2 = h →
      |L * angular x y| ≤ K * (1 + 2*act x + 2*act y) := by
  let P := 1 + a⁻¹ + b⁻¹
  have hp : 1 ≤ P := by unfold P; linarith [inv_pos.mpr ha, inv_pos.mpr hb]
  let M := 1 + |h| + 256*P^4
  have hm : 1 ≤ M := by unfold M; linarith [abs_nonneg h, show 0 ≤ P^4 by positivity]
  refine ⟨2*M^2*(1+a+b), by positivity, ?_⟩
  intro x y L he
  have hx := act_nonneg x
  have hy := act_nonneg y
  let R := 1 + a*act x + b*act y
  have hr : 1 ≤ R := by unfold R; nlinarith
  have hr' : 0 < R := by linarith
  have hx' : act x ≤ P*R := by
    have : a⁻¹ ≤ P := by unfold P; linarith [inv_pos.mpr hb]
    exact (show act x ≤ a⁻¹*R by rw [le_inv_mul_iff₀ ha]; unfold R; nlinarith).trans
      (mul_le_mul_of_nonneg_right this hr'.le)
  have hy' : act y ≤ P*R := by
    have : b⁻¹ ≤ P := by unfold P; linarith [inv_pos.mpr ha]
    exact (show act y ≤ b⁻¹*R by rw [le_inv_mul_iff₀ hb]; unfold R; nlinarith).trans
      (mul_le_mul_of_nonneg_right this hr'.le)
  obtain ⟨ub,ud⟩ := two_factors (one_le_mul_of_one_le_of_one_le hp hr) x y hx' hy'
  have hc : 256*(P*R)^4 ≤ M*R^4 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith [abs_nonneg h]) (by positivity)
  refine (action_speed_bound hr hm (mul_pos (factor_pos x) (factor_pos y)) (ub.trans hc)
    he (by unfold M; linarith [show 0 ≤ P^4 by positivity]) (ud.trans hc)).trans ?_
  rw [mul_assoc (2*M^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold R
  linarith only [ha,hb,hx,hy,mul_nonneg ha.le hx,mul_nonneg hb.le hy,
    mul_nonneg ha.le hy,mul_nonneg hb.le hx]

end Growth
end Elliptic
