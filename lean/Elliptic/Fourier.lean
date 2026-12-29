module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Approx
public import Elliptic.Twist

/-!
# Analytic Fourier division in §4

The angles here are the original angles, so that the reciprocal factors
have only even harmonics. The sign of the homological operator is that of
the bracket with the linear Hamiltonian in its first slot.

* `weighted_loss` and `weighted_derivative_loss` start with a pointwise
  exponential bound. `Normal.homological` solves the equation on the strip.
* `divisions_of_not_exceptional` supplies both divisions for the paper's W
  and either choice of C. `Divisions.first_equation` and
  `Divisions.second_equation` express them with function derivatives.
* `Divisions.first_analytic` and `Divisions.second_analytic` give joint
  complex analyticity. `first_real`, `second_real` and `series_periods`
  identify periodic real Hamiltonians on the real slice.
* `Divisions.mean_bracket`, `Divisions.spectral_sum` and `Divisions.Z`
  identify the mean and normal coefficient using the angular integrals
  in `Elliptic.Twist`. No changes of variables by flows are assumed here.
-/

@[expose] public section
noncomputable section

namespace Elliptic.Fourier
open Set Filter Metric
open scoped Topology Real ComplexConjugate

abbrev Mode := ℤ × ℤ
abbrev V := ℂ × ℂ
abbrev Coeff := Mode → V → ℂ

def length (k : Mode) : ℝ := |(k.1 : ℝ)| + |(k.2 : ℝ)|
def divisor (a : ℝ) (k : Mode) : ℝ := k.1 * a - k.2

def Lower (a D : ℝ) : Prop :=
  ∀ k : Mode, k ≠ 0 → Real.exp (-D * length k) ≤ |divisor a k|

variable {a D r s : ℝ} {U U' : Set V} {f g : Coeff} {x θ : V}

theorem exists_lower (ha : ¬ Exceptional a) : ∃ D, 0 < D ∧ Lower a D :=
  small_divisor_lower_bound_pair ha

theorem Lower.ne (h : Lower a D) {k : Mode} (hk : k ≠ 0) : divisor a k ≠ 0 :=
  abs_pos.mp ((Real.exp_pos _).trans_le (h k hk))

theorem length_nonneg (k : Mode) : 0 ≤ length k :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem length_add (k l : Mode) : length (k + l) ≤ length k + length l := by
  simp only [length, Prod.fst_add, Prod.snd_add, Int.cast_add]
  linarith [abs_add_le (k.1 : ℝ) l.1, abs_add_le (k.2 : ℝ) l.2]

theorem summable_exp_length (hs : 0 < s) :
    Summable (fun k : Mode => Real.exp (-s * length k)) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-s)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hi : Summable (fun j : ℤ => Real.exp (-s * |(j : ℝ)|)) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa only [Int.cast_natCast, Nat.abs_cast, mul_comm (-s), Real.exp_natCast_mul] using h
    · convert! (summable_nat_add_iff 1).mpr h using 1
      ext n
      rw [Int.cast_neg, abs_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), mul_comm, ← Nat.cast_succ,
        Real.exp_natCast_mul]
  simpa only [length, mul_add, Real.exp_add] using
    hi.mul_of_nonneg hi (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

/-- Summable weighted majorants uniform on the action domain. -/
def Weighted (U : Set V) (r : ℝ) (f : Coeff) : Prop :=
  ∃ u : Mode → ℝ, Summable u ∧ 0 ≤ u ∧
    ∀ k x, x ∈ U → ‖f k x‖ * Real.exp (r * length k) ≤ u k

structure Normal (U : Set V) (r : ℝ) (f : Coeff) : Prop where
  weighted : Weighted U r f
  diff : ∀ k x, x ∈ U → DifferentiableAt ℂ (f k) x

theorem Weighted.summable (hf : Weighted U r f) (hx : x ∈ U) :
    Summable (fun k => ‖f k x‖ * Real.exp (r * length k)) := by
  obtain ⟨_, hu, _, hb⟩ := hf
  exact hu.of_nonneg_of_le (fun _ => by positivity) (fun k => hb k x hx)

theorem weighted_of_decay {M : ℝ} (hM : 0 ≤ M) (hs : s < r)
    (h : ∀ k x, x ∈ U → ‖f k x‖ ≤ M * Real.exp (-r * length k)) : Weighted U s f := by
  refine ⟨_, (summable_exp_length (sub_pos.mpr hs)).mul_left M,
    fun _ => by dsimp; positivity, fun k x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h k x hx) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem Normal.mono (hf : Normal U r f) (hU : U' ⊆ U) (hs : s ≤ r) : Normal U' s f := by
  obtain ⟨u, hu, hp, hb⟩ := hf.weighted
  refine ⟨⟨u, hu, hp, fun k x hx => ?_⟩, fun k x hx => hf.diff k x (hU hx)⟩
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hs (length_nonneg k))) (norm_nonneg _)).trans (hb k x (hU hx))

/-- Normalized inverse of {L, ·}. Lean's division by zero gives the zero mode. -/
def solve (a : ℝ) (f : Coeff) : Coeff :=
  fun k x => -f k x / (Complex.I * divisor a k)

@[simp] theorem solve_zero (a : ℝ) (f : Coeff) (x : V) : solve a f 0 x = 0 := by
  simp [solve, divisor]

theorem solve_coeff (h : Lower a D) (f : Coeff) (k : Mode) (x : V) :
    -(Complex.I * divisor a k) * solve a f k x = if k = 0 then 0 else f k x := by
  by_cases hk : k = 0
  · simp [hk]
  have hne : (divisor a k : ℂ) ≠ 0 := by exact_mod_cast h.ne hk
  rw [ite_eq_right hk, solve]
  field_simp

theorem norm_solve (h : Lower a D) (f : Coeff) (k : Mode) (x : V) :
    ‖solve a f k x‖ ≤ ‖f k x‖ * Real.exp (D * length k) := by
  by_cases hk : k = 0
  · rw [hk, solve_zero, norm_zero]
    positivity
  rw [solve, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr (h.ne hk))]
  calc
    _ = ‖f k x‖ * Real.exp (D * length k) * Real.exp (-D * length k) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h k hk) (by positivity)

theorem Weighted.solved (hf : Weighted U r f) (h : Lower a D) :
    Weighted U (r - D) (solve a f) := by
  obtain ⟨u, hu, hp, hb⟩ := hf
  refine ⟨u, hu, hp, fun k x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (norm_solve h f k x) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, show D * length k + (r - D) * length k = r * length k by ring]
  exact hb k x hx

theorem weighted_loss {M : ℝ} (h : Lower a D) (hM : 0 ≤ M)
    (hb : ∀ k x, x ∈ U → ‖f k x‖ ≤ M * Real.exp (-r * length k)) :
    Weighted U (r - (D + 1)) (solve a f) := by
  rw [show r - (D + 1) = r - 1 - D by ring]
  exact (weighted_of_decay hM (by linarith : r - 1 < r) hb).solved h

theorem Normal.solved (hf : Normal U r f) (h : Lower a D) :
    Normal U (r - D) (solve a f) := by
  refine ⟨hf.weighted.solved h, ?_⟩
  intro k x hx
  change DifferentiableAt ℂ (fun y => -f k y / (Complex.I * (divisor a k : ℂ))) x
  simp only [div_eq_mul_inv]
  exact (hf.diff k x hx).neg.mul_const _

/-- Pointwise exponential decay at width r suffices for a summable solution
at width r − (D + 1), uniformly on exactly the same action domain. -/
theorem solve_loss {M : ℝ} (h : Lower a D) (hM : 0 ≤ M)
    (hb : ∀ k x, x ∈ U → ‖f k x‖ ≤ M * Real.exp (-r * length k))
    (hd : ∀ k x, x ∈ U → DifferentiableAt ℂ (f k) x) :
    Normal U (r - (D + 1)) (solve a f) := by
  rw [show r - (D + 1) = r - 1 - D by ring]
  exact (Normal.mk (weighted_of_decay hM (by linarith : r - 1 < r) hb) hd).solved h

section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type} {S : Set E} {z : E} {F : ι → E → ℂ} {u : ι → ℝ}

private theorem schwarz_bound {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {b : ℝ} {g : E → G} (hr : 0 < r)
    (h : ball z r ⊆ S) (hd : ∀ y ∈ S, DifferentiableAt ℂ g y)
    (hb : ∀ y ∈ S, ‖g y‖ ≤ b) :
    ‖fderiv ℂ g z‖ ≤ (b + b) / r := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun y hy => (hd y (h hy)).differentiableWithinAt) ?_ hr
  intro y hy
  rw [mem_closedBall, dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hb _ (h hy)) (hb _ (h (mem_ball_self hr))))

/-- Uniform summability on a neighborhood permits joint complex Fréchet
differentiation. Schwarz's estimate on smaller balls gives a summable
majorant for the derivatives without any extra hypotheses on them. -/
theorem normal_tsum (hS : IsOpen S) (hz : z ∈ S) (hu : Summable u)
    (hd : ∀ i y, y ∈ S → DifferentiableAt ℂ (F i) y)
    (hb : ∀ i y, y ∈ S → ‖F i y‖ ≤ u i) :
    Summable (fun i => fderiv ℂ (F i) z) ∧
    HasFDerivAt (fun y => ∑' i, F i y) (∑' i, fderiv ℂ (F i) z) z := by
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hS z hz
  have hh := half_pos hR
  have hz' := mem_ball_self (x := z) hh
  have hsub' : ball z (R/2) ⊆ S := (ball_subset_ball (half_le_self hR.le)).trans hsub
  have hb' : ∀ i y, y ∈ ball z (R/2) → ‖fderiv ℂ (F i) y‖ ≤ (u i + u i) / (R/2) := by
    intro i y hy
    refine schwarz_bound hh ?_ (hd i) (hb i)
    intro w hw
    apply hsub
    rw [mem_ball] at hy hw ⊢
    linarith [dist_triangle w y z]
  have hs := (hu.add hu).div_const (R/2)
  exact ⟨.of_norm_bounded hs (fun i => hb' i z hz'),
    hasFDerivAt_tsum_of_isPreconnected hs isOpen_ball (convex_ball z (R/2)).isPreconnected
      (fun i y hy => (hd i y (hsub' hy)).hasFDerivAt) hb' hz'
      (.of_norm_bounded hu (fun i => hb i z hz)) hz'⟩

theorem normal_tsum_apply (hS : IsOpen S) (hz : z ∈ S) (hu : Summable u)
    (hd : ∀ i y, y ∈ S → DifferentiableAt ℂ (F i) y)
    (hb : ∀ i y, y ∈ S → ‖F i y‖ ≤ u i) (v : E) :
    HasSum (fun i => fderiv ℂ (F i) z v)
      (fderiv ℂ (fun y => ∑' i, F i y) z v) := by
  obtain ⟨hs, h⟩ := normal_tsum hS hz hu hd hb
  rw [h.fderiv]
  exact hs.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ v)

end Local

def strip (r : ℝ) : Set V := {θ | |θ.1.im| < r ∧ |θ.2.im| < r}

theorem isOpen_strip (r : ℝ) : IsOpen (strip r) :=
  (isOpen_lt (by fun_prop : Continuous fun z : V => |z.1.im|) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous fun z : V => |z.2.im|) continuous_const)

def dot (k : Mode) (θ : V) : ℂ := k.1 * θ.1 + k.2 * θ.2
def wave (k : Mode) (θ : V) : ℂ := Complex.exp (Complex.I * dot k θ)

@[simp] theorem wave_zero (θ : V) : wave 0 θ = 1 := by simp [wave, dot]

theorem wave_add (k l : Mode) (θ : V) : wave (k + l) θ = wave k θ * wave l θ := by
  unfold wave
  rw [← Complex.exp_add]
  simp only [dot, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring_nf

theorem norm_wave_le (hθ : θ ∈ strip r) (k : Mode) :
    ‖wave k θ‖ ≤ Real.exp (r * length k) := by
  rw [wave, Complex.norm_exp, Real.exp_le_exp]
  simp [dot, length, Complex.mul_re, Complex.mul_im]
  have h₁ := (neg_le_abs ((k.1 : ℝ) * θ.1.im)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hθ.1.le (abs_nonneg _)))
  have h₂ := (neg_le_abs ((k.2 : ℝ) * θ.2.im)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hθ.2.le (abs_nonneg _)))
  linarith

def term (f : Coeff) (k : Mode) (z : V × V) := f k z.1 * wave k z.2
def series (f : Coeff) (x θ : V) : ℂ := ∑' k, f k x * wave k θ

theorem Weighted.series_summable (hf : Weighted U r f) (hx : x ∈ U) (hθ : θ ∈ strip r) :
    Summable fun k => f k x * wave k θ := by
  refine .of_norm_bounded (hf.summable hx) (fun k => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_wave_le hθ k) (norm_nonneg _)

/-- Uniform convergence over the whole action set times the angle strip. -/
theorem Weighted.uniform (hf : Weighted U r f) :
    TendstoUniformlyOn (fun t : Finset Mode => fun z => ∑ k ∈ t, term f k z)
      (fun z => series f z.1 z.2) atTop (U ×ˢ strip r) := by
  obtain ⟨u, hu, _, hb⟩ := hf
  refine tendstoUniformlyOn_tsum (f := term f) hu ?_
  intro k y hy
  rw [term, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_wave_le hy.2 k) (norm_nonneg _)).trans (hb k y.1 hy.1)

theorem Normal.term_diff (hf : Normal U r f) (k : Mode) (z : V × V) (hz : z ∈ U ×ˢ strip r) :
    DifferentiableAt ℂ (term f k) z := by
  have h := hf.diff k z.1 hz.1
  unfold term wave dot
  fun_prop

theorem Normal.holomorphic (hf : Normal U r f) (hU : IsOpen U) :
    DifferentiableOn ℂ (fun z : V × V => series f z.1 z.2) (U ×ˢ strip r) := by
  obtain ⟨u, hu, _, hb⟩ := hf.weighted
  intro z hz
  refine (normal_tsum (hU.prod (isOpen_strip r)) hz hu hf.term_diff ?_).2.differentiableAt.differentiableWithinAt
  intro k y hy
  rw [term, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_wave_le hy.2 k) (norm_nonneg _)).trans (hb k y.1 hy.1)

def angle (v : V) (f : Coeff) : Coeff := fun k x => Complex.I * dot k v * f k x
def action (v : V) (f : Coeff) : Coeff := fun k x => fderiv ℂ (f k) x v
def omega (a : ℝ) : V := (a, -1)

theorem dot_omega (a : ℝ) (k : Mode) : dot k (omega a) = (divisor a k : ℂ) := by
  simp [dot, omega, divisor, sub_eq_add_neg]

theorem hasDerivAt_line (x v : V) :
    HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add x

private theorem wave_derivative (k : Mode) (θ v : V) (b : ℂ) :
    fderiv ℂ (fun y => b * wave k y) θ v = Complex.I * dot k v * b * wave k θ := by
  have hd : DifferentiableAt ℂ (fun y => b * wave k y) (θ + (0 : ℂ) • v) := by
    unfold wave dot
    fun_prop
  have ha := hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line θ v)
  have he : (fun t : ℂ => b * wave k (θ + t • v)) =
      fun t : ℂ => b * Complex.exp (Complex.I * dot k θ + Complex.I * dot k v * t) := by
    ext t
    simp only [wave, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring_nf
  have hb := ((((hasDerivAt_id' (0 : ℂ)).const_mul (Complex.I * dot k v)).const_add
    (Complex.I * dot k θ)).cexp).const_mul b
  rw [← he] at hb
  have heq := ha.unique hb
  simp only [zero_smul, add_zero, mul_one, mul_zero] at heq
  rw [heq, wave]
  ring

theorem Normal.angle_derivative (hf : Normal U r f) (hx : x ∈ U)
    (hθ : θ ∈ strip r) (v : V) :
    HasSum (fun k => angle v f k x * wave k θ) (fderiv ℂ (series f x) θ v) := by
  have hs := normal_tsum_apply (F := fun k y => f k x * wave k y)
    (isOpen_strip r) hθ (hf.weighted.summable hx)
    (fun k y _ => by unfold wave dot; fun_prop)
    (fun k y hy => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_wave_le hy k) (norm_nonneg _)) v
  simp_rw [wave_derivative] at hs
  exact hs

theorem Normal.action_derivative (hf : Normal U r f) (hU : IsOpen U) (hx : x ∈ U)
    (hθ : θ ∈ strip r) (v : V) :
    HasSum (fun k => action v f k x * wave k θ) (fderiv ℂ (fun y => series f y θ) x v) := by
  obtain ⟨u, hu, _, hb⟩ := hf.weighted
  have hs := normal_tsum_apply (F := fun k y => f k y * wave k θ)
    hU hx hu (fun k y hy => (hf.diff k y hy).mul_const _)
    (fun k y hy => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_wave_le hθ k) (norm_nonneg _)).trans (hb k y hy)) v
  refine hs.congr_fun (fun k => ?_)
  rw [(hf.diff k x hx).hasFDerivAt.mul_const (wave k θ) |>.fderiv]
  simp [action, mul_comm]

/-- The bracket {L, ·} on functions of the complexified angles. -/
def lie (a : ℝ) (F : V → ℂ) (θ : V) := -fderiv ℂ F θ (omega a)

theorem Normal.homological (hf : Normal U r f) (h : Lower a D) (hx : x ∈ U)
    (hθ : θ ∈ strip (r - D)) (hD : 0 ≤ D) :
    lie a (series (solve a f) x) θ = series f x θ - f 0 x := by
  have hs := ((hf.solved h).angle_derivative hx hθ (omega a)).neg
  have hθ' : θ ∈ strip r := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have ht := (hf.weighted.series_summable hx hθ').hasSum.sub
    (hasSum_ite_eq (0 : Mode) (f 0 x))
  refine hs.unique (ht.congr_fun (fun k => ?_))
  rw [angle, dot_omega, ← neg_mul, ← neg_mul, solve_coeff h]
  by_cases hk : k = 0 <;> simp [hk]

/-! ## Multiplication and angular differentiation -/

/-- The first coordinate is the output frequency, the second the first input. -/
def split : Mode × Mode ≃ Mode × Mode where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

def conv (f g : Coeff) : Coeff := fun k x => ∑' j, f j x * g (k - j) x

theorem Normal.product (hf : Normal U r f) (hg : Normal U r g) (hU : IsOpen U)
    (hr : 0 ≤ r) : Normal U r (conv f g) := by
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.weighted
  obtain ⟨v, hv, hv₀, hgv⟩ := hg.weighted
  have hs : Summable fun p : Mode × Mode => u p.2 * v (p.1 - p.2) :=
    split.summable_iff.mpr (hu.mul_of_nonneg hv hu₀ hv₀)
  have hb : ∀ k j x, x ∈ U →
      ‖f j x * g (k - j) x‖ * Real.exp (r * length k) ≤ u j * v (k-j) := by
    intro k j x hx
    have hl : length k ≤ length j + length (k-j) := by
      simpa only [add_sub_cancel] using length_add j (k-j)
    rw [norm_mul]
    refine le_trans ?_ (mul_le_mul (hfu j x hx) (hgv (k-j) x hx) (by positivity) (hu₀ _))
    rw [mul_mul_mul_comm ‖f j x‖, ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hr)) (by positivity)
  have hb' : ∀ k j x, x ∈ U → ‖f j x * g (k - j) x‖ ≤ u j * v (k-j) := by
    intro k j x hx
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg hr (length_nonneg k)))).trans (hb k j x hx)
  refine ⟨⟨_, hs.prod, fun k => tsum_nonneg (fun j => mul_nonneg (hu₀ j) (hv₀ _)), ?_⟩, ?_⟩
  · intro k x hx
    have hn : Summable fun j => ‖f j x * g (k - j) x‖ :=
      (hs.prod_factor k).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hb' k j x hx)
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hn) (Real.exp_pos _).le).trans ?_
    rw [← hn.tsum_mul_right]
    exact (hn.mul_right _).tsum_le_tsum (fun j => hb k j x hx) (hs.prod_factor k)
  · intro k x hx
    exact (normal_tsum (F := fun j y => f j y * g (k - j) y) hU hx (hs.prod_factor k)
      (fun j y hy => (hf.diff j y hy).mul (hg.diff _ y hy)) (hb' k)).2.differentiableAt

theorem Weighted.series_conv (hf : Weighted U r f) (hg : Weighted U r g)
    (hx : x ∈ U) (hθ : θ ∈ strip r) :
    series (conv f g) x θ = series f x θ * series g x θ := by
  have hf' := hf.series_summable hx hθ
  have hg' := hg.series_summable hx hθ
  let H : Mode × Mode → ℂ := fun p => f p.1 x * wave p.1 θ * (g p.2 x * wave p.2 θ)
  have hH : Summable H := summable_mul_of_summable_norm hf'.norm hg'.norm
  rw [series, series, series, hf'.tsum_mul_tsum hg' hH, ← split.tsum_eq H]
  have hp : Summable (fun p => H (split p)) := split.summable_iff.mpr hH
  rw [hp.tsum_prod]
  apply tsum_congr
  intro k
  rw [conv, ← tsum_mul_right]
  apply tsum_congr
  intro j
  change _ = f j x * wave j θ * (g (k-j) x * wave (k-j) θ)
  rw [mul_mul_mul_comm (f j x) (wave j θ), ← wave_add, add_sub_cancel]

theorem norm_dot (k : Mode) (v : V) : ‖dot k v‖ ≤ length k * ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_intCast, length, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg _))

theorem Weighted.angular (hf : Weighted U r f) {δ : ℝ} (hδ : 0 < δ) (v : V) :
    Weighted U (r - δ) (angle v f) := by
  obtain ⟨u, hu, hp, hb⟩ := hf
  have hv : 0 ≤ ‖v‖ / δ := by positivity
  refine ⟨_, hu.mul_left (‖v‖ / δ), fun k => mul_nonneg hv (hp k), ?_⟩
  intro k x hx
  have hl : ‖dot k v‖ ≤ Real.exp (δ * length k) * (‖v‖ / δ) := by
    refine (norm_dot k v).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hδ, mul_right_comm, mul_comm (length k) δ]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (δ * length k)])
      (norm_nonneg _)
  rw [angle, norm_mul, norm_mul, Complex.norm_I, one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
    (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb k x hx) hv)
  conv_rhs => rw [show r * length k = δ * length k + (r-δ) * length k by ring, Real.exp_add]
  exact le_of_eq (by ring)

theorem Normal.angular (hf : Normal U r f) (v : V) : Normal U (r - 1) (angle v f) :=
  ⟨hf.weighted.angular zero_lt_one v, fun k x hx => (hf.diff k x hx).const_mul _⟩

/-- Even after angular differentiation one unit of slack suffices: use
one half for summation and the other half for the factor k·v. -/
theorem weighted_derivative_loss {M : ℝ} (h : Lower a D) (hM : 0 ≤ M)
    (hb : ∀ k x, x ∈ U → ‖f k x‖ ≤ M * Real.exp (-r * length k)) (v : V) :
    Weighted U (r - (D + 1)) (angle v (solve a f)) := by
  rw [show r - (D+1) = r - 1/2 - D - 1/2 by ring]
  exact ((weighted_of_decay hM (by linarith : r - 1/2 < r) hb).solved h).angular
    (by norm_num : (0:ℝ) < 1/2) v

theorem Normal.sub (hf : Normal U r f) (hg : Normal U r g) : Normal U r (f - g) := by
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.weighted
  obtain ⟨v, hv, hv₀, hgv⟩ := hg.weighted
  refine ⟨⟨_, hu.add hv, fun k => add_nonneg (hu₀ k) (hv₀ k), ?_⟩,
    fun k x hx => (hf.diff k x hx).sub (hg.diff k x hx)⟩
  intro k x hx
  refine (mul_le_mul_of_nonneg_right (norm_sub_le (f k x) (g k x)) (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add (hfu k x hx) (hgv k x hx)

theorem Weighted.series_sub (hf : Weighted U r f) (hg : Weighted U r g)
    (hx : x ∈ U) (hθ : θ ∈ strip r) :
    series (f - g) x θ = series f x θ - series g x θ := by
  unfold series
  simp only [Pi.sub_apply, sub_mul]
  exact (hf.series_summable hx hθ).tsum_sub (hg.series_summable hx hθ)

theorem Normal.add (hf : Normal U r f) (hg : Normal U r g) : Normal U r (f + g) := by
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.weighted
  obtain ⟨v, hv, hv₀, hgv⟩ := hg.weighted
  refine ⟨⟨_, hu.add hv, fun k => add_nonneg (hu₀ k) (hv₀ k), ?_⟩,
    fun k x hx => (hf.diff k x hx).add (hg.diff k x hx)⟩
  intro k x hx
  refine (mul_le_mul_of_nonneg_right (norm_add_le (f k x) (g k x)) (Real.exp_pos _).le).trans ?_
  rw [add_mul]
  exact add_le_add (hfu k x hx) (hgv k x hx)

theorem Weighted.series_add (hf : Weighted U r f) (hg : Weighted U r g)
    (hx : x ∈ U) (hθ : θ ∈ strip r) :
    series (f + g) x θ = series f x θ + series g x θ := by
  unfold series
  simp only [Pi.add_apply, add_mul]
  exact (hf.series_summable hx hθ).tsum_add (hg.series_summable hx hθ)

def scale (b : V → ℂ) (f : Coeff) : Coeff := fun k x => b x * f k x

theorem Normal.scaled (hf : Normal U r f) {b : V → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x ∈ U, ‖b x‖ ≤ M) (hd : ∀ x ∈ U, DifferentiableAt ℂ b x) :
    Normal U r (scale b f) := by
  obtain ⟨u, hu, hu₀, hfu⟩ := hf.weighted
  refine ⟨⟨_, hu.mul_left M, fun k => mul_nonneg hM (hu₀ k), ?_⟩,
    fun k x hx => (hd x hx).mul (hf.diff k x hx)⟩
  intro k x hx
  rw [scale, norm_mul, mul_assoc]
  exact mul_le_mul (hb x hx) (hfu k x hx) (by positivity) hM

theorem series_scale (b : V → ℂ) (f : Coeff) (x θ : V) :
    series (scale b f) x θ = b x * series f x θ := by
  simp only [series, scale, mul_assoc, tsum_mul_left]

/-- A derivative in any fixed action direction, on a smaller polydisc. -/
theorem Normal.action_deriv_normal (hf : Normal U r f)
    (ha : ∀ k, AnalyticOnNhd ℂ (f k) U)
    {δ : ℝ} (hδ : 0 < δ) (hU : ∀ x ∈ U', ball x δ ⊆ U) (v : V) :
    Normal U' r (action v f) := by
  obtain ⟨u, hu, hp, hb⟩ := hf.weighted
  refine ⟨⟨_, ((hu.add hu).div_const δ).mul_right ‖v‖,
    fun k => mul_nonneg (div_nonneg (add_nonneg (hp k) (hp k)) hδ.le) (norm_nonneg _), ?_⟩, ?_⟩
  · intro k x hx
    let w := Real.exp (r * length k)
    have hw : 0 < w := Real.exp_pos _
    have hbound : ∀ y ∈ U, ‖f k y‖ ≤ u k / w :=
      fun y hy => (le_div_iff₀ hw).mpr (hb k y hy)
    have hder := schwarz_bound hδ (hU x hx) (hf.diff k) hbound
    refine (mul_le_mul_of_nonneg_right ((fderiv ℂ (f k) x).le_opNorm v) hw.le).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hder (norm_nonneg v)) hw.le).trans_eq ?_
    change _ = (u k + u k) / δ * ‖v‖
    field_simp
  · intro k x hx
    have hx' := hU x hx (mem_ball_self hδ)
    exact (ContinuousLinearMap.apply ℂ ℂ v).differentiableAt.comp x
      (ha k x hx').fderiv.differentiableAt

def e₁ : V := (1, 0)
def e₂ : V := (0, 1)

def crossTerm (v : V) (f g : Coeff) : Coeff :=
  conv (angle v f) (action v g) - conv (action v f) (angle v g)

def bracket (f g : Coeff) : Coeff := crossTerm e₁ f g + crossTerm e₂ f g

/-- Action and angle derivatives in the paper's bracket convention. -/
def contribution (v : V) (F G : V → V → ℂ) (x θ : V) : ℂ :=
  fderiv ℂ (F x) θ v * fderiv ℂ (fun y => G y θ) x v -
  fderiv ℂ (fun y => F y θ) x v * fderiv ℂ (G x) θ v

def poisson (F G : V → V → ℂ) (x θ : V) : ℂ :=
  contribution e₁ F G x θ + contribution e₂ F G x θ

theorem Normal.cross (hf : Normal U r f) (hg : Normal U r g)
    (af : ∀ k, AnalyticOnNhd ℂ (f k) U) (ag : ∀ k, AnalyticOnNhd ℂ (g k) U)
    {δ : ℝ} (hδ : 0 < δ) (hU : ∀ y ∈ U', ball y δ ⊆ U)
    (ho : IsOpen U) (ho' : IsOpen U') (hr : 0 ≤ r - 1) (v : V) :
    Normal U' (r-1) (crossTerm v f g) ∧
    ∀ x ∈ U', ∀ θ ∈ strip (r-1),
      series (crossTerm v f g) x θ = contribution v (series f) (series g) x θ := by
  have hsub : U' ⊆ U := fun y hy => hU y hy (mem_ball_self hδ)
  have df := (hf.action_deriv_normal af hδ hU v).mono (Subset.refl _) (sub_le_self r zero_le_one)
  have dg := (hg.action_deriv_normal ag hδ hU v).mono (Subset.refl _) (sub_le_self r zero_le_one)
  have tf := (hf.angular v).mono hsub le_rfl
  have tg := (hg.angular v).mono hsub le_rfl
  have h₁ := tf.product dg ho' hr
  have h₂ := df.product tg ho' hr
  refine ⟨h₁.sub h₂, fun x hx θ hθ => ?_⟩
  have hθ' : θ ∈ strip r := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [crossTerm, h₁.weighted.series_sub h₂.weighted hx hθ,
    tf.weighted.series_conv dg.weighted hx hθ, df.weighted.series_conv tg.weighted hx hθ]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (hf.angle_derivative (hsub hx) hθ' v).tsum_eq
      (hg.action_derivative ho (hsub hx) hθ' v).tsum_eq)
    (congrArg₂ (· * ·) (hf.action_derivative ho (hsub hx) hθ' v).tsum_eq
      (hg.angle_derivative (hsub hx) hθ' v).tsum_eq)

theorem Normal.bracket_spec (hf : Normal U r f) (hg : Normal U r g)
    (af : ∀ k, AnalyticOnNhd ℂ (f k) U) (ag : ∀ k, AnalyticOnNhd ℂ (g k) U)
    {δ : ℝ} (hδ : 0 < δ) (hU : ∀ y ∈ U', ball y δ ⊆ U)
    (ho : IsOpen U) (ho' : IsOpen U') (hr : 0 ≤ r - 1) :
    Normal U' (r-1) (bracket f g) ∧
    ∀ x ∈ U', ∀ θ ∈ strip (r-1),
      series (bracket f g) x θ = poisson (series f) (series g) x θ := by
  obtain ⟨h₁, e⟩ := hf.cross hg af ag hδ hU ho ho' hr e₁
  obtain ⟨h₂, d⟩ := hf.cross hg af ag hδ hU ho ho' hr e₂
  refine ⟨h₁.add h₂, fun x hx θ hθ => ?_⟩
  rw [bracket, h₁.weighted.series_add h₂.weighted hx hθ, e x hx θ hθ, d x hx θ hθ, poisson]

/-! ## Pairing opposite modes -/

theorem conv_zero (hf : Summable fun k => f k x) (hg : Summable fun k => g k x) :
    HasSum (fun k => f k x * g (-k) x) (conv f g 0 x) := by
  have h : Function.Injective (fun k : Mode => (k, -k)) := fun _ _ eq => congrArg Prod.fst eq
  have hs := (summable_mul_of_summable_norm hf.norm hg.norm).comp_injective h
  simpa only [conv, zero_sub, Function.comp_def] using hs.hasSum

theorem Normal.derivative_summable (hf : Normal U r f) (hU : IsOpen U) (hx : x ∈ U)
    (hr : 0 < r) (v : V) :
    Summable (fun k => angle v f k x) ∧ Summable (fun k => action v f k x) := by
  have hz : (0 : V) ∈ strip r := by simpa [strip]
  have hw (k : Mode) : wave k 0 = 1 := by simp [wave, dot]
  simpa only [hw, mul_one] using And.intro
    (hf.angle_derivative hx hz v).summable (hf.action_derivative hU hx hz v).summable

def crossPair (v : V) (f g : Coeff) (x : V) (k : Mode) :=
  angle v f k x * action v g (-k) x - action v f k x * angle v g (-k) x

theorem cross_zero (hf : Normal U r f) (hg : Normal U r g) (hU : IsOpen U)
    (hx : x ∈ U) (hr : 0 < r) (v : V) :
    HasSum (crossPair v f g x) (crossTerm v f g 0 x) := by
  obtain ⟨tf,df⟩ := hf.derivative_summable hU hx hr v
  obtain ⟨tg,dg⟩ := hg.derivative_summable hU hx hr v
  exact (conv_zero tf dg).sub (conv_zero df tg)

def dir (k : Mode) : V := (k.1,k.2)

def paired (a : ℝ) (f : Coeff) (x : V) (k : Mode) : ℂ :=
  fderiv ℂ (fun y => f k y * f (-k) y) x (dir k) / (divisor a k : ℂ)

theorem action_solve (a : ℝ) (f : Coeff) (x v : V) (k : Mode)
    (hd : DifferentiableAt ℂ (f k) x) :
    action v (solve a f) k x = -action v f k x / (Complex.I * divisor a k) := by
  unfold action
  change fderiv ℂ (fun y => -f k y / (Complex.I * (divisor a k : ℂ))) x v = _
  simp only [div_eq_mul_inv]
  rw [(hd.hasFDerivAt.fun_neg.mul_const _).fderiv]
  simp [mul_comm]

theorem crossPair_eq (a : ℝ) (f : Coeff) (x v : V) (k : Mode)
    (hd : DifferentiableAt ℂ (f (-k)) x) :
    crossPair v f (solve a f) x k =
      dot k v * (f k x * action v f (-k) x + action v f k x * f (-k) x) / (divisor a k : ℂ) := by
  have hneg : divisor a (-k) = -divisor a k := by simp [divisor]; ring
  have hdot : dot (-k) v = -dot k v := by simp [dot]; ring
  rw [crossPair, action_solve _ _ _ _ _ hd, angle, angle, solve, hneg, hdot]
  by_cases hz : (divisor a k : ℂ) = 0
  · simp [hz]
  push_cast
  field_simp
  ring

/-- The diagonal in the Poisson bracket is the derivative of a product.
The signs use χ₋ₖ = W₋ₖ / (i k·ω). -/
theorem paired_eq (a : ℝ) (f : Coeff) (x : V) (k : Mode)
    (hd : ∀ j, DifferentiableAt ℂ (f j) x) :
    paired a f x k = crossPair e₁ f (solve a f) x k + crossPair e₂ f (solve a f) x k := by
  rw [crossPair_eq _ _ _ _ _ (hd _), crossPair_eq _ _ _ _ _ (hd _), paired,
    ((hd k).hasFDerivAt.fun_mul (hd (-k)).hasFDerivAt).fderiv]
  have hk : dir k = (k.1 : ℂ) • e₁ + (k.2 : ℂ) • e₂ := by simp [dir, e₁, e₂]
  rw [hk, map_add, map_smul, map_smul]
  simp [action, dot, e₁, e₂]
  ring

theorem Normal.zero_mode (hf : Normal U r f) (h : Lower a D) (hD : 0 ≤ D)
    (hU : IsOpen U) (hx : x ∈ U) (hr : D < r) :
    HasSum (paired a f x) (bracket f (solve a f) 0 x) := by
  have hs := cross_zero (hf.mono (Subset.refl _) (sub_le_self r hD)) (hf.solved h)
    hU hx (sub_pos.mpr hr)
  exact ((hs e₁).add (hs e₂)).congr_fun (fun k => paired_eq a f x k (fun j => hf.diff j x hx))

/-! ## The actual reciprocal B⁻¹, complexified in both actions -/

def amp (ε z : ℂ) := -z * (z - ε) / (1 + z ^ 2)

def harmonic (m : ℤ) (z : ℂ) :=
  amp (if m < 0 then -Complex.I else Complex.I) z ^ m.natAbs

def single (k : ℤ) (z : ℂ) :=
  if 2 ∣ k then harmonic (k / 2) z else 0

theorem single_even (m : ℤ) (z : ℂ) : single (2*m) z = harmonic m z := by
  simp [single]

def W : Coeff := fun k x => single k.1 x.1 * single k.2 x.2

@[simp] theorem W_zero (x : V) : W 0 x = 1 := by simp [W, single, harmonic]

theorem harmonic_real (m : ℤ) (t : ℝ) : harmonic m t = Twist.coeff t m := by
  cases m with
  | ofNat n =>
    change harmonic (n : ℤ) t = Twist.coeff t (n : ℤ)
    rw [harmonic, ite_eq_right (show ¬(n:ℤ) < 0 by omega)]
    simp [amp, Twist.d]
  | negSucc n =>
    change harmonic (-(↑n+1)) t = Twist.coeff t (-(↑n+1))
    rw [Twist.coeff_neg_succ]
    have hn : -(↑n+1 : ℤ) < 0 := by omega
    have ha : (-(↑n+1 : ℤ)).natAbs = n + 1 := by omega
    rw [harmonic, ite_eq_left hn, ha]
    simp [amp, Twist.d]

theorem single_real (k : ℤ) (t : ℝ) : single k t = Twist.fourier t k := by
  by_cases h : 2 ∣ k
  · obtain ⟨m,rfl⟩ := h
    rw [single_even, harmonic_real, Twist.fourier_even]
  · rw [single, ite_eq_right h, Twist.fourier_other _ _ (fun m hm => h ⟨m, hm.symm⟩)]

theorem W_real (k : Mode) (t u : ℝ) : W k (t,u) = Twist.Wcoeff k t u := by
  rw [Twist.Wcoeff_eq, W, single_real, single_real]

theorem single_hasSum (t θ : ℝ) :
    HasSum (fun k : ℤ => single k t * Twist.wave k θ) (1 / ↑(Twist.B t θ)) := by
  have hi : Function.Injective (fun m : ℤ => 2*m) := by intro i j h; dsimp only at h; omega
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, single_even, harmonic_real] using Twist.poisson_hasSum t θ
  · intro k hk
    have hn : ¬ 2 ∣ k := by rintro ⟨m,rfl⟩; exact hk ⟨m, rfl⟩
    simp [single, hn]

theorem wave_real (k : Mode) (θ φ : ℝ) :
    wave k (θ,φ) = Twist.wave k.1 θ * Twist.wave k.2 φ := by
  rw [wave, Twist.wave, Twist.wave, ← Complex.exp_add, dot]
  congr 1
  ring

theorem W_hasSum (t u θ φ : ℝ) :
    HasSum (fun k => W k (t,u) * wave k (θ,φ)) (1 / ↑(Twist.B t θ * Twist.B u φ)) := by
  have h₁ := single_hasSum t θ
  have h₂ := single_hasSum u φ
  have h := h₁.mul h₂ (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm)
  rw [Complex.ofReal_mul, one_div, mul_inv, ← one_div, ← one_div (Twist.B u φ : ℂ)]
  exact h.congr_fun (fun k => by rw [W, wave_real, mul_mul_mul_comm])

theorem series_W_real (t u θ φ : ℝ) :
    series W (t,u) (θ,φ) = 1 / ↑(Twist.B t θ * Twist.B u φ) :=
  (W_hasSum t u θ φ).tsum_eq

def Small (r : ℝ) (z : ℂ) : Prop :=
  1 + z^2 ≠ 0 ∧ ‖amp Complex.I z‖ < Real.exp (-r*2) ∧
    ‖amp (-Complex.I) z‖ < Real.exp (-r*2)

theorem small_near_zero (r : ℝ) : ∀ᶠ z in 𝓝 (0 : ℂ), Small r z := by
  have hd : ContinuousAt (fun z : ℂ => 1 + z^2) 0 := by fun_prop
  have h (ε : ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ‖amp ε z‖ < Real.exp (-r*2) := by
    have hh : ContinuousAt (amp ε) 0 := by unfold amp; fun_prop (disch := norm_num)
    exact hh.norm.eventually (gt_mem_nhds (by simp [amp, Real.exp_pos]))
  exact (hd.eventually_ne (by simp)).and ((h _).and (h _))

theorem Small.bound {z : ℂ} (hz : Small r z) (k : ℤ) :
    ‖single k z‖ ≤ Real.exp (-r * |(k : ℝ)|) := by
  by_cases h : 2 ∣ k
  · obtain ⟨m,rfl⟩ := h
    have h₀ : ‖amp (if m < 0 then -Complex.I else Complex.I) z‖ ≤ Real.exp (-r*2) := by
      split
      · exact hz.2.2.le
      · exact hz.2.1.le
    rw [single_even, harmonic, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) h₀ _).trans_eq ?_
    rw [← Real.exp_natCast_mul, Int.cast_mul, abs_mul, Int.cast_ofNat, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have ha : (m.natAbs : ℝ) = |(m : ℝ)| := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [ha]
    ring_nf
  · simp [single, h, (Real.exp_pos _).le]

theorem single_analytic {z : ℂ} (hz : 1 + z^2 ≠ 0) (k : ℤ) : AnalyticAt ℂ (single k) z := by
  unfold single harmonic amp
  by_cases h : 2 ∣ k
  · simp only [ite_eq_left h]
    exact ((analyticAt_id.neg.mul (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_const.add (analyticAt_id.pow 2)) hz).pow _
  · simp only [ite_eq_right h]
    exact analyticAt_const

theorem W_normal (r : ℝ) :
    ∃ R : ℝ, 0 < R ∧ Normal (ball 0 R) r W ∧
      ∀ k, AnalyticOnNhd ℂ (W k) (ball 0 R) := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (small_near_zero (r+1))
  have hx (x : V) (hx : x ∈ ball (0 : V) R) : Small (r+1) x.1 ∧ Small (r+1) x.2 := by
    rw [mem_ball_zero_iff] at hx
    exact ⟨h (mem_ball_zero_iff.mpr ((norm_fst_le x).trans_lt hx)),
      h (mem_ball_zero_iff.mpr ((norm_snd_le x).trans_lt hx))⟩
  have ha : ∀ k, AnalyticOnNhd ℂ (W k) (ball 0 R) := by
    intro k x hmem
    obtain ⟨h₁,h₂⟩ := hx x hmem
    exact ((single_analytic h₁.1 k.1).comp analyticAt_fst).mul
      ((single_analytic h₂.1 k.2).comp analyticAt_snd)
  refine ⟨R,hR,⟨weighted_of_decay zero_le_one (lt_add_one r) ?_,
    fun k x hmem => (ha k x hmem).differentiableAt⟩,ha⟩
  intro k x hmem
  obtain ⟨h₁,h₂⟩ := hx x hmem
  rw [one_mul, W, norm_mul, length, mul_add, Real.exp_add]
  exact mul_le_mul (h₁.bound k.1) (h₂.bound k.2) (norm_nonneg _) (Real.exp_pos _).le

/-! ## The zero coefficient is the angular integral -/

def avg (F : ℝ → ℂ) : ℂ := (∫ t in (0:ℝ)..2 * π, F t) / ↑(2 * π : ℝ)
def mean (F : V → ℂ) := avg (fun θ => avg (fun φ => F (θ,φ)))

private theorem avg_sum {b : Mode → ℂ} {j : Mode → ℤ} {F : ℝ → ℂ}
    (hs : Summable b) (h : ∀ t, HasSum (fun k => b k * Twist.wave (j k) t) (F t)) :
    HasSum (fun k => if j k = 0 then b k else 0) (avg F) := by
  have hi : HasSum (fun k => ∫ t in (0:ℝ)..2 * π, b k * Twist.wave (j k) t)
      (∫ t in (0:ℝ)..2 * π, F t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k (_ : ℝ) => ‖b k‖)
    · intro k
      exact (show Continuous (fun t => b k * Twist.wave (j k) t) by
        unfold Twist.wave; fun_prop).aestronglyMeasurable
    · intro k
      filter_upwards with t _
      simp [Twist.wave_norm]
    · filter_upwards with t _
      exact hs.norm
    · exact intervalIntegrable_const
    · filter_upwards with t _
      exact h t
  refine (hi.div_const (↑(2 * π : ℝ) : ℂ)).congr_fun (fun k => ?_)
  rw [intervalIntegral.integral_const_mul, Twist.integral_wave]
  split
  · have hp : (↑(2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * π ≠ 0 by positivity)
    rw [mul_div_cancel_right₀ _ hp]
  · simp

theorem mean_series (hs : Summable fun k => f k x) :
    mean (series f x) = f 0 x := by
  let b : Mode → ℂ := fun k => if k.2 = 0 then f k x else 0
  have hb : Summable b := by
    apply Summable.of_norm_bounded hs.norm
    intro k
    unfold b
    split <;> simp
  have hi (θ : ℝ) : HasSum (fun k => b k * Twist.wave k.1 θ)
      (avg fun φ : ℝ => series f x (θ,φ)) := by
    have hc : Summable (fun k => f k x * Twist.wave k.1 θ) := by
      apply Summable.of_norm_bounded hs.norm
      intro k
      simp [Twist.wave_norm]
    refine (avg_sum (j := Prod.snd) hc (F := fun φ => series f x (θ,φ)) ?_).congr_fun
      (fun k => by simp [b, ite_mul])
    intro φ
    unfold series
    simp_rw [wave_real, ← mul_assoc]
    apply Summable.hasSum
    apply Summable.of_norm_bounded hc.norm
    intro k
    simp [Twist.wave_norm]
  refine (avg_sum (j := Prod.fst) hb hi).unique ((hasSum_ite_eq (0 : Mode) (f 0 x)).congr_fun ?_)
  rintro ⟨m,n⟩
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [b, hm, hn, Prod.mk_zero_zero]

theorem Weighted.summable_at (hf : Weighted U r f) (hx : x ∈ U) (hr : 0 ≤ r) :
    Summable fun k => f k x := by
  exact .of_norm_bounded (hf.summable hx) fun k =>
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hr (length_nonneg k)))

theorem mean_W_cube (t u : ℝ) :
    mean (fun θ => series W (t,u) θ ^ 3) = ↑(Twist.meanW3 t u) := by
  simp only [mean, avg, Twist.meanW3, series_W_real,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div,
    intervalIntegral.integral_ofReal]

set_option maxHeartbeats 500000 in
/-- Identification with the real directional derivative of the angular
integrals, including the factor −1/2 used by the spectral formula. -/
theorem paired_spectral (a t u : ℝ) (k : Mode)
    (hd : ∀ j, DifferentiableAt ℂ (W j) (t,u)) :
    -(1 / 2 : ℂ) * paired a W (t,u) k = ↑(Twist.spectralTerm a t u k) := by
  let F := fun y : V => W k y * W (-k) y
  let P := fun z : ℂ => F (((↑t,↑u) : V) + z • dir k)
  let G := fun z : ℝ => Twist.Wcoeff k (t + k.1 * z) (u + k.2 * z) *
    Twist.Wcoeff (-k) (t + k.1 * z) (u + k.2 * z)
  let b := fderiv ℂ F (↑t,↑u) (dir k)
  have he (z : ℝ) : P z = G z := by
    have eq : ((↑t,↑u) : V) + (z : ℂ) • dir k =
        (↑(t + k.1 * z : ℝ), ↑(u + k.2 * z : ℝ)) := by
      simp [dir, mul_comm]
    unfold P F G
    rw [eq, W_real, W_real]
  have hP : HasDerivAt P b ↑(0 : ℝ) := by
    have hF : DifferentiableAt ℂ F (((↑t,↑u) : V) + (0 : ℂ) • dir k) := by
      rw [zero_smul, add_zero]
      exact (hd _).mul (hd _)
    simpa only [Complex.ofReal_zero, zero_smul, add_zero, Function.comp_def] using
      hF.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line ((↑t,↑u) : V) (dir k))
  have hr := hP.real_of_complex
  have hc := hP.comp_ofReal
  simp_rw [he] at hr hc
  have hb : b = ↑(deriv (fun z => (G z).re) 0) := by
    rw [hr.deriv]
    exact hc.unique (hr.ofReal_comp.congr_of_eventuallyEq
      (Eventually.of_forall (fun z => Twist.Wcoeff_product_real k _ _)))
  change -(1 / 2 : ℂ) * (b / ↑(divisor a k)) =
    ↑(-(1 / 2 : ℝ) * (deriv (fun z => (G z).re) 0 / divisor a k))
  rw [hb]
  push_cast
  rfl

theorem Normal.mean_bracket (hf : Normal U r f) (h : Lower a D) (hD : 0 ≤ D)
    (hU : IsOpen U) (hx : x ∈ U) (hr : D < r)
    (hb : Normal U' s (bracket f (solve a f))) (hx' : x ∈ U')
    (he : ∀ θ ∈ strip s, series (bracket f (solve a f)) x θ =
      poisson (series f) (series (solve a f)) x θ) (hs' : 0 < s) :
    HasSum (paired a f x) (mean (poisson (series f) (series (solve a f)) x)) := by
  have eq (θ φ : ℝ) : poisson (series f) (series (solve a f)) x (θ,φ) =
      series (bracket f (solve a f)) x (θ,φ) := (he _ (by simp [strip, hs'])).symm
  have hm := mean_series (hb.weighted.summable_at hx' hs'.le)
  unfold mean at hm ⊢
  simp_rw [eq, hm]
  exact hf.zero_mode h hD hU hx hr

/-! ## The two divisions and the second-order coefficient -/

def cube (f : Coeff) : Coeff := conv (conv f f) f
def second (a : ℝ) (b : V → ℂ) (f : Coeff) :=
  scale b (cube f) - scale (fun _ => 1/2) (bracket f (solve a f))

/-- The second equation has the opposite sign: add {L, ψ} to cancel the
oscillatory part of the second-order coefficient. -/
def psi (a : ℝ) (b : V → ℂ) (f : Coeff) := solve a (-second a b f)

theorem Normal.cubed (hf : Normal U r f) (hU : IsOpen U) (hr : 0 ≤ r) :
    Normal U r (cube f) :=
  (hf.product hf hU hr).product hf hU hr

theorem Normal.series_cube (hf : Normal U r f) (hU : IsOpen U) (hr : 0 ≤ r)
    (hx : x ∈ U) (hθ : θ ∈ strip r) : series (cube f) x θ = series f x θ ^ 3 := by
  rw [cube, (hf.product hf hU hr).weighted.series_conv hf.weighted hx hθ,
    hf.weighted.series_conv hf.weighted hx hθ]
  ring

theorem Normal.cube_zero (hf : Normal U r W) (hU : IsOpen U) (hr : 0 < r)
    {t u : ℝ} (hx : ((t:ℂ),(u:ℂ)) ∈ U) :
    cube W 0 (t,u) = ↑(Twist.meanW3 t u) := by
  rw [← mean_series ((hf.cubed hU hr.le).weighted.summable_at hx hr.le), ← mean_W_cube]
  unfold mean
  simp_rw [show ∀ θ φ : ℝ, series (cube W) (t,u) (θ,φ) = series W (t,u) (θ,φ) ^ 3 from
    fun θ φ => hf.series_cube hU hr.le hx (by simp [strip, hr])]

theorem Normal.second_zero (hf : Normal U r W) (h : Lower a D) (hD : 0 ≤ D)
    (hU : IsOpen U) (hr : D < r) {t u : ℝ} (hx : ((t:ℂ),(u:ℂ)) ∈ U) (b : V → ℂ) :
    second a b W 0 (t,u) =
      b (t,u) * ↑(Twist.meanW3 t u) + ↑(∑' k, Twist.spectralTerm a t u k) := by
  have hp := hf.zero_mode h hD hU hx hr
  have hsum : HasSum (fun k => (Twist.spectralTerm a t u k : ℂ))
      (-(1/2 : ℂ) * bracket W (solve a W) 0 (t,u)) :=
    (hp.mul_left _).congr_fun (fun k => (paired_spectral a t u k (fun j => hf.diff j _ hx)).symm)
  simp only [second, Pi.sub_apply, scale, hf.cube_zero hU (hD.trans_lt hr) hx,
    Complex.ofReal_tsum, hsum.tsum_eq, neg_mul, sub_eq_add_neg]

theorem Normal.negated (hf : Normal U r f) : Normal U r (-f) := by
  have h := hf.scaled (b := fun _ => -1) (norm_nonneg _)
    (fun _ _ => le_rfl) (fun _ _ => differentiableAt_const _)
  rw [show -f = scale (fun _ => -1) f by funext k y; simp [scale]]
  exact h

theorem series_neg (f : Coeff) (x θ : V) : series (-f) x θ = -series f x θ := by
  simp only [series, Pi.neg_apply, neg_mul, tsum_neg]

theorem Normal.second_equation {b : V → ℂ} (hf : Normal U r (second a b f))
    (h : Lower a D) (hD : 0 ≤ D) (hx : x ∈ U) (hθ : θ ∈ strip (r-D)) :
    series (second a b f) x θ + lie a (series (psi a b f) x) θ = second a b f 0 x := by
  rw [psi, hf.negated.homological h hx hθ hD, series_neg, Pi.neg_apply, Pi.neg_apply]
  ring

theorem Normal.solved_loss (hf : Normal U r f) (h : Lower a D) :
    Normal U (r - (D+1)) (solve a f) :=
  (hf.solved h).mono (Subset.refl _) (by linarith)

theorem solve_analytic (a : ℝ) (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (k : Mode) :
    AnalyticOnNhd ℂ (solve a f k) U := by
  intro x hx
  unfold solve
  exact (hf k x hx).neg.div_const

theorem Normal.second_spec (hf : Normal U r f) (af : ∀ k, AnalyticOnNhd ℂ (f k) U)
    (h : Lower a D) (hD : 0 ≤ D) (hU : IsOpen U)
    {δ : ℝ} (hδ : 0 < δ) (hsub : ∀ y ∈ U', ball y δ ⊆ U) (hU' : IsOpen U')
    (hr : 0 ≤ r - (D+1) - 1) {b : V → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ y ∈ U', ‖b y‖ ≤ M) (hd : ∀ y ∈ U', DifferentiableAt ℂ b y) :
    Normal U' (r - (D+1) - 1) (second a b f) ∧
    ∀ y ∈ U', ∀ θ ∈ strip (r - (D+1) - 1),
      series (second a b f) y θ = b y * series f y θ ^ 3 -
        poisson (series f) (series (solve a f)) y θ / 2 := by
  have hg := hf.solved_loss h
  obtain ⟨hn, he⟩ := (hf.mono (Subset.refl _) (by linarith : r - (D+1) ≤ r)).bracket_spec
    hg af (solve_analytic a af) hδ hsub hU hU' hr
  have ht := hf.mono (show U' ⊆ U from fun y hy => hsub y hy (mem_ball_self hδ))
    (by linarith : r - (D+1) - 1 ≤ r)
  have hw := (ht.cubed hU' hr).scaled hM hb hd
  have hk := hn.scaled (b := fun _ => 1/2) (norm_nonneg _) (fun _ _ => le_rfl)
    (fun _ _ => differentiableAt_const _)
  refine ⟨hw.sub hk, fun y hy θ hθ => ?_⟩
  rw [second, hw.weighted.series_sub hk.weighted hy hθ, series_scale, series_scale,
    ht.series_cube hU' hr hy hθ, he y hy θ hθ]
  ring

/-- Both choices of C, extended to complex actions. -/
def C (a : ℝ) (complete : Bool) (y : V) : ℂ :=
  if complete then (1 + a * y.1 + y.2)^7 else 0

theorem C_analytic (a : ℝ) (complete : Bool) (x : V) : AnalyticAt ℂ (C a complete) x := by
  cases complete
  · exact analyticAt_const
  · exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).add analyticAt_snd).pow 7

theorem C_real (a t u : ℝ) (complete : Bool) :
    C a complete (t,u) = ↑(Elliptic.weight complete (a * t) u) := by
  cases complete <;> simp [C, Elliptic.weight]

def χ (a : ℝ) := solve a W
def H₂ (a : ℝ) (complete : Bool) := second a (C a complete) W
def ψ (a : ℝ) (complete : Bool) := psi a (C a complete) W

/-! ## Joint analyticity

We record the power series conclusion in addition to complex Fréchet
differentiability. We use a common Taylor radius for all summands.
Iterating Schwarz on n concentric balls gives (2n/R)ⁿ. Division by n!
makes this a geometric bound, so Taylor expansion commutes with the sum.
-/

section Taylor
open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type} {S : Set E} {z : E} {F : E → ℂ} {M δ : ℝ}

private theorem iter_bound (ha : AnalyticOnNhd ℂ F S) (hb : ∀ y ∈ S, ‖F y‖ ≤ M)
    (hδ : 0 < δ) (n : ℕ) (hz : z ∈ S) (hsub : ball z (n * δ) ⊆ S) :
    ‖iteratedFDeriv ℂ n F z‖ ≤ M * (2 / δ)^n := by
  induction n generalizing z with
  | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hb z hz
  | succ n ih =>
    rw [← norm_fderiv_iteratedFDeriv]
    have hsmall : ball z δ ⊆ S := by
      apply Subset.trans _ hsub
      apply ball_subset_ball
      rw [Nat.cast_succ, add_mul, one_mul]
      exact le_add_of_nonneg_left (by positivity)
    have haux (y : E) (hy : y ∈ ball z δ) :
        ‖iteratedFDeriv ℂ n F y‖ ≤ M * (2/δ)^n := by
      apply ih (hsmall hy)
      intro w hw
      apply hsub
      rw [mem_ball, Nat.cast_succ, add_mul, one_mul]
      exact (dist_triangle w y z).trans_lt (add_lt_add (mem_ball.mp hw) (mem_ball.mp hy))
    exact (schwarz_bound hδ (Subset.refl (ball z δ))
      (fun y hy => (ha.iteratedFDeriv n y (hsmall hy)).differentiableAt) haux).trans_eq (by ring)

private def taylor (F : E → ℂ) (z : E) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n F z

private theorem taylor_bound (ha : AnalyticOnNhd ℂ F S) (hb : ∀ y ∈ S, ‖F y‖ ≤ M)
    (hR : 0 < R) (hsub : ball z R ⊆ S) (n : ℕ) :
    ‖taylor F z n‖ * (R / (2 * Real.exp 1))^n ≤ M := by
  have hz := hsub (mem_ball_self hR)
  have hM := (norm_nonneg _).trans (hb z hz)
  by_cases hn : n = 0
  · subst n
    simpa [taylor, norm_iteratedFDeriv_zero] using hb z hz
  have hn' : 0 < (n:ℝ) := by positivity
  have hd := iter_bound ha hb (show 0 < R / n by positivity) n hz
    (by rwa [mul_div_cancel₀ _ hn'.ne'])
  rw [taylor, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity : 0 ≤ (R / (2 * Real.exp 1))^n)).trans ?_
  have hp : (n:ℝ)^n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.pow_div_factorial_le_exp _ hn'.le n
  calc
    _ = M * ((n:ℝ)^n / n.factorial) / (Real.exp 1 ^ n) := by
      rw [mul_left_comm _ M, mul_assoc, mul_assoc, ← mul_pow,
        show 2 / (R / n) * (R / (2 * Real.exp 1)) = n / Real.exp 1 by field_simp, div_pow]
      ring
    _ ≤ M := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hp hM)

private theorem taylor_hasSum {ρ : ℝ≥0} (hρ : 0 < ρ)
    (ha : AnalyticOnNhd ℂ F S) (hsub : ball z (ρ:ℝ) ⊆ S)
    (hb : ∀ n : ℕ, ‖taylor F z n‖ * (ρ:ℝ)^n ≤ M)
    {y : E} (hy : y ∈ ball 0 (ρ:ℝ)) :
    HasSum (fun n => taylor F z n (fun _ => y)) (F (z+y)) := by
  let p := taylor F z
  have hρ' : 0 < (ρ:ℝ) := hρ
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound M hb
  have hinc : ball (0:E) (ρ:ℝ) ⊆ eball (0:E) p.radius := by
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball hrad
  have hg : AnalyticOnNhd ℂ (fun w => F (z+w)) (ball (0:E) (ρ:ℝ)) := by
    intro w hw
    have hw' : z+w ∈ ball z (ρ:ℝ) := by simpa [mem_ball, dist_eq_norm_sub] using hw
    exact (ha _ (hsub hw')).comp (analyticAt_const.add analyticAt_id)
  have he : p.sum =ᶠ[𝓝 (0:E)] (fun w => F (z+w)) := by
    obtain ⟨q,d,hq⟩ := ha z (hsub (mem_ball_self hρ'))
    filter_upwards [Metric.eball_mem_nhds (0:E) hq.r_pos, ball_mem_nhds (0:E) hρ'] with w hw hw'
    exact (p.hasSum (hinc hw')).unique (hq.hasSum_iteratedFDeriv hw)
  have he' := (show AnalyticOnNhd ℂ p.sum (ball (0:E) (ρ:ℝ)) from
    fun w hw => FormalMultilinearSeries.analyticOnNhd w (hinc hw)).eqOn_of_preconnected_of_eventuallyEq
    hg (convex_ball (0:E) (ρ:ℝ)).isPreconnected (mem_ball_self hρ') he
  rw [← show p.sum y = F (z+y) from he' hy]
  exact p.hasSum (hinc hy)

theorem analytic_tsum {G : ι → E → ℂ} {u : ι → ℝ}
    (ho : IsOpen S) (hu : Summable u) (ha : ∀ i, AnalyticOnNhd ℂ (G i) S)
    (hb : ∀ i y, y ∈ S → ‖G i y‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun w => ∑' i, G i w) S := by
  intro z hz
  obtain ⟨T,hT,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  let ρ : ℝ≥0 := ⟨T / (2 * Real.exp 1), by positivity⟩
  have hρ : 0 < (ρ:ℝ) := show 0 < T / (2 * Real.exp 1) by positivity
  have hρ' : 0 < ρ := hρ
  have hs : ball z (ρ:ℝ) ⊆ S := by
    refine (ball_subset_ball ?_).trans hsub
    exact div_le_self hT.le (by linarith [Real.add_one_le_exp 1])
  let p := fun i => taylor (G i) z
  have hu₀ : 0 ≤ u := fun i => (norm_nonneg _).trans (hb i z hz)
  have hn (i : ι) (n : ℕ) : ‖p i n‖ * (ρ:ℝ)^n ≤ u i :=
    taylor_bound (ha i) (hb i) hT hsub n
  have hn' (i : ι) (n : ℕ) : ‖p i n‖ ≤ u i / (ρ:ℝ)^n := (le_div_iff₀ (by positivity)).mpr (hn i n)
  have hsum (n : ℕ) : Summable (fun i => ‖p i n‖) :=
    (hu.div_const _).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hn' i n)
  let P : FormalMultilinearSeries ℂ E ℂ := fun n => ∑' i, p i n
  refine ⟨P, ↑ρ, P.le_radius_of_bound (∑' i, u i) ?_, by positivity, ?_⟩
  · intro n
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsum n))
      (by positivity : 0 ≤ (ρ:ℝ)^n)).trans ?_
    rw [← (hsum n).tsum_mul_right]
    exact ((hsum n).mul_right _).tsum_le_tsum (fun i => hn i n) hu
  · intro y hy
    rw [Metric.eball_coe] at hy
    have hq : ‖y‖ / (ρ:ℝ) < 1 := (div_lt_one hρ).mpr (mem_ball_zero_iff.mp hy)
    have hgeom := summable_geometric_of_lt_one (by positivity) hq
    let a : ι → ℕ → ℂ := fun i n => p i n (fun _ => y)
    have hs' : Summable fun w : ι × ℕ => a w.1 w.2 := by
      refine .of_norm_bounded (hu.mul_of_nonneg hgeom hu₀ (fun _ => by positivity)) ?_
      rintro ⟨i,n⟩
      refine ((p i n).le_opNorm _).trans ?_
      simp only [Finset.prod_const, Finset.card_fin, div_pow]
      refine (mul_le_mul_of_nonneg_right (hn' i n) (by positivity : 0 ≤ ‖y‖^n)).trans_eq ?_
      ring
    have hcoef (i : ι) : ∑' n, a i n = G i (z+y) :=
      (taylor_hasSum hρ' (ha i) hs (hn i) hy).tsum_eq
    have ht : Summable fun n => ∑' i, a i n := hs'.prod_symm.prod
    have he : ∑' n, ∑' i, a i n = ∑' i, G i (z+y) := by
      have hunc : Summable (Function.uncurry a) := hs'
      rw [hunc.tsum_comm]
      exact tsum_congr hcoef
    rw [← he]
    exact ht.hasSum.congr_fun fun n => tsum_apply (hsum n).of_norm (fun _ => y)

end Taylor

def Regular (U : Set V) (f : Coeff) : Prop := ∀ k, AnalyticOnNhd ℂ (f k) U

theorem Normal.analytic (hf : Normal U r f) (af : Regular U f) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun z : V × V => series f z.1 z.2) (U ×ˢ strip r) := by
  obtain ⟨u, hu, _, hb⟩ := hf.weighted
  refine analytic_tsum (G := term f) (hU.prod (isOpen_strip r)) hu ?_ ?_
  · intro k z hz
    have h₁ : AnalyticAt ℂ (fun y : V => dot k y) z.2 :=
      (analyticAt_const.mul analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)
    have h₂ : AnalyticAt ℂ (wave k) z.2 := (analyticAt_const.mul h₁).cexp
    exact ((af k z.1 hz.1).comp analyticAt_fst).mul (h₂.comp analyticAt_snd)
  · intro k y hy
    rw [term, norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_wave_le hy.2 k) (norm_nonneg _)).trans (hb k y.1 hy.1)

theorem Regular.product (af : Regular U f) (ag : Regular U g)
    (hf : Normal U r f) (hg : Normal U r g) (ho : IsOpen U) (hr : 0 ≤ r) :
    Regular U (conv f g) := by
  obtain ⟨u, hu, hu₀, hfu⟩ := (hf.mono (Subset.refl _) hr).weighted
  obtain ⟨v, hv, hv₀, hgv⟩ := (hg.mono (Subset.refl _) hr).weighted
  simp only [zero_mul, Real.exp_zero, mul_one] at hfu hgv
  have hs : Summable fun p : Mode × Mode => u p.2 * v (p.1 - p.2) :=
    split.summable_iff.mpr (hu.mul_of_nonneg hv hu₀ hv₀)
  intro k
  refine analytic_tsum (G := fun j y => f j y * g (k-j) y) ho (hs.prod_factor k)
    (fun j y hy => (af j y hy).mul (ag _ y hy)) ?_
  intro j y hy
  rw [norm_mul]
  exact mul_le_mul (hfu _ _ hy) (hgv _ _ hy) (norm_nonneg _) (hu₀ _)

theorem Regular.mono (af : Regular U f) (h : U' ⊆ U) : Regular U' f :=
  fun k y hy => af k y (h hy)

theorem Regular.solved (af : Regular U f) (a : ℝ) : Regular U (solve a f) :=
  solve_analytic a af

theorem Regular.angular (af : Regular U f) (v : V) : Regular U (angle v f) :=
  fun k y hy => analyticAt_const.mul (af k y hy)

theorem Regular.action_deriv (af : Regular U f) (v : V) : Regular U (action v f) := by
  intro k y hy
  exact (ContinuousLinearMap.apply ℂ ℂ v).analyticAt _ |>.comp (af k y hy).fderiv

theorem Regular.cross (af : Regular U f) (ag : Regular U g) (hf : Normal U r f)
    (hg : Normal U r g) {δ : ℝ} (hδ : 0 < δ) (hU : ∀ y ∈ U', ball y δ ⊆ U)
    (ho' : IsOpen U') (hr : 0 ≤ r-1) (v : V) : Regular U' (crossTerm v f g) := by
  have hsub : U' ⊆ U := fun y hy => hU y hy (mem_ball_self hδ)
  have df := (hf.action_deriv_normal af hδ hU v).mono (Subset.refl _) (sub_le_self r zero_le_one)
  have dg := (hg.action_deriv_normal ag hδ hU v).mono (Subset.refl _) (sub_le_self r zero_le_one)
  have tf := (hf.angular v).mono hsub le_rfl
  have tg := (hg.angular v).mono hsub le_rfl
  have h₁ := ((af.angular v).mono hsub).product ((ag.action_deriv v).mono hsub) tf dg ho' hr
  have h₂ := ((af.action_deriv v).mono hsub).product ((ag.angular v).mono hsub) df tg ho' hr
  exact fun k y hy => (h₁ k y hy).sub (h₂ k y hy)

theorem Regular.second_reg (af : Regular U f) (hf : Normal U r f)
    (h : Lower a D) (hD : 0 ≤ D) (ho : IsOpen U)
    {δ : ℝ} (hδ : 0 < δ) (hsub : ∀ y ∈ U', ball y δ ⊆ U) (ho' : IsOpen U')
    (hr : 0 ≤ r - (D+1) - 1) {b : V → ℂ} (hb : AnalyticOnNhd ℂ b U') :
    Regular U' (second a b f) := by
  have hu : U' ⊆ U := fun y hy => hsub y hy (mem_ball_self hδ)
  have hh := af.cross (af.solved a) (hf.mono (Subset.refl _) (by linarith : r - (D+1) ≤ r))
    (hf.solved_loss h) hδ hsub ho' hr
  have hr' : 0 ≤ r := by linarith
  have hc := (af.product af hf hf ho hr').product af (hf.product hf ho hr') hf ho hr'
  intro k y hy
  have hbr : AnalyticAt ℂ (bracket f (solve a f) k) y :=
    (hh e₁ k y hy).add (hh e₂ k y hy)
  exact ((hb y hy).mul (hc k y (hu hy))).sub (analyticAt_const.mul hbr)

/-- The two homological equations use the original θ, with ω = (a,−1).
This packages a common action polydisc and the actual widths used. -/
structure Divisions (a D R : ℝ) (complete : Bool) : Prop where
  lower : Lower a D
  Dpos : 0 < D
  Rpos : 0 < R
  source_reg : Regular (ball 0 R) W
  forcing_reg : Regular (ball 0 R) (H₂ a complete)
  source : Normal (ball 0 R) (4*D+12) W
  first : Normal (ball 0 R) (3*D+11) (χ a)
  bracket_normal : Normal (ball 0 R) (3*D+10) (bracket W (χ a))
  bracket_eq : ∀ y ∈ ball (0:V) R, ∀ θ ∈ strip (3*D+10),
    series (bracket W (χ a)) y θ = poisson (series W) (series (χ a)) y θ
  forcing : Normal (ball 0 R) (3*D+10) (H₂ a complete)
  last : Normal (ball 0 R) (2*D+9) (ψ a complete)
  forcing_eq : ∀ y ∈ ball (0:V) R, ∀ θ ∈ strip (3*D+10),
    series (H₂ a complete) y θ = C a complete y * series W y θ ^ 3 -
      poisson (series W) (series (χ a)) y θ / 2

variable {R : ℝ} {complete : Bool}

theorem Lower.divisions (h : Lower a D) (hD : 0 < D) (complete : Bool) :
    ∃ R, Divisions a D R complete := by
  obtain ⟨T,hT,hw,ha⟩ := W_normal (4*D+12)
  let b := C a complete
  have hc := (C_analytic a complete 0).continuousAt.norm
  obtain ⟨S,hS,hs⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually (gt_mem_nhds (lt_add_one ‖b 0‖)))
  let R := min (T/2) S
  have hR : 0 < R := lt_min (half_pos hT) hS
  have hsub : ball (0:V) R ⊆ ball 0 T :=
    ball_subset_ball ((min_le_left _ _).trans (half_le_self hT.le))
  have hball : ∀ y ∈ ball (0:V) R, ball y (T/2) ⊆ ball 0 T := by
    intro y hy z hz
    have hy' : y ∈ ball (0:V) (T/2) := ball_subset_ball (min_le_left _ _) hy
    rw [mem_ball] at hy' hz ⊢
    linarith [dist_triangle z y 0]
  have hc' : ∀ y ∈ ball (0:V) R, ‖b y‖ ≤ ‖b 0‖ + 1 :=
    fun y hy => le_of_lt (hs (ball_subset_ball (min_le_right _ _) hy))
  obtain ⟨hh,he⟩ := hw.second_spec ha h hD.le isOpen_ball (half_pos hT) hball isOpen_ball
    (by linarith) (by positivity : 0 ≤ ‖b 0‖ + 1) hc' (fun y _ => (C_analytic a complete y).differentiableAt)
  rw [show 4*D+12-(D+1)-1 = 3*D+10 by ring] at hh he
  have hw' := hw.mono hsub le_rfl
  have ha' : Regular (ball 0 T) W := ha
  have hs' := ha'.second_reg hw h hD.le isOpen_ball (half_pos hT) hball isOpen_ball
    (by linarith) (b := b) (fun y _ => C_analytic a complete y)
  have hχ : Normal (ball 0 T) (3*D+11) (χ a) :=
    (hw.solved_loss h).mono (Subset.refl _) (by linarith)
  obtain ⟨hbr,hbr'⟩ := (hw.mono (Subset.refl _) (by linarith : 3*D+11 ≤ 4*D+12)).bracket_spec
    hχ ha (solve_analytic a ha) (half_pos hT) hball isOpen_ball isOpen_ball (by linarith)
  rw [show 3*D+11-1 = 3*D+10 by ring] at hbr hbr'
  refine ⟨R,h,hD,hR,ha'.mono hsub,hs',hw',?_,hbr,hbr',hh,?_,he⟩
  · exact (hw'.solved_loss h).mono (Subset.refl _) (by linarith)
  · exact (hh.negated.solved_loss h).mono (Subset.refl _) (by linarith)

theorem divisions_of_not_exceptional (ha : ¬ Exceptional a) :
    ∃ D, ∀ complete, ∃ R, Divisions a D R complete := by
  obtain ⟨D,hD,h⟩ := exists_lower ha
  exact ⟨D,h.divisions hD⟩

theorem Divisions.first_equation (H : Divisions a D R complete)
    (hx : x ∈ ball (0:V) R) (hθ : θ ∈ strip (3*D+11)) :
    lie a (series (χ a) x) θ = series W x θ - 1 := by
  have hθ' : θ ∈ strip (4*D+12-D) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [χ, H.source.homological H.lower hx hθ' H.Dpos.le, W_zero]

theorem Divisions.second_equation (H : Divisions a D R complete)
    (hx : x ∈ ball (0:V) R) (hθ : θ ∈ strip (2*D+9)) :
    C a complete x * series W x θ ^ 3 - poisson (series W) (series (χ a)) x θ / 2 +
      lie a (series (ψ a complete) x) θ = H₂ a complete 0 x := by
  have hθ' : θ ∈ strip (3*D+10) := ⟨by linarith [hθ.1, H.Dpos], by linarith [hθ.2,H.Dpos]⟩
  have hθ'' : θ ∈ strip (3*D+10-D) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [← H.forcing_eq x hx θ hθ']
  exact H.forcing.second_equation H.lower H.Dpos.le hx hθ''

theorem Divisions.Z (H : Divisions a D R complete) {t u : ℝ}
    (hx : ((t:ℂ),(u:ℂ)) ∈ ball (0:V) R) :
    H₂ a complete 0 (t,u) = ↑(Elliptic.weight complete (a*t) u * Twist.meanW3 t u +
      ∑' k, Twist.spectralTerm a t u k) := by
  rw [H₂, H.source.second_zero H.lower H.Dpos.le isOpen_ball (by linarith [H.Dpos]) hx, C_real]
  push_cast
  rfl

theorem Divisions.source_analytic (H : Divisions a D R complete) :
    AnalyticOnNhd ℂ (fun z : V × V => series W z.1 z.2)
      (ball 0 R ×ˢ strip (4*D+12)) :=
  H.source.analytic H.source_reg isOpen_ball

theorem Divisions.Z_analytic (H : Divisions a D R complete) :
    AnalyticOnNhd ℂ (H₂ a complete 0) (ball 0 R) := H.forcing_reg 0

theorem Divisions.first_analytic (H : Divisions a D R complete) :
    AnalyticOnNhd ℂ (fun z : V × V => series (χ a) z.1 z.2)
      (ball 0 R ×ˢ strip (3*D+11)) :=
  H.first.analytic (H.source_reg.solved a) isOpen_ball

theorem Divisions.second_analytic (H : Divisions a D R complete) :
    AnalyticOnNhd ℂ (fun z : V × V => series (ψ a complete) z.1 z.2)
      (ball 0 R ×ˢ strip (2*D+9)) := by
  have hn : Regular (ball 0 R) (-H₂ a complete) :=
    fun k y hy => (H.forcing_reg k y hy).neg
  exact H.last.analytic (hn.solved a) isOpen_ball

theorem Divisions.mean_bracket (H : Divisions a D R complete) (hx : x ∈ ball (0:V) R) :
    HasSum (paired a W x) (mean (poisson (series W) (series (χ a)) x)) :=
  H.source.mean_bracket H.lower H.Dpos.le isOpen_ball hx (by linarith [H.Dpos])
    H.bracket_normal hx (H.bracket_eq x hx) (by linarith [H.Dpos])

theorem Divisions.spectral_sum (H : Divisions a D R complete) {t u : ℝ}
    (hx : ((t:ℂ),(u:ℂ)) ∈ ball (0:V) R) :
    HasSum (fun k => (Twist.spectralTerm a t u k : ℂ))
      (-(1/2 : ℂ) * mean (poisson (series W) (series (χ a)) (t,u))) :=
  ((H.mean_bracket hx).mul_left _).congr_fun
    (fun k => (paired_spectral a t u k (fun j => H.source.diff j _ hx)).symm)

theorem Divisions.real_spectral_sum (H : Divisions a D R complete) {t u : ℝ}
    (hx : ((t:ℂ),(u:ℂ)) ∈ ball (0:V) R) :
    HasSum (Twist.spectralTerm a t u)
      (-(1/2 : ℂ) * mean (poisson (series W) (series (χ a)) (t,u))).re := by
  simpa using (H.spectral_sum hx).mapL Complex.reCLM

/-! ## Periodicity and the real slice -/

theorem series_periods (f : Coeff) (x θ : V) (m n : ℤ) :
    series f x (θ + ((2*Real.pi:ℝ) * (m:ℂ), (2*Real.pi:ℝ) * (n:ℂ))) = series f x θ := by
  apply tsum_congr
  intro k
  have he : Complex.I * dot k (θ + ((2*Real.pi:ℝ) * (m:ℂ), (2*Real.pi:ℝ) * (n:ℂ))) =
      Complex.I * dot k θ + ↑(k.1*m + k.2*n) * (2 * Real.pi * Complex.I) := by
    simp only [dot, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  rw [wave, he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, wave]

def Hermitian (f : Coeff) : Prop :=
  ∀ k : Mode, ∀ t u : ℝ, f (-k) (t,u) = conj (f k (t,u))

theorem Hermitian.real_series (hf : Hermitian f) (t u θ φ : ℝ) :
    conj (series f (t,u) (θ,φ)) = series f (t,u) (θ,φ) := by
  unfold series
  rw [Complex.conj_tsum]
  conv_rhs => rw [← (Equiv.neg Mode).tsum_eq]
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply, hf k t u, wave_real, Prod.fst_neg, Prod.snd_neg,
    Twist.wave_neg, map_mul]

theorem single_conj (k : ℤ) (t : ℝ) : single (-k) t = conj (single k t) := by
  by_cases hk : 2 ∣ k
  · obtain ⟨m,rfl⟩ := hk
    rw [← mul_neg, single_even, single_even]
    by_cases hz : m = 0
    · simp [hz, harmonic]
    rcases lt_or_gt_of_ne hz with hm|hm
    · rw [harmonic, harmonic, ite_eq_right (show ¬ -m < 0 by omega), ite_eq_left hm]
      simp [amp, sub_eq_add_neg]
    · rw [harmonic, harmonic, ite_eq_left (show -m < 0 by omega), ite_eq_right hm.not_gt]
      simp [amp]
  · simp [single, hk]

theorem W_hermitian : Hermitian W := by
  intro k t u
  simp only [W, Prod.fst_neg, Prod.snd_neg, single_conj, map_mul]

theorem Hermitian.solved (hf : Hermitian f) (a : ℝ) : Hermitian (solve a f) := by
  intro k t u
  have hneg : divisor a (-k) = -divisor a k := by simp [divisor]; ring
  simp [solve, hf k t u, hneg]

theorem Hermitian.product (hf : Hermitian f) (hg : Hermitian g) : Hermitian (conv f g) := by
  intro k t u
  unfold conv
  rw [Complex.conj_tsum]
  conv_lhs => rw [← (Equiv.neg Mode).tsum_eq]
  apply tsum_congr
  intro j
  rw [Equiv.neg_apply, show -k - -j = -(k-j) by abel, hf, hg, map_mul]

theorem Hermitian.angular (hf : Hermitian f) (m n : ℝ) :
    Hermitian (angle (m,n) f) := by
  intro k t u
  simp [angle, dot, hf k t u]
  ring

private theorem real_line_deriv (f : Coeff) (k : Mode) (t u m n : ℝ)
    (hd : DifferentiableAt ℂ (f k) (t,u)) :
    HasDerivAt (fun r : ℝ => f k (↑(t + r*m), ↑(u + r*n))) (action (m,n) f k (t,u)) 0 := by
  have h : HasDerivAt (fun z : ℂ => f k (((↑t,↑u) : V) + z • ((↑m,↑n) : V)))
      (action (m,n) f k (t,u)) ↑(0:ℝ) := by
    have hd' : DifferentiableAt ℂ (f k) (((↑t,↑u) : V) + (0:ℂ) • ((↑m,↑n) : V)) := by
      simpa only [zero_smul, add_zero] using hd
    simpa only [Complex.ofReal_zero, zero_smul, add_zero, Function.comp_def, action] using
      hd'.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line ((↑t,↑u) : V) ((↑m,↑n) : V))
  simpa [Prod.mk_add_mk] using h.comp_ofReal

theorem Hermitian.action_deriv (hf : Hermitian f)
    (hd : ∀ k, ∀ t u : ℝ, DifferentiableAt ℂ (f k) (t,u)) (m n : ℝ) :
    Hermitian (action (m,n) f) := by
  intro k t u
  have h := real_line_deriv f (-k) t u m n (hd _ _ _)
  simp_rw [hf k] at h
  exact h.unique (real_line_deriv f k t u m n (hd _ _ _)).star

theorem Hermitian.cross (hf : Hermitian f) (hg : Hermitian g)
    (df : ∀ k, ∀ t u : ℝ, DifferentiableAt ℂ (f k) (t,u))
    (dg : ∀ k, ∀ t u : ℝ, DifferentiableAt ℂ (g k) (t,u)) (m n : ℝ) :
    Hermitian (crossTerm (m,n) f g) := by
  have h₁ := (hf.angular m n).product (hg.action_deriv dg m n)
  have h₂ := (hf.action_deriv df m n).product (hg.angular m n)
  intro k t u
  rw [crossTerm, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h₁, h₂, map_sub]

theorem first_real (a t u θ φ : ℝ) :
    conj (series (χ a) (t,u) (θ,φ)) = series (χ a) (t,u) (θ,φ) :=
  (W_hermitian.solved a).real_series t u θ φ

theorem forcing_hermitian (a : ℝ) (complete : Bool) : Hermitian (H₂ a complete) := by
  have hW (k : Mode) (t u : ℝ) : AnalyticAt ℂ (W k) (t,u) := by
    have hn (s : ℝ) : 1 + (s:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show 1 + s^2 ≠ 0 by positivity)
    have aux (x : V) (h₁ : 1 + x.1^2 ≠ 0) (h₂ : 1 + x.2^2 ≠ 0) :
        AnalyticAt ℂ (W k) x :=
      ((single_analytic h₁ k.1).comp analyticAt_fst).mul
        ((single_analytic h₂ k.2).comp analyticAt_snd)
    exact aux (t,u) (hn t) (hn u)
  have dχ (k : Mode) (t u : ℝ) : DifferentiableAt ℂ (χ a k) (t,u) := by
    have h : AnalyticAt ℂ (χ a k) (t,u) := (hW k t u).neg.div_const
    exact h.differentiableAt
  have hcr := W_hermitian.cross (W_hermitian.solved a)
    (fun k t u => (hW k t u).differentiableAt) dχ
  have h₁ : Hermitian (crossTerm e₁ W (χ a)) := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, e₁, e₂, χ] using hcr 1 0
  have h₂ : Hermitian (crossTerm e₂ W (χ a)) := by
    simpa only [Complex.ofReal_one, Complex.ofReal_zero, e₁, e₂, χ] using hcr 0 1
  have hcu : Hermitian (cube W) := (W_hermitian.product W_hermitian).product W_hermitian
  intro k t u
  change C a complete (t,u) * cube W (-k) (t,u) -
    1/2 * (crossTerm e₁ W (χ a) (-k) (t,u) + crossTerm e₂ W (χ a) (-k) (t,u)) =
    conj (C a complete (t,u) * cube W k (t,u) -
      1/2 * (crossTerm e₁ W (χ a) k (t,u) + crossTerm e₂ W (χ a) k (t,u)))
  rw [hcu, h₁, h₂, C_real]
  have htwo : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  simp [htwo]

theorem second_real (a t u θ φ : ℝ) (complete : Bool) :
    conj (series (ψ a complete) (t,u) (θ,φ)) = series (ψ a complete) (t,u) (θ,φ) := by
  have hh : Hermitian (-H₂ a complete) := by
    intro k x y
    simp only [Pi.neg_apply, forcing_hermitian a complete k x y, map_neg]
  exact (hh.solved a).real_series t u θ φ

/-- Along the unperturbed angular motion the ordinary derivative is
the negative of the linear Hamiltonian acting in the first bracket slot. -/
theorem Normal.along (hf : Normal U r f) (hx : x ∈ U) (hθ : θ ∈ strip r) (a : ℝ) :
    HasDerivAt (fun z : ℂ => series f x (θ + z • omega a)) (-lie a (series f x) θ) 0 := by
  have hd : DifferentiableAt ℂ (series f x) (θ + (0:ℂ) • omega a) := by
    rw [zero_smul, add_zero]
    refine (normal_tsum (F := fun k y => f k x * wave k y)
      (isOpen_strip r) hθ (hf.weighted.summable hx)
      (fun k y _ => by unfold wave dot; fun_prop) ?_).2.differentiableAt
    intro k y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_wave_le hy k) (norm_nonneg _)
  simpa only [zero_smul, add_zero, Function.comp_def, lie, neg_neg] using
    hd.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line θ (omega a))

theorem Divisions.first_along (H : Divisions a D R complete) {t u : ℝ}
    (hx : ((t:ℂ),(u:ℂ)) ∈ ball (0:V) R) (θ φ : ℝ) :
    HasDerivAt (fun s : ℝ => series (χ a) (t,u) (↑(θ+s*a), ↑(φ-s)))
      (1 - 1 / ↑(Twist.B t θ * Twist.B u φ)) 0 := by
  have hθ : ((θ:ℂ),(φ:ℂ)) ∈ strip (3*D+11) := by
    have h : 0 < 3*D+11 := by linarith [H.Dpos]
    simp [strip,h]
  have hd := H.first.along hx hθ a
  rw [H.first_equation hx hθ, series_W_real, neg_sub, ← Complex.ofReal_zero] at hd
  simpa [omega, sub_eq_add_neg] using hd.comp_ofReal

theorem Divisions.second_along (H : Divisions a D R complete) {t u : ℝ}
    (hx : ((t:ℂ),(u:ℂ)) ∈ ball (0:V) R) (θ φ : ℝ) :
    HasDerivAt (fun s : ℝ => series (ψ a complete) (t,u) (↑(θ+s*a), ↑(φ-s)))
      (series (H₂ a complete) (t,u) (θ,φ) - H₂ a complete 0 (t,u)) 0 := by
  have hθ : ((θ:ℂ),(φ:ℂ)) ∈ strip (2*D+9) := by
    have h : 0 < 2*D+9 := by linarith [H.Dpos]
    simp [strip,h]
  have hd := H.last.along hx hθ a
  have hθ' : ((θ:ℂ),(φ:ℂ)) ∈ strip (3*D+10-D) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have he : series (H₂ a complete) (↑t,↑u) (↑θ,↑φ) +
      lie a (series (ψ a complete) (↑t,↑u)) (↑θ,↑φ) = H₂ a complete 0 (↑t,↑u) :=
    H.forcing.second_equation H.lower H.Dpos.le hx hθ'
  rw [← he, show ∀ x y : ℂ, x - (x+y) = -y by intros; ring]
  rw [← Complex.ofReal_zero] at hd
  simpa [omega, sub_eq_add_neg] using hd.comp_ofReal

end Elliptic.Fourier
