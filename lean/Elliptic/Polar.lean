module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Poisson

/-!
# Polar coordinates and the resonant average (§2)
-/

@[expose] public section

noncomputable section

namespace Elliptic.Polar

open Poisson
open scoped Real

/-! ### The sign of the momentum -/

/-- The complex coordinate is position minus i times momentum. -/
def z (a : ℝ × ℝ) : ℂ := a.1 - a.2 * Complex.I

/-- Canonical coordinates of a point with action `x` and angle `θ`. -/
def coord (x θ : ℝ) : ℝ × ℝ :=
  (√(2 * x) * Real.cos θ, -√(2 * x) * Real.sin θ)

@[simp] theorem z_re (a : ℝ × ℝ) : (z a).re = a.1 := by simp [z]

@[simp] theorem z_im (a : ℝ × ℝ) : (z a).im = -a.2 := by simp [z]

theorem z_injective : Function.Injective z := by
  intro a b h
  exact Prod.ext (by simpa using congrArg Complex.re h)
    (by simpa using congrArg Complex.im h)

theorem z_coord (x θ : ℝ) :
    z (coord x θ) = (√(2 * x) : ℝ) * phase θ := by
  apply Complex.ext
  · rw [z_re, Complex.re_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re]
    rfl
  · rw [z_im, Complex.im_ofReal_mul, phase, Complex.exp_ofReal_mul_I_im]
    simp [coord]

theorem norm_z_sq (a : ℝ × ℝ) : ‖z a‖ ^ 2 = 2 * act a := by
  rw [Complex.sq_norm, Complex.normSq_apply, z_re, z_im, act]
  ring

@[simp] theorem act_coord {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) : act (coord x θ) = x := by
  have h := norm_z_sq (coord x θ)
  rw [z_coord, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by positivity)] at h
  linarith

/-- The inverse formula is valid at the origin as well. -/
theorem coord_act_arg (a : ℝ × ℝ) : coord (act a) (z a).arg = a := by
  apply z_injective
  rw [z_coord, ← norm_z_sq, Real.sqrt_sq (norm_nonneg _)]
  exact Complex.norm_mul_exp_arg_mul_I _

theorem factor_eq_complex (a : ℝ × ℝ) :
    factor a = 1 + 2 * act a ^ 2 + (z a ^ 2).im + act a * (z a ^ 2).re := by
  rw [factor, sq (z a), Complex.mul_im, Complex.mul_re, z_re, z_im]
  ring

theorem factor_coord {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    factor (coord x θ) = B x θ := by
  rw [factor_eq_complex, act_coord hx, z_coord, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), phase_pow, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
    phase, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, B]
  push_cast
  ring

theorem factor_eq_B (a : ℝ × ℝ) : factor a = B (act a) (z a).arg := by
  have ha : 0 ≤ act a := by unfold act; positivity
  simpa only [coord_act_arg] using factor_coord ha (z a).arg

/-- The time mean from Poisson is exactly the average of the reciprocal
of the product of the two Cartesian factors along the rational rotation. -/
theorem mean_eq_factor_average (p q : ℕ) (ν : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (θ φ : ℝ) :
    mean p q ν x y θ φ =
      (∫ t in (0 : ℝ)..period q ν, 1 /
        (factor (coord x (θ + t * (ν * (p / (q : ℝ))))) * factor (coord y (φ - t * ν)))) /
        period q ν := by
  simp only [mean, factor_coord hx, factor_coord hy, one_div, mul_inv]

/-! ### Uniform bounds on the resonant amplitude -/

theorem norm_d_pos {x : ℝ} (hx : 0 < x) : 0 < ‖d x‖ := by
  rw [norm_d hx.le]
  positivity

theorem norm_d_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖d x‖ ≤ ‖d y‖ := by
  have h : ‖d x‖ ^ 2 ≤ ‖d y‖ ^ 2 := by
    rw [norm_d_sq, norm_d_sq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hx hxy 2]
  nlinarith [norm_nonneg (d y)]

theorem norm_resonant_pos (p q : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (θ φ : ℝ) :
    0 < ‖resonant p q x y θ φ‖ := by
  rw [norm_resonant]
  exact mul_pos (pow_pos (norm_d_pos hx) _) (pow_pos (norm_d_pos hy) _)

/-- A rate depending only on the lower endpoint and an upper bound for p/q. -/
def rate (u M : ℝ) : ℝ := -(1 + M) * Real.log ‖d u‖

theorem rate_pos {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M) : 0 < rate u M :=
  mul_pos_of_neg_of_neg (by linarith) (Real.log_neg (norm_d_pos hu) (norm_d_lt_one u))

theorem amplitude_lower {u M x y : ℝ} (hu : 0 < u) (hx : u ≤ x) (hy : u ≤ y)
    {p q : ℕ} (hpq : (p : ℝ) ≤ M * q) (θ φ : ℝ) :
    Real.exp (-rate u M * q) ≤ ‖resonant p q x y θ φ‖ := by
  rw [norm_resonant]
  calc
    _ ≤ Real.exp (q * Real.log ‖d u‖ + p * Real.log ‖d u‖) := by
      apply Real.exp_le_exp.mpr
      unfold rate
      linarith only [mul_le_mul_of_nonpos_right hpq
        (Real.log_neg (norm_d_pos hu) (norm_d_lt_one u)).le]
    _ = ‖d u‖ ^ q * ‖d u‖ ^ p := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (norm_d_pos hu)]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_d_mono hu.le hx) _)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_d_mono hu.le hy) _) (by positivity) (by positivity)

theorem amplitude_upper {v x : ℝ} (hx : 0 ≤ x) (hxv : x ≤ v)
    (p q : ℕ) (y θ φ : ℝ) : ‖resonant p q x y θ φ‖ ≤ ‖d v‖ ^ q := by
  rw [norm_resonant]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) (norm_d_lt_one y).le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_d_mono hx hxv) q)

/-- The same D and threshold work for all angles and both actions in [u,v].
No coprimality or positive lower bound on p/q is needed for this estimate. -/
theorem uniform_amplitude_bounds {u : ℝ} (hu : 0 < u) (v : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 < D ∧ ∃ Q : ℕ, 0 < Q ∧ ∀ q ≥ Q, ∀ p : ℕ, (p : ℝ) / q ≤ M →
      ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ∀ θ φ : ℝ,
        Real.exp (-D * q) ≤ ‖resonant p q x y θ φ‖ ∧ ‖resonant p q x y θ φ‖ ≤ 1 / 4 := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_d_lt_one v)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hpow.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  refine ⟨rate u M, rate_pos hu hM, N + 1, Nat.succ_pos _, ?_⟩
  intro q hq p hp x hx y hy θ φ
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  exact ⟨amplitude_lower hu hx.1 hy.1 ((div_le_iff₀ hq').mp hp) θ φ,
    (amplitude_upper (hu.le.trans hx.1) hx.2 p q y θ φ).trans (hN q (by omega)).le⟩

/-! ### A real lift of the phase and the initial angles -/

/-- A smooth choice of argument for `d` on the positive action axis. -/
def diskAngle (x : ℝ) : ℝ := π / 2 + Real.arctan x

theorem d_polar {x : ℝ} (hx : 0 ≤ x) :
    (‖d x‖ : ℂ) * phase (diskAngle x) = d x := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, norm_d hx, phase, Complex.exp_ofReal_mul_I_re, diskAngle,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, d_re,
      zero_mul, one_mul, zero_sub, mul_neg, div_mul_div_comm,
      Real.mul_self_sqrt (by positivity), neg_div, sq]
  · rw [Complex.im_ofReal_mul, norm_d hx, phase, Complex.exp_ofReal_mul_I_im, diskAngle,
      Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_arctan, d_im,
      zero_mul, one_mul, add_zero, div_mul_div_comm, Real.mul_self_sqrt (by positivity), mul_one]

/-- The lift avoids taking the principal argument of the product of powers. -/
def psi (p q : ℕ) (x y θ φ : ℝ) : ℝ :=
  q * diskAngle x + p * diskAngle y + 2 * (q * θ + p * φ)

theorem resonant_polar (p q : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (θ φ : ℝ) :
    (‖resonant p q x y θ φ‖ : ℂ) * phase (psi p q x y θ φ) = resonant p q x y θ φ := by
  conv_rhs => rw [resonant, ← d_polar hx, ← d_polar hy]
  rw [norm_resonant, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    psi, phase_add, phase_add, mul_pow, mul_pow, phase_pow, phase_pow]
  ring

theorem exists_theta_of_phase (p : ℕ) {q : ℕ} (hq : 0 < q) (x y φ ψ : ℝ) :
    ∃ θ, psi p q x y θ φ = ψ := by
  refine ⟨(ψ - q * diskAngle x - p * diskAngle y - 2 * p * φ) / (2 * q), ?_⟩
  unfold psi
  field_simp
  ring

variable {p q : ℕ} {ν x y θ φ A ψ : ℝ}

/-- The denominator is the squared distance from the resonant point to 1. -/
theorem denominator_pos (hp : 0 < p) (hq : 0 < q)
    (h : (A : ℂ) * phase ψ = resonant p q x y θ φ) :
    0 < 1 + A ^ 2 - 2 * A * Real.cos ψ := by
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr
    (one_sub_ne_zero (norm_resonant_lt_one hp hq x y θ φ)))
  rw [← h, norm_one_sub_sq, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Complex.re_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re,
    ← mul_assoc] at hpos
  exact hpos

theorem mean_eq_one_of_cos (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ)
    (hc : Real.cos ψ = A) : mean p q ν x y θ φ = 1 := by
  rw [mean_eq_polar hp hq hcop hν _ _ _ _ _ _ h, div_eq_iff (denominator_pos hp hq h).ne', hc]
  ring

/-- The second angle may be fixed in advance. The sign is chosen for an
increasing first action in the averaged flow of the negative reciprocal. -/
theorem exists_theta_mean_one (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (hx : 0 ≤ x) (hy : 0 ≤ y) (φ : ℝ) :
    ∃ θ, Real.cos (psi p q x y θ φ) = ‖resonant p q x y θ φ‖ ∧
      Real.sin (psi p q x y θ φ) < 0 ∧ mean p q ν x y θ φ = 1 := by
  let a := ‖resonant p q x y 0 φ‖
  have ha : 0 ≤ a := norm_nonneg _
  have ha' : a < 1 := norm_resonant_lt_one hp hq x y 0 φ
  obtain ⟨θ, hθ⟩ := exists_theta_of_phase p hq x y φ (-Real.arccos a)
  have hc : Real.cos (psi p q x y θ φ) = ‖resonant p q x y θ φ‖ := by
    rw [hθ, Real.cos_neg, Real.cos_arccos (by linarith) ha'.le]
    simp only [a, norm_resonant]
  refine ⟨θ, hc, ?_, mean_eq_one_of_cos hp hq hcop hν (resonant_polar p q hx hy θ φ) hc⟩
  rw [hθ, Real.sin_neg, Real.sin_arccos]
  exact neg_neg_of_pos (Real.sqrt_pos.2 (by nlinarith))

theorem exists_angles_mean_one (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ θ φ ψ : ℝ, (‖resonant p q x y θ φ‖ : ℂ) * phase ψ = resonant p q x y θ φ ∧
      Real.cos ψ = ‖resonant p q x y θ φ‖ ∧ Real.sin ψ < 0 ∧ mean p q ν x y θ φ = 1 := by
  obtain ⟨θ, hθ⟩ := exists_theta_mean_one hp hq hcop hν hx hy 0
  exact ⟨θ, 0, _, resonant_polar p q hx hy θ 0, hθ⟩

/-! ### Angular derivatives of the integral mean -/

/-- Differentiate along an angular path by lifting the phase from the base
point. Only the combination `q Θ + p Φ` needs to have a derivative. -/
theorem hasDerivAt_mean_angles (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) {Θ Φ : ℝ → ℝ} {t b : ℝ}
    (h : (A : ℂ) * phase ψ = resonant p q x y (Θ t) (Φ t))
    (hd : HasDerivAt (fun s => q * Θ s + p * Φ s) b t) :
    HasDerivAt (fun s => mean p q ν x y (Θ s) (Φ s))
      (-4 * b * A * (1 - A ^ 2) * Real.sin ψ / (1 + A ^ 2 - 2 * A * Real.cos ψ) ^ 2) t := by
  let f (s : ℝ) := ψ + 2 * ((q * Θ s + p * Φ s) - (q * Θ t + p * Φ t))
  have hf : f t = ψ := by simp [f]
  have hdf : HasDerivAt f (2 * b) t :=
    ((hd.sub_const (q * Θ t + p * Φ t)).const_mul 2).const_add ψ
  have heq : (fun s => mean p q ν x y (Θ s) (Φ s)) =
      (fun _ : ℝ => 1 - A ^ 2) / (fun s => 1 + A ^ 2 - 2 * A * Real.cos (f s)) := by
    funext s
    apply mean_eq_polar hp hq hcop hν
    unfold f
    rw [phase_add, ← mul_assoc, h, resonant, resonant,
      mul_assoc, ← phase_add]
    congr 2
    ring
  rw [heq]
  have hden := (hdf.cos.const_mul (2 * A)).const_sub (1 + A ^ 2)
  have hquot := (hasDerivAt_const t (1 - A ^ 2)).div hden
    (by simpa only [hf] using (denominator_pos hp hq h).ne')
  simp only [hf] at hquot
  convert hquot using 1
  ring

/-- The first action component of the averaged vector field, with the
phase specified at the point of differentiation only. -/
theorem hasDerivAt_mean_theta (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ) :
    HasDerivAt (fun s => mean p q ν x y s φ)
      (-4 * q * A * (1 - A ^ 2) * Real.sin ψ / (1 + A ^ 2 - 2 * A * Real.cos ψ) ^ 2) θ := by
  apply hasDerivAt_mean_angles (Θ := fun s => s) (Φ := fun _ => φ) hp hq hcop hν h
  simpa only [mul_one] using ((hasDerivAt_id' θ).const_mul (q : ℝ)).add_const (p * φ)

theorem deriv_mean_theta (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ) :
    deriv (fun s => mean p q ν x y s φ) θ =
      -4 * q * A * (1 - A ^ 2) * Real.sin ψ / (1 + A ^ 2 - 2 * A * Real.cos ψ) ^ 2 :=
  (hasDerivAt_mean_theta hp hq hcop hν h).deriv

theorem hasDerivAt_mean_phi (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ) :
    HasDerivAt (fun s => mean p q ν x y θ s)
      (-4 * p * A * (1 - A ^ 2) * Real.sin ψ / (1 + A ^ 2 - 2 * A * Real.cos ψ) ^ 2) φ := by
  apply hasDerivAt_mean_angles (Θ := fun _ => θ) (Φ := fun s => s) hp hq hcop hν h
  simpa only [mul_one] using ((hasDerivAt_id' φ).const_mul (p : ℝ)).const_add (q * θ)

/-- Quantitative slope in the region of phase retention. -/
theorem deriv_mean_theta_lower (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ)
    {l : ℝ} (hl : 0 < l) (hlo : l ≤ A) (hhi : A ≤ 1 / 4) (hs : Real.sin ψ ≤ -(1 / 2)) :
    q * l / 4 ≤ deriv (fun s => mean p q ν x y s φ) θ := by
  have ha := hl.trans_le hlo
  have hd := denominator_pos hp hq h
  have hu : 1 + A ^ 2 - 2 * A * Real.cos ψ ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ψ) ha.le]
  have hsq : 1 / 2 ≤ 1 - A ^ 2 := by nlinarith
  have hs' : 1 / 2 ≤ -Real.sin ψ := by linarith
  rw [deriv_mean_theta hp hq hcop hν h, le_div_iff₀ (sq_pos_of_pos hd)]
  calc
    _ ≤ q * l / 4 * 2 ^ 2 := by gcongr
    _ = 4 * (q : ℝ) * l * (1 / 2) * (1 / 2) := by ring
    _ ≤ 4 * (q : ℝ) * A * (1 - A ^ 2) * (-Real.sin ψ) := by gcongr
    _ = _ := by ring

/-- At the selected angles the slope is exactly `4 q A / (-sin ψ)`. -/
theorem deriv_mean_theta_at_start (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (h : (A : ℂ) * phase ψ = resonant p q x y θ φ)
    (hc : Real.cos ψ = A) (hs : Real.sin ψ < 0) :
    deriv (fun s => mean p q ν x y s φ) θ = 4 * (q : ℝ) * A / (-Real.sin ψ) := by
  have hsq : 1 - A ^ 2 = Real.sin ψ ^ 2 := by
    rw [← hc]
    linarith [Real.sin_sq_add_cos_sq ψ]
  rw [deriv_mean_theta hp hq hcop hν h, hc,
    show 1 + A ^ 2 - 2 * A * A = 1 - A ^ 2 by ring, hsq]
  field_simp [hs.ne]

/-! ### Control of the phase -/

theorem hasDerivAt_diskAngle (x : ℝ) : HasDerivAt diskAngle (1 / (1 + x ^ 2)) x :=
  (Real.hasDerivAt_arctan x).const_add (π / 2)

theorem abs_diskAngle_sub_le (x y : ℝ) : |diskAngle x - diskAngle y| ≤ |x - y| := by
  have hb (t : ℝ) : ‖1 / (1 + t ^ 2)‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  simpa only [Real.norm_eq_abs, one_mul] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := diskAngle) (f' := fun t => 1 / (1 + t ^ 2))
      (fun t _ => (hasDerivAt_diskAngle t).hasDerivWithinAt) (fun t _ => hb t)
      (Set.mem_univ y) (Set.mem_univ x)

/-- Changing the second action at fixed angles changes the phase by at
most p times the change of action. -/
theorem abs_psi_sub_le (p q : ℕ) (x y y' θ φ : ℝ) :
    |psi p q x y' θ φ - psi p q x y θ φ| ≤ p * |y' - y| := by
  unfold psi
  rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg p)]
  exact mul_le_mul_of_nonneg_left (abs_diskAngle_sub_le y' y) (Nat.cast_nonneg _)

theorem sin_psi_after_adjustment {y' : ℝ}
    (hc : Real.cos (psi p q x y θ φ) = ‖resonant p q x y θ φ‖)
    (hs : Real.sin (psi p q x y θ φ) < 0) (ha : ‖resonant p q x y θ φ‖ ≤ 1 / 4)
    (hsmall : p * |y' - y| ≤ 1 / 4) :
    Real.sin (psi p q x y' θ φ) ≤ -(1 / 2) := by
  have hstart : Real.sin (psi p q x y θ φ) ≤ -(3 / 4) := by
    have hcircle := Real.sin_sq_add_cos_sq (psi p q x y θ φ)
    rw [hc] at hcircle
    nlinarith [norm_nonneg (resonant p q x y θ φ)]
  have hd := (Real.abs_sin_sub_sin_le _ _).trans ((abs_psi_sub_le p q x y y' θ φ).trans hsmall)
  linarith only [hstart, (abs_le.mp hd).2]

theorem continuousOn_psi {s : Set ℝ} {X Y Θ Φ : ℝ → ℝ} (p q : ℕ)
    (hX : ContinuousOn X s) (hY : ContinuousOn Y s)
    (hΘ : ContinuousOn Θ s) (hΦ : ContinuousOn Φ s) :
    ContinuousOn (fun t => psi p q (X t) (Y t) (Θ t) (Φ t)) s := by
  unfold psi diskAngle
  fun_prop

/-- Passing to the rotating frame preserves the lifted phase exactly. -/
theorem psi_rotation (p : ℕ) (hq : 0 < q) (ν x y θ φ t : ℝ) :
    psi p q x y (θ + t * (ν * (p / (q : ℝ)))) (φ - t * ν) = psi p q x y θ φ := by
  unfold psi
  field_simp
  ring

theorem resonant_rotation (p : ℕ) (hq : 0 < q) (ν x y θ φ t : ℝ) :
    resonant p q x y (θ + t * (ν * (p / (q : ℝ)))) (φ - t * ν) = resonant p q x y θ φ := by
  unfold resonant
  congr 3
  field_simp
  ring

theorem mean_rotation (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (x y θ φ t : ℝ) :
    mean p q ν x y (θ + t * (ν * (p / (q : ℝ)))) (φ - t * ν) = mean p q ν x y θ φ := by
  rw [mean_eq_kernel hp hq hcop hν, resonant_rotation p hq, mean_eq_kernel hp hq hcop hν]

end Elliptic.Polar

end
