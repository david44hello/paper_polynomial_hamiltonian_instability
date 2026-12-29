-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The reciprocal and its resonant average (§2)

We use complex Fourier coefficients indexed by all integers. Time integration
selects a line in the double series, whose sum is another Poisson kernel.
-/

@[expose] public section

noncomputable section

namespace Elliptic.Poisson

open Complex MeasureTheory
open scoped ComplexConjugate Real

/-- The single-action factor in action-angle coordinates. -/
def B (x θ : ℝ) : ℝ :=
  1 + 2 * x ^ 2 + 2 * x * Real.sin (2 * θ) + 2 * x ^ 2 * Real.cos (2 * θ)

/-- Disk parameter for action `x`. -/
def d (x : ℝ) : ℂ := -(x : ℂ) * (x - I) / ↑(1 + x ^ 2 : ℝ)

/-- The point on the unit circle of argument `u`. -/
def phase (u : ℝ) : ℂ := exp (u * I)

/-- The disk parameter rotated through the doubled angle. -/
def point (x θ : ℝ) : ℂ := d x * phase (2 * θ)

/-- The Poisson kernel evaluated at the boundary point 1. -/
def kernel (z : ℂ) : ℝ := (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2

@[simp] theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := norm_exp_ofReal_mul_I u

theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  simp only [phase, ofReal_add, add_mul, exp_add]

theorem phase_pow (u : ℝ) (n : ℕ) : phase u ^ n = phase (n * u) := by
  simp only [phase, ofReal_mul, ofReal_natCast, mul_assoc, exp_natCast_mul]

theorem d_re (x : ℝ) : (d x).re = -x ^ 2 / (1 + x ^ 2) := by
  rw [d, div_ofReal_re]
  simp [mul_re, sq]

theorem d_im (x : ℝ) : (d x).im = x / (1 + x ^ 2) := by
  rw [d, div_ofReal_im]
  simp [mul_im]

theorem norm_d_sq (x : ℝ) : ‖d x‖ ^ 2 = x ^ 2 / (1 + x ^ 2) := by
  rw [Complex.sq_norm, normSq_apply, d_re, d_im]
  field_simp
  ring

theorem norm_d {x : ℝ} (hx : 0 ≤ x) : ‖d x‖ = x / Real.sqrt (1 + x ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (d x)), norm_d_sq, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq hx]

theorem norm_d_lt_one (x : ℝ) : ‖d x‖ < 1 := by
  have h : ‖d x‖ ^ 2 < 1 := by
    rw [norm_d_sq, div_lt_iff₀ (by positivity)]
    linarith
  nlinarith

@[simp] theorem norm_point (x θ : ℝ) : ‖point x θ‖ = ‖d x‖ := by
  simp [point]

theorem norm_point_lt_one (x θ : ℝ) : ‖point x θ‖ < 1 := by
  rw [norm_point]
  exact norm_d_lt_one x

theorem norm_one_sub_sq (z : ℂ) : ‖1 - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * z.re := by
  rw [Complex.sq_norm, normSq_sub, normSq_eq_norm_sq z]
  simp

theorem norm_one_sub_point_sq (x θ : ℝ) :
    ‖1 - point x θ‖ ^ 2 = B x θ / (1 + x ^ 2) := by
  rw [norm_one_sub_sq, norm_point, norm_d_sq, point, mul_re, d_re, d_im, phase,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, B]
  field_simp
  ring

theorem one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  exact sub_ne_zero.mpr (fun h => by simp [← h] at hz)

theorem B_pos (x θ : ℝ) : 0 < B x θ := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (one_sub_ne_zero (norm_point_lt_one x θ)))
  rw [norm_one_sub_point_sq, lt_div_iff₀ (by positivity), zero_mul] at h
  exact h

theorem reciprocal_eq_kernel (x θ : ℝ) : 1 / B x θ = kernel (point x θ) := by
  rw [kernel, norm_one_sub_point_sq, norm_point, norm_d_sq,
    show 1 - x ^ 2 / (1 + x ^ 2) = 1 / (1 + x ^ 2) by field_simp; ring,
    div_div_div_cancel_right₀ (by positivity)]

/-- Poisson kernel identity in the original variables. -/
theorem reciprocal_eq_poisson (x θ : ℝ) :
    1 / B x θ = (1 - ‖d x‖ ^ 2) / ‖1 - d x * exp (↑(2 * θ : ℝ) * I)‖ ^ 2 := by
  rw [reciprocal_eq_kernel, kernel, norm_point]
  rfl

/-! ### Geometric series on the disk -/

theorem kernel_eq_re {z : ℂ} (hz : ‖z‖ < 1) :
    kernel z = 1 + 2 * ((1 - z)⁻¹ * z).re := by
  have h : kernel z = poissonKernel 0 z 1 := by simp [kernel, poissonKernel_def]
  rw [h, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, sub_zero, sub_zero,
    show (1 + z) / (1 - z) = 1 + 2 * ((1 - z)⁻¹ * z) by
      field_simp [one_sub_ne_zero hz]
      ring]
  simp

theorem hasSum_positive_modes {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1)) ((1 - z)⁻¹ * z) := by
  simpa only [pow_succ] using (hasSum_geometric_of_norm_lt_one hz).mul_right z

/-- The positive modes start with `k = n + 1 = 1`. -/
theorem reciprocal_expansion (x θ : ℝ) :
    1 / B x θ = 1 + 2 * (∑' n : ℕ,
      d x ^ (n + 1) * phase (2 * (↑(n + 1 : ℕ) : ℝ) * θ)).re := by
  rw [reciprocal_eq_kernel, kernel_eq_re (norm_point_lt_one x θ),
    ← (hasSum_positive_modes (norm_point_lt_one x θ)).tsum_eq]
  congr 3
  apply tsum_congr
  intro n
  rw [point, mul_pow, phase_pow, mul_left_comm, mul_assoc]

/-- The coefficients of the bilateral series, with the initial phase included. -/
def coeff (z : ℂ) : ℤ → ℂ
  | .ofNat n => z ^ n
  | .negSucc n => conj (z ^ (n + 1))

@[simp] theorem coeff_natCast (z : ℂ) (n : ℕ) : coeff z n = z ^ n := rfl

theorem coeff_neg_succ (z : ℂ) (n : ℕ) :
    coeff z (-(↑n + 1)) = conj (z ^ (n + 1)) := rfl

/-- Absolute convergence follows from the two one-sided geometric series. -/
theorem hasSum_coeff {z : ℂ} (hz : ‖z‖ < 1) : HasSum (coeff z) (kernel z : ℂ) := by
  have hs : HasSum (coeff z) ((1 - z)⁻¹ + conj ((1 - z)⁻¹ * z)) :=
    HasSum.of_nat_of_neg_add_one (hasSum_geometric_of_norm_lt_one hz)
      (Complex.hasSum_conj'.mpr (hasSum_positive_modes hz))
  rw [kernel_eq_re hz, ofReal_add, ofReal_one, ← Complex.add_conj, ← add_assoc,
    show 1 + (1 - z)⁻¹ * z = (1 - z)⁻¹ by field_simp [one_sub_ne_zero hz]; ring]
  exact hs

theorem summable_norm_coeff {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℤ => ‖coeff z k‖) :=
  (hasSum_coeff hz).summable.norm

theorem norm_coeff (z : ℂ) (k : ℤ) : ‖coeff z k‖ = ‖z‖ ^ k.natAbs := by
  cases k <;> simp [coeff]

/-- One summable majorant works on a whole compact action set and for all angles. -/
theorem compact_coeff_bound {K : Set ℝ} (hK : IsCompact K) :
    ∃ b : ℤ → ℝ, Summable b ∧ (∀ k, 0 ≤ b k) ∧
      ∀ x ∈ K, ∀ θ k, ‖coeff (point x θ) k‖ ≤ b k := by
  have hd : Continuous d := by
    unfold d
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro x
    exact ofReal_ne_zero.mpr (by positivity)
  obtain ⟨r, _, hr⟩ := (hK.insert 0).exists_isMaxOn (Set.insert_nonempty _ _)
    hd.norm.continuousOn
  refine ⟨fun k => ‖coeff (d r) k‖, summable_norm_coeff (norm_d_lt_one r),
    fun k => norm_nonneg _, ?_⟩
  intro x hx θ k
  simp only [norm_coeff, norm_point]
  have hxr : ‖d x‖ ≤ ‖d r‖ := hr (Set.mem_insert_of_mem 0 hx)
  exact pow_le_pow_left₀ (norm_nonneg _) hxr _

/-- Normal convergence of the double series on compact action rectangles,
uniformly in both angular variables. -/
theorem compact_product_bound {K L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ b : ℤ × ℤ → ℝ, Summable b ∧ ∀ x ∈ K, ∀ y ∈ L, ∀ θ φ (a : ℤ × ℤ),
      ‖coeff (point x θ) a.1 * coeff (point y φ) a.2‖ ≤ b a := by
  obtain ⟨u, hu, hu₀, hux⟩ := compact_coeff_bound hK
  obtain ⟨v, hv, hv₀, hvy⟩ := compact_coeff_bound hL
  refine ⟨fun a => u a.1 * v a.2, hu.mul_of_nonneg hv hu₀ hv₀, ?_⟩
  intro x hx y hy θ φ a
  rw [norm_mul]
  exact mul_le_mul (hux x hx θ a.1) (hvy y hy φ a.2) (norm_nonneg _) (hu₀ _)

theorem coeff_mul (z w : ℂ) (k : ℤ) :
    coeff (z * w) k = coeff z k * coeff w k := by
  cases k <;> simp [coeff, mul_pow]

theorem coeff_neg_natCast (z : ℂ) (n : ℕ) : coeff z (-(n : ℤ)) = conj (z ^ n) := by
  cases n with
  | zero => simp [show coeff z 0 = 1 from pow_zero z]
  | succ n => rfl

theorem coeff_pow (z : ℂ) (m : ℕ) (k : ℤ) :
    coeff (z ^ m) k = coeff z (m * k) := by
  cases k with
  | ofNat n =>
    change (z ^ m) ^ n = coeff z (m * (n : ℤ))
    rw [← Nat.cast_mul, coeff_natCast, pow_mul]
  | negSucc n =>
    change conj ((z ^ m) ^ (n + 1)) = coeff z (m * (-(↑(n + 1 : ℕ) : ℤ)))
    rw [mul_neg, ← Nat.cast_mul, coeff_neg_natCast, pow_mul]

theorem conj_phase (u : ℝ) : conj (phase u) = phase (-u) := by
  simp [phase, ← exp_conj]

theorem coeff_phase (u : ℝ) (k : ℤ) : coeff (phase u) k = phase (k * u) := by
  cases k with
  | ofNat n =>
    change phase u ^ n = phase ((↑(n : ℤ) : ℝ) * u)
    rw [phase_pow, Int.cast_natCast]
  | negSucc n =>
    change conj (phase u ^ (n + 1)) = phase ((↑(-(↑(n + 1 : ℕ) : ℤ)) : ℝ) * u)
    rw [phase_pow, conj_phase, Int.cast_neg, Int.cast_natCast, neg_mul]

/-! ### Orthogonality and resonance -/

/-- The period of the flow with angular velocities `(ν p/q, -ν)`. -/
def period (q : ℕ) (ν : ℝ) : ℝ := 2 * π * q / ν

theorem period_pos {q : ℕ} (hq : 0 < q) {ν : ℝ} (hν : 0 < ν) : 0 < period q ν := by
  unfold period
  positivity

/-- Time dependence of a doubled Fourier mode. -/
def wave (q : ℕ) (ν : ℝ) (m : ℤ) (t : ℝ) : ℂ := phase (2 * m * (ν / q) * t)

@[simp] theorem wave_zero (q : ℕ) (ν t : ℝ) : wave q ν 0 t = 1 := by
  simp [wave, phase]

theorem integral_wave {q : ℕ} (hq : 0 < q) {ν : ℝ} (hν : 0 < ν) (m : ℤ) :
    (∫ t in (0 : ℝ)..period q ν, wave q ν m t) =
      if m = 0 then (period q ν : ℂ) else 0 := by
  split_ifs with hm
  · subst m
    simp [Complex.real_smul]
  let c : ℂ := ↑(2 * m * (ν / q) : ℝ) * I
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero
  have hw : wave q ν m = fun t : ℝ => exp (c * t) := by
    funext t
    unfold wave phase c
    rw [ofReal_mul, mul_right_comm]
  have he : c * ↑(period q ν) = ↑(2 * m : ℤ) * (2 * ↑π * I) := by
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hν' : (ν : ℂ) ≠ 0 := ofReal_ne_zero.mpr hν.ne'
    unfold c period
    push_cast
    field_simp
  rw [hw, integral_exp_mul_complex hc, he, exp_int_mul_two_pi_mul_I]
  simp

/-- For a reduced rotation, the pairs with zero time frequency are the
integer multiples of `(q,p)`. -/
theorem resonance_iff {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) (k l : ℤ) :
    k * p - l * q = 0 ↔ ∃ n : ℤ, k = q * n ∧ l = p * n := by
  rw [sub_eq_zero]
  constructor
  · intro h
    have hd : (q : ℤ) ∣ k * p := by rw [h]; exact dvd_mul_left _ _
    obtain ⟨n, hn⟩ := hcop.symm.isCoprime.dvd_of_dvd_mul_right hd
    refine ⟨n, hn, mul_right_cancel₀ (show (q : ℤ) ≠ 0 by omega) ?_⟩
    rw [← h, hn]
    ring
  · rintro ⟨n, rfl, rfl⟩
    ring

/-- A term of the product series along the rational orbit. -/
def mode (p q : ℕ) (ν : ℝ) (z w : ℂ) (a : ℤ × ℤ) (t : ℝ) : ℂ :=
  coeff z a.1 * coeff w a.2 * wave q ν (a.1 * p - a.2 * q) t

theorem mode_eq_product {p q : ℕ} (hq : 0 < q) (ν : ℝ) (z w : ℂ) (a : ℤ × ℤ) (t : ℝ) :
    mode p q ν z w a t =
      coeff (z * phase (2 * (t * (ν * (p / (q : ℝ)))))) a.1 *
      coeff (w * phase (2 * (-(t * ν)))) a.2 := by
  rw [mode, wave, coeff_mul, coeff_mul, coeff_phase, coeff_phase,
    mul_mul_mul_comm (coeff z a.1) (phase _), ← phase_add]
  congr 2
  push_cast
  field_simp
  ring

theorem integral_mode {p q : ℕ} (hq : 0 < q) {ν : ℝ} (hν : 0 < ν)
    (z w : ℂ) (a : ℤ × ℤ) :
    (∫ t in (0 : ℝ)..period q ν, mode p q ν z w a t) =
      if a.1 * p - a.2 * q = 0 then coeff z a.1 * coeff w a.2 * ↑(period q ν) else 0 := by
  unfold mode
  rw [intervalIntegral.integral_const_mul, integral_wave hq hν, mul_ite, mul_zero]

/-- Absolute convergence of the product at each time, summed before integration. -/
theorem hasSum_modes {p q : ℕ} (hq : 0 < q) (ν : ℝ) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (t : ℝ) :
    HasSum (fun a => mode p q ν z w a t)
      (↑(kernel (z * phase (2 * (t * (ν * (p / (q : ℝ)))))) *
          kernel (w * phase (2 * (-(t * ν)))) : ℝ) : ℂ) := by
  have hz' : ‖z * phase (2 * (t * (ν * (p / (q : ℝ)))))‖ < 1 := by simpa using hz
  have hw' : ‖w * phase (2 * (-(t * ν)))‖ < 1 := by simpa using hw
  rw [ofReal_mul]
  exact ((hasSum_coeff hz').mul (hasSum_coeff hw')
    (summable_mul_of_summable_norm (summable_norm_coeff hz')
      (summable_norm_coeff hw'))).congr_fun fun a => mode_eq_product hq ν z w a t

/-- Time-independent majorants allow termwise integration over the full period. -/
theorem hasSum_integral_modes {p q : ℕ} (hq : 0 < q) (ν : ℝ) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun a => ∫ t in (0 : ℝ)..period q ν, mode p q ν z w a t)
      (↑(∫ t in (0 : ℝ)..period q ν,
        kernel (z * phase (2 * (t * (ν * (p / (q : ℝ)))))) *
          kernel (w * phase (2 * (-(t * ν))))) : ℂ) := by
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := mode p q ν z w) (fun a _ => ‖coeff z a.1 * coeff w a.2‖) ?_ ?_ ?_
    intervalIntegrable_const ?_
  · intro a
    have hc : Continuous (mode p q ν z w a) := by
      unfold mode wave phase
      fun_prop
    exact hc.aestronglyMeasurable
  · exact fun a => ae_of_all _ fun t _ => by simp [mode, wave]
  · exact ae_of_all _ fun _ _ => (summable_norm_coeff hz).mul_norm (summable_norm_coeff hw)
  · exact ae_of_all _ fun t _ => hasSum_modes hq ν hz hw t

theorem norm_product_pow_lt_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : ‖z ^ q * w ^ p‖ < 1 := by
  rw [norm_mul, norm_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_lt_one₀ (norm_nonneg _) hw hp.ne').le).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hz hq.ne')

/-- After integration, sum just the coefficients indexed by `n ↦ (qn,pn)`. -/
theorem hasSum_resonant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {ν : ℝ} (hν : 0 < ν) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun a => ∫ t in (0 : ℝ)..period q ν, mode p q ν z w a t)
      ((kernel (z ^ q * w ^ p) : ℂ) * ↑(period q ν)) := by
  let e : ℤ → ℤ × ℤ := fun n => (q * n, p * n)
  have he : Function.Injective e := by
    intro n m h
    exact mul_left_cancel₀ (show (q : ℤ) ≠ 0 by omega) (congrArg Prod.fst h)
  have hzero : ∀ a, a ∉ Set.range e →
      (∫ t in (0 : ℝ)..period q ν, mode p q ν z w a t) = 0 := by
    rintro ⟨k, l⟩ ha
    rw [integral_mode hq hν, ite_eq_right]
    intro h
    obtain ⟨n, rfl, rfl⟩ := (resonance_iff hq hcop k l).mp h
    exact ha ⟨n, rfl⟩
  apply (he.hasSum_iff hzero).mp
  refine ((hasSum_coeff (norm_product_pow_lt_one hp hq hz hw)).mul_right
    (period q ν : ℂ)).congr_fun ?_
  intro n
  simp only [Function.comp_apply, e, integral_mode hq hν, coeff_mul, coeff_pow]
  rw [ite_eq_left (by ring)]

/-! ### Summing the resonant series -/

/-- A rational rotation averages a product of two Poisson kernels to one kernel. -/
theorem kernel_average {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {ν : ℝ} (hν : 0 < ν) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (∫ t in (0 : ℝ)..period q ν,
      kernel (z * phase (2 * (t * (ν * (p / (q : ℝ)))))) *
        kernel (w * phase (2 * (-(t * ν))))) / period q ν =
      kernel (z ^ q * w ^ p) := by
  rw [div_eq_iff (period_pos hq hν).ne']
  apply Complex.ofReal_injective
  rw [ofReal_mul]
  exact (hasSum_integral_modes hq ν hz hw).unique (hasSum_resonant hp hq hcop hν hz hw)

/-- The complex number `A exp(i ψ)` in the resonant average. -/
def resonant (p q : ℕ) (x y θ φ : ℝ) : ℂ :=
  d x ^ q * d y ^ p * phase (2 * (q * θ + p * φ))

theorem resonant_eq (p q : ℕ) (x y θ φ : ℝ) :
    resonant p q x y θ φ = point x θ ^ q * point y φ ^ p := by
  rw [resonant, point, point, mul_pow, mul_pow, phase_pow, phase_pow,
    mul_mul_mul_comm (d x ^ q) (phase _), ← phase_add]
  congr 2
  ring

theorem norm_resonant (p q : ℕ) (x y θ φ : ℝ) :
    ‖resonant p q x y θ φ‖ = ‖d x‖ ^ q * ‖d y‖ ^ p := by
  simp [resonant]

theorem norm_resonant_lt_one {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (x y θ φ : ℝ) :
    ‖resonant p q x y θ φ‖ < 1 := by
  rw [resonant_eq]
  exact norm_product_pow_lt_one hp hq (norm_point_lt_one x θ) (norm_point_lt_one y φ)

theorem point_add (x θ u : ℝ) : point x (θ + u) = point x θ * phase (2 * u) := by
  rw [point, point, mul_add, phase_add, mul_assoc]

/-- The time average of the product of reciprocals over `T = 2πq/ν`. -/
def mean (p q : ℕ) (ν x y θ φ : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..period q ν,
    (1 / B x (θ + t * (ν * (p / (q : ℝ))))) * (1 / B y (φ - t * ν))) / period q ν

theorem mean_eq_kernel {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {ν : ℝ} (hν : 0 < ν) (x y θ φ : ℝ) :
    mean p q ν x y θ φ = kernel (resonant p q x y θ φ) := by
  unfold mean
  simp only [reciprocal_eq_kernel, sub_eq_add_neg, point_add, resonant_eq]
  exact kernel_average hp hq hcop hν (norm_point_lt_one x θ) (norm_point_lt_one y φ)

theorem kernel_polar (A ψ : ℝ) :
    kernel (A * phase ψ) = (1 - A ^ 2) / (1 + A ^ 2 - 2 * A * Real.cos ψ) := by
  rw [kernel, norm_one_sub_sq, norm_mul, norm_phase, mul_one, norm_real, Real.norm_eq_abs,
    sq_abs, re_ofReal_mul, phase, exp_ofReal_mul_I_re, mul_assoc]

/-- Equation (ell-poisson) with an arbitrary choice of the phase `ψ`. -/
theorem mean_eq_polar {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    {ν : ℝ} (hν : 0 < ν) (x y θ φ A ψ : ℝ)
    (h : (A : ℂ) * phase ψ = resonant p q x y θ φ) :
    mean p q ν x y θ φ = (1 - A ^ 2) / (1 + A ^ 2 - 2 * A * Real.cos ψ) := by
  rw [mean_eq_kernel hp hq hcop hν, ← h, kernel_polar]

/-- Explicit real integral formula, using the principal argument for the phase.
The formula also applies when an action vanishes. -/
theorem rational_rotation_average {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) {ν : ℝ} (hν : 0 < ν) (x y θ φ : ℝ) :
    (∫ t in (0 : ℝ)..period q ν,
      (1 / B x (θ + t * (ν * (p / (q : ℝ))))) * (1 / B y (φ - t * ν))) / period q ν =
    (1 - ‖resonant p q x y θ φ‖ ^ 2) /
      (1 + ‖resonant p q x y θ φ‖ ^ 2 -
        2 * ‖resonant p q x y θ φ‖ * Real.cos (resonant p q x y θ φ).arg) :=
  mean_eq_polar hp hq hcop hν x y θ φ _ _ (norm_mul_exp_arg_mul_I _)

/-- The full angle period is also a period of the reciprocal product. -/
theorem periodic_reciprocal_product (p : ℕ) {q : ℕ} (hq : 0 < q) {ν : ℝ}
    (hν : 0 < ν) (x y θ φ : ℝ) :
    Function.Periodic (fun t : ℝ =>
      (1 / B x (θ + t * (ν * (p / (q : ℝ))))) * (1 / B y (φ - t * ν))) (period q ν) := by
  intro t
  have h₁ : 2 * (θ + (t + period q ν) * (ν * (p / (q : ℝ)))) =
      2 * (θ + t * (ν * (p / (q : ℝ)))) + ↑(2 * p : ℕ) * (2 * π) := by
    unfold period
    push_cast
    field_simp
    ring
  have h₂ : 2 * (φ - (t + period q ν) * ν) =
      2 * (φ - t * ν) - ↑(2 * q : ℕ) * (2 * π) := by
    unfold period
    push_cast
    field_simp
    ring
  simp only [B, h₁, h₂, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
    Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi]

/-- The same average for a full period starting at any time `s`. -/
theorem rational_rotation_average_from {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hcop : Nat.Coprime p q) {ν : ℝ} (hν : 0 < ν) (x y θ φ s : ℝ) :
    (∫ t in s..s + period q ν,
      (1 / B x (θ + t * (ν * (p / (q : ℝ))))) * (1 / B y (φ - t * ν))) / period q ν =
      kernel (resonant p q x y θ φ) := by
  rw [(periodic_reciprocal_product p hq hν x y θ φ).intervalIntegral_add_eq s 0, zero_add]
  exact mean_eq_kernel hp hq hcop hν x y θ φ

end Elliptic.Poisson

end
