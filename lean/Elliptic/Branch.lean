module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Poisson

/-!
# Energy reduction on the small branch (§§2 and 4)

The normalized root is regular even at zero energy. Factoring the remainders
exactly gives uniform estimates for either sign of the energy.

* `smallRoot_unique`, `quadratic_bound`, `cubic_bound` give explicit scalar bounds.
* `field_energy` identifies the positive speed factor on the branch.
* `fderiv_quadratic_bound` and `fderiv_cubic_bound` use only pointwise first derivatives.
* `angle_expansion` and `angle_field_expansion` work at every fixed derivative order.
* `leading_field_C1` and `detuned_error_C1` specialize to the rotating-frame estimates.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Branch

open Set Filter
open scoped Topology

/-- Normalized small root, including its value at zero energy. -/
def scale (B C h : ℝ) : ℝ := 2 / (B + Real.sqrt (B ^ 2 + 4 * C * h))

/-- The root through zero of the scalar energy equation. -/
def smallRoot (B C h : ℝ) : ℝ := h * scale B C h

variable {B C h b M : ℝ}

theorem smallRoot_formula (B C h : ℝ) :
    smallRoot B C h = 2 * h / (B + Real.sqrt (B ^ 2 + 4 * C * h)) := by
  unfold smallRoot scale
  ring

@[simp] theorem smallRoot_zero (B C : ℝ) : smallRoot B C 0 = 0 := by
  simp [smallRoot]

theorem scale_pos (hB : 0 < B) (C h : ℝ) : 0 < scale B C h := by
  unfold scale
  positivity

theorem scale_eqn (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    B * scale B C h + C * h * scale B C h ^ 2 = 1 := by
  have hn : 0 < B + Real.sqrt (B ^ 2 + 4 * C * h) := by positivity
  unfold scale
  field_simp
  linear_combination -(Real.sq_sqrt hd)

theorem smallRoot_eqn (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    B * smallRoot B C h + C * smallRoot B C h ^ 2 = h := by
  unfold smallRoot
  linear_combination h * scale_eqn hB hd

theorem branch_speed (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    B + 2 * C * smallRoot B C h = Real.sqrt (B ^ 2 + 4 * C * h) := by
  have hn : 0 < B + Real.sqrt (B ^ 2 + 4 * C * h) := by positivity
  have hs := Real.sq_sqrt hd
  rw [smallRoot_formula]
  generalize Real.sqrt (B ^ 2 + 4 * C * h) = s at *
  field_simp
  linear_combination -hs

theorem energy_factorization (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) (L : ℝ) :
    L * B + C * L ^ 2 - h =
      (L - smallRoot B C h) * (B + C * (L + smallRoot B C h)) := by
  linear_combination smallRoot_eqn hB hd

/-- The positive derivative in the level variable singles out this root. -/
theorem eq_smallRoot_iff (hB : 0 < B) (hd : 0 < B ^ 2 + 4 * C * h) (L : ℝ) :
    L = smallRoot B C h ↔ L * B + C * L ^ 2 = h ∧ 0 < B + 2 * C * L := by
  constructor
  · rintro rfl
    rw [branch_speed hB hd.le, mul_comm (smallRoot B C h) B]
    exact ⟨smallRoot_eqn hB hd.le, Real.sqrt_pos.2 hd⟩
  · rintro ⟨he, hL⟩
    have hs := (branch_speed hB hd.le).symm ▸ Real.sqrt_pos.2 hd
    have hp : 0 < B + C * (L + smallRoot B C h) := by linarith
    have hf := energy_factorization hB hd.le L
    rw [he, sub_self] at hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right hp.ne')

/-- A two-sided range that works on the entire region where
`b ≤ B` and `|C| ≤ M`. -/
def radius (b M : ℝ) : ℝ := b ^ 2 / (8 * (M + 1))

theorem radius_pos (hb : 0 < b) (hM : 0 ≤ M) : 0 < radius b M := by
  unfold radius
  positivity

theorem disc_lower (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) : b ^ 2 / 2 ≤ B ^ 2 + 4 * C * h := by
  have hM := (abs_nonneg C).trans hC
  have ha : |C * h| ≤ b ^ 2 / 8 := by
    rw [abs_mul]
    calc
      _ ≤ (M + 1) * radius b M :=
        mul_le_mul (by linarith) hh (abs_nonneg _) (by positivity)
      _ = _ := by unfold radius; field_simp
  nlinarith [(abs_le.mp ha).1, pow_le_pow_left₀ hb.le hB 2]

theorem disc_pos (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) : 0 < B ^ 2 + 4 * C * h :=
  lt_of_lt_of_le (by positivity) (disc_lower hb hB hC hh)

theorem speed_lower (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) : b / 2 ≤ Real.sqrt (B ^ 2 + 4 * C * h) := by
  have hd := disc_pos hb hB hC hh
  nlinarith [disc_lower hb hB hC hh, Real.sq_sqrt hd.le,
    Real.sqrt_nonneg (B ^ 2 + 4 * C * h)]

theorem scale_le (hb : 0 < b) (hB : b ≤ B) (C h : ℝ) :
    scale B C h ≤ 2 / b :=
  div_le_div_of_nonneg_left (by norm_num) hb (hB.trans (le_add_of_nonneg_right
    (Real.sqrt_nonneg _)))

theorem abs_smallRoot_le (hb : 0 < b) (hB : b ≤ B) (C h : ℝ) :
    |smallRoot B C h| ≤ 2 / b * |h| := by
  rw [smallRoot, abs_mul, abs_of_pos (scale_pos (hb.trans_le hB) C h), mul_comm]
  exact mul_le_mul_of_nonneg_right (scale_le hb hB C h) (abs_nonneg _)

/-- For positive `B` and `h` the expression `smallRoot B C h` is positive.
The energy identity in `smallRoot_eqn` also uses a nonnegative discriminant. -/
theorem smallRoot_pos (hB : 0 < B) (C : ℝ) (hh : 0 < h) : 0 < smallRoot B C h :=
  mul_pos hh (scale_pos hB C h)

@[simp] theorem smallRoot_zero_coeff (hB : 0 < B) (h : ℝ) : smallRoot B 0 h = h / B := by
  rw [smallRoot_formula]
  simp only [mul_zero, zero_mul, add_zero, Real.sqrt_sq hB.le]
  field_simp
  ring

/-- There is exactly one solution in a fixed neighborhood of the zero
level variable. This also covers the linear case `C = 0`. -/
theorem smallRoot_unique (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) (L : ℝ) :
    L = smallRoot B C h ↔ L * B + C * L ^ 2 = h ∧ |L| ≤ b / (4 * (M + 1)) := by
  have hM := (abs_nonneg C).trans hC
  have he := eq_smallRoot_iff (hb.trans_le hB) (disc_pos hb hB hC hh) L
  constructor
  · intro hl
    refine ⟨(he.mp hl).1, ?_⟩
    rw [hl]
    calc
      _ ≤ 2 / b * |h| := abs_smallRoot_le hb hB C h
      _ ≤ 2 / b * radius b M := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by unfold radius; field_simp; norm_num
  · rintro ⟨hE, hL⟩
    have hu : |C * L| ≤ b / 4 := by
      rw [abs_mul]
      calc
        _ ≤ (M + 1) * (b / (4 * (M + 1))) :=
          mul_le_mul (by linarith) hL (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    exact he.mpr ⟨hE, by linarith [(abs_le.mp hu).1]⟩

/-- Exact coefficient of the order-two remainder in the reduced Hamiltonian. -/
def quad (B C h : ℝ) := C * (1 / B) * scale B C h ^ 2

/-- Exact coefficient of the order-three remainder in the small root. -/
def cubic (B C h : ℝ) := C * (1 / B) * quad B C h * (scale B C h + 1 / B)

theorem scale_sub (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    scale B C h - 1 / B = -h * quad B C h := by
  unfold quad
  field_simp
  linear_combination scale_eqn hB hd

theorem quad_sub (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    quad B C h - C * (1 / B) ^ 3 = -h * cubic B C h := by
  unfold cubic
  calc
    _ = C * (1 / B) * (scale B C h - 1 / B) * (scale B C h + 1 / B) := by
      unfold quad
      ring
    _ = _ := by rw [scale_sub hB hd]; ring

theorem smallRoot_quadratic (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    smallRoot B C h - h / B = -(h ^ 2) * quad B C h := by
  unfold smallRoot
  linear_combination h * scale_sub hB hd

theorem smallRoot_cubic (hB : 0 < B) (hd : 0 ≤ B ^ 2 + 4 * C * h) :
    smallRoot B C h - h / B + h ^ 2 * C * (1 / B) ^ 3 = h ^ 3 * cubic B C h := by
  linear_combination smallRoot_quadratic hB hd - h ^ 2 * quad_sub hB hd

def quadBound (b M : ℝ) := M * (1 / b) * (2 / b) ^ 2
def cubicBound (b M : ℝ) := M * (1 / b) * quadBound b M * (2 / b + 1 / b)

theorem abs_quad_le (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M) (h : ℝ) :
    |quad B C h| ≤ quadBound b M := by
  have hp := hb.trans_le hB
  have hM := (abs_nonneg C).trans hC
  unfold quad quadBound
  rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hp), abs_pow,
    abs_of_pos (scale_pos hp C h)]
  have hs := scale_pos hp C h
  gcongr
  exact scale_le hb hB C h

theorem abs_cubic_le (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M) (h : ℝ) :
    |cubic B C h| ≤ cubicBound b M := by
  have hp := hb.trans_le hB
  have hM := (abs_nonneg C).trans hC
  have hs := scale_pos hp C h
  have hq : 0 ≤ quadBound b M := by unfold quadBound; positivity
  unfold cubic cubicBound
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hp),
    abs_of_pos (add_pos hs (one_div_pos.mpr hp))]
  gcongr
  · exact abs_quad_le hb hB hC h
  · exact scale_le hb hB C h

/-- Uniform quadratic estimate, for either sign of `h`, with no upper bound on `B`. -/
theorem quadratic_bound (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) :
    |smallRoot B C h - h / B| ≤ quadBound b M * h ^ 2 := by
  rw [smallRoot_quadratic (hb.trans_le hB) (disc_pos hb hB hC hh).le, abs_mul,
    abs_neg, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_quad_le hb hB hC h) (sq_nonneg _)

/-- Cubic estimate in the sign convention for `K = L - ℓ` of §4. -/
theorem cubic_bound (hb : 0 < b) (hB : b ≤ B) (hC : |C| ≤ M)
    (hh : |h| ≤ radius b M) (L : ℝ) :
    |(L - smallRoot B C h) - (L - h / B + h ^ 2 * C * (1 / B) ^ 3)| ≤
      cubicBound b M * |h| ^ 3 := by
  have e := smallRoot_cubic (hb.trans_le hB) (disc_pos hb hB hC hh).le
  rw [show (L - smallRoot B C h) - (L - h / B + h ^ 2 * C * (1 / B) ^ 3) =
      -(h ^ 3 * cubic B C h) by linarith, abs_neg, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_cubic_le hb hB hC h) (by positivity)

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L B C : E → ℝ} {x : E}

private theorem eventually_regular (dB : DifferentiableAt ℝ B x)
    (dC : DifferentiableAt ℝ C x) (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h) :
    ∀ᶠ y in 𝓝 x, 0 < B y ∧ 0 < B y ^ 2 + 4 * C y * h := by
  have hc : ContinuousAt (fun y => B y ^ 2 + 4 * C y * h) x :=
    (dB.continuousAt.pow 2).add ((continuousAt_const.mul dC.continuousAt).mul continuousAt_const)
  exact (dB.continuousAt.eventually (lt_mem_nhds hB)).and (hc.eventually (lt_mem_nhds hd))

theorem differentiableAt_scale (dB : DifferentiableAt ℝ B x)
    (dC : DifferentiableAt ℝ C x) (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h) :
    DifferentiableAt ℝ (fun y => scale (B y) (C y) h) x := by
  have d := (dB.pow 2).add ((dC.const_mul 4).mul_const h)
  simp only [scale, div_eq_mul_inv]
  exact ((dB.add (d.sqrt hd.ne')).inv
    (add_pos_of_pos_of_nonneg hB (Real.sqrt_nonneg _)).ne').const_mul 2

theorem differentiableAt_smallRoot (dB : DifferentiableAt ℝ B x)
    (dC : DifferentiableAt ℝ C x) (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h) :
    DifferentiableAt ℝ (fun y => smallRoot (B y) (C y) h) x :=
  (differentiableAt_scale dB dC hB hd).const_mul h

/-- Differentiate the local factorization. The term containing the
derivative of the second factor vanishes on the branch. -/
theorem fderiv_energy (dL : DifferentiableAt ℝ L x) (dB : DifferentiableAt ℝ B x)
    (dC : DifferentiableAt ℝ C x) (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h)
    (hl : L x = smallRoot (B x) (C x) h) :
    fderiv ℝ (fun y => L y * B y + C y * L y ^ 2) x =
      Real.sqrt (B x ^ 2 + 4 * C x * h) •
        fderiv ℝ (fun y => L y - smallRoot (B y) (C y) h) x := by
  let r := fun y => smallRoot (B y) (C y) h
  have dr : DifferentiableAt ℝ r x := differentiableAt_smallRoot dB dC hB hd
  have he : (fun y => L y * B y + C y * L y ^ 2) =ᶠ[𝓝 x]
      (fun y => (L y - r y) * (B y + C y * (L y + r y)) + h) := by
    filter_upwards [eventually_regular dB dC hB hd] with y hy
    exact sub_eq_iff_eq_add.mp (energy_factorization hy.1 hy.2.le (L y))
  have hk : DifferentiableAt ℝ (fun y => L y - r y) x := dL.sub dr
  have hg : DifferentiableAt ℝ (fun y => B y + C y * (L y + r y)) x :=
    dB.add (dC.mul (dL.add dr))
  have hs : B x + C x * (L x + r x) = Real.sqrt (B x ^ 2 + 4 * C x * h) := by
    rw [hl, ← branch_speed hB hd.le]
    unfold r
    ring
  rw [he.fderiv_eq, ((hk.hasFDerivAt.fun_mul hg.hasFDerivAt).add_const h).fderiv,
    hs, show L x - r x = 0 from sub_eq_zero.mpr hl, zero_smul, zero_add]

end Differential

/-- The Hamiltonian field is exactly a positive multiple of the reduced field
on the small branch, including for small negative energy. -/
theorem field_energy {n : ℕ} {L B C : PhasePoint n → ℝ} {x : PhasePoint n}
    (dL : DifferentiableAt ℝ L x) (dB : DifferentiableAt ℝ B x)
    (dC : DifferentiableAt ℝ C x) (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h)
    (hl : L x = smallRoot (B x) (C x) h) :
    0 < Real.sqrt (B x ^ 2 + 4 * C x * h) ∧
    field (fun y => L y * B y + C y * L y ^ 2) x =
      Real.sqrt (B x ^ 2 + 4 * C x * h) •
        field (fun y => L y - smallRoot (B y) (C y) h) x := by
  refine ⟨Real.sqrt_pos.2 hd, ?_⟩
  funext i
  simp [field, fderiv_energy dL dB dC hB hd hl]

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B C : E → ℝ} {x : E} {D : ℝ}

/-- Implicit differentiation with respect to the state, keeping `h` fixed. -/
theorem fderiv_scale (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hB : 0 < B x) (hd : 0 < B x ^ 2 + 4 * C x * h) :
    Real.sqrt (B x ^ 2 + 4 * C x * h) • fderiv ℝ (fun y => scale (B y) (C y) h) x =
      -(scale (B x) (C x) h • fderiv ℝ B x +
        (h * scale (B x) (C x) h ^ 2) • fderiv ℝ C x) := by
  let r := fun y => scale (B y) (C y) h
  have dr : DifferentiableAt ℝ r x := differentiableAt_scale dB dC hB hd
  have he : (fun y => B y * r y + C y * h * r y ^ 2) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_regular dB dC hB hd] with y hy
    exact scale_eqn hy.1 hy.2.le
  have de := he.fderiv_eq (𝕜 := ℝ)
  rw [((dB.hasFDerivAt.fun_mul dr.hasFDerivAt).fun_add
    ((dC.hasFDerivAt.mul_const h).fun_mul (dr.hasFDerivAt.pow 2))).fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).fderiv] at de
  rw [← branch_speed hB hd.le]
  ext v
  have e := DFunLike.congr_fun de v
  simp [smallRoot, r, two_smul] at e ⊢
  linear_combination e

/-- Bound for the state derivative of the normalized root. -/
def scaleD (b M D : ℝ) :=
  (2 / b * D + radius b M * (2 / b) ^ 2 * D) / (b / 2)

theorem norm_fderiv_scale_le (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    ‖fderiv ℝ (fun y => scale (B y) (C y) h) x‖ ≤ scaleD b M D := by
  have hD := (norm_nonneg _).trans uB
  have hM := (abs_nonneg _).trans hC
  have hr := radius_pos hb hM
  have hp := hb.trans_le hB
  have hs := scale_pos hp (C x) h
  have hl := scale_le hb hB (C x) h
  rw [scaleD, le_div_iff₀ (by positivity), mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (speed_lower hb hB hC hh) (norm_nonneg _))
  rw [← Real.norm_of_nonneg (Real.sqrt_nonneg _), ← norm_smul,
    fderiv_scale dB dC hp (disc_pos hb hB hC hh), norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_pow, abs_of_pos hs]
  gcongr

/- Applying the scalar product rule to the two exact coefficients uses
both value and derivative bounds. -/
private structure BoundAt (f : E → ℝ) (x : E) (A U : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  val : |f x| ≤ A
  der : ‖fderiv ℝ f x‖ ≤ U

private theorem BoundAt.mul {f g : E → ℝ} {A U P V : ℝ}
    (hf : BoundAt f x A U) (hg : BoundAt g x P V) :
    BoundAt (fun y => f y * g y) x (A * P) (A * V + P * U) := by
  have ha := (abs_nonneg _).trans hf.val
  have hp := (abs_nonneg _).trans hg.val
  refine ⟨hf.diff.mul hg.diff, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hf.val hg.val (abs_nonneg _) ha
  · rw [(hf.diff.hasFDerivAt.fun_mul hg.diff.hasFDerivAt).fderiv]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hf.val hg.der (norm_nonneg _) ha)
      (mul_le_mul hg.val hf.der (norm_nonneg _) hp)

private theorem BoundAt.add {f g : E → ℝ} {A U P V : ℝ}
    (hf : BoundAt f x A U) (hg : BoundAt g x P V) :
    BoundAt (fun y => f y + g y) x (A + P) (U + V) := by
  refine ⟨hf.diff.add hg.diff, (abs_add_le _ _).trans (add_le_add hf.val hg.val), ?_⟩
  rw [(hf.diff.hasFDerivAt.fun_add hg.diff.hasFDerivAt).fderiv]
  exact (norm_add_le _ _).trans (add_le_add hf.der hg.der)

private theorem BoundAt.sq {f : E → ℝ} {A U : ℝ} (hf : BoundAt f x A U) :
    BoundAt (fun y => f y ^ 2) x (A ^ 2) (A * U + A * U) := by
  simpa only [pow_two] using hf.mul hf

private theorem bound_inv (dB : DifferentiableAt ℝ B x)
    (hb : 0 < b) (hB : b ≤ B x) (uB : ‖fderiv ℝ B x‖ ≤ D) :
    BoundAt (fun y => 1 / B y) x (1 / b) ((1 / b) ^ 2 * D) := by
  have hp := hb.trans_le hB
  have di := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x dB.hasFDerivAt
  simp only [one_div]
  refine ⟨di.differentiableAt, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hp)]
    simpa only [one_div] using one_div_le_one_div_of_le hb hB
  · change ‖fderiv ℝ ((fun u : ℝ => u⁻¹) ∘ B) x‖ ≤ _
    rw [di.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
      ← inv_pow]
    have hi : (B x)⁻¹ ≤ b⁻¹ := by simpa using one_div_le_one_div_of_le hb hB
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi 2)
      uB (norm_nonneg _) (sq_nonneg _)

private theorem bound_scale (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    BoundAt (fun y => scale (B y) (C y) h) x (2 / b) (scaleD b M D) := by
  have hp := hb.trans_le hB
  refine ⟨differentiableAt_scale dB dC hp (disc_pos hb hB hC hh), ?_,
    norm_fderiv_scale_le dB dC hb hB hC hh uB uC⟩
  rw [abs_of_pos (scale_pos hp _ _)]
  exact scale_le hb hB _ _

/-- Product-rule bounds for the derivatives of `C / B`, `quad` and `cubic`. -/
def ratioD (b M D : ℝ) := M * ((1 / b) ^ 2 * D) + 1 / b * D

def quadD (b M D : ℝ) := M * (1 / b) * (2 / b * scaleD b M D + 2 / b * scaleD b M D) +
  (2 / b) ^ 2 * ratioD b M D

def cubicD (b M D : ℝ) :=
  M * (1 / b) * quadBound b M * (scaleD b M D + (1 / b) ^ 2 * D) +
    (2 / b + 1 / b) * (M * (1 / b) * quadD b M D + quadBound b M * ratioD b M D)

private theorem bound_quad (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    BoundAt (fun y => quad (B y) (C y) h) x (quadBound b M) (quadD b M D) := by
  have c : BoundAt C x M D := ⟨dC, hC, uC⟩
  exact (c.mul (bound_inv dB hb hB uB)).mul (bound_scale dB dC hb hB hC hh uB uC).sq

private theorem bound_cubic (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    BoundAt (fun y => cubic (B y) (C y) h) x (cubicBound b M) (cubicD b M D) := by
  have c : BoundAt C x M D := ⟨dC, hC, uC⟩
  have i := bound_inv dB hb hB uB
  exact ((c.mul i).mul (bound_quad dB dC hb hB hC hh uB uC)).mul
    ((bound_scale dB dC hb hB hC hh uB uC).add i)

/-- Uniform first derivative estimate for §2. The state is in an arbitrary
real normed space and need not lie in the interior of the set of estimates. -/
theorem fderiv_quadratic_bound (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    ‖fderiv ℝ (fun y => smallRoot (B y) (C y) h) x -
      h • fderiv ℝ (fun y => 1 / B y) x‖ ≤ quadD b M D * h ^ 2 := by
  have hp := hb.trans_le hB
  have hd := disc_pos hb hB hC hh
  have dr := differentiableAt_smallRoot dB dC hp hd
  have di := (bound_inv dB hb hB uB).diff
  have q := bound_quad dB dC hb hB hC hh uB uC
  have he : (fun y => smallRoot (B y) (C y) h - h * (1 / B y)) =ᶠ[𝓝 x]
      (fun y => -(h ^ 2) * quad (B y) (C y) h) := by
    filter_upwards [eventually_regular dB dC hp hd] with y hy
    rw [← mul_div_assoc, mul_one]
    exact smallRoot_quadratic hy.1 hy.2.le
  rw [← (dr.hasFDerivAt.fun_sub (di.hasFDerivAt.const_mul h)).fderiv, he.fderiv_eq,
    (q.diff.hasFDerivAt.const_mul (-(h ^ 2))).fderiv, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (sq_nonneg h), mul_comm]
  exact mul_le_mul_of_nonneg_right q.der (sq_nonneg _)

/-- The first derivative of the third-order error in §4 has the same order. -/
theorem fderiv_cubic_bound (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    ‖fderiv ℝ (fun y => smallRoot (B y) (C y) h) x -
      h • fderiv ℝ (fun y => 1 / B y) x +
      h ^ 2 • fderiv ℝ (fun y => C y * (1 / B y) ^ 3) x‖ ≤ cubicD b M D * |h| ^ 3 := by
  have hp := hb.trans_le hB
  have hd := disc_pos hb hB hC hh
  have dr := differentiableAt_smallRoot dB dC hp hd
  have di := (bound_inv dB hb hB uB).diff
  have dt : DifferentiableAt ℝ (fun y => C y * (1 / B y) ^ 3) x := dC.mul (di.pow 3)
  have c := bound_cubic dB dC hb hB hC hh uB uC
  have he : (fun y => smallRoot (B y) (C y) h - h * (1 / B y) +
      h ^ 2 * (C y * (1 / B y) ^ 3)) =ᶠ[𝓝 x] (fun y => h ^ 3 * cubic (B y) (C y) h) := by
    filter_upwards [eventually_regular dB dC hp hd] with y hy
    rw [← mul_div_assoc, mul_one, ← mul_assoc]
    exact smallRoot_cubic hy.1 hy.2.le
  rw [← ((dr.hasFDerivAt.fun_sub (di.hasFDerivAt.const_mul h)).fun_add
    (dt.hasFDerivAt.const_mul (h ^ 2))).fderiv, he.fderiv_eq,
    (c.diff.hasFDerivAt.const_mul (h ^ 3)).fderiv, norm_smul, Real.norm_eq_abs,
    abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right c.der (by positivity)

end Estimates

section Fields

variable {n : ℕ} {L B C : PhasePoint n → ℝ} {x : PhasePoint n} {D : ℝ}

/-- The canonical skew map on covectors in the coordinates of `field`. -/
private def J (n : ℕ) : (PhasePoint n →L[ℝ] ℝ) →ₗ[ℝ] PhasePoint n where
  toFun A i := (A (Pi.single i (0, 1)), -A (Pi.single i (1, 0)))
  map_add' A G := by ext <;> simp [add_comm]
  map_smul' r A := by ext <;> simp

private theorem norm_J_le (A : PhasePoint n →L[ℝ] ℝ) : ‖J n A‖ ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · change ‖A (Pi.single i (0, 1))‖ ≤ _
    simpa [Pi.norm_single, Prod.norm_def] using A.le_opNorm (Pi.single i (0, 1))
  · change ‖-A (Pi.single i (1, 0))‖ ≤ _
    rw [norm_neg]
    simpa [Pi.norm_single, Prod.norm_def] using A.le_opNorm (Pi.single i (1, 0))

/-- The exact reduced vector field with the unperturbed field subtracted.
The leading term has the sign of `X_{-W}`, with `W = 1/B`. -/
theorem field_quadratic_bound (dL : DifferentiableAt ℝ L x)
    (dB : DifferentiableAt ℝ B x) (dC : DifferentiableAt ℝ C x)
    (hb : 0 < b) (hB : b ≤ B x) (hC : |C x| ≤ M) (hh : |h| ≤ radius b M)
    (uB : ‖fderiv ℝ B x‖ ≤ D) (uC : ‖fderiv ℝ C x‖ ≤ D) :
    ‖field (fun y => L y - smallRoot (B y) (C y) h) x - field L x -
      h • field (fun y => -(1 / B y)) x‖ ≤ quadD b M D * h ^ 2 := by
  have dr := differentiableAt_smallRoot dB dC (hb.trans_le hB) (disc_pos hb hB hC hh)
  have di := (bound_inv dB hb hB uB).diff
  have cancel (A R W : PhasePoint n →L[ℝ] ℝ) : A - R - A - h • -W = -(R - h • W) := by
    rw [smul_neg]
    abel
  change ‖J n (fderiv ℝ (fun y => L y - smallRoot (B y) (C y) h) x) -
    J n (fderiv ℝ L x) - h • J n (fderiv ℝ (fun y => -(1 / B y)) x)‖ ≤ _
  rw [(dL.hasFDerivAt.fun_sub dr.hasFDerivAt).fderiv, di.hasFDerivAt.fun_neg.fderiv,
    ← map_smul, ← map_sub, ← map_sub, cancel, map_neg, norm_neg]
  exact (norm_J_le _).trans (fderiv_quadratic_bound dB dC hb hB hC hh uB uC)

end Fields

section ActionAngle

open Real
open scoped ContDiff

/-- Use the canonical order `(θ, I)` so the first component of `field`
is the action derivative and the second is minus the angle derivative. -/
def actions (x : PhasePoint 2) : ℝ × ℝ := ((x 0).2, (x 1).2)

/-- The two-factor coefficient in lifted action-angle coordinates. -/
def angleB (x : PhasePoint 2) :=
  Poisson.B (x 0).2 (x 0).1 * Poisson.B (x 1).2 (x 1).1

theorem angleB_pos (x : PhasePoint 2) : 0 < angleB x :=
  mul_pos (Poisson.B_pos _ _) (Poisson.B_pos _ _)

theorem contDiff_angleB : ContDiff ℝ ∞ angleB := by
  unfold angleB Poisson.B
  fun_prop

theorem contDiff_actions : ContDiff ℝ ∞ actions := by
  unfold actions
  fun_prop

private def turns (k : Fin 2 → ℤ) : PhasePoint 2 := fun i => (k i * π, 0)

private theorem actions_turns (k : Fin 2 → ℤ) (x : PhasePoint 2) :
    actions (x - turns k) = actions x := by
  simp [actions, turns]

private theorem angleB_turns (k : Fin 2 → ℤ) (x : PhasePoint 2) :
    angleB (x - turns k) = angleB x := by
  have aux (z : ℝ) (m : ℤ) : 2 * (z - m * π) = 2 * z - m * (2 * π) := by ring
  simp [angleB, Poisson.B, turns, aux, sin_sub_int_mul_two_pi, cos_sub_int_mul_two_pi]

private theorem fderiv_turns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : PhasePoint 2 → F} (hf : ∀ k x, f (x - turns k) = f x)
    (k : Fin 2 → ℤ) (x : PhasePoint 2) :
    fderiv ℝ f (x - turns k) = fderiv ℝ f x := by
  rw [← fderiv_comp_sub (𝕜 := ℝ) (f := f) (turns k), show (fun y => f (y - turns k)) = f
    from funext (hf k)]

/-- A compact set containing a representative of every lift with the given actions. -/
private theorem exists_compact_lifts {s : Set (ℝ × ℝ)} (hs : IsCompact s) :
    ∃ K : Set (PhasePoint 2), IsCompact K ∧
      ∀ x, actions x ∈ s → ∃ k, x - turns k ∈ K := by
  let pack : (ℝ × ℝ) × (ℝ × ℝ) → PhasePoint 2 := fun z i =>
    if i = 0 then (z.2.1, z.1.1) else (z.2.2, z.1.2)
  have cp : Continuous pack := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0 <;> simp only [pack, hi, ite_true, ite_false] <;> fun_prop
  refine ⟨pack '' (s ×ˢ (Icc 0 π ×ˢ Icc 0 π)),
    (hs.prod (isCompact_Icc.prod isCompact_Icc)).image cp, ?_⟩
  intro x hx
  let k := fun i => toIcoDiv pi_pos 0 (x i).1
  have ht (i : Fin 2) : (x i).1 - k i * π ∈ Icc (0 : ℝ) π := by
    apply Ico_subset_Icc_self
    simpa [k, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico pi_pos 0 (x i).1
  refine ⟨k, ⟨(actions x, ((x 0).1 - k 0 * π, (x 1).1 - k 1 * π)),
    ⟨hx, ht 0, ht 1⟩, ?_⟩⟩
  funext i
  fin_cases i <;> ext <;> simp [pack, actions, turns]

variable {s : Set (ℝ × ℝ)} {c : ℝ × ℝ → ℝ}

/-- Uniform regularity of the root, independent of both angle lifts. -/
theorem angle_regular (hs : IsCompact s) (hc : Continuous c) :
    ∃ δ > 0, ∀ h : ℝ, |h| ≤ δ → ∀ x, actions x ∈ s →
      0 < angleB x ^ 2 + 4 * c (actions x) * h := by
  obtain ⟨K, hK, hk⟩ := exists_compact_lifts hs
  obtain ⟨b, hb, hB⟩ := hK.exists_forall_le' contDiff_angleB.continuous.continuousOn
    (fun x _ => angleB_pos x)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨radius b |M|, radius_pos hb (abs_nonneg _), ?_⟩
  intro h hh x hx
  obtain ⟨k, hkx⟩ := hk x hx
  have hp := hB _ hkx
  rw [angleB_turns] at hp
  have hu := (hM _ hx).trans (le_abs_self M)
  rw [Real.norm_eq_abs] at hu
  exact disc_pos hb hp hu hh

/- Smoothness of the state derivatives of a family, jointly in energy and state. -/
private theorem smooth_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → PhasePoint 2 → F} {p : ℝ × PhasePoint 2} (dg : ContDiffAt ℝ ∞ (Function.uncurry g) p) :
    ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => fderiv ℝ (g z.1) z.2) p := by
  have d : ContDiffAt ℝ ∞ (Function.uncurry (fun z : ℝ × PhasePoint 2 => g z.1)) (p, p.2) :=
    dg.comp (𝕜 := ℝ) (n := ∞) (f := fun q : (ℝ × PhasePoint 2) × PhasePoint 2 => (q.1.1, q.2))
      (p, p.2) (by fun_prop)
  exact d.fderiv (g := Prod.snd) contDiffAt_snd (by simp)

private theorem continuousAt_partial_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → PhasePoint 2 → F} {p : ℝ × PhasePoint 2} (dg : ContDiffAt ℝ ∞ (Function.uncurry g) p)
    (j : ℕ) :
    ContinuousAt (fun z : ℝ × PhasePoint 2 => ‖iteratedFDeriv ℝ j (g z.1) z.2‖) p := by
  induction j generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact dg.continuousAt.norm
  | succ j ih =>
    simp_rw [← norm_iteratedFDeriv_fderiv]
    exact ih (g := fun t => fderiv ℝ (g t)) (smooth_partial dg)

private theorem uniform_partial {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → PhasePoint 2 → F} {δ : ℝ} (hs : IsCompact s)
    (dg : ∀ t, |t| ≤ δ → ∀ x, actions x ∈ s → ContDiffAt ℝ ∞ (Function.uncurry g) (t, x))
    (per : ∀ t k x, g t (x - turns k) = g t x) (j : ℕ) :
    ∃ R ≥ 0, ∀ t, |t| ≤ δ → ∀ x, actions x ∈ s → ‖iteratedFDeriv ℝ j (g t) x‖ ≤ R := by
  obtain ⟨K, hK, hk⟩ := exists_compact_lifts hs
  have hc := (isCompact_Icc (a := -δ) (b := δ)).prod
    (hK.inter_right (hs.isClosed.preimage contDiff_actions.continuous))
  have dc : ContinuousOn (fun z : ℝ × PhasePoint 2 => ‖iteratedFDeriv ℝ j (g z.1) z.2‖)
      (Icc (-δ) δ ×ˢ (K ∩ actions ⁻¹' s)) := by
    intro z hz
    exact (continuousAt_partial_norm (dg z.1 (abs_le.mpr hz.1) z.2 hz.2.2) j).continuousWithinAt
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn dc
  refine ⟨|R|, abs_nonneg _, ?_⟩
  intro t ht x hx
  obtain ⟨k, hkx⟩ := hk x hx
  have hx' : actions (x - turns k) ∈ s := by rwa [actions_turns]
  have u := hR (t, x - turns k) ⟨abs_le.mp ht, hkx, hx'⟩
  change ‖‖iteratedFDeriv ℝ j (g t) (x - turns k)‖‖ ≤ R at u
  rw [Real.norm_of_nonneg (norm_nonneg _), ← iteratedFDeriv_comp_sub,
    show (fun y => g t (y - turns k)) = g t from funext (per t k)] at u
  exact u.trans (le_abs_self R)

/-- Smooth exact coefficients, jointly in the energy and lifted state. -/
private theorem smooth_coefficients (hc : ContDiff ℝ ∞ c) {x : PhasePoint 2}
    (hd : 0 < angleB x ^ 2 + 4 * c (actions x) * h) :
    ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => quad (angleB z.2) (c (actions z.2)) z.1) (h, x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => cubic (angleB z.2) (c (actions z.2)) z.1) (h, x) := by
  have dB : ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => angleB z.2) (h, x) :=
    (contDiff_angleB.comp contDiff_snd).contDiffAt
  have dC : ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => c (actions z.2)) (h, x) :=
    ((hc.comp contDiff_actions).comp contDiff_snd).contDiffAt
  have ds : ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => scale (angleB z.2) (c (actions z.2)) z.1)
      (h, x) := by
    have dd := (dB.pow 2).add (((contDiffAt_const (c := (4 : ℝ))).mul dC).mul contDiffAt_fst)
    exact (contDiffAt_const (c := (2 : ℝ))).div (dB.add (dd.sqrt hd.ne'))
      (add_pos_of_pos_of_nonneg (angleB_pos x) (sqrt_nonneg _)).ne'
  have di : ContDiffAt ℝ ∞ (fun z : ℝ × PhasePoint 2 => 1 / angleB z.2) (h, x) :=
    (contDiffAt_const (c := (1 : ℝ))).div dB (angleB_pos x).ne'
  have dq := (dC.mul di).mul (ds.pow 2)
  exact ⟨dq, ((dC.mul di).mul dq).mul (ds.add di)⟩

private theorem smooth_slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → PhasePoint 2 → F} {t : ℝ} {x : PhasePoint 2}
    (dg : ContDiffAt ℝ ∞ (Function.uncurry g) (t, x)) :
    ContDiffAt ℝ ∞ (g t) x :=
  dg.comp (f := fun y => (t, y)) x (contDiffAt_const.prodMk contDiffAt_id)

private theorem uniform_error {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g e : ℝ → PhasePoint 2 → F} {δ : ℝ} {a : ℝ → ℝ} (hs : IsCompact s)
    (dg : ∀ t, |t| ≤ δ → ∀ x, actions x ∈ s → ContDiffAt ℝ ∞ (Function.uncurry g) (t, x))
    (per : ∀ t k x, g t (x - turns k) = g t x)
    (he : ∀ t, |t| ≤ δ → ∀ x, actions x ∈ s → e t =ᶠ[𝓝 x] (fun y => a t • g t y)) (j : ℕ) :
    ∃ R ≥ 0, ∀ t, |t| ≤ δ → ∀ x, actions x ∈ s →
      ContDiffAt ℝ ∞ (e t) x ∧ ‖iteratedFDeriv ℝ j (e t) x‖ ≤ R * |a t| := by
  obtain ⟨R, hr, hR⟩ := uniform_partial hs dg per j
  refine ⟨R, hr, ?_⟩
  intro t ht x hx
  have d := smooth_slice (dg t ht x hx)
  have heq := he t ht x hx
  refine ⟨(d.const_smul (a t)).congr_of_eventuallyEq heq, ?_⟩
  have dj : ContDiffAt ℝ j (g t) x := d.of_le (by simp)
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_smul_apply' dj,
    norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hR t ht x hx) (abs_nonneg _)

/-- The paper's reciprocal `W` on the angle lift. -/
def angleW (x : PhasePoint 2) : ℝ := 1 / angleB x

def angleRoot (c : ℝ × ℝ → ℝ) (h : ℝ) (x : PhasePoint 2) : ℝ :=
  smallRoot (angleB x) (c (actions x)) h

private def Q (c : ℝ × ℝ → ℝ) (h : ℝ) (x : PhasePoint 2) : ℝ :=
  quad (angleB x) (c (actions x)) h

private def U (c : ℝ × ℝ → ℝ) (h : ℝ) (x : PhasePoint 2) : ℝ :=
  cubic (angleB x) (c (actions x)) h

private theorem Q_turns (c : ℝ × ℝ → ℝ) (t : ℝ) (k : Fin 2 → ℤ) (x : PhasePoint 2) :
    Q c t (x - turns k) = Q c t x := by
  rw [Q, angleB_turns, actions_turns, Q]

private theorem regular_near (hc : ContDiff ℝ ∞ c) {x : PhasePoint 2}
    (hd : 0 < angleB x ^ 2 + 4 * c (actions x) * h) :
    ∀ᶠ y in 𝓝 x, 0 < angleB y ∧ 0 < angleB y ^ 2 + 4 * c (actions y) * h :=
  eventually_regular (contDiff_angleB.differentiable (by simp) x)
    ((hc.comp contDiff_actions).differentiable (by simp) x) (angleB_pos x) hd

private theorem angle_quadratic_eq (hc : ContDiff ℝ ∞ c) {x : PhasePoint 2}
    (hd : 0 < angleB x ^ 2 + 4 * c (actions x) * h) :
    (fun y => h * angleW y - angleRoot c h y) =ᶠ[𝓝 x] (fun y => h ^ 2 • Q c h y) := by
  filter_upwards [regular_near hc hd] with y hy
  simp only [angleW, angleRoot, Q, smul_eq_mul, ← mul_div_assoc, mul_one]
  linear_combination -smallRoot_quadratic hy.1 hy.2.le

private theorem angle_cubic_eq (hc : ContDiff ℝ ∞ c) {x : PhasePoint 2}
    (hd : 0 < angleB x ^ 2 + 4 * c (actions x) * h) :
    (fun y => h * angleW y - angleRoot c h y - h ^ 2 * c (actions y) * angleW y ^ 3) =ᶠ[𝓝 x]
      (fun y => -(h ^ 3) • U c h y) := by
  filter_upwards [regular_near hc hd] with y hy
  simp only [angleW, angleRoot, U, smul_eq_mul, ← mul_div_assoc, mul_one]
  linear_combination -smallRoot_cubic hy.1 hy.2.le

/-- The two expansions of the reduced Hamiltonian `K = L - ℓ` on any compact
action set. One energy interval works for all derivative orders and all
angle lifts. Taking `j = 0` or `j = 1` gives the value or first derivative. -/
theorem angle_expansion (hs : IsCompact s) (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∀ j : ℕ, ∃ R ≥ 0, ∀ h : ℝ, |h| ≤ δ → ∀ x, actions x ∈ s →
      ‖iteratedFDeriv ℝ j (fun y => h * angleW y - angleRoot c h y) x‖ ≤ R * h ^ 2 ∧
      ‖iteratedFDeriv ℝ j (fun y => h * angleW y - angleRoot c h y -
        h ^ 2 * c (actions y) * angleW y ^ 3) x‖ ≤ R * |h| ^ 3 := by
  obtain ⟨δ, hd, reg⟩ := angle_regular hs hc.continuous
  refine ⟨δ, hd, fun j => ?_⟩
  obtain ⟨A, ha, hA⟩ := uniform_error (δ := δ) (g := Q c) (a := fun t => t ^ 2)
    (e := fun t y => t * angleW y - angleRoot c t y) hs
    (fun t ht x hx => (smooth_coefficients hc (reg t ht x hx)).1) (Q_turns c)
    (fun t ht x hx => angle_quadratic_eq hc (reg t ht x hx)) j
  obtain ⟨P, _, hP⟩ := uniform_error (δ := δ) (g := U c) (a := fun t => -(t ^ 3))
    (e := fun t y => t * angleW y - angleRoot c t y - t ^ 2 * c (actions y) * angleW y ^ 3)
    hs (fun t ht x hx => (smooth_coefficients hc (reg t ht x hx)).2)
    (by intros; simp [U, angleB_turns, actions_turns])
    (fun t ht x hx => angle_cubic_eq hc (reg t ht x hx)) j
  refine ⟨max A P, ha.trans (le_max_left _ _), ?_⟩
  intro t ht x hx
  have hq := (hA t ht x hx).2
  have hu := (hP t ht x hx).2
  rw [abs_of_nonneg (sq_nonneg _)] at hq
  rw [abs_neg, abs_pow] at hu
  exact ⟨hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Joint smoothness of the canonical field of a family of Hamiltonians. -/
private theorem smooth_field {g : ℝ → PhasePoint 2 → ℝ} {p : ℝ × PhasePoint 2}
    (dg : ContDiffAt ℝ ∞ (Function.uncurry g) p) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => field (g t))) p := by
  have dp := smooth_partial dg
  apply contDiffAt_pi.mpr
  intro i
  exact (dp.clm_apply (contDiffAt_const (c := Pi.single i (0, 1)))).prodMk
    (dp.clm_apply (contDiffAt_const (c := Pi.single i (1, 0)))).neg

private theorem field_turns {f : PhasePoint 2 → ℝ} (hf : ∀ k x, f (x - turns k) = f x)
    (k : Fin 2 → ℤ) (x : PhasePoint 2) : field f (x - turns k) = field f x := by
  exact congrArg (J 2) (fderiv_turns hf k x)

private theorem field_Q_eq (hc : ContDiff ℝ ∞ c) {x : PhasePoint 2}
    (hd : 0 < angleB x ^ 2 + 4 * c (actions x) * h) :
    field (fun y => h * angleW y - angleRoot c h y) =ᶠ[𝓝 x]
      (fun y => h ^ 2 • field (Q c h) y) := by
  filter_upwards [regular_near hc hd] with y hy
  have dq := (smooth_slice (g := Q c) (smooth_coefficients hc hy.2).1).differentiableAt
    (by simp)
  have he := (angle_quadratic_eq hc hy.2).fderiv_eq (𝕜 := ℝ)
  simp only [smul_eq_mul] at he
  rw [(dq.hasFDerivAt.const_mul (h ^ 2)).fderiv] at he
  change J 2 (fderiv ℝ (fun z => h * angleW z - angleRoot c h z) y) =
    h ^ 2 • J 2 (fderiv ℝ (Q c h) y)
  rw [he, map_smul]

/-- The error field is smooth and of order two with every fixed state
derivative, uniformly on a compact action set times the entire angle lift. -/
theorem angle_field_expansion (hs : IsCompact s) (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∀ j : ℕ, ∃ R ≥ 0, ∀ h : ℝ, |h| ≤ δ → ∀ x, actions x ∈ s →
      ContDiffAt ℝ ∞ (field (fun y => h * angleW y - angleRoot c h y)) x ∧
      ‖iteratedFDeriv ℝ j (field (fun y => h * angleW y - angleRoot c h y)) x‖ ≤ R * h ^ 2 := by
  obtain ⟨δ, hd, reg⟩ := angle_regular hs hc.continuous
  refine ⟨δ, hd, fun j => ?_⟩
  have result := uniform_error (δ := δ) (g := fun t => field (Q c t)) (a := fun t => t ^ 2)
    (e := fun t => field (fun y => t * angleW y - angleRoot c t y)) hs
    (fun t ht x hx => smooth_field (g := Q c) (smooth_coefficients hc (reg t ht x hx)).1)
    (fun t => field_turns (Q_turns c t))
    (fun t ht x hx => field_Q_eq hc (reg t ht x hx)) j
  simpa only [abs_pow, sq_abs] using result

/-- The leading rotating field and its state derivative are uniformly
bounded, independently of the rotation speed and time. -/
theorem leading_field_C1 (hs : IsCompact s) :
    ∃ M ≥ 0, ∀ a, actions a = 0 → ∀ x, actions x ∈ s →
      ContDiffAt ℝ ∞ (field (fun y => -angleW (y + a))) x ∧
      ‖field (fun y => -angleW (y + a)) x‖ ≤ M ∧
      ‖fderiv ℝ (field (fun y => -angleW (y + a))) x‖ ≤ M := by
  let H : PhasePoint 2 → ℝ := fun y => -angleW y
  have dH : ContDiff ℝ ∞ H :=
    ((contDiff_const (c := (1 : ℝ))).div contDiff_angleB (fun x => (angleB_pos x).ne')).neg
  have dg (t : ℝ) (x : PhasePoint 2) :
      ContDiffAt ℝ ∞ (Function.uncurry (fun _ : ℝ => field H)) (t, x) :=
    smooth_field (g := fun _ => H) (dH.comp contDiff_snd).contDiffAt
  have hp (k : Fin 2 → ℤ) (x : PhasePoint 2) : H (x - turns k) = H x := by
    simp only [H, angleW, angleB_turns]
  have bound := uniform_partial (g := fun _ => field H) (δ := 0) hs
    (fun t _ x _ => dg t x) (fun _ => field_turns hp)
  obtain ⟨A, ha, hA⟩ := bound 0
  obtain ⟨P, _, hP⟩ := bound 1
  refine ⟨max A P, ha.trans (le_max_left _ _), ?_⟩
  intro a ha x hx
  have hx' : actions (x + a) ∈ s := by
    rwa [show actions (x + a) = actions x + actions a from rfl, ha, add_zero]
  have hv := hA 0 (by simp) _ hx'
  have hu := hP 0 (by simp) _ hx'
  rw [norm_iteratedFDeriv_zero] at hv
  rw [norm_iteratedFDeriv_one] at hu
  have e : field (fun y => -angleW (y + a)) = fun y => field H (y + a) := by
    funext y
    exact congrArg (J 2) (fderiv_comp_add_right (𝕜 := ℝ) (f := H) (x := y) a)
  have ds : ContDiffAt ℝ ∞ (field H) (x + a) :=
    smooth_slice (g := fun _ => field H) (dg 0 _)
  rw [e, fderiv_comp_add_right]
  exact ⟨ds.comp (f := fun y => y + a) x (by fun_prop), hv.trans (le_max_left _ _),
    hu.trans (le_max_right _ _)⟩

/-- An arbitrary angle translation, for example the free rotation at any time. -/
def rotatingError (c : ℝ × ℝ → ℝ) (L : PhasePoint 2 → ℝ) (h : ℝ) (a x : PhasePoint 2) : PhasePoint 2 :=
  field (fun y => L y - angleRoot c h y) (x + a) - field L (x + a) -
    h • field (fun y => -angleW (y + a)) x

private theorem rotatingError_eq (hc : ContDiff ℝ ∞ c) {L : PhasePoint 2 → ℝ}
    (dL : Differentiable ℝ L) {x a : PhasePoint 2}
    (hd : 0 < angleB (x + a) ^ 2 + 4 * c (actions (x + a)) * h) :
    rotatingError c L h a x = field (fun y => h * angleW y - angleRoot c h y) (x + a) := by
  have dr : DifferentiableAt ℝ (angleRoot c h) (x + a) :=
    differentiableAt_smallRoot (contDiff_angleB.differentiable (by simp) _)
      ((hc.comp contDiff_actions).differentiable (by simp) _) (angleB_pos _) hd
  have dw : DifferentiableAt ℝ angleW (x + a) := by
    unfold angleW
    simp only [one_div]
    exact (contDiff_angleB.differentiable (by simp) _).inv (angleB_pos _).ne'
  change J 2 (fderiv ℝ (fun y => L y - angleRoot c h y) (x + a)) -
      J 2 (fderiv ℝ L (x + a)) - h • J 2 (fderiv ℝ (fun y => -angleW (y + a)) x) =
    J 2 (fderiv ℝ (fun y => h * angleW y - angleRoot c h y) (x + a))
  rw [fderiv_comp_add_right (f := fun y => -angleW y),
    ((dL _).hasFDerivAt.fun_sub dr.hasFDerivAt).fderiv, dw.hasFDerivAt.fun_neg.fderiv,
    ((dw.hasFDerivAt.const_mul h).fun_sub dr.hasFDerivAt).fderiv, map_sub, map_neg,
    map_sub, map_smul, smul_neg]
  abel

/-- Uniform rotating-frame error for §2, with the first state derivative.
The translation `a` may depend on time. Its action components must vanish.
No bound on the unperturbed frequencies is needed for this cancellation. -/
theorem rotating_error_C1 (hs : IsCompact s) (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ h : ℝ, |h| ≤ δ → ∀ L : PhasePoint 2 → ℝ, Differentiable ℝ L →
      ∀ a, actions a = 0 → ∀ x, actions x ∈ s →
      ContDiffAt ℝ ∞ (rotatingError c L h a) x ∧
      ‖rotatingError c L h a x‖ ≤ R * h ^ 2 ∧
      ‖fderiv ℝ (rotatingError c L h a) x‖ ≤ R * h ^ 2 := by
  obtain ⟨δ, hd, bounds⟩ := angle_field_expansion hs hc
  obtain ⟨ε, he, reg⟩ := angle_regular hs hc.continuous
  obtain ⟨A, ha, hA⟩ := bounds 0
  obtain ⟨P, _, hP⟩ := bounds 1
  refine ⟨min δ ε, lt_min hd he, max A P, ha.trans (le_max_left _ _), ?_⟩
  intro t ht L dL a hshift x hx
  have hx' : actions (x + a) ∈ s := by
    rwa [show actions (x + a) = actions x + actions a from rfl, hshift, add_zero]
  obtain ⟨htd, hte⟩ := le_min_iff.mp ht
  obtain ⟨dg, hv⟩ := hA t htd _ hx'
  have hu := (hP t htd _ hx').2
  rw [norm_iteratedFDeriv_zero] at hv
  rw [norm_iteratedFDeriv_one] at hu
  let G := field (fun y => t * angleW y - angleRoot c t y)
  have ca : ContinuousAt (fun y => y + a) x := by fun_prop
  have heq : rotatingError c L t a =ᶠ[𝓝 x] (fun y => G (y + a)) := by
    filter_upwards [ca.eventually (regular_near hc (reg t hte _ hx'))] with y hy
    exact rotatingError_eq hc dL hy.2
  refine ⟨(dg.comp (f := fun y => y + a) x (by fun_prop)).congr_of_eventuallyEq heq, ?_, ?_⟩
  · rw [heq.eq_of_nhds]
    exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · rw [heq.fderiv_eq, fderiv_comp_add_right]
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- The linear Hamiltonian in action-angle coordinates. -/
def angleL (ν α : ℝ) (x : PhasePoint 2) := ν * (α * (x 0).2 - (x 1).2)

theorem differentiable_angleL (ν α : ℝ) : Differentiable ℝ (angleL ν α) := by
  unfold angleL
  fun_prop

theorem field_angleL (ν α : ℝ) (x : PhasePoint 2) :
    field (angleL ν α) x = ![(ν * α, 0), (-ν, 0)] := by
  have d (i : Fin 2) := (hasFDerivAt_apply (𝕜 := ℝ)
    (F' := fun _ : Fin 2 => ℝ × ℝ) i x).snd
  have de := ((((d 0).const_mul α).fun_sub (d 1)).const_mul ν).fderiv
  unfold angleL
  funext i
  fin_cases i <;> simp [field, de]

/-- Error when the subtracted rotation uses the resonant ratio `r`
instead of the actual ratio `α`. -/
def detunedError (c : ℝ × ℝ → ℝ) (ν α r h : ℝ) (a x : PhasePoint 2) : PhasePoint 2 :=
  field (fun y => angleL ν α y - angleRoot c h y) (x + a) -
    field (angleL ν r) (x + a) - h • field (fun y => -angleW (y + a)) x

theorem detunedError_eq (c : ℝ × ℝ → ℝ) (ν α r h : ℝ) (a : PhasePoint 2) :
    detunedError c ν α r h a =
      fun x => rotatingError c (angleL ν α) h a x + (Pi.single 0 (ν * (α - r), 0) : PhasePoint 2) := by
  funext x
  have hs : field (angleL ν α) (x + a) - field (angleL ν r) (x + a) =
      (Pi.single 0 (ν * (α - r), 0) : PhasePoint 2) := by
    rw [field_angleL, field_angleL]
    funext i
    fin_cases i <;> ext <;> simp [mul_sub]
  unfold detunedError rotatingError
  rw [← hs]
  abel

/-- The §2 estimate with detuning, uniform in the angle translation and
both ratios. The detuning is a constant vector, so it costs nothing in
the state derivative. In the paper take `r = p / q`. -/
theorem detuned_error_C1 (hs : IsCompact s) (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ h : ℝ, |h| ≤ δ → ∀ ν α r : ℝ, |α - r| ≤ h ^ 2 →
      ∀ a, actions a = 0 → ∀ x, actions x ∈ s →
      ContDiffAt ℝ ∞ (detunedError c ν α r h a) x ∧
      ‖detunedError c ν α r h a x‖ ≤ (R + |ν|) * h ^ 2 ∧
      ‖fderiv ℝ (detunedError c ν α r h a) x‖ ≤ R * h ^ 2 := by
  obtain ⟨δ, hd, R, hr, hu⟩ := rotating_error_C1 hs hc
  refine ⟨δ, hd, R, hr, ?_⟩
  intro t ht ν α r herr a ha x hx
  obtain ⟨d, hv, hf⟩ := hu t ht _ (differentiable_angleL ν α) a ha x hx
  rw [detunedError_eq]
  refine ⟨d.add contDiffAt_const, ?_, ?_⟩
  · apply (norm_add_le _ _).trans
    rw [add_mul]
    apply add_le_add hv
    rw [Pi.norm_single, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left herr (abs_nonneg _)
  · rw [fderiv_add_const]
    exact hf

end ActionAngle

end Elliptic.Branch
