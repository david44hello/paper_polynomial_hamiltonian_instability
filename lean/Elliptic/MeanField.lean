module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Block
public import Elliptic.Poisson

/-!
# The rotating field and its rational average (§2)

The state is a pair of (angle, action) pairs with real angle lifts.
Rotation acts by translation. Its state derivative is the identity, so the
first two derivatives of the mean are means of the corresponding derivatives.
-/

@[expose] public section
noncomputable section
namespace Elliptic.MeanField

open Set MeasureTheory
open scoped Real

/-- The unaveraged reciprocal product in action-angle coordinates. -/
def W0 (y : PhasePoint 2) : ℝ :=
  (1 / Poisson.B (y 0).2 (y 0).1) * (1 / Poisson.B (y 1).2 (y 1).1)

/-- The flow of the rational linear Hamiltonian, with unwrapped angles. -/
def rotate (p q : ℕ) (ν t : ℝ) (y : PhasePoint 2) : PhasePoint 2 :=
  y + fun i => (if i = 0 then t * (ν * (p / (q : ℝ))) else -(t * ν), 0)

/-- The leading term in the equation in the rotating frame. -/
def f (p q : ℕ) (ν t : ℝ) (y : PhasePoint 2) : PhasePoint 2 :=
  -field (fun z => W0 (rotate p q ν t z)) y

/-- The scalar observable used in the one-turn drift estimate. -/
def W (p q : ℕ) (ν : ℝ) (y : PhasePoint 2) : ℝ :=
  Poisson.mean p q ν (y 0).2 (y 1).2 (y 0).1 (y 1).1

variable (p q : ℕ) (ν t : ℝ) (y : PhasePoint 2)

@[simp] theorem rotate_zero :
    rotate p q ν t y 0 = ((y 0).1 + t * (ν * (p / (q : ℝ))), (y 0).2) := by
  simp [rotate, Prod.ext_iff]

@[simp] theorem rotate_one :
    rotate p q ν t y 1 = ((y 1).1 - t * ν, (y 1).2) := by
  simp [rotate, Prod.ext_iff, sub_eq_add_neg]

@[simp] theorem rotate_snd (i : Fin 2) : (rotate p q ν t y i).2 = (y i).2 := by
  simp [rotate]

theorem contDiff_W0 : ContDiff ℝ 2 W0 := by
  have hB (i : Fin 2) : ContDiff ℝ 2 (fun z : PhasePoint 2 => Poisson.B (z i).2 (z i).1) := by
    unfold Poisson.B
    fun_prop
  exact (contDiff_const.div (hB 0) (fun _ => (Poisson.B_pos _ _).ne')).mul
    (contDiff_const.div (hB 1) (fun _ => (Poisson.B_pos _ _).ne'))

theorem contDiff_DW0 : ContDiff ℝ 1 (fderiv ℝ W0) :=
  contDiff_W0.fderiv_right (by norm_num)

theorem contDiff_rotate :
    ContDiff ℝ 1 (fun z : PhasePoint 2 × ℝ => rotate p q ν z.2 z.1) := by
  unfold rotate
  apply contDiff_fst.add
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> fun_prop

section Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Average an observable by translating its argument along the linear flow. -/
def turnMean (p q : ℕ) (ν : ℝ) (g : PhasePoint 2 → E) (x : PhasePoint 2) : E :=
  (Poisson.period q ν)⁻¹ • (∫ s in (0 : ℝ)..Poisson.period q ν, g (rotate p q ν s x))

theorem W_eq_turnMean : W p q ν = turnMean p q ν W0 := by
  funext x
  simp only [W, Poisson.mean, turnMean, W0, rotate_zero, rotate_one, smul_eq_mul,
    div_eq_mul_inv, mul_comm _ (Poisson.period q ν)⁻¹]

theorem fderiv_rotate (g : PhasePoint 2 → E) :
    fderiv ℝ (fun z => g (rotate p q ν t z)) y = fderiv ℝ g (rotate p q ν t y) := by
  unfold rotate
  exact fderiv_comp_add_right _

theorem hasFDerivAt_turnMean {g : PhasePoint 2 → E} (hg : ContDiff ℝ 1 g) :
    HasFDerivAt (turnMean p q ν g) (turnMean p q ν (fderiv ℝ g) y) y := by
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := (0 : ℝ)) (b := Poisson.period q ν) (x₀ := y)
    (f := fun z s => g (rotate p q ν s z)) Filter.univ_mem
    (hg.comp (contDiff_rotate p q ν)).contDiffOn
  simp only [fderiv_rotate] at h
  exact h.const_smul _

end Mean

theorem hasFDerivAt_W :
    HasFDerivAt (W p q ν) (turnMean p q ν (fderiv ℝ W0) y) y := by
  rw [W_eq_turnMean]
  exact hasFDerivAt_turnMean p q ν y (contDiff_W0.of_le (by norm_num))

theorem differentiable_W : Differentiable ℝ (W p q ν) :=
  fun x => (hasFDerivAt_W p q ν x).differentiableAt

theorem fderiv_W : fderiv ℝ (W p q ν) = turnMean p q ν (fderiv ℝ W0) :=
  funext fun x => (hasFDerivAt_W p q ν x).fderiv

theorem hasFDerivAt_DW :
    HasFDerivAt (fderiv ℝ (W p q ν)) (turnMean p q ν (fderiv ℝ (fderiv ℝ W0)) y) y := by
  rw [fderiv_W]
  exact hasFDerivAt_turnMean p q ν y contDiff_DW0

theorem differentiable_DW : Differentiable ℝ (fderiv ℝ (W p q ν)) :=
  fun x => (hasFDerivAt_DW p q ν x).differentiableAt

theorem hessian_W :
    fderiv ℝ (fderiv ℝ (W p q ν)) = turnMean p q ν (fderiv ℝ (fderiv ℝ W0)) :=
  funext fun x => (hasFDerivAt_DW p q ν x).fderiv

/-! ### The Hamiltonian vector field -/

/-- The fixed linear map sending a differential to the field of the
negative Hamiltonian. It commutes with integration. -/
def negHamiltonian : (PhasePoint 2 →L[ℝ] ℝ) →L[ℝ] PhasePoint 2 :=
  -(ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (0, 1) : PhasePoint 2)).prod
      (-(ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1, 0) : PhasePoint 2))))

theorem negHamiltonian_fderiv (g : PhasePoint 2 → ℝ) (x : PhasePoint 2) :
    negHamiltonian (fderiv ℝ g x) = -field g x := rfl

theorem f_eq : f p q ν t y = -field W0 (rotate p q ν t y) := by
  rw [f, ← negHamiltonian_fderiv, fderiv_rotate, negHamiltonian_fderiv]

theorem fderiv_f :
    fderiv ℝ (f p q ν t) y = fderiv ℝ (fun x => -field W0 x) (rotate p q ν t y) := by
  rw [show f p q ν t = fun z => -field W0 (rotate p q ν t z) from funext (f_eq p q ν t)]
  exact fderiv_rotate p q ν t y (fun x => -field W0 x)

theorem contDiff_neg_field : ContDiff ℝ 1 (fun x => -field W0 x) :=
  negHamiltonian.contDiff.comp contDiff_DW0

theorem continuous_rotate : Continuous (fun s => rotate p q ν s y) :=
  (contDiff_rotate p q ν).continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_f : Continuous (fun s => f p q ν s y) := by
  simp only [f_eq]
  exact contDiff_neg_field.continuous.comp (continuous_rotate p q ν y)

theorem differentiable_f : Differentiable ℝ (f p q ν t) := by
  rw [show f p q ν t = fun z => -field W0 (rotate p q ν t z) from funext (f_eq p q ν t)]
  exact contDiff_neg_field.differentiable_one.comp (differentiable_id.add_const _)

theorem periodic_f {q : ℕ} (hq : 0 < q) {ν : ℝ} (hν : 0 < ν) :
    Function.Periodic (fun s => f p q ν s y) (Poisson.period q ν) := by
  intro s
  have h : (fun z => W0 (rotate p q ν (s + Poisson.period q ν) z)) =
      fun z => W0 (rotate p q ν s z) := by
    funext z
    simp only [W0, rotate_zero, rotate_one]
    exact Poisson.periodic_reciprocal_product p hq hν _ _ _ _ s
  simp only [f, h]

/-- The averaged rotating field is the Hamiltonian field of the negative
scalar mean. This is the average hypothesis of the full-turn estimate. -/
theorem average_f :
    Block.average (f p q ν) (Poisson.period q ν) y = -field (W p q ν) y := by
  have hi : IntervalIntegrable (fun s => fderiv ℝ W0 (rotate p q ν s y))
      volume 0 (Poisson.period q ν) :=
    (contDiff_DW0.continuous.comp (continuous_rotate p q ν y)).intervalIntegrable _ _
  simp only [Block.average, f_eq, ← negHamiltonian_fderiv, fderiv_W, turnMean]
  rw [negHamiltonian.intervalIntegral_comp_comm hi, map_smul]

/-- The same field identity after starting the clock at any time. -/
theorem average_f_shift {q : ℕ} (hq : 0 < q) {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    Block.average (fun s => f p q ν (a + s)) (Poisson.period q ν) y =
      -field (W p q ν) y := by
  have hT := Poisson.period_pos hq hν
  rw [Block.average, Block.integral_shift_eq_smul_average (f := f p q ν) a hT
    (periodic_f p y hq hν), smul_smul, inv_mul_cancel₀ hT.ne', one_smul, average_f]

/-! ### Compactness with lifted angles -/

/-- Only the actions are restricted. Each action may have its own endpoints. -/
def rectangle (lo hi : Fin 2 → ℝ) : Set (PhasePoint 2) :=
  {x | ∀ i, (x i).2 ∈ Icc (lo i) (hi i)}

theorem convex_rectangle (lo hi : Fin 2 → ℝ) : Convex ℝ (rectangle lo hi) := by
  intro x hx z hz a b ha hb hab i
  exact convex_Icc (lo i) (hi i) (hx i) (hz i) ha hb hab

theorem rotate_mem {lo hi : Fin 2 → ℝ} {x : PhasePoint 2} (hx : x ∈ rectangle lo hi) :
    rotate p q ν t x ∈ rectangle lo hi := by
  intro i
  rw [rotate_snd]
  exact hx i

/-- Subtract integral multiples of the period of each doubled angle. -/
def angleShift (k : Fin 2 → ℤ) : PhasePoint 2 := fun i => (-(k i • π), 0)

theorem W0_shift (k : Fin 2 → ℤ) (x : PhasePoint 2) : W0 (x + angleShift k) = W0 x := by
  have hB (u θ : ℝ) (m : ℤ) : Poisson.B u (θ + -(m • π)) = Poisson.B u θ := by
    rw [Poisson.B, Poisson.B, zsmul_eq_mul, show 2 * (θ + -(↑m * π)) =
      2 * θ - ↑m * (2 * π) by ring, Real.sin_sub_int_mul_two_pi, Real.cos_sub_int_mul_two_pi]
  simp only [W0, angleShift, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zero, hB]

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_shift {g : PhasePoint 2 → E} (hg : ∀ k x, g (x + angleShift k) = g x)
    (k : Fin 2 → ℤ) (x : PhasePoint 2) :
    fderiv ℝ g (x + angleShift k) = fderiv ℝ g x := by
  rw [← fderiv_comp_add_right, show (fun z => g (z + angleShift k)) = g from funext (hg k)]

omit [NormedSpace ℝ E] in
/-- Bound a periodic observable on a compact box and reduce both angle
lifts to that box, leaving both action coordinates unchanged. -/
theorem bound_on_rectangle (lo hi : Fin 2 → ℝ) {g : PhasePoint 2 → E}
    (hc : Continuous g) (hg : ∀ k x, g (x + angleShift k) = g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ rectangle lo hi, ‖g x‖ ≤ C := by
  let a : PhasePoint 2 := fun i => (0, lo i)
  let b : PhasePoint 2 := fun i => (π, hi i)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  let k := fun i => toIcoDiv Real.pi_pos 0 (x i).1
  have hk (i : Fin 2) : ((x + angleShift k) i).1 ∈ Icc (0 : ℝ) π := by
    have h := Ico_subset_Icc_self (sub_toIcoDiv_zsmul_mem_Ico Real.pi_pos 0 (x i).1)
    simpa only [k, angleShift, Pi.add_apply, Prod.fst_add, sub_eq_add_neg, zero_add] using h
  have hI (i : Fin 2) : ((x + angleShift k) i).2 ∈ Icc (lo i) (hi i) := by
    simpa only [angleShift, Pi.add_apply, Prod.snd_add, add_zero] using hx i
  rw [← hg k x]
  exact (hC _ ⟨fun i => ⟨(hk i).1, (hI i).1⟩, fun i => ⟨(hk i).2, (hI i).2⟩⟩).trans
    (le_max_left _ _)

/-- Normalization cancels the whole interval length. This bound does
not need positivity or coprimality assumptions on the parameters. -/
theorem norm_turnMean_le {g : PhasePoint 2 → E} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ s, ‖g (rotate p q ν s y)‖ ≤ C) : ‖turnMean p q ν g y‖ ≤ C := by
  by_cases hT : Poisson.period q ν = 0
  · simpa [turnMean, hT] using hC
  rw [turnMean, norm_smul, Real.norm_eq_abs, abs_inv]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s _ => hg s)) (by positivity)).trans_eq ?_
  rw [sub_zero, mul_comm C, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hT), one_mul]

end Uniform

/-- A common bound for the reciprocal, both its state derivatives,
the negative Hamiltonian field and its first derivative before rotation. -/
theorem uniform_W0_bounds (lo hi : Fin 2 → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ rectangle lo hi,
      ‖W0 x‖ ≤ C ∧ ‖fderiv ℝ W0 x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ W0) x‖ ≤ C ∧
      ‖-field W0 x‖ ≤ C ∧ ‖fderiv ℝ (fun z => -field W0 z) x‖ ≤ C := by
  let V := fun z => -field W0 z
  have hV : ∀ k x, V (x + angleShift k) = V x := by
    intro k x
    exact congrArg negHamiltonian (fderiv_shift W0_shift k x)
  let g := fun x => (W0 x, fderiv ℝ W0 x, fderiv ℝ (fderiv ℝ W0) x, V x, fderiv ℝ V x)
  have hc : Continuous g :=
    contDiff_W0.continuous.prodMk (contDiff_DW0.continuous.prodMk
      ((contDiff_DW0.continuous_fderiv one_ne_zero).prodMk
        (contDiff_neg_field.continuous.prodMk
          (contDiff_neg_field.continuous_fderiv one_ne_zero))))
  have hg (k : Fin 2 → ℤ) (x : PhasePoint 2) : g (x + angleShift k) = g x := by
    simp only [g, W0_shift, fderiv_shift W0_shift, fderiv_shift (fderiv_shift W0_shift),
      hV, fderiv_shift hV]
  simpa only [g, V, Prod.norm_def, max_le_iff] using bound_on_rectangle lo hi hc hg

/-- One constant for the state estimates in the freezing and Taylor
arguments. There is no restriction on time or on the rotation rates. -/
structure UniformBounds (S : Set (PhasePoint 2)) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  f_le : ∀ p q ν t, ∀ x ∈ S, ‖f p q ν t x‖ ≤ C
  Df_le : ∀ p q ν t, ∀ x ∈ S, ‖fderiv ℝ (f p q ν t) x‖ ≤ C
  W_le : ∀ p q ν, ∀ x ∈ S, ‖W p q ν x‖ ≤ C
  DW_le : ∀ p q ν, ∀ x ∈ S, ‖fderiv ℝ (W p q ν) x‖ ≤ C
  hessian_le : ∀ p q ν, ∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (W p q ν)) x‖ ≤ C

/-- The constant depends only on the fixed action rectangle. -/
theorem uniform_bounds (lo hi : Fin 2 → ℝ) :
    ∃ C : ℝ, UniformBounds (rectangle lo hi) C := by
  obtain ⟨C, hC, h⟩ := uniform_W0_bounds lo hi
  refine ⟨C, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q ν t x hx
    rw [f_eq]
    exact (h _ (rotate_mem p q ν t hx)).2.2.2.1
  · intro p q ν t x hx
    rw [fderiv_f]
    exact (h _ (rotate_mem p q ν t hx)).2.2.2.2
  · intro p q ν x hx
    rw [W_eq_turnMean]
    exact norm_turnMean_le p q ν x hC (fun s => (h _ (rotate_mem p q ν s hx)).1)
  · intro p q ν x hx
    rw [fderiv_W]
    exact norm_turnMean_le p q ν x hC (fun s => (h _ (rotate_mem p q ν s hx)).2.1)
  · intro p q ν x hx
    rw [hessian_W]
    exact norm_turnMean_le p q ν x hC (fun s => (h _ (rotate_mem p q ν s hx)).2.2.1)

/-- Supply all the field estimates in a block, including a block with
a shifted clock `τ s = a + s`. Use `τ := id` for the original clock. -/
theorem UniformBounds.block {S : Set (PhasePoint 2)} {C h T R : ℝ}
    (U : UniformBounds S C) (hS : Convex ℝ S)
    {p q : ℕ} {ν : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ)
    {x r : ℝ → PhasePoint 2} (hT : 0 ≤ T) (hx : MapsTo x (Icc 0 T) S)
    (hh : h ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    (hode : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt x (h • f p q ν (τ s) (x s) + r s) (Icc 0 T) s)
    (hr : ∀ s ∈ Icc 0 T, ‖r s‖ ≤ R * h ^ 2) :
    Block.Bounds x (fun s => f p q ν (τ s)) r h T C C R :=
  Block.Bounds.of_fderiv hS hT hx hh U.nonneg hR hode hr
    (fun z _ => ((continuous_f p q ν z).comp hτ).continuousOn)
    (fun s _ => U.f_le p q ν (τ s))
    (fun s _ z _ => differentiable_f p q ν (τ s) z)
    (fun s _ => U.Df_le p q ν (τ s))

end Elliptic.MeanField
