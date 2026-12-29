module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Basic
public import Elliptic.Continuation

/-!
# Conservation of energy and actions along Hamiltonian arcs

A zero derivative along the field suffices on the part of the arc traversed.
This covers the branch where the linear combination of the actions vanishes,
even when that branch is only part of the zero level.
-/

@[expose] public section
noncomputable section
namespace Elliptic

open Set

/-- Integrate a first integral on a closed subinterval, using only derivatives
within the original time interval at its endpoints. -/
theorem arc_firstIntegral {n : ℕ} {H J : PhasePoint n → ℝ} (hJ : Differentiable ℝ J)
    {T : ℝ} {x : ℝ → PhasePoint n} (arc : Arc H x T) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hzero : ∀ r ∈ Icc 0 t, fderiv ℝ J (x r) (field H (x r)) = 0) :
    J (x t) = J (x 0) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hd (r : ℝ) (hr : r ∈ Icc 0 t) : HasDerivWithinAt (J ∘ x) 0 (Icc 0 t) r := by
    simpa only [hzero r hr] using
      (hJ (x r)).hasFDerivAt.comp_hasDerivWithinAt r ((arc r (hsub hr)).mono hsub)
  have bound := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simpa [sub_eq_zero] using bound

/-- The energy of a differentiable Hamiltonian is constant along each arc. -/
theorem arc_energy {n : ℕ} {H : PhasePoint n → ℝ} (hh : Differentiable ℝ H)
    {T : ℝ} {x : ℝ → PhasePoint n} (arc : Arc H x T) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    H (x t) = H (x 0) :=
  arc_firstIntegral hh arc t ht (fun r _ => Continuation.fderiv_field_eq_zero H (x r))

variable {n : ℕ}

theorem differentiable_action (i : Fin n) :
    Differentiable ℝ (fun y : PhasePoint n => act (y i)) := by
  unfold act
  fun_prop

theorem action_fderiv (x v : PhasePoint n) (i : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => act (y i)) x v =
      (x i).1 * (v i).1 + (x i).2 * (v i).2 := by
  have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i x
  unfold act
  simp only [div_eq_mul_inv]
  rw [(((hp.fst.pow 2).fun_add (hp.snd.pow 2)).mul_const (2 : ℝ)⁻¹).fderiv]
  simp
  ring

/-- The infinitesimal rotation in the plane of the specified action. -/
def rotation (x : PhasePoint n) (i : Fin n) : PhasePoint n :=
  (x i).1 • (Pi.single i (0, 1) : PhasePoint n) - (x i).2 • (Pi.single i (1, 0) : PhasePoint n)

/-- The rate of change of an action along the Hamiltonian field is the
directional derivative of the Hamiltonian along the corresponding rotation. -/
theorem action_field (H : PhasePoint n → ℝ) (x : PhasePoint n) (i : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => act (y i)) x (field H x) =
      fderiv ℝ H x (rotation x i) := by
  rw [action_fderiv]
  simp [rotation, field, sub_eq_add_neg]

/-- Each coordinate rotation is tangent to every action level. -/
theorem action_rotation (x : PhasePoint n) (i j : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => act (y j)) x (rotation x i) = 0 := by
  rw [action_fderiv]
  by_cases h : j = i
  · subst j
    simp [rotation]
    ring
  · simp [rotation, Pi.single_eq_of_ne h]

private theorem two_action_deriv {a : ℝ} {c : Bool} (x : PhasePoint 2)
    (hl : a * act (x 0) = act (x 1)) (i : Fin 2) :
    fderiv ℝ (fun y : PhasePoint 2 => act (y i)) x (field (two a c) x) = 0 := by
  have hL := (((differentiable_action 0 x).hasFDerivAt).const_mul a).fun_sub
    (differentiable_action 1 x).hasFDerivAt
  have hB : DifferentiableAt ℝ (fun y : PhasePoint 2 => factor (y 0) * factor (y 1)) x := by
    unfold factor act
    fun_prop
  have hC : DifferentiableAt ℝ (fun y : PhasePoint 2 => weight c (a * act (y 0)) (act (y 1))) x := by
    cases c <;> simp [weight]
    unfold act
    fun_prop
  rw [action_field]
  unfold two
  rw [((hL.fun_mul hB.hasFDerivAt).fun_add (hC.hasFDerivAt.fun_mul (hL.pow 2))).fderiv]
  simp [action_rotation, hl]

/-- Both versions preserve the actions along the branch where the linear
combination of the actions vanishes. -/
theorem linear_actions {a : ℝ} {c : Bool} {T : ℝ} {x : ℝ → PhasePoint 2}
    (arc : Arc (two a c) x T) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hl : ∀ r ∈ Set.Icc 0 t, a * act (x r 0) = act (x r 1)) (i : Fin 2) :
    act (x t i) = act (x 0 i) :=
  arc_firstIntegral (differentiable_action i) arc t ht
    (fun r hr => two_action_deriv (x r) (hl r hr) i)

/-- For the original polynomial every zero-energy arc lies on the linear branch. -/
theorem two_zero_actions {a : ℝ} {T : ℝ} {x : ℝ → PhasePoint 2}
    (arc : Arc (two a false) x T) (h0 : two a false (x 0) = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 2) :
    act (x t i) = act (x 0 i) := by
  refine linear_actions arc t ht ?_ i
  intro r hr
  apply (two_zero_iff a (x r)).mp
  have hd : Differentiable ℝ (two a false) :=
    fun y => (two_analytic a false y (mem_univ y)).differentiableAt
  exact (arc_energy hd arc r ⟨hr.1, hr.2.trans ht.2⟩).trans h0

/-- In the third coordinate the Hamiltonian depends only on the action.
The rotation therefore annihilates it, including on the coordinate axes. -/
theorem third_action_deriv (a b w : ℝ) (c : Bool) (x : PhasePoint 3) :
    fderiv ℝ (fun y : PhasePoint 3 => act (y 2)) x (field (three a b w c) x) = 0 := by
  rw [action_field]
  have hH := (three_analytic a b w c x (mem_univ x)).differentiableAt
  apply (hH.hasFDerivAt.hasLineDerivAt (rotation x 2)).unique
  have hI := (differentiable_action 2 x).hasFDerivAt.hasLineDerivAt (rotation x 2)
  rw [action_rotation] at hI
  have hfix (i : Fin 3) (hi : i ≠ 2) (r : ℝ) : (x + r • rotation x 2) i = x i := by
    simp [rotation, Pi.single_eq_of_ne hi]
  unfold HasLineDerivAt at hI ⊢
  simp only [three, hfix 0 (by decide), hfix 1 (by decide)]
  let u := a * act (x 0)
  let v := b * act (x 1)
  let B := factor (x 0) * factor (x 1)
  let C := if c then weight true u v else 1
  have hL := (((hI.const_mul |w|).const_add 1).mul_const u).sub_const v
  simpa only [mul_zero, zero_mul, add_zero] using
    ((hI.const_mul w).fun_add (hL.mul_const B)).fun_add ((hL.fun_pow 2).const_mul C)

/-- The third action is conserved along every arc of either version. -/
theorem third_action {a b w : ℝ} {c : Bool} {T : ℝ} {x : ℝ → PhasePoint 3}
    (arc : Arc (three a b w c) x T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    act (x t 2) = act (x 0 2) :=
  arc_firstIntegral (differentiable_action 2) arc t ht
    (fun r _ => third_action_deriv a b w c (x r))

end Elliptic
