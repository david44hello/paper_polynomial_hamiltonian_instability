module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Energy
public import Elliptic.Growth
@[expose] public section
noncomputable section
namespace Elliptic

namespace Growth
variable {n : ℕ}

/-- Rotate all the planes simultaneously. -/
def spin (x : PhasePoint n) : PhasePoint n := ∑ i, rotation x i

@[simp] theorem spin_apply (x : PhasePoint n) (j : Fin n) :
    spin x j = (-(x j).2, (x j).1) := by
  rw [spin, Finset.sum_apply, Finset.sum_eq_single j]
  · ext <;> simp [rotation]
  · intro i _ hij
    simp [rotation,Pi.single_eq_of_ne hij.symm]
  · simp

@[simp] theorem spin_action (x : PhasePoint n) (j : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => act (y j)) x (spin x) = 0 := by
  rw [action_fderiv,spin_apply]
  dsimp
  ring

theorem rad_spin (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    fderiv ℝ radiusSq x (field H x) = 2 * fderiv ℝ H x (spin x) := by
  unfold radiusSq spin
  rw [fderiv_fun_sum (fun i _ => (differentiable_action i x).const_mul (2:ℝ)),
    map_sum, Finset.mul_sum]
  change (ContinuousLinearMap.apply ℝ ℝ (field H x))
    (∑ i, fderiv ℝ (fun y : PhasePoint n => 2 * act (y i)) x) = _
  rw [map_sum]
  simp only [ContinuousLinearMap.apply_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [((differentiable_action i x).hasFDerivAt.const_mul 2).fderiv]
  simp [action_field]

theorem spin_factor (x : PhasePoint n) (i : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => factor (y i)) x (spin x) = turn (x i) := by
  have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i x
  have hi := (differentiable_action i x).hasFDerivAt
  have h₁ := ((hi.pow 2).const_mul 2).const_add 1
  have h₂ := (hp.fst.const_mul 2).fun_mul hp.snd
  have h₃ := hi.fun_mul ((hp.fst.pow 2).fun_sub (hp.snd.pow 2))
  unfold factor
  rw [((h₁.fun_sub h₂).fun_add h₃).fderiv]
  simp [turn]
  ring

theorem spin_product (x : PhasePoint n) (i j : Fin n) :
    2 * fderiv ℝ (fun y : PhasePoint n => factor (y i) * factor (y j)) x (spin x) =
      angular (x i) (x j) := by
  have diff (k : Fin n) : DifferentiableAt ℝ (fun y : PhasePoint n => factor (y k)) x := by
    unfold factor act; fun_prop
  rw [((diff i).hasFDerivAt.fun_mul (diff j).hasFDerivAt).fderiv]
  simp [angular,spin_factor]
  ring

theorem two_rate (a : ℝ) (x : PhasePoint 2) :
    fderiv ℝ radiusSq x (field (two a true) x) =
      (a * act (x 0) - act (x 1)) * angular (x 0) (x 1) := by
  have hu := (differentiable_action 0 x).hasFDerivAt.const_mul a
  have hv := (differentiable_action 1 x).hasFDerivAt
  have hL := hu.fun_sub hv
  have hC := ((hu.const_add 1).fun_add hv).pow 7
  have hB : DifferentiableAt ℝ (fun y : PhasePoint 2 => factor (y 0) * factor (y 1)) x := by
    unfold factor act; fun_prop
  rw [rad_spin, ← spin_product]
  unfold two weight
  simp only [ite_true]
  rw [((hL.fun_mul hB.hasFDerivAt).fun_add (hC.fun_mul (hL.pow 2))).fderiv]
  simp
  ring

theorem three_rate (a b w : ℝ) (x : PhasePoint 3) :
    fderiv ℝ radiusSq x (field (three a b w true) x) =
      ((1 + |w| * act (x 2)) * (a * act (x 0)) - b * act (x 1)) *
        angular (x 0) (x 1) := by
  have hu := (differentiable_action 0 x).hasFDerivAt.const_mul a
  have hv := (differentiable_action 1 x).hasFDerivAt.const_mul b
  have hw := (differentiable_action 2 x).hasFDerivAt
  have hL := ((((hw.const_mul |w|).const_add 1).fun_mul hu).fun_sub hv)
  have hC := ((hu.const_add 1).fun_add hv).pow 7
  have hB : DifferentiableAt ℝ (fun y : PhasePoint 3 => factor (y 0) * factor (y 1)) x := by
    unfold factor act; fun_prop
  rw [rad_spin, ← spin_product]
  unfold three weight
  simp only [ite_true]
  rw [(((hw.const_mul w).fun_add (hL.fun_mul hB.hasFDerivAt)).fun_add (hC.fun_mul (hL.pow 2))).fderiv]
  simp
  ring

end Growth

theorem two_complete {a : ℝ} (ha : 0 < a) : CompleteFlow (two a true) := by
  apply completeFlow_of_radiusSq_bound (two_analytic a true)
  intro h
  obtain ⟨K,hK,hb⟩ := Growth.uniform ha one_pos h
  refine ⟨K,hK,fun x hx => ?_⟩
  rw [Growth.two_rate]
  simpa only [radiusSq,Fin.sum_univ_two,add_assoc] using
    hb (x 0) (x 1) (a * act (x 0) - act (x 1)) (by simpa [two,weight] using hx)

theorem three_complete {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    CompleteFlow (three a b w true) := by
  let H := three a b w true
  let J := fun x : PhasePoint 3 => H x - w * act (x 2)
  have hH : Differentiable ℝ H :=
    fun x => (three_analytic a b w true x (Set.mem_univ _)).differentiableAt
  have hJ : Differentiable ℝ J := hH.sub ((differentiable_action 2).const_mul w)
  apply completeFlow_of_firstIntegral_radiusSq_bound (three_analytic a b w true) hJ
  · intro x
    unfold J
    rw [((hH x).hasFDerivAt.fun_sub ((differentiable_action 2 x).hasFDerivAt.const_mul w)).fderiv]
    simp [H, Continuation.fderiv_field_eq_zero, third_action_deriv]
  intro h
  obtain ⟨K,hK,hub⟩ := Growth.uniform ha hb h
  refine ⟨K,hK,fun x hx => ?_⟩
  rw [Growth.three_rate]
  refine (hub (x 0) (x 1) _ ?_).trans (mul_le_mul_of_nonneg_left ?_ hK)
  · simp only [J,H,three,weight,ite_true] at hx
    linarith only [hx]
  · simp only [radiusSq,Fin.sum_univ_three]
    linarith [act_nonneg (x 2)]

end Elliptic
