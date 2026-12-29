module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Tori
public import Elliptic.OrderTransport
@[expose] public section
noncomputable section
namespace Elliptic

namespace Transport
open KAM MvPolynomial

variable {n : ℕ}

/-- Reindex the actions by the same permutation as the canonical pairs. -/
def permuteActions (σ : Equiv.Perm (Fin n)) : Coordinates n ≃L[ℝ] Coordinates n where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem permute_actions (σ : Equiv.Perm (Fin n)) (x : PhasePoint n) :
    actions (change σ x) = permuteActions σ (actions x) := rfl

theorem permute_single (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permuteActions σ (Pi.single i 1) = Pi.single (σ.symm i) 1 := by
  funext j
  change (Pi.single i 1 : Coordinates n) (σ j) = _
  simp only [Pi.single_apply, ← σ.eq_symm_apply]

theorem smooth_poly (P : ActionPoly n) : ContDiff ℝ 2 (value P) := by
  unfold value
  induction P using MvPolynomial.induction_on with
  | C c => simp; exact contDiff_const
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (by fun_prop)

theorem value_permute (σ : Equiv.Perm (Fin n)) (P : ActionPoly n) :
    value (rename σ P) = value P ∘ permuteActions σ := by
  funext x
  simp only [value,eval_rename,Function.comp_apply]
  rfl

theorem derivative_permute (σ : Equiv.Perm (Fin n)) (P : ActionPoly n)
    (I v : Coordinates n) :
    fderiv ℝ (value (rename σ P)) I v =
    fderiv ℝ (value P) (permuteActions σ I) (permuteActions σ v) := by
  rw [value_permute, fderiv_comp _ ((smooth_poly P).differentiable (by decide) _)
    (permuteActions σ).differentiableAt, (permuteActions σ).hasFDerivAt.fderiv]
  rfl

theorem hessian_permute (σ : Equiv.Perm (Fin n)) (P : ActionPoly n) :
    ThreeNormal.actionHessian (rename σ P) =
      Matrix.reindex σ σ (ThreeNormal.actionHessian P) := by
  ext i j
  let g := fun I => fderiv ℝ (value P) I (Pi.single (σ.symm i) 1)
  have hg : DifferentiableAt ℝ g (permuteActions σ 0) :=
    (((smooth_poly P).contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := Pi.single (σ.symm i) 1))).differentiableAt one_ne_zero
  have h : (fun I => fderiv ℝ (value (rename σ P)) I (Pi.single i 1)) =
      g ∘ permuteActions σ := by
    funext I
    rw [derivative_permute,permute_single]
    rfl
  simp only [ThreeNormal.actionHessian,Matrix.of_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [h, fderiv_comp _ hg (permuteActions σ).differentiableAt,
    (permuteActions σ).hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (permuteActions σ 0) (permuteActions σ (Pi.single j 1)) = _
  rw [map_zero,permute_single]

theorem hessian_signed {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ≠ 0)
    (σ : Equiv.Perm (Fin 3)) :
    (ThreeNormal.actionHessian (rename σ (normalThree a b w))).det ≠ 0 := by
  rw [hessian_permute,Matrix.det_reindex_self,ThreeNormal.det_actionHessian]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb.ne'))
    (pow_ne_zero _ (mul_ne_zero ha.ne' (abs_ne_zero.mpr hw)))

end Transport
end Elliptic
