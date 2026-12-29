module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Scales
public import Elliptic.Block
public import Elliptic.Polar
public import Elliptic.Energy
@[expose] public section
noncomputable section
namespace Elliptic

namespace Averaging

open Set

/-- The action-angle pairs in the rotating frame are ordered (angle,action). -/
def W (p q : ℕ) (ν : ℝ) (y : PhasePoint 2) : ℝ :=
  Poisson.mean p q ν (y 0).2 (y 1).2 (y 0).1 (y 1).1

def amp (p q : ℕ) (y : PhasePoint 2) : ℝ :=
  ‖Poisson.resonant p q (y 0).2 (y 1).2 (y 0).1 (y 1).1‖

def ψ (p q : ℕ) (y : PhasePoint 2) : ℝ :=
  Polar.psi p q (y 0).2 (y 1).2 (y 0).1 (y 1).1

theorem phase_continuous (p q : ℕ) : Continuous (ψ p q) := by
  unfold ψ Polar.psi Polar.diskAngle
  fun_prop

variable {p q : ℕ} {ν : ℝ}

theorem W_eq (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) {y : PhasePoint 2} (hy : ∀ j, 0 ≤ (y j).2) :
    W p q ν y = average (amp p q y) (Real.cos (ψ p q y)) :=
  Poisson.mean_eq_polar hp hq hcop hν _ _ _ _ _ _
    (Polar.resonant_polar p q (hy 0) (hy 1) _ _)

theorem first_velocity (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) {y : PhasePoint 2} (hy : ∀ j, 0 ≤ (y j).2)
    (hw : DifferentiableAt ℝ (W p q ν) y) :
    ((-field (W p q ν) y) 0).2 =
      q * slope (amp p q y) (Real.cos (ψ p q y)) (Real.sin (ψ p q y)) := by
  let e : PhasePoint 2 := Pi.single 0 (1,0)
  have hd := hw.hasFDerivAt.hasLineDerivAt e
  have hr := Polar.hasDerivAt_mean_theta hp hq hcop hν
    (Polar.resonant_polar p q (hy 0) (hy 1) (y 0).1 (y 1).1)
  have he := hr.comp_of_eq 0
    (show HasDerivAt (fun t : ℝ => (y 0).1 + t) 1 0 from (hasDerivAt_id' (0:ℝ)).const_add _)
    (add_zero _).symm
  unfold HasLineDerivAt at hd
  simp only [W, e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne
    (show (1:Fin 2) ≠ 0 by decide), smul_zero, add_zero, Prod.snd_add, Prod.fst_add,
    Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero] at hd
  have h := hd.unique he
  simp only [Pi.neg_apply,field,Prod.snd_neg,neg_neg]
  unfold amp ψ slope
  rw [h]
  ring

theorem coord_bound (v : PhasePoint 2) : |(v 0).2| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_snd_le (v 0)).trans (norm_le_pi_norm v 0)

/-- Estimates at the endpoints of a single period. The average identity is
assumed at the initial state. The first component and cancellation are derived. -/
theorem full_turn {y : ℝ → PhasePoint 2} {f : ℝ → PhasePoint 2 → PhasePoint 2} {r : ℝ → PhasePoint 2}
    {h T M L R G K : ℝ} {S : Set (PhasePoint 2)}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hν : 0 < ν)
    (B : Block.Bounds y f r h T M L R) (hT : 1 ≤ T)
    (havg : Block.average f T (y 0) = -field (W p q ν) (y 0))
    (hS : Convex ℝ S) (h0 : y 0 ∈ S) (ht : y T ∈ S)
    (hact : ∀ j, 0 ≤ (y 0 j).2)
    (hW : ∀ z ∈ S, DifferentiableAt ℝ (W p q ν) z)
    (hD : ∀ z ∈ S, DifferentiableAt ℝ (fderiv ℝ (W p q ν)) z)
    (hG : ‖fderiv ℝ (W p q ν) (y 0)‖ ≤ G) (hK : 0 ≤ K)
    (hess : ∀ z ∈ S, ‖fderiv ℝ (fderiv ℝ (W p q ν)) z‖ ≤ K) :
    |W p q ν (y T) - W p q ν (y 0)| ≤
      (K/2*(M+R)^2 + G*(L*(M+R)/2+R))*h^2*T^2 ∧
    |(y T 0).2 - (y 0 0).2 - (h*T)*q*slope (amp p q (y 0))
      (Real.cos (ψ p q (y 0))) (Real.sin (ψ p q (y 0)))| ≤ (L*(M+R)/2+R)*h^2*T^2 := by
  constructor
  · apply B.drift_of_hessian hT hS h0 ht hW hD hG hK hess
    rw [havg,map_neg,Continuation.fderiv_field_eq_zero,neg_zero]
  · have he := (coord_bound _).trans (B.oneTurn_average hT)
    rw [havg] at he
    simp only [Pi.sub_apply,Pi.smul_apply,Prod.snd_sub,Prod.smul_snd,smul_eq_mul] at he
    rw [first_velocity hp hq hcop hν hact (hW _ h0),← mul_assoc] at he
    exact he

end Averaging
end Elliptic
