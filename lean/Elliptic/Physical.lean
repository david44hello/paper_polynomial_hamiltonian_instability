module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Transfer
public import Elliptic.Branch

/-!
# Physical trajectories on the small energy branch (§2)

The active actions are the second components of angle-action pairs. After
changing time and passing to Cartesian coordinates, the three-degree system
also requires a rotation at fixed third action.
-/

@[expose] public section
noncomputable section
namespace Elliptic

open Branch Set Filter
open scoped ContDiff Topology

/-- Coefficient of the quadratic energy term for the two-degree system. -/
def c2 (a : ℝ) (c : Bool) : ℝ × ℝ → ℝ :=
  fun x => weight c (a * x.1) x.2

/-- The third action tunes the linear term but leaves this coefficient fixed. -/
def c3 (a b : ℝ) (c : Bool) : ℝ × ℝ → ℝ :=
  fun x => if c then weight true (a * x.1) (b * x.2) else 1

theorem contDiff_c2 (a : ℝ) (c : Bool) : ContDiff ℝ ∞ (c2 a c) := by
  unfold c2 weight
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem contDiff_c3 (a b : ℝ) (c : Bool) : ContDiff ℝ ∞ (c3 a b c) := by
  unfold c3 weight
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem c2_nonneg {a : ℝ} (ha : 0 ≤ a) (c : Bool) {x : ℝ × ℝ}
    (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) : 0 ≤ c2 a c x := by
  cases c <;> simp only [c2, weight, Bool.false_eq_true, ite_false, ite_true] <;> positivity

theorem c3_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : Bool) {x : ℝ × ℝ}
    (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) : 0 ≤ c3 a b c x := by
  cases c <;> simp only [c3, weight, Bool.false_eq_true, ite_false, ite_true] <;> positivity

variable {t u h a b w s : ℝ} {c : Bool} {y : ℝ → PhasePoint 2}

/-- The common active part of both transfers. The comparison of actions is
valid at every reduced time, including the endpoints. -/
private theorem active_transfer {ν α : ℝ} {C : ℝ × ℝ → ℝ} {H : PhasePoint 2 → ℝ}
    (arc : Arc (fun z => angleL ν α z - angleRoot C h z) y t)
    (ht : 0 < t) (hy : ∀ r ∈ Icc 0 t, ∀ i, 0 < (y r i).2) (hh : 0 < h)
    (h0 : angleL ν α (y 0) - angleRoot C h (y 0) = 0)
    (hc : ContDiff ℝ ∞ C) (hn : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ C x)
    (he : ∀ z : PhasePoint 2, (∀ i, 0 ≤ (z i).2) →
      H (polar z) = angleL ν α z * angleB z + C (actions z) * angleL ν α z ^ 2) :
    ∃ (x : ℝ → PhasePoint 2) (τ : ℝ → ℝ), τ 0 = 0 ∧ 0 < τ t ∧ Arc H x (τ t) ∧
      radiusSq (x 0) = 2 * (y 0 0).2 + 2 * (y 0 1).2 ∧
      act (x 0 0) = (y 0 0).2 ∧ ∀ r ∈ Icc 0 t, act (x (τ r) 0) = (y r 0).2 := by
  let G := fun z => angleB z + C (actions z) * (angleL ν α z + angleRoot C h z)
  have dB := contDiff_angleB.differentiable (by simp)
  have dC := (hc.comp contDiff_actions).differentiable (by simp)
  have dL := differentiable_angleL ν α
  have disc (z : PhasePoint 2) (hz : ∀ i, 0 < (z i).2) :
      0 < angleB z ^ 2 + 4 * C (actions z) * h := by
    have hb := angleB_pos z
    have hC := hn (actions z) (hz 0).le (hz 1).le
    positivity
  have droot (r : ℝ) (hr : r ∈ Icc 0 t) : DifferentiableAt ℝ (angleRoot C h) (y r) :=
    differentiableAt_smallRoot (dB _) (dC _) (angleB_pos _) (disc _ (hy r hr))
  have dk (r : ℝ) (hr : r ∈ Icc 0 t) :
      DifferentiableAt ℝ (fun z => angleL ν α z - angleRoot C h z) (y r) :=
    (dL _).sub (droot r hr)
  have dg (r : ℝ) (hr : r ∈ Icc 0 t) : DifferentiableAt ℝ G (y r) :=
    (dB _).add ((dC _).mul ((dL _).add (droot r hr)))
  have hp (r : ℝ) (hr : r ∈ Icc 0 t) : 0 < G (y r) := by
    have hl : angleL ν α (y r) = angleRoot C h (y r) :=
      sub_eq_zero.mp ((arc.energy_local dk r hr).trans h0)
    have hroot : 0 < angleRoot C h (y r) := smallRoot_pos (angleB_pos _) _ hh
    have hC := hn (actions (y r)) (hy r hr 0).le (hy r hr 1).le
    unfold G
    rw [hl]
    exact add_pos_of_pos_of_nonneg (angleB_pos _) (mul_nonneg hC (add_pos hroot hroot).le)
  have hf (r : ℝ) (hr : r ∈ Icc 0 t) : ∀ᶠ z in 𝓝 (y r),
      H (polar z) - h = (angleL ν α z - angleRoot C h z) * G z := by
    filter_upwards [eventually_actions_pos (hy r hr)] with z hz
    rw [he z (fun i => (hz i).le)]
    exact energy_factorization (angleB_pos z) (disc z hz).le _
  obtain ⟨T, x, τ, hT, hx, hτ, hmatch⟩ := arc.polar_of_factor ht hy h0 dk dg hp hf
  have hi := hmatch 0 (left_mem_Icc.mpr ht.le)
  rw [hτ.zero, Fin.sum_univ_two] at hi
  rw [← hτ.last] at hT hx
  exact ⟨x, τ, hτ.zero, hT, hx, hi.2.2.2, hi.2.2.1 0, fun r hr => (hmatch r hr).2.2.1 0⟩

/-- In two degrees of freedom the small-root trajectory gives a Cartesian
trajectory for either choice of the completion flag. -/
theorem Arc.physical_two
    (arc : Arc (fun z => angleL 1 a z - angleRoot (c2 a c) h z) y t)
    (ht : 0 < t) (hy : ∀ r ∈ Icc 0 t, ∀ i, 0 < (y r i).2) (hh : 0 < h)
    (hu : 0 < u) (hu0 : (y 0 0).2 = u) (hv : (y 0 1).2 ≤ a * u)
    (h0 : angleL 1 a (y 0) - angleRoot (c2 a c) h (y 0) = 0) :
    ∃ (x : ℝ → PhasePoint 2) (τ : ℝ → ℝ), τ 0 = 0 ∧ 0 < τ t ∧ Arc (two a c) x (τ t) ∧
      radiusSq (x 0) ≤ (4 + 2 * a) * u ∧ act (x 0 0) = u ∧
      ∀ r ∈ Icc 0 t, act (x (τ r) 0) = (y r 0).2 := by
  have ha : 0 < a := pos_of_mul_pos_left ((hy 0 (left_mem_Icc.mpr ht.le) 1).trans_le hv) hu.le
  have he (z : PhasePoint 2) (hz : ∀ i, 0 ≤ (z i).2) :
      two a c (Elliptic.polar z) =
        angleL 1 a z * angleB z + c2 a c (actions z) * angleL 1 a z ^ 2 := by
    rw [two_polar a c hz]
    simp only [angleL, one_mul, angleB, c2, actions]
  obtain ⟨x, τ, hτ, hT, hx, hr, hi, hm⟩ :=
    active_transfer arc ht hy hh h0 (contDiff_c2 a c) (fun _ => c2_nonneg ha.le c) he
  refine ⟨x, τ, hτ, hT, hx, ?_, hi.trans hu0, hm⟩
  rw [hr, hu0]
  linarith only [hu, hv]

/-- In three degrees of freedom set the third action to `s / |w|` and
integrate the third angle in physical time, starting at angle zero. -/
theorem Arc.physical_three
    (arc : Arc (fun z => angleL b ((1 + s) * (a / b)) z - angleRoot (c3 a b c) h z) y t)
    (ht : 0 < t) (hy : ∀ r ∈ Icc 0 t, ∀ i, 0 < (y r i).2) (hh : 0 < h)
    (hu : 0 < u) (hu0 : (y 0 0).2 = u) (hv : (y 0 1).2 ≤ (1 + s) * (a / b) * u)
    (h0 : angleL b ((1 + s) * (a / b)) (y 0) - angleRoot (c3 a b c) h (y 0) = 0)
    (hs : 0 < s) (hs' : s < min 1 (|w| * u)) (hw : w ≠ 0) :
    ∃ (x : ℝ → PhasePoint 3) (τ : ℝ → ℝ), τ 0 = 0 ∧ 0 < τ t ∧ Arc (three a b w c) x (τ t) ∧
      radiusSq (x 0) ≤ (6 + 4 * (a / b)) * u ∧ act (x 0 0) = u ∧
      (∀ r ∈ Icc 0 t, act (x (τ r) 0) = (y r 0).2) ∧ |w| * act (x 0 2) = s := by
  -- The initial branch identity and the action bound force a and b to be positive.
  have hl : 0 < angleL b ((1 + s) * (a / b)) (y 0) := by
    rw [sub_eq_zero.mp h0]
    exact smallRoot_pos (angleB_pos _) _ hh
  rw [angleL, hu0] at hl
  have hb : 0 < b := pos_of_mul_pos_left hl (sub_nonneg.mpr hv)
  have hα : 0 < (1 + s) * (a / b) :=
    pos_of_mul_pos_left ((hy 0 (left_mem_Icc.mpr ht.le) 1).trans_le hv) hu.le
  have hab : 0 < a / b := pos_of_mul_pos_right hα (by positivity)
  have ha : 0 < a := (div_pos_iff_of_pos_right hb).mp hab
  let J := s / |w|
  have hw' := abs_pos.mpr hw
  have hJ : 0 ≤ J := (div_pos hs hw').le
  have hwJ : |w| * J = s := by
    unfold J
    field_simp
  have hJu : J < u := (div_lt_iff₀ hw').mpr (by rw [mul_comm]; exact (lt_min_iff.mp hs').2)
  have he (z : PhasePoint 2) (hz : ∀ i, 0 ≤ (z i).2) :
      threeReduced a b w c J (Elliptic.polar z) =
        angleL b ((1 + s) * (a / b)) z * angleB z +
          c3 a b c (actions z) * angleL b ((1 + s) * (a / b)) z ^ 2 := by
    have hL : angleL b ((1 + s) * (a / b)) z =
        (1 + |w| * J) * (a * (z 0).2) - b * (z 1).2 := by
      rw [angleL, hwJ]
      field_simp
    rw [threeReduced_polar a b w c hz, hL]
    rfl
  obtain ⟨x, τ, hτ, hT, hx, hr, hi, hm⟩ := active_transfer arc ht hy hh h0
    (contDiff_c3 a b c) (fun _ => c3_nonneg ha.le hb.le c) he
  refine ⟨Elliptic.liftThird a b w c J 0 x, τ, hτ, hT, hx.liftThird hJ 0, ?_,
    hi.trans hu0, hm, ?_⟩
  · rw [liftThird_radiusSq a b w c 0 x hJ, hr, hu0]
    have hs1 := (lt_min_iff.mp hs').1
    have hv' : (y 0 1).2 ≤ 2 * (a / b) * u :=
      hv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hs1]) hab.le) hu.le)
    linarith only [hu, hJu, hv']
  · rw [liftThird_action a b w c 0 x hJ, hwJ]

end Elliptic
