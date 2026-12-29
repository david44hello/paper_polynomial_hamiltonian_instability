module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Definitions
@[expose] public section
noncomputable section
namespace Elliptic

open MvPolynomial

variable {n : ℕ}

/-- Equality at every phase point determines a real Cartesian polynomial. -/
theorem phasePoly_ext {p q : PhasePoly n}
    (h : ∀ x : PhasePoint n, eval (phaseCoords x) p = eval (phaseCoords x) q) : p = q := by
  apply MvPolynomial.funext
  intro y
  let x : PhasePoint n := fun i => (y (i, false), y (i, true))
  have hy : phaseCoords x = y := by
    funext ⟨i, b⟩
    cases b <;> rfl
  rw [← hy]
  exact h x

def actPoly (i : Fin n) : PhasePoly n :=
  C (1 / 2 : ℝ) * (X (i, false) ^ 2 + X (i, true) ^ 2)

/-- Group the quartic terms of the factor as q²(q² + p²). -/
def factorPoly (i : Fin n) : PhasePoly n :=
  1 - C (2 : ℝ) * X (i, false) * X (i, true) +
    X (i, false) ^ 2 * (X (i, false) ^ 2 + X (i, true) ^ 2)

def weightPoly (u v : PhasePoly n) : PhasePoly n := (1 + u + v) ^ 7

def twoPoly (a : ℝ) (complete : Bool) : PhasePoly 2 :=
  let u : PhasePoly 2 := C a * actPoly 0
  let v : PhasePoly 2 := actPoly 1
  (u - v) * (factorPoly 0 * factorPoly 1) +
    (if complete then weightPoly u v else 0) * (u - v) ^ 2

def threePoly (a b w : ℝ) (complete : Bool) : PhasePoly 3 :=
  let u : PhasePoly 3 := C a * actPoly 0
  let v : PhasePoly 3 := C b * actPoly 1
  let L := (1 + C |w| * actPoly 2) * u - v
  C w * actPoly 2 + L * (factorPoly 0 * factorPoly 1) +
    (if complete then weightPoly u v else 1) * L ^ 2

@[simp] theorem eval_actPoly (x : PhasePoint n) (i : Fin n) :
    eval (phaseCoords x) (actPoly i) = act (x i) := by
  simp [actPoly, phaseCoords, act]
  ring

@[simp] theorem eval_factorPoly (x : PhasePoint n) (i : Fin n) :
    eval (phaseCoords x) (factorPoly i) = factor (x i) := by
  simp [factorPoly, phaseCoords, factor, act]
  ring

@[simp] theorem eval_twoPoly (a : ℝ) (complete : Bool) (x : PhasePoint 2) :
    eval (phaseCoords x) (twoPoly a complete) = two a complete x := by
  cases complete <;> simp [twoPoly, weightPoly, two, weight]

@[simp] theorem eval_threePoly (a b w : ℝ) (complete : Bool) (x : PhasePoint 3) :
    eval (phaseCoords x) (threePoly a b w complete) = three a b w complete x := by
  cases complete <;> simp [threePoly, weightPoly, three, weight]

theorem actPoly_homogeneous (i : Fin n) : (actPoly i).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (i, false) 2).add (isHomogeneous_X_pow (i, true) 2)).C_mul _

theorem totalDegree_actPoly (i : Fin n) : (actPoly i).totalDegree = 2 := by
  apply (actPoly_homogeneous i).totalDegree
  intro h
  have e := congrArg (eval (phaseCoords (fun _ : Fin n => (1, 0)))) h
  norm_num [act] at e

theorem totalDegree_factorPoly (i : Fin n) : (factorPoly i).totalDegree = 4 := by
  have top : (X (i, false) ^ 2 * (X (i, false) ^ 2 + X (i, true) ^ 2) :
      PhasePoly n).totalDegree = 4 := by
    apply IsHomogeneous.totalDegree
    · exact (isHomogeneous_X_pow (i, false) 2).mul
        ((isHomogeneous_X_pow (i, false) 2).add (isHomogeneous_X_pow (i, true) 2))
    · intro h
      have e := congrArg (eval (fun _ : Fin n × Bool => (1 : ℝ))) h
      norm_num at e
  unfold factorPoly
  rw [totalDegree_add_eq_right_of_totalDegree_lt, top]
  rw [top]
  refine lt_of_le_of_lt (totalDegree_sub _ _) (max_lt ?_ ?_)
  · simp
  · exact lt_of_le_of_lt (((isHomogeneous_C_mul_X (2 : ℝ) (i, false)).mul
      (isHomogeneous_X ℝ (i, true))).totalDegree_le) (by decide)

/-! Positive total degrees certify nonvanishing, so degrees add in products.
A lower-degree summand cannot cancel the leading terms. -/

private theorem ne_zero_of_degree {p : PhasePoly n} {d : ℕ}
    (hp : p.totalDegree = d) (hd : 0 < d) : p ≠ 0 := by
  intro h
  rw [h, totalDegree_zero] at hp
  exact hd.ne hp

private theorem degree_mul {p q : PhasePoly n} {d e : ℕ}
    (hp : p.totalDegree = d) (hq : q.totalDegree = e)
    (hd : 0 < d := by decide) (he : 0 < e := by decide) :
    (p * q).totalDegree = d + e := by
  rw [totalDegree_mul_of_isDomain (ne_zero_of_degree hp hd) (ne_zero_of_degree hq he), hp, hq]

private theorem degree_pow {p : PhasePoly n} {d : ℕ} (k : ℕ)
    (hp : p.totalDegree = d) (hd : 0 < d := by decide) :
    (p ^ k).totalDegree = k * d := by
  have h := ne_zero_of_degree hp hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ h) h, ih, hp, Nat.succ_mul]

private theorem degree_add_right {p q : PhasePoly n} {d e : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree = e) (hlt : d < e := by decide) :
    (p + q).totalDegree = e := by
  rw [totalDegree_add_eq_right_of_totalDegree_lt (hp.trans_lt (hlt.trans_eq hq.symm)), hq]

theorem totalDegree_weightPoly {u v : PhasePoly n} (hs : (u + v).totalDegree = 2) :
    (weightPoly u v).totalDegree = 14 := by
  unfold weightPoly
  rw [add_assoc]
  exact degree_pow 7 (degree_add_right totalDegree_one.le hs)

theorem totalDegree_weightPoly_le {u v : PhasePoly n}
    (hu : u.totalDegree ≤ 2) (hv : v.totalDegree ≤ 2) : (weightPoly u v).totalDegree ≤ 14 := by
  unfold weightPoly
  grw [totalDegree_pow, totalDegree_add, totalDegree_add, totalDegree_one, hu, hv]
  decide

/-- The second oscillator alone witnesses that both u − v and u + v are nonzero,
even when a vanishes. -/
theorem totalDegree_twoPoly (a : ℝ) (complete : Bool) :
    (twoPoly a complete).totalDegree = if complete then 18 else 10 := by
  let u : PhasePoly 2 := C a * actPoly 0
  let v : PhasePoly 2 := actPoly 1
  have hu : u.IsHomogeneous 2 := (actPoly_homogeneous 0).C_mul a
  have hv : v.IsHomogeneous 2 := actPoly_homogeneous 1
  have hL : (u - v).totalDegree = 2 := by
    apply (hu.sub hv).totalDegree
    intro h
    have e := congrArg (eval (phaseCoords ![(0, 0), (1, 0)])) h
    norm_num [u, v, act] at e
  have hmain := degree_mul hL (degree_mul (totalDegree_factorPoly (0 : Fin 2))
    (totalDegree_factorPoly 1))
  cases complete
  · simp only [twoPoly, Bool.false_eq_true, ite_false, zero_mul, add_zero]
    exact hmain
  · have hs : (u + v).totalDegree = 2 := by
      apply (hu.add hv).totalDegree
      intro h
      have e := congrArg (eval (phaseCoords ![(0, 0), (1, 0)])) h
      norm_num [u, v, act] at e
    exact degree_add_right hmain.le (degree_mul (totalDegree_weightPoly hs) (degree_pow 2 hL))

theorem totalDegree_twoPoly_le (a : ℝ) (complete : Bool) :
    (twoPoly a complete).totalDegree ≤ if complete then 18 else 10 :=
  (totalDegree_twoPoly a complete).le

/-- The third action raises the degree of L to at most four. -/
theorem totalDegree_threePoly_le (a b w : ℝ) (complete : Bool) :
    (threePoly a b w complete).totalDegree ≤ if complete then 22 else 12 := by
  let u : PhasePoly 3 := C a * actPoly 0
  let v : PhasePoly 3 := C b * actPoly 1
  let L := (1 + C |w| * actPoly 2) * u - v
  have hu : u.totalDegree ≤ 2 := ((actPoly_homogeneous 0).C_mul a).totalDegree_le
  have hv : v.totalDegree ≤ 2 := ((actPoly_homogeneous 1).C_mul b).totalDegree_le
  have hL : L.totalDegree ≤ 4 := by
    unfold L
    grw [totalDegree_sub, totalDegree_mul, totalDegree_add, totalDegree_one,
      ((actPoly_homogeneous (2 : Fin 3)).C_mul |w|).totalDegree_le, hu, hv]
    decide
  have hmain : (C w * actPoly 2 + L * (factorPoly 0 * factorPoly 1)).totalDegree ≤ 12 := by
    grw [totalDegree_add, ((actPoly_homogeneous (2 : Fin 3)).C_mul w).totalDegree_le,
      totalDegree_mul, hL, totalDegree_mul, totalDegree_factorPoly, totalDegree_factorPoly]
    decide
  have hsq : (L ^ 2).totalDegree ≤ 8 := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 hL)
  cases complete
  · simp only [threePoly, Bool.false_eq_true, ite_false, one_mul]
    exact (totalDegree_add _ _).trans (max_le hmain (hsq.trans (by decide)))
  · have hc : (weightPoly u v * L ^ 2).totalDegree ≤ 22 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_weightPoly_le hu hv) hsq)
    exact (totalDegree_add _ _).trans (max_le (hmain.trans (by decide)) hc)

private theorem degree_scaled_act (i : Fin n) {a : ℝ} (ha : a ≠ 0) :
    (C a * actPoly i).totalDegree = 2 := by
  apply ((actPoly_homogeneous i).C_mul a).totalDegree
  exact mul_ne_zero (C_ne_zero.mpr ha) (ne_zero_of_degree (totalDegree_actPoly i) (by decide))

/-- Both three-oscillator bounds are attained whenever the coupling a|w| is nonzero. -/
theorem totalDegree_threePoly {a : ℝ} (b : ℝ) {w : ℝ} (ha : a ≠ 0) (hw : w ≠ 0)
    (complete : Bool) :
    (threePoly a b w complete).totalDegree = if complete then 22 else 12 := by
  let u : PhasePoly 3 := C a * actPoly 0
  let v : PhasePoly 3 := C b * actPoly 1
  let L := (1 + C |w| * actPoly 2) * u - v
  have hu : u.totalDegree = 2 := degree_scaled_act 0 ha
  have hv : v.IsHomogeneous 2 := (actPoly_homogeneous 1).C_mul b
  have hL : L.totalDegree = 4 := by
    have hs := degree_scaled_act (2 : Fin 3) (abs_ne_zero.mpr hw)
    have htop := degree_mul (degree_add_right totalDegree_one.le hs) hu
    unfold L
    rw [sub_eq_add_neg, add_comm]
    exact degree_add_right hv.neg.totalDegree_le htop
  have hmain : (C w * actPoly 2 + L * (factorPoly 0 * factorPoly 1)).totalDegree = 12 :=
    degree_add_right ((actPoly_homogeneous (2 : Fin 3)).C_mul w).totalDegree_le
      (degree_mul hL (degree_mul (totalDegree_factorPoly 0) (totalDegree_factorPoly 1)))
  cases complete
  · simp only [threePoly, Bool.false_eq_true, ite_false, one_mul]
    rw [add_comm]
    exact degree_add_right (degree_pow 2 hL).le hmain
  · have hs : (u + v).totalDegree = 2 := by
      apply (((actPoly_homogeneous 0).C_mul a).add hv).totalDegree
      intro h
      have e := congrArg (eval (phaseCoords ![(1, 0), (0, 0), (0, 0)])) h
      norm_num [v, act, ha] at e
    exact degree_add_right hmain.le (degree_mul (totalDegree_weightPoly hs) (degree_pow 2 hL))

/-- In particular, no polynomial of smaller degree can represent this Hamiltonian. -/
theorem totalDegree_of_eval_two {a : ℝ} {complete : Bool} {p : PhasePoly 2}
    (h : ∀ x : PhasePoint 2, eval (phaseCoords x) p = two a complete x) :
    p.totalDegree = if complete then 18 else 10 := by
  have hp : p = twoPoly a complete := phasePoly_ext fun x => (h x).trans (eval_twoPoly _ _ x).symm
  rw [hp, totalDegree_twoPoly]

theorem totalDegree_of_eval_three {a b w : ℝ} {complete : Bool} {p : PhasePoly 3}
    (ha : a ≠ 0) (hw : w ≠ 0)
    (h : ∀ x : PhasePoint 3, eval (phaseCoords x) p = three a b w complete x) :
    p.totalDegree = if complete then 22 else 12 := by
  have hp : p = threePoly a b w complete :=
    phasePoly_ext fun x => (h x).trans (eval_threePoly _ _ _ _ x).symm
  rw [hp, totalDegree_threePoly b ha hw]

end Elliptic
