module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Degree
public import Elliptic.FormalSeries
public import Elliptic.ThreeNormal

@[expose] public section
noncomputable section

/-!
# The three-oscillator Cartesian Lie jet

The two versions of the Hamiltonian in §2 have the same quadratic and
quartic terms. The generator below removes the oscillatory part of the
quartic term in the polynomial ring used by the formal Lie recursion.
-/

namespace Elliptic.ThreeJet

open Elliptic.FormalSeries MvPolynomial

/-- The linear term in the actions, with the signed third frequency. -/
def q0 (a b w : ℝ) : Act 3 :=
  C a * X 0 - C b * X 1 + C w * X 2

/-- The quadratic term in the actions, common to both versions. -/
def q1 (a b w : ℝ) : Act 3 :=
  C (a * |w|) * X 0 * X 2 + (C a * X 0 - C b * X 1)^2

theorem q0_homogeneous (a b w : ℝ) : (q0 a b w).IsHomogeneous 1 :=
  ((isHomogeneous_C_mul_X a 0).sub (isHomogeneous_C_mul_X b 1)).add
    (isHomogeneous_C_mul_X w 2)

theorem q1_homogeneous (a b w : ℝ) : (q1 a b w).IsHomogeneous 2 :=
  ((isHomogeneous_C_mul_X (a * |w|) 0).mul (isHomogeneous_X ℝ 2)).add
    (((isHomogeneous_C_mul_X a 0).sub (isHomogeneous_C_mul_X b 1)).pow 2)

theorem q0_add_q1 (a b w : ℝ) : q0 a b w + q1 a b w = KAM.normalThree a b w :=
  (add_assoc _ _ _).symm

/-- Active quadratic part of the Hamiltonian. -/
def L (a b : ℝ) : Cart 3 := C a * actPoly 0 - C b * actPoly 1

/-- The primitive of the oscillatory quadratic factor with signed frequencies. -/
def G (a b : ℝ) : Cart 3 :=
  C (2 * a)⁻¹ * (X (0, false)^2 - X (0, true)^2) -
  C (2 * b)⁻¹ * (X (1, false)^2 - X (1, true)^2)

/-- The polynomial representative of the quartic Lie generator. -/
def U (a b : ℝ) : Cart 3 := L a b * G a b

theorem eval_U (a b : ℝ) (x : PhasePoint 3) :
    eval (phaseCoords x) (U a b) = KAM.ThreeNormal.generator a b x := by
  simp [U, L, G, KAM.ThreeNormal.generator, KAM.ThreeNormal.L, KAM.ThreeNormal.G, phaseCoords]

theorem L_homogeneous (a b : ℝ) : (L a b).IsHomogeneous 2 :=
  ((actPoly_homogeneous 0).C_mul a).sub ((actPoly_homogeneous 1).C_mul b)

theorem U_homogeneous (a b : ℝ) : (U a b).IsHomogeneous 4 := by
  have hs (i : Fin 3) (r : ℝ) :
      (C r * (X (i, false)^2 - X (i, true)^2) : Cart 3).IsHomogeneous 2 :=
    ((isHomogeneous_X_pow (i, false) 2).sub (isHomogeneous_X_pow (i, true) 2)).C_mul r
  exact (L_homogeneous a b).mul ((hs 0 (2 * a)⁻¹).sub (hs 1 (2 * b)⁻¹))

/-- The coupling term of Cartesian degree four. -/
def M (a w : ℝ) : Cart 3 := C (a * |w|) * actPoly 0 * actPoly 2

private theorem inActions_q0 (a b w : ℝ) :
    inActions 3 (q0 a b w) = L a b + C w * actPoly 2 := by
  simp only [q0, inActions, map_add, map_sub, map_mul, aeval_C, aeval_X, algebraMap_eq]
  rfl

private theorem inActions_q1 (a b w : ℝ) :
    inActions 3 (q1 a b w) = M a w + L a b ^ 2 := by
  simp only [q1, M, inActions, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, algebraMap_eq]
  rfl

/-! ## An even remainder of Cartesian order at least six

We keep a lower bound on every monomial degree in the support. Multiplication
adds the bounds and preserves parity, including in the seventh power used
for the complete flow.
-/

private def EvenFrom (d : ℕ) (p : Cart 3) : Prop :=
  ∀ m ∈ p.support, d ≤ m.degree ∧ Even m.degree

namespace EvenFrom

variable {p q : Cart 3} {d e : ℕ}

private theorem homogeneous (hp : p.IsHomogeneous d) (hd : Even d) :
    EvenFrom d p := by
  intro m hm
  rw [Finsupp.degree_apply, ← hp.degree_eq_sum_deg_support hm]
  exact ⟨le_rfl, hd⟩

private theorem weaken (hp : EvenFrom d p) (h : e ≤ d) : EvenFrom e p :=
  fun m hm => ⟨h.trans (hp m hm).1, (hp m hm).2⟩

private theorem add (hp : EvenFrom d p) (hq : EvenFrom d q) : EvenFrom d (p + q) := by
  intro m hm
  exact (Finset.mem_union.mp (support_add hm)).elim (hp m) (hq m)

private theorem mul (hp : EvenFrom d p) (hq : EvenFrom e q) : EvenFrom (d + e) (p * q) := by
  intro m hm
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
  rw [map_add]
  exact ⟨Nat.add_le_add (hp i hi).1 (hq j hj).1, (hp i hi).2.add (hq j hj).2⟩

private theorem pow_sub_one (hp : EvenFrom 2 p) (k : ℕ) :
    EvenFrom 2 ((1 + p)^k - 1) := by
  induction k with
  | zero => simp [EvenFrom]
  | succ k ih =>
    rw [pow_succ, show (1 + p)^k * (1 + p) - 1 =
      ((1 + p)^k - 1) + p + ((1 + p)^k - 1) * p by ring]
    exact (ih.add hp).add ((ih.mul hp).weaken (by decide))

private theorem component_eq_zero (hp : EvenFrom d p) {k : ℕ} (hk : k < d ∨ Odd k) :
    homogeneousComponent k p = 0 := by
  apply homogeneousComponent_eq_zero'
  intro m hm he
  rw [← he] at hk
  exact hk.elim (not_lt_of_ge (hp m hm).1)
    (fun ho => Nat.not_even_iff_odd.mpr ho (hp m hm).2)

end EvenFrom

/-- Quadratic part of a single factor of B. -/
def osc (i : Fin 3) : Cart 3 := -(C (2 : ℝ) * X (i, false) * X (i, true))

/-- Quadratic part of the product B. -/
def F : Cart 3 := osc 0 + osc 1

private theorem osc_homogeneous (i : Fin 3) : (osc i).IsHomogeneous 2 :=
  ((isHomogeneous_C_mul_X (2 : ℝ) (i, false)).mul (isHomogeneous_X ℝ (i, true))).neg

private theorem factor_remainder (i : Fin 3) :
    EvenFrom 2 (factorPoly i - 1) ∧ EvenFrom 4 (factorPoly i - 1 - osc i) := by
  have h : EvenFrom 4 (factorPoly i - 1 - osc i) := by
    rw [show factorPoly i - 1 - osc i =
      X (i, false)^2 * (X (i, false)^2 + X (i, true)^2) by unfold factorPoly osc; ring]
    exact EvenFrom.homogeneous ((isHomogeneous_X_pow (i, false) 2).mul
      ((isHomogeneous_X_pow (i, false) 2).add (isHomogeneous_X_pow (i, true) 2))) ⟨2, rfl⟩
  refine ⟨?_, h⟩
  simpa only [sub_add_cancel] using (h.weaken (by decide : 2 ≤ 4)).add
    (EvenFrom.homogeneous (osc_homogeneous i) ⟨1, rfl⟩)

private theorem product_remainder :
    EvenFrom 4 (factorPoly 0 * factorPoly 1 - 1 - F) := by
  have h₀ := factor_remainder 0
  have h₁ := factor_remainder 1
  rw [show factorPoly 0 * factorPoly 1 - 1 - F =
      (factorPoly 0 - 1 - osc 0) + (factorPoly 1 - 1 - osc 1) +
      (factorPoly 0 - 1) * (factorPoly 1 - 1) by unfold F; ring]
  exact (h₀.2.add h₁.2).add (h₀.1.mul h₁.1)

private theorem weight_remainder (a b : ℝ) (c : Bool) :
    EvenFrom 2 ((if c then weightPoly (C a * actPoly 0) (C b * actPoly 1) else 1) - 1) := by
  cases c with
  | false => simp [EvenFrom]
  | true =>
    simp only [ite_true, weightPoly, add_assoc]
    exact (EvenFrom.homogeneous (((actPoly_homogeneous 0).C_mul a).add
      ((actPoly_homogeneous 1).C_mul b)) ⟨1, rfl⟩).pow_sub_one 7

private theorem remainder_aux (x l m B W : Cart 3)
    (hl : EvenFrom 2 l) (hm : EvenFrom 4 m)
    (hB : EvenFrom 4 (B - 1 - F)) (hW : EvenFrom 2 (W - 1)) :
    EvenFrom 6 (x + (l + m) * B + W * (l + m)^2 -
      ((l + x) + (m + l^2 + l * F))) := by
  have h := hl.add (hm.weaken (by decide))
  have hf := EvenFrom.homogeneous
    ((osc_homogeneous 0).add (osc_homogeneous 1)) ⟨1, rfl⟩
  rw [show x + (l + m) * B + W * (l + m)^2 - ((l + x) + (m + l^2 + l * F)) =
      (l + m) * (B - 1 - F) + m * F +
      ((W - 1) * ((l + m) * (l + m)) + m * (l + (l + m))) by ring]
  exact ((h.mul hB).add (hm.mul hf)).add ((hW.mul (h.mul h)).add (hm.mul (hl.add h)))

private theorem remainder (a b w : ℝ) (c : Bool) :
    EvenFrom 6 (threePoly a b w c -
      (inActions 3 (q0 a b w) + (inActions 3 (q1 a b w) + L a b * F))) := by
  have hL : (1 + C |w| * actPoly 2) * (C a * actPoly 0) - C b * actPoly 1 =
      L a b + M a w := by
    unfold L M
    rw [map_mul]
    ring
  simp only [threePoly, hL, inActions_q0, inActions_q1]
  exact remainder_aux _ _ _ _ _
    (EvenFrom.homogeneous (L_homogeneous a b) ⟨1, rfl⟩)
    (EvenFrom.homogeneous (((actPoly_homogeneous 0).C_mul (a * |w|)).mul
      (actPoly_homogeneous 2)) ⟨2, rfl⟩)
    product_remainder (weight_remainder a b c)

private theorem components (a b w : ℝ) (c : Bool) {k : ℕ} (hk : k < 6 ∨ Odd k) :
    homogeneousComponent k (threePoly a b w c) =
      (if k = 2 then inActions 3 (q0 a b w) else 0) +
      (if k = 4 then inActions 3 (q1 a b w) + L a b * F else 0) := by
  have h₂ : (inActions 3 (q0 a b w)).IsHomogeneous 2 :=
    (q0_homogeneous a b w).aeval actionPoly actionPoly_homogeneous
  have h₄ : (inActions 3 (q1 a b w) + L a b * F).IsHomogeneous 4 :=
    ((q1_homogeneous a b w).aeval actionPoly actionPoly_homogeneous).add
      ((L_homogeneous a b).mul ((osc_homogeneous 0).add (osc_homogeneous 1)))
  have h := (remainder a b w c).component_eq_zero hk
  rw [map_sub, sub_eq_zero, map_add, homogeneousComponent_of_mem h₂,
    homogeneousComponent_of_mem h₄] at h
  exact h

theorem component_zero (a b w : ℝ) (c : Bool) :
    homogeneousComponent 0 (threePoly a b w c) = 0 := by
  rw [components a b w c (Or.inl (by decide : 0 < 6))]
  norm_num

theorem component_odd (a b w : ℝ) (c : Bool) {k : ℕ} (hk : Odd k) :
    homogeneousComponent k (threePoly a b w c) = 0 := by
  have ho := Nat.odd_iff.mp hk
  simp [components a b w c (Or.inr hk), show k ≠ 2 by omega, show k ≠ 4 by omega]

theorem component_two (a b w : ℝ) (c : Bool) :
    homogeneousComponent 2 (threePoly a b w c) = inActions 3 (q0 a b w) := by
  simp [components a b w c (Or.inl (by decide : 2 < 6))]

/-- The raw quartic component before the Lie transformation. -/
theorem component_four (a b w : ℝ) (c : Bool) :
    homogeneousComponent 4 (threePoly a b w c) =
      inActions 3 (q1 a b w) + L a b * F := by
  simp [components a b w c (Or.inl (by decide : 4 < 6))]

/-! ## Quartic homological equation -/

private theorem poisson_mul_left (P Q R : Cart 3) :
    poisson (P * Q) R = poisson P R * Q + P * poisson Q R := by
  unfold poisson
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul, pderiv_mul]
  ring

private theorem poisson_L (a b w : ℝ) :
    poisson (L a b) (inActions 3 (q0 a b w)) = 0 := by
  rw [inActions_q0]
  apply MvPolynomial.funext
  intro y
  simp [poisson, Fin.sum_univ_three, L, actPoly, Pi.single_apply]
  ring

private theorem poisson_G {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) :
    poisson (G a b) (inActions 3 (q0 a b w)) = -F := by
  rw [inActions_q0]
  apply MvPolynomial.funext
  intro y
  simp [poisson, Fin.sum_univ_three, G, L, F, osc, actPoly, Pi.single_apply]
  field_simp
  ring

theorem poisson_U {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) :
    poisson (U a b) (inActions 3 (q0 a b w)) = -(L a b * F) := by
  rw [U, poisson_mul_left, poisson_L, poisson_G ha hb, zero_mul, zero_add, mul_neg]

/-- The first Lie step gives the prescribed normal form in both versions of §2. -/
theorem quartic_normalization {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) (c : Bool) :
    homogeneousComponent 4 (threePoly a b w c) +
      FormalSeries.poisson (U a b) (inActions 3 (q0 a b w)) = inActions 3 (q1 a b w) := by
  rw [component_four, poisson_U ha.ne' hb.ne', add_neg_cancel_right]

theorem exists_U {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) (c : Bool) :
    ∃ u : Cart 3, u.IsHomogeneous 4 ∧
      homogeneousComponent 4 (threePoly a b w c) +
        FormalSeries.poisson u (inActions 3 (q0 a b w)) = inActions 3 (q1 a b w) :=
  ⟨U a b, U_homogeneous a b, quartic_normalization ha hb w c⟩

/-- The initial segment for `FormalSeries.formal_continuation`. Only the
first two coefficients of the prescribed action sequence matter here. -/
theorem normalizedThrough_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) (c : Bool)
    {Q : ℕ → Act 3} (h₀ : Q 0 = q0 a b w) (h₁ : Q 1 = q1 a b w) :
    NormalizedThrough 1
      (cartExp 1 (U a b) (fun j => homogeneousComponent (2 * (j + 1)) (threePoly a b w c))) Q := by
  intro j hj
  interval_cases j
  · rw [h₀, cartExp_of_lt (by decide : 0 < 1)]
    exact ⟨q0_homogeneous a b w, component_two a b w c⟩
  · rw [h₁, cartExp_self (by decide : 0 < 1)]
    refine ⟨q1_homogeneous a b w, ?_⟩
    change homogeneousComponent 4 (threePoly a b w c) +
      poisson (U a b) (homogeneousComponent 2 (threePoly a b w c)) = _
    rw [component_two, quartic_normalization ha hb]

end Elliptic.ThreeJet
