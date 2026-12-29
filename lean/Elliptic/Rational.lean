module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Definitions
public import Elliptic.Basic

/-!
# A rational realization in three degrees of freedom

The change of variables sends each pair (q,p) to (√ν q, p / √ν).
It preserves the canonical one-form exactly. In the new variables both
the weighted action and the factor depend only on the square of ν.
-/

@[expose] public section
noncomputable section
namespace Elliptic
namespace Rational

section Scaling

variable {n : ℕ} (ν : Fin n → ℝ) (hν : ∀ i, 0 < ν i)

/-- The new coordinates are the input, the old coordinates are the output. -/
def rescale : PhasePoint n ≃L[ℝ] PhasePoint n where
  toFun x i := (Real.sqrt (ν i) * (x i).1, (x i).2 / Real.sqrt (ν i))
  invFun x i := ((x i).1 / Real.sqrt (ν i), Real.sqrt (ν i) * (x i).2)
  left_inv x := by
    funext i
    have h := (Real.sqrt_pos.mpr (hν i)).ne'
    simp [h, mul_div_cancel₀ _ h]
  right_inv x := by
    funext i
    have h := (Real.sqrt_pos.mpr (hν i)).ne'
    simp [h, mul_div_cancel₀ _ h]
  map_add' x y := by
    funext i
    simp [mul_add, add_div]
  map_smul' c x := by
    funext i
    simp [mul_left_comm, mul_div_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rescale_apply (x : PhasePoint n) (i : Fin n) :
    rescale ν hν x i = (Real.sqrt (ν i) * (x i).1, (x i).2 / Real.sqrt (ν i)) := rfl

/-- The complex-coordinate substitution with the paper's sign convention. -/
theorem rescale_complex (x : PhasePoint n) (i : Fin n) :
    ((rescale ν hν x i).1 : ℂ) - Complex.I * (rescale ν hν x i).2 =
      ((ν i : ℂ) * (x i).1 - Complex.I * (x i).2) / (Real.sqrt (ν i) : ℂ) := by
  have hc : (Real.sqrt (ν i) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hν i)).ne'
  simp only [rescale_apply, Complex.ofReal_mul, Complex.ofReal_div]
  rw [eq_div_iff hc, sub_mul, mul_assoc Complex.I, div_mul_cancel₀ _ hc,
    mul_right_comm, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hν i).le]

theorem rescale_liouville (x v : PhasePoint n) :
    liouville (rescale ν hν x) (rescale ν hν v) = liouville x v := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [rescale_apply, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hν i)).ne']

theorem rescale_symplectic (u v : PhasePoint n) :
    symplectic (rescale ν hν u) (rescale ν hν v) = symplectic u v := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [rescale_apply]
  have h := (Real.sqrt_pos.mpr (hν i)).ne'
  field_simp

theorem rescale_weightedAct (x : PhasePoint n) (i : Fin n) :
    ν i * act (rescale ν hν x i) = ((ν i)^2 * (x i).1^2 + (x i).2^2) / 2 := by
  simp only [act, rescale_apply, mul_pow, div_pow, Real.sq_sqrt (hν i).le]
  have h := (hν i).ne'
  field_simp

theorem rescale_factor (x : PhasePoint n) (i : Fin n) :
    factor (rescale ν hν x i) = (1 - (x i).1 * (x i).2)^2 + (ν i)^2 * (x i).1^4 := by
  have h := (Real.sqrt_pos.mpr (hν i)).ne'
  rw [factor_squares, rescale_apply]
  dsimp only
  rw [mul_assoc, mul_left_comm, mul_div_cancel₀ _ h, mul_pow, Real.sq_sqrt (hν i).le]
  ring

/-- Conjugacy of the Hamiltonian fields, in the same time parameter. -/
theorem field_rescale (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    rescale ν hν (field (H ∘ rescale ν hν) x) = field H (rescale ν hν x) := by
  funext i
  have hq : rescale ν hν (Pi.single i (1, 0)) =
      Real.sqrt (ν i) • (Pi.single i (1, 0) : PhasePoint n) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [rescale_apply]
    · simp [rescale_apply, Pi.single_eq_of_ne h]
  have hp : rescale ν hν (Pi.single i (0, 1)) =
      (Real.sqrt (ν i))⁻¹ • (Pi.single i (0, 1) : PhasePoint n) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [rescale_apply]
    · simp [rescale_apply, Pi.single_eq_of_ne h]
  rw [rescale_apply]
  simp only [field, (rescale ν hν).comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, hp, hq, map_smul, smul_eq_mul]
  have h := (Real.sqrt_pos.mpr (hν i)).ne'
  simp [h, neg_div]

theorem arc_rescale_iff (H : PhasePoint n → ℝ) (x : ℝ → PhasePoint n) (T : ℝ) :
    Arc (H ∘ rescale ν hν) x T ↔ Arc H (rescale ν hν ∘ x) T := by
  constructor
  · intro hx t ht
    rw [Function.comp_apply, ← field_rescale]
    exact (rescale ν hν).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  · intro hx t ht
    have hd := (rescale ν hν).symm.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    rw [Function.comp_apply, ← field_rescale] at hd
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd

end Scaling

open MvPolynomial

theorem aeval_actionPoly (x : PhasePoint 3) (d : ℚ) (i : Fin 3) :
    aeval (coords x) (actionPoly d i) = ((d : ℝ) * (x i).1^2 + (x i).2^2) / 2 := by
  norm_num [actionPoly, coords]
  ring

theorem aeval_factorPoly (x : PhasePoint 3) (d : ℚ) (i : Fin 3) :
    aeval (coords x) (factorPoly d i) = (1 - (x i).1 * (x i).2)^2 + (d : ℝ) * (x i).1^4 := by
  norm_num [factorPoly, aeval_actionPoly, coords]
  ring

/-- Magnitudes, so the second entry is positive even though its sign in H is negative. -/
def magnitudes : Fin 3 → ℝ := ![Real.sqrt 2, 1, Real.sqrt 3]

theorem magnitudes_pos (i : Fin 3) : 0 < magnitudes i := by
  fin_cases i <;> norm_num [magnitudes]

/-- The linear symplectic change of variables for the rational example. -/
def change : PhasePoint 3 ≃L[ℝ] PhasePoint 3 := rescale magnitudes magnitudes_pos

theorem change_liouville (x v : PhasePoint 3) :
    liouville (change x) (change v) = liouville x v :=
  rescale_liouville magnitudes magnitudes_pos x v

theorem change_symplectic (u v : PhasePoint 3) :
    symplectic (change u) (change v) = symplectic u v :=
  rescale_symplectic magnitudes magnitudes_pos u v

/-- Exact evaluation in ℝ, with coefficients embedded from ℚ. -/
theorem aeval_threePoly (x : PhasePoint 3) :
    aeval (coords x) threePoly = three (Real.sqrt 2) 1 (Real.sqrt 3) false (change x) := by
  have hu := rescale_weightedAct magnitudes magnitudes_pos x 0
  have hv := rescale_weightedAct magnitudes magnitudes_pos x 1
  have hs := rescale_weightedAct magnitudes magnitudes_pos x 2
  have hb := rescale_factor magnitudes magnitudes_pos x 0
  have hc := rescale_factor magnitudes magnitudes_pos x 1
  change aeval (coords x) threePoly =
    three (Real.sqrt 2) 1 (Real.sqrt 3) false (rescale magnitudes magnitudes_pos x)
  norm_num [magnitudes, threePoly, linearPoly, aeval_actionPoly, aeval_factorPoly,
    three, abs_of_nonneg (Real.sqrt_nonneg _)] at hu hv hs hb hc ⊢
  rw [hu, hv, hs, hb, hc]

section Degree

theorem totalDegree_actionPoly (d : ℚ) (i : Fin 3) :
    (actionPoly d i).totalDegree = 2 := by
  apply IsHomogeneous.totalDegree
  · apply IsHomogeneous.C_mul
    exact (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_X_pow _ _)
  · intro h
    have he := congrArg (eval (fun j : Var => if j.2 = 0 then (0 : ℚ) else 1)) h
    norm_num [actionPoly] at he

private theorem degree_mul {p q : MvPolynomial Var ℚ} {a b : ℕ}
    (hp : p.totalDegree = a) (hq : q.totalDegree = b)
    (ha : 0 < a := by decide) (hb : 0 < b := by decide) :
    (p * q).totalDegree = a + b := by
  have hp' : p ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hp
    exact ha.ne hp
  have hq' : q ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hq
    exact hb.ne hq
  rw [totalDegree_mul_of_isDomain hp' hq', hp, hq]

theorem totalDegree_factorPoly (d : ℚ) (i : Fin 3) :
    (factorPoly d i).totalDegree = 4 := by
  have h₂ : (C 2 * X (i, 0)^2 : MvPolynomial Var ℚ).totalDegree = 2 := by
    apply (isHomogeneous_C_mul_X_pow _ _ _).totalDegree
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero _ (X_ne_zero _))
  have h₄ : (C 2 * X (i, 0)^2 * actionPoly d i).totalDegree = 4 :=
    degree_mul h₂ (totalDegree_actionPoly d i)
  unfold factorPoly
  rw [totalDegree_add_eq_right_of_totalDegree_lt, h₄]
  rw [h₄]
  apply lt_of_le_of_lt (totalDegree_sub _ _)
  rw [totalDegree_one]
  apply max_lt (by decide)
  apply lt_of_le_of_lt (totalDegree_mul _ _)
  rw [totalDegree_C, zero_add]
  exact (totalDegree_mul _ _).trans_lt (by simp)

theorem totalDegree_linearPoly : linearPoly.totalDegree = 4 := by
  have hs : (1 + actionPoly 3 2).totalDegree = 2 := by
    rw [totalDegree_add_eq_right_of_totalDegree_lt, totalDegree_actionPoly]
    simp [totalDegree_actionPoly]
  have hl : ((1 + actionPoly 3 2) * actionPoly 2 0).totalDegree = 4 :=
    degree_mul hs (totalDegree_actionPoly _ _)
  unfold linearPoly
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt, hl]
  simp [hl, totalDegree_actionPoly]

/-- The term L B₁ B₂ has degree twelve, strictly above both remaining terms. -/
theorem totalDegree_threePoly : threePoly.totalDegree = 12 := by
  have hb : (factorPoly 2 0 * factorPoly 1 1).totalDegree = 8 :=
    degree_mul (totalDegree_factorPoly _ _) (totalDegree_factorPoly _ _)
  have hlb : (linearPoly * (factorPoly 2 0 * factorPoly 1 1)).totalDegree = 12 :=
    degree_mul totalDegree_linearPoly hb
  have hsum : (actionPoly 3 2 + linearPoly * (factorPoly 2 0 * factorPoly 1 1)).totalDegree = 12 := by
    rw [totalDegree_add_eq_right_of_totalDegree_lt, hlb]
    simp [hlb, totalDegree_actionPoly]
  unfold threePoly
  rw [totalDegree_add_eq_left_of_totalDegree_lt, hsum]
  exact (totalDegree_pow _ _).trans_lt (by simp [hsum, totalDegree_linearPoly])

end Degree

section Dynamics

theorem field_threePoly (x : PhasePoint 3) :
    change (field (fun y => aeval (coords y) threePoly) x) =
      field (three (Real.sqrt 2) 1 (Real.sqrt 3) false) (change x) := by
  simp_rw [aeval_threePoly]
  exact field_rescale magnitudes magnitudes_pos (three (Real.sqrt 2) 1 (Real.sqrt 3) false) x

theorem arc_threePoly_iff (x : ℝ → PhasePoint 3) (T : ℝ) :
    Arc (fun y => aeval (coords y) threePoly) x T ↔
      Arc (three (Real.sqrt 2) 1 (Real.sqrt 3) false) (change ∘ x) T := by
  simp_rw [aeval_threePoly]
  exact arc_rescale_iff magnitudes magnitudes_pos (three (Real.sqrt 2) 1 (Real.sqrt 3) false) x T

/-- All three magnitudes lie between one and two. The squared radius
therefore changes by at most a factor of two in either direction. -/
theorem change_radiusSq (x : PhasePoint 3) :
    radiusSq (change x) ≤ 2 * radiusSq x ∧ radiusSq x ≤ 2 * radiusSq (change x) := by
  have hb (i : Fin 3) : 1 ≤ magnitudes i ∧ magnitudes i ≤ 2 := by
    fin_cases i <;> norm_num [magnitudes, Real.sqrt_le_iff]
  have pair (i : Fin 3) :
      2 * act (change x i) ≤ 2 * (2 * act (x i)) ∧
      2 * act (x i) ≤ 2 * (2 * act (change x i)) := by
    obtain ⟨hl, hu⟩ := hb i
    have hq := sq_nonneg (x i).1
    have hp := sq_nonneg (x i).2
    have hp₁ := div_le_self hp hl
    have hp₂ : (x i).2^2 ≤ 2 * ((x i).2^2 / magnitudes i) := by
      rw [← mul_div_assoc, le_div_iff₀ (magnitudes_pos i), mul_comm]
      exact mul_le_mul_of_nonneg_right hu hp
    simp only [change, act, rescale_apply, mul_pow, div_pow, Real.sq_sqrt (magnitudes_pos i).le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hl hq, mul_le_mul_of_nonneg_right hu hq]
  unfold radiusSq
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (pair i).1, Finset.sum_le_sum fun i _ => (pair i).2⟩

/-- The change of coordinates preserves the two quantifiers on excursion radii. -/
theorem excursions_threePoly_iff :
    Excursions (fun y => aeval (coords y) threePoly) ↔
      Excursions (three (Real.sqrt 2) 1 (Real.sqrt 3) false) := by
  have transport {H K : PhasePoint 3 → ℝ} (S : PhasePoint 3 → PhasePoint 3)
      (hb : ∀ x, radiusSq (S x) ≤ 2 * radiusSq x ∧ radiusSq x ≤ 2 * radiusSq (S x))
      (ha : ∀ x T, Arc H x T → Arc K (S ∘ x) T) : Excursions H → Excursions K := by
    intro he ε R hε hR
    obtain ⟨T, x, ht, hx, h₀, hT⟩ := he (ε / 2) (2 * R) (by positivity) (by positivity)
    refine ⟨T, S ∘ x, ht, ha x T hx, ?_, ?_⟩
    · rw [Function.comp_apply]
      nlinarith [(hb (x 0)).1]
    · rw [Function.comp_apply]
      nlinarith [(hb (x T)).2]
  constructor
  · exact transport change change_radiusSq fun x T => (arc_threePoly_iff x T).mp
  · apply transport change.symm
    · intro x
      simpa using (change_radiusSq (change.symm x)).symm
    · intro x T hx
      apply (arc_threePoly_iff _ _).mpr
      simpa [Function.comp_def] using hx

end Dynamics

end Rational

open MvPolynomial Rational

/-- The rational realization, with the coefficient homomorphism explicit. -/
theorem rational_realization :
    ∃ (S : PhasePoint 3 ≃L[ℝ] PhasePoint 3) (P : MvPolynomial (Fin 3 × Fin 2) ℚ),
      (∀ x v, liouville (S x) (S v) = liouville x v) ∧
      (∀ u v, symplectic (S u) (S v) = symplectic u v) ∧
      P.totalDegree = 12 ∧
      ∀ x, eval₂ (algebraMap ℚ ℝ) (coords x) P =
        three (Real.sqrt 2) 1 (Real.sqrt 3) false (S x) :=
  ⟨change, threePoly, change_liouville, change_symplectic, totalDegree_threePoly, aeval_threePoly⟩

end Elliptic
