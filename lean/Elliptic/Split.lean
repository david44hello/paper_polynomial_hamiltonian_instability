module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs

@[expose] public section
noncomputable section

namespace Elliptic.Split

open MvPolynomial

abbrev Cart (n : ℕ) := MvPolynomial (Fin n × Bool) ℝ
abbrev Act (n : ℕ) := MvPolynomial (Fin n) ℝ

def inActions (n : ℕ) : Act n →ₐ[ℝ] Cart n :=
  aeval fun i => C (1 / 2 : ℝ) * (X (i, false) ^ 2 + X (i, true) ^ 2)

def rotation {n : ℕ} (w : Fin n → ℝ) (U : Cart n) : Cart n :=
  ∑ i, C (w i) * (X (i, true) * pderiv (i, false) U -
    X (i, false) * pderiv (i, true) U)

section

variable {n : ℕ}

private abbrev CCart (n : ℕ) := MvPolynomial (Fin n × Bool) ℂ
private abbrev CAct (n : ℕ) := MvPolynomial (Fin n) ℂ

private def complexActions (n : ℕ) : CAct n →ₐ[ℂ] CCart n :=
  aeval fun i => C (1 / 2 : ℂ) * (X (i, false) ^ 2 + X (i, true) ^ 2)

private def turn (w : Fin n → ℝ) (U : CCart n) : CCart n :=
  ∑ i, C (w i : ℂ) * (X (i, true) * pderiv (i, false) U -
    X (i, false) * pderiv (i, true) U)

private theorem turn_zero (w : Fin n → ℝ) : turn w 0 = 0 := by
  simp [turn]

private theorem turn_add (w : Fin n → ℝ) (P Q : CCart n) :
    turn w (P + Q) = turn w P + turn w Q := by
  unfold turn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add]
  ring

private theorem turn_C_mul (w : Fin n → ℝ) (a : ℂ) (P : CCart n) :
    turn w (C a * P) = C a * turn w P := by
  unfold turn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_C_mul]
  ring

private theorem turn_mul (w : Fin n → ℝ) (P Q : CCart n) :
    turn w (P * Q) = turn w P * Q + P * turn w Q := by
  unfold turn
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pderiv_mul]
  ring

private theorem eigen_pow {w : Fin n → ℝ} {P : CCart n} {z : ℂ}
    (h : turn w P = C z * P) (m : ℕ) :
    turn w (P ^ m) = C ((m : ℂ) * z) * P ^ m := by
  induction m with
  | zero => simp [turn]
  | succ m ih =>
    rw [pow_succ, turn_mul, ih, h, Nat.cast_succ]
    simp only [map_mul, map_add, map_one]
    ring

private theorem eigen_prod {ι : Type} {w : Fin n → ℝ} (s : Finset ι)
    (f : ι → CCart n) (a : ι → ℂ)
    (h : ∀ i, turn w (f i) = C (a i) * f i) :
    turn w (∏ i ∈ s, f i) = C (∑ i ∈ s, a i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [turn]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, turn_mul, h i, ih, map_add]
    ring

private def spin (b : Bool) : ℂ :=
  if b then -Complex.I else Complex.I

private def mode (j : Fin n × Bool) : CCart n :=
  X (j.1, false) + C (spin j.2) * X (j.1, true)

private def back (j : Fin n × Bool) : CCart n :=
  if j.2 then
    C (Complex.I / 2) * (X (j.1, true) - X (j.1, false))
  else
    C (1 / 2 : ℂ) * (X (j.1, true) + X (j.1, false))

private theorem mode_homogeneous (j : Fin n × Bool) :
    (mode j).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ (j.1, false)).add
    (isHomogeneous_C_mul_X (spin j.2) (j.1, true))

private theorem back_homogeneous (j : Fin n × Bool) :
    (back j).IsHomogeneous 1 := by
  unfold back
  split
  · exact ((isHomogeneous_X ℂ (j.1, true)).sub
      (isHomogeneous_X ℂ (j.1, false))).C_mul _
  · exact ((isHomogeneous_X ℂ (j.1, true)).add
      (isHomogeneous_X ℂ (j.1, false))).C_mul _

private theorem recover_X (j : Fin n × Bool) :
    aeval mode (back j) = X j := by
  apply MvPolynomial.funext
  intro x
  rcases j with ⟨i, b⟩
  cases b
  · simp [back, mode, spin, algebraMap_eq]
    ring
  · simp [back, mode, spin, algebraMap_eq]
    linear_combination -x (i, true) * Complex.I_sq

private theorem recover (P : CCart n) :
    aeval mode (aeval back P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, hP, recover_X]

private theorem turn_mode (w : Fin n → ℝ) (i : Fin n) (b : Bool) :
    turn w (mode (i, b)) =
      C (-(spin b) * (w i : ℂ)) * mode (i, b) := by
  have hb : spin b ^ 2 = -1 := by
    cases b <;> simp [spin, Complex.I_sq]
  unfold turn
  rw [Finset.sum_eq_single i]
  · apply MvPolynomial.funext
    intro x
    simp [mode]
    linear_combination (w i : ℂ) * x (i, true) * hb
  · intro j _ hji
    simp [mode, Ne.symm hji]
  · simp

private def excess (d : (Fin n × Bool) →₀ ℕ) (i : Fin n) : ℤ :=
  (d (i, true) : ℤ) - (d (i, false) : ℤ)

private def frequency (w : Fin n → ℝ) (d : (Fin n × Bool) →₀ ℕ) : ℝ :=
  ∑ i, (excess d i : ℝ) * w i

private theorem mode_monomial (d : (Fin n × Bool) →₀ ℕ) (c : ℂ) :
    aeval mode (monomial d c) = C c * ∏ j, mode j ^ d j := by
  rw [aeval_monomial, algebraMap_eq, d.prod_fintype _ (fun _ => pow_zero _)]

private theorem turn_monomial (w : Fin n → ℝ)
    (d : (Fin n × Bool) →₀ ℕ) (c : ℂ) :
    turn w (aeval mode (monomial d c)) =
      C (Complex.I * (frequency w d : ℂ)) * aeval mode (monomial d c) := by
  let a (j : Fin n × Bool) : ℂ :=
    (d j : ℂ) * (-(spin j.2) * (w j.1 : ℂ))
  have he (j : Fin n × Bool) :
      turn w (mode j ^ d j) = C (a j) * mode j ^ d j := by
    rcases j with ⟨i, b⟩
    exact eigen_pow (turn_mode w i b) _
  have hs : (∑ j, a j) = Complex.I * (frequency w d : ℂ) := by
    rw [Fintype.sum_prod_type, frequency, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp [a, spin, excess]
    ring
  rw [mode_monomial, turn_C_mul,
    eigen_prod Finset.univ (fun j => mode j ^ d j) a he, hs]
  ring

private theorem complexActions_C (c : ℂ) :
    complexActions n (C c) = C c := by
  simp [complexActions, algebraMap_eq]

private theorem mode_pair (i : Fin n) :
    mode (i, true) * mode (i, false) =
      complexActions n (C (2 : ℂ) * X i) := by
  apply MvPolynomial.funext
  intro x
  simp [mode, spin, complexActions, algebraMap_eq]
  linear_combination -(x (i, true) ^ 2) * Complex.I_sq

private theorem paired_monomial {k : ℕ}
    (d : (Fin n × Bool) →₀ ℕ) (c : ℂ)
    (hd : d.degree = 2 * k) (h : excess d = 0) :
    ∃ Q : CAct n, Q.IsHomogeneous k ∧
      aeval mode (monomial d c) = complexActions n Q := by
  have he (i : Fin n) : d (i, false) = d (i, true) := by
    have hi := congrFun h i
    change (d (i, true) : ℤ) - (d (i, false) : ℤ) = 0 at hi
    omega
  have hk : (∑ i : Fin n, d (i, true)) = k := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type] at hd
    simp only [Fintype.sum_bool, he, Finset.sum_add_distrib] at hd
    omega
  refine ⟨C c * ∏ i : Fin n, (C (2 : ℂ) * X i) ^ d (i, true), ?_, ?_⟩
  · apply IsHomogeneous.C_mul
    rw [← hk]
    apply IsHomogeneous.prod _ _ (fun i => d (i, true))
    intro i _
    simpa only [one_mul] using
      (isHomogeneous_C_mul_X (2 : ℂ) i).pow (d (i, true))
  · rw [mode_monomial, Fintype.prod_prod_type, map_mul, complexActions_C, map_prod]
    refine congrArg (fun T : CCart n => C c * T) ?_
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool, he i, ← mul_pow, map_pow, mode_pair]

private def HasSolution (w : Fin n → ℝ) (k : ℕ) (P : CCart n) : Prop :=
  ∃ U : CCart n, ∃ Q : CAct n,
    U.IsHomogeneous (2 * k) ∧ Q.IsHomogeneous k ∧
    P + turn w U = complexActions n Q

private theorem solve_eigen {w : Fin n → ℝ} {k : ℕ}
    {P : CCart n} {z : ℂ} (hp : P.IsHomogeneous (2 * k))
    (hz : z ≠ 0) (he : turn w P = C z * P) :
    HasSolution w k P := by
  refine ⟨C (-z⁻¹) * P, 0, hp.C_mul _, isHomogeneous_zero _ _ _, ?_⟩
  rw [turn_C_mul, he, ← mul_assoc, ← MvPolynomial.C_mul, neg_mul, inv_mul_cancel₀ hz]
  simp

private theorem split_modes {w : Fin n → ℝ} (hn : Nonresonant w)
    {k : ℕ} {P : CCart n} (hp : P.IsHomogeneous (2 * k)) :
    HasSolution w k (aeval mode P) := by
  unfold IsHomogeneous at hp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, ?_⟩
    simp [turn_zero]
  | add P Q _ _ ihP ihQ =>
    obtain ⟨U, A, hU, hA, eP⟩ := ihP
    obtain ⟨V, B, hV, hB, eQ⟩ := ihQ
    refine ⟨U + V, A + B, hU.add hV, hA.add hB, ?_⟩
    rw [map_add, turn_add, map_add, ← eP, ← eQ]
    ring
  | monomial d c hd =>
    have hd' : d.degree = 2 * k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hd
    by_cases h : frequency w d = 0
    · obtain ⟨Q, hQ, e⟩ := paired_monomial d c hd' (hn (excess d) h)
      refine ⟨0, Q, isHomogeneous_zero _ _ _, hQ, ?_⟩
      rw [turn_zero, add_zero, e]
    · have hm : (aeval mode (monomial d c)).IsHomogeneous (2 * k) := by
        simpa only [one_mul] using
          (isHomogeneous_monomial c hd').aeval mode mode_homogeneous
      exact solve_eigen hm
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h))
        (turn_monomial w d c)

private theorem split_complex {w : Fin n → ℝ} (hn : Nonresonant w)
    {k : ℕ} {P : CCart n} (hp : P.IsHomogeneous (2 * k)) :
    HasSolution w k P := by
  have hb : (aeval back P).IsHomogeneous (2 * k) := by
    simpa only [one_mul] using hp.aeval back back_homogeneous
  have h := split_modes hn hb
  rw [recover] at h
  exact h

private theorem homogeneous_parts {σ : Type} {m : ℕ}
    {P : MvPolynomial σ ℂ} (hp : P.IsHomogeneous m) :
    ∃ A B : MvPolynomial σ ℝ, A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
      P = MvPolynomial.map Complex.ofRealHom A +
        C Complex.I * MvPolynomial.map Complex.ofRealHom B := by
  unfold IsHomogeneous at hp
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, ?_⟩
    simp
  | add P Q _ _ ihP ihQ =>
    obtain ⟨A, B, hA, hB, eP⟩ := ihP
    obtain ⟨D, E, hD, hE, eQ⟩ := ihQ
    refine ⟨A + D, B + E, hA.add hD, hB.add hE, ?_⟩
    simp only [eP, eQ, map_add]
    ring
  | monomial d c hd =>
    have hd' : d.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hd
    refine ⟨monomial d c.re, monomial d c.im,
      isHomogeneous_monomial _ hd', isHomogeneous_monomial _ hd', ?_⟩
    simp only [map_monomial, Complex.ofRealHom_eq_coe, C_mul_monomial]
    rw [← map_add, mul_comm Complex.I, Complex.re_add_im]

private theorem turn_map (w : Fin n → ℝ) (U : Cart n) :
    turn w (MvPolynomial.map Complex.ofRealHom U) =
      MvPolynomial.map Complex.ofRealHom (rotation w U) := by
  simp only [turn, rotation, map_sum, map_mul, map_sub, map_C, map_X,
    pderiv_map, Complex.ofRealHom_eq_coe]

private theorem complexActions_map (Q : Act n) :
    complexActions n (MvPolynomial.map Complex.ofRealHom Q) =
      MvPolynomial.map Complex.ofRealHom (inActions n Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [complexActions, inActions, algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, map_X, hP]
    simp [complexActions, inActions]

end

theorem split {n : ℕ} {w : Fin n → ℝ} (hn : Nonresonant w)
    {k : ℕ} {P : Cart n} (hp : P.IsHomogeneous (2*k)) :
    ∃ U : Cart n, ∃ Q : Act n,
      U.IsHomogeneous (2*k) ∧ Q.IsHomogeneous k ∧
      P + rotation w U = inActions n Q := by
  obtain ⟨U, Q, hU, hQ, e⟩ := split_complex hn (hp.map Complex.ofRealHom)
  obtain ⟨A, B, hA, _, eU⟩ := homogeneous_parts hU
  obtain ⟨D, E, hD, _, eQ⟩ := homogeneous_parts hQ
  refine ⟨A, D, hA, hD, ?_⟩
  rw [eU, eQ] at e
  simp only [turn_add, turn_C_mul, turn_map, map_add, map_mul,
    complexActions_C, complexActions_map] at e
  apply MvPolynomial.ext
  intro d
  have he := congrArg (fun Z : CCart n => (Z.coeff d).re) e
  simpa [coeff_map, coeff_C_mul, Complex.I_mul_re] using he

end Elliptic.Split
