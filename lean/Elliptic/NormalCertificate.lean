module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Normal
public import Elliptic.Defs

@[expose] public section
noncomputable section

/-!
# Cartesian Birkhoff normal form through degree six

`Birkhoff6` is a relation on a Hamiltonian on two canonical pairs, a signed
frequency vector and two polynomials in the actions. It is formulated entirely
in Cartesian polynomial algebra, independently of the family in §3.
-/

namespace Elliptic.Normal

open MvPolynomial

abbrev ActionPoly := MvPolynomial (Fin 2) ℝ

/-- The index (i,false) is qᵢ and (i,true) is pᵢ. -/
def coordinates (x : PhasePoint 2) (k : Coord) : ℝ :=
  if k.2 then (x k.1).2 else (x k.1).1

def inActions : ActionPoly →ₐ[ℝ] CartPoly := aeval actionPoly

def linearPart (ω : Fin 2 → ℝ) : ActionPoly := C (ω 0) * X 0 + C (ω 1) * X 1

/-- Cartesian Poisson bracket, using the polynomial partial derivatives. -/
def poisson (P Q : CartPoly) : CartPoly :=
  pderiv (0, false) P * pderiv (0, true) Q - pderiv (0, true) P * pderiv (0, false) Q +
  pderiv (1, false) P * pderiv (1, true) Q - pderiv (1, true) P * pderiv (1, false) Q

/-- The degree-four coefficient after the Lie transformations. -/
def cartLie4 (P U : CartPoly) : CartPoly :=
  homogeneousComponent 4 P + poisson U (homogeneousComponent 2 P)

/-- The degree-six coefficient after exp(ad U) followed by exp(ad V).
The bracket with U raises degree by two, the bracket with V by four. -/
def cartLie6 (P U V : CartPoly) : CartPoly :=
  homogeneousComponent 6 P + poisson U (homogeneousComponent 4 P) +
    C (1/2 : ℝ) * poisson U (poisson U (homogeneousComponent 2 P)) +
    poisson V (homogeneousComponent 2 P)

/-- A normalized even polynomial Hamiltonian, in signed oscillator coordinates,
has the specified Birkhoff normal form through Cartesian degree six.
The condition on the constant fixes the zero of energy. The whole polynomial
must represent H and the two generators must be homogeneous in q,p. -/
def Birkhoff6 (H : PhasePoint 2 → ℝ) (ω : Fin 2 → ℝ) (Z₄ Z₆ : ActionPoly) : Prop :=
  Nonresonant ω ∧ Z₄.IsHomogeneous 2 ∧ Z₆.IsHomogeneous 3 ∧
  ∃ P U V : CartPoly,
    (∀ x, eval (coordinates x) P = H x) ∧
    homogeneousComponent 0 P = 0 ∧ (∀ n, homogeneousComponent (2*n+1) P = 0) ∧
    homogeneousComponent 2 P = inActions (linearPart ω) ∧
    U.IsHomogeneous 4 ∧ V.IsHomogeneous 6 ∧
    cartLie4 P U = inActions Z₄ ∧ cartLie6 P U V = inActions Z₆

def directional (p q : ℝ) (Z : ActionPoly) : ActionPoly :=
  C p * pderiv 0 Z + C q * pderiv 1 Z

/-- No constant vector annihilates the gradient of the finite action polynomial. -/
def Nondegenerate6 (ω : Fin 2 → ℝ) (Z₄ Z₆ : ActionPoly) : Prop :=
  ∀ p q : ℝ, directional p q (linearPart ω + Z₄ + Z₆) = 0 → p = 0 ∧ q = 0

/-- Compatibility of the formal partial derivative with coordinate differentiation. -/
theorem hasDerivAt_eval_coord {σ : Type} (P : MvPolynomial σ ℝ) (i : σ)
    (s : ℝ → σ → ℝ) (t : ℝ)
    (hs : ∀ j : σ, HasDerivAt (fun u => s u j) (eval (s t) (pderiv i (X j))) t) :
    HasDerivAt (fun u => eval (s u) P) (eval (s t) (pderiv i P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const t a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P j hP =>
    simp only [pderiv_mul, map_add, map_mul, eval_X]
    exact hP.mul (hs j)

theorem eval_directional (p q x y : ℝ) (Z : ActionPoly) :
    eval ![x,y] (directional p q Z) =
      frequencyPair (fun i j => eval ![i,j] Z) p q x y := by
  have h₀ := hasDerivAt_eval_coord Z 0 (fun t => ![t,y]) x (by
    intro j
    fin_cases j
    · simpa using hasDerivAt_id' x
    · simpa using hasDerivAt_const x y)
  have h₁ := hasDerivAt_eval_coord Z 1 (fun t => ![x,t]) y (by
    intro j
    fin_cases j
    · simpa using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y)
  rw [directional, map_add, map_mul, map_mul, eval_C, eval_C, frequencyPair,
    h₀.deriv, h₁.deriv]

abbrev ActionSeries := MvPowerSeries (Fin 2) ℝ

def formalDirectional (p q : ℝ) (K : ActionSeries) : ActionSeries :=
  MvPowerSeries.C p * MvPowerSeries.pderiv 0 K +
    MvPowerSeries.C q * MvPowerSeries.pderiv 1 K

/-- Truncation to total degree strictly less than n commutes with differentiation
if we keep one more degree before differentiating. -/
theorem trunc_formalDirectional (p q : ℝ) (K : ActionSeries) (n : ℕ) :
    MvPowerSeries.truncTotal n (formalDirectional p q K) =
      directional p q (MvPowerSeries.truncTotal (n+1) K) := by
  ext d
  simp only [directional, formalDirectional, MvPowerSeries.coeff_truncTotal_eq_ite,
    map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_pderiv, AddMonoidAlgebra.coeff_add,
    add_apply, coeff_C_mul,
    coeff_pderiv, Finsupp.degree_single, Nat.add_lt_add_iff_right]
  by_cases hd : d.degree < n <;> simp [hd]

/-- Every formal extension with the specified Taylor coefficients has a frequency
map with no nontrivial constant annihilator. The series need not converge. -/
theorem Nondegenerate6.no_formal_annihilator {ω : Fin 2 → ℝ} {Z₄ Z₆ : ActionPoly}
    (h : Nondegenerate6 ω Z₄ Z₆) (K : ActionSeries)
    (hK : MvPowerSeries.truncTotal 4 K = linearPart ω + Z₄ + Z₆)
    {p q : ℝ} (hz : formalDirectional p q K = 0) : p = 0 ∧ q = 0 := by
  apply h p q
  rw [← hK, ← trunc_formalDirectional p q K 3, hz, map_zero]

/-! ## Reading Taylor coefficients on rays -/

def rayPoly (P : CartPoly) (s : Coord → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval s (homogeneousComponent k P)) * Polynomial.X ^ k

theorem eval_rayPoly (P : CartPoly) (s : Coord → ℝ) (t : ℝ) :
    eval (t • s) P = (rayPoly P s).eval t := by
  rw [rayPoly, Polynomial.eval_finsetSum]
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(homogeneousComponent_isHomogeneous k P).eval_smul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

/-- Evaluating the degree-n homogeneous component of P at s gives exactly
the coefficient of t^n in P(t s). -/
theorem eval_component_of_ray (P : CartPoly) (s : Coord → ℝ) (p : Polynomial ℝ)
    (h : ∀ t : ℝ, eval (t • s) P = p.eval t) (n : ℕ) :
    eval s (homogeneousComponent n P) = p.coeff n := by
  have hp : p = rayPoly P s :=
    Polynomial.funext fun t => (h t).symm.trans (eval_rayPoly P s t)
  rw [hp, rayPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro k _ hk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]
  · intro hn
    have ht : P.totalDegree < n := by simpa [Finset.mem_range] using hn
    simp [homogeneousComponent_eq_zero n P ht]

private theorem polynomial_derivs (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => p.eval t) =
      (fun t => (Polynomial.derivative^[n] p).eval t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext t
    exact (Polynomial.hasDerivAt _ t).deriv

/-- Every component used in the certificate is the actual directional Taylor
coefficient of H, along every line through the origin of the given phase space. -/
theorem taylor_coefficient {P : CartPoly} {H : PhasePoint 2 → ℝ}
    (h : ∀ x, eval (coordinates x) P = H x) (x : PhasePoint 2) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => H (t • x)) 0 =
      (n.factorial : ℝ) * eval (coordinates x) (homogeneousComponent n P) := by
  have ht : (fun t : ℝ => H (t • x)) = (fun t => (rayPoly P (coordinates x)).eval t) := by
    funext t
    have hs : coordinates (t • x) = t • coordinates x := by
      funext k
      simp [coordinates, apply_ite (fun a : ℝ => t * a)]
    rw [← h, hs, eval_rayPoly]
  simp only [ht, polynomial_derivs, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  rw [eval_component_of_ray P (coordinates x) _ (eval_rayPoly P _) n]

/-- Polar parametrization includes both axes, so it detects polynomial equalities. -/
theorem polar_ext {P Q : CartPoly}
    (h : ∀ r θ : Fin 2 → ℝ, eval (polar r θ) P = eval (polar r θ) Q) : P = Q := by
  apply MvPolynomial.funext
  intro s
  let z (i : Fin 2) : ℂ := (s (i,false) : ℂ) - Complex.I * s (i,true)
  have hs : polar (fun i => ‖z i‖) (fun i => Complex.arg (z i)) = s := by
    funext k
    rcases k with ⟨i, b⟩
    cases b <;> simp [polar, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
  rw [← hs]
  apply h

theorem eval_inActions (s : Coord → ℝ) (Z : ActionPoly) :
    eval s (inActions Z) = eval (fun j => eval s (actionPoly j)) Z := by
  induction Z using MvPolynomial.induction_on with
  | C b => simp [inActions, algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, map_mul, hP, map_mul, eval_X]
    simp [inActions]

theorem eval_action_coordinates (x : PhasePoint 2) (j : Fin 2) :
    eval (coordinates x) (actionPoly j) = act (x j) := by
  simp [coordinates, actionPoly, act]
  ring

theorem eval_inActions_coordinates (x : PhasePoint 2) (Z : ActionPoly) :
    eval (coordinates x) (inActions Z) = eval (fun i => act (x i)) Z := by
  simp only [eval_inActions, eval_action_coordinates]

theorem eval_inActions_polar (r θ : Fin 2 → ℝ) (Z : ActionPoly) :
    eval (polar r θ) (inActions Z) = eval ![r 0 ^ 2 / 2, r 1 ^ 2 / 2] Z := by
  rw [eval_inActions]
  have h : (fun j => eval (polar r θ) (actionPoly j)) = ![r 0 ^ 2 / 2, r 1 ^ 2 / 2] := by
    funext j
    rw [eval_actionPoly]
    fin_cases j <;> rfl
  rw [h]

/-! ## Verification by the formal Cartesian Lie series

A coefficient of index n has Cartesian degree 2(n+1). Since one partial
derivative is taken in each argument, the bracket adds indices. In particular
each coefficient of the exponential is a finite sum.
-/

theorem homogeneous_pderiv {σ : Type} {P : MvPolynomial σ ℝ} {n : ℕ}
    (hP : P.IsHomogeneous (n+1)) (j : σ) : (pderiv j P).IsHomogeneous n := by
  intro d hd
  rw [coeff_pderiv] at hd
  have he := hP (left_ne_zero_of_mul hd)
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, map_add, Finsupp.degree_single] at he
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact Nat.succ.inj he

def CartGraded (K : ℕ → CartPoly) : Prop :=
  ∀ n, (K n).IsHomogeneous (2*(n+1))

def parts (P : CartPoly) (n : ℕ) : CartPoly := homogeneousComponent (2*(n+1)) P

theorem parts_graded (P : CartPoly) : CartGraded (parts P) :=
  fun n => homogeneousComponent_isHomogeneous (2*(n+1)) P

theorem poisson_homogeneous {P Q : CartPoly} {m n : ℕ}
    (hp : P.IsHomogeneous (2*(m+1))) (hq : Q.IsHomogeneous (2*(n+1))) :
    (poisson P Q).IsHomogeneous (2*(m+n+1)) := by
  rw [show 2*(m+1) = (2*m+1)+1 by omega] at hp
  rw [show 2*(n+1) = (2*n+1)+1 by omega] at hq
  rw [show 2*(m+n+1) = (2*m+1)+(2*n+1) by omega]
  have hm (i j : Coord) := (homogeneous_pderiv hp i).mul (homogeneous_pderiv hq j)
  exact (((hm _ _).sub (hm _ _)).add (hm _ _)).sub (hm _ _)

def cartAd (U P : CartPoly) : ℕ → CartPoly
  | 0 => P
  | k+1 => poisson U (cartAd U P k)

theorem cartAd_homogeneous {U P : CartPoly} {d n : ℕ}
    (hu : U.IsHomogeneous (2*(d+1))) (hp : P.IsHomogeneous (2*(n+1))) (k : ℕ) :
    (cartAd U P k).IsHomogeneous (2*(k*d+n+1)) := by
  induction k with
  | zero => simpa [cartAd] using hp
  | succ k ih =>
    rw [cartAd, Nat.succ_mul k d, show k*d+d+n+1 = d+(k*d+n)+1 by omega]
    exact poisson_homogeneous hu ih

/-- Formal exponential of the bracket with a homogeneous generator, d > 0. -/
def cartExp (d : ℕ) (U : CartPoly) (K : ℕ → CartPoly) (n : ℕ) : CartPoly :=
  ∑ k ∈ Finset.range (n/d+1), C ((k.factorial : ℝ)⁻¹) * cartAd U (K (n-k*d)) k

theorem cartExp_graded {U : CartPoly} {d : ℕ} {K : ℕ → CartPoly} (hd : 0 < d)
    (hu : U.IsHomogeneous (2*(d+1))) (hk : CartGraded K) : CartGraded (cartExp d U K) := by
  intro n
  apply IsHomogeneous.sum
  intro k hk'
  have hle := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hk'))
  have h := cartAd_homogeneous hu (hk (n-k*d)) k
  rw [Nat.add_sub_of_le hle] at h
  exact h.C_mul _

theorem cartExp_of_lt {n d : ℕ} (h : n < d) (U : CartPoly) (K : ℕ → CartPoly) :
    cartExp d U K n = K n := by
  simp [cartExp, Nat.div_eq_of_lt h, cartAd]

def transformed (P U V : CartPoly) : ℕ → CartPoly :=
  cartExp 2 V (cartExp 1 U (parts P))

theorem transformed_graded (P : CartPoly) {U V : CartPoly}
    (hu : U.IsHomogeneous 4) (hv : V.IsHomogeneous 6) :
    CartGraded (transformed P U V) :=
  cartExp_graded (by decide : 0 < 2) hv
    (cartExp_graded (by decide : 0 < 1) hu (parts_graded P))

theorem transformed_two (P U V : CartPoly) :
    transformed P U V 0 = homogeneousComponent 2 P := by
  rw [transformed, cartExp_of_lt (by decide : 0 < 2), cartExp_of_lt (by decide : 0 < 1)]
  rfl

theorem transformed_four (P U V : CartPoly) : transformed P U V 1 = cartLie4 P U := by
  rw [transformed, cartExp_of_lt (by decide : 1 < 2)]
  norm_num [cartExp, parts, cartAd, Finset.sum_range_succ, Nat.factorial, cartLie4]

theorem transformed_six (P U V : CartPoly) : transformed P U V 2 = cartLie6 P U V := by
  norm_num [transformed, cartExp, parts, cartAd, Finset.sum_range_succ, Nat.factorial, cartLie6]

/-- The short bracket identities in the definition are equivalent to taking
the first three terms of the two full formal Lie exponentials. -/
theorem birkhoff6_iff_transformed (H : PhasePoint 2 → ℝ) (ω : Fin 2 → ℝ) (Z₄ Z₆ : ActionPoly) :
    Birkhoff6 H ω Z₄ Z₆ ↔
    Nonresonant ω ∧ Z₄.IsHomogeneous 2 ∧ Z₆.IsHomogeneous 3 ∧
    ∃ P U V : CartPoly,
      (∀ x, eval (coordinates x) P = H x) ∧
      homogeneousComponent 0 P = 0 ∧ (∀ n, homogeneousComponent (2*n+1) P = 0) ∧
      U.IsHomogeneous 4 ∧ V.IsHomogeneous 6 ∧ CartGraded (transformed P U V) ∧
      transformed P U V 0 = inActions (linearPart ω) ∧
      transformed P U V 1 = inActions Z₄ ∧ transformed P U V 2 = inActions Z₆ := by
  simp only [Birkhoff6, transformed_two, transformed_four, transformed_six]
  constructor
  · rintro ⟨hn, h₄, h₆, P, U, V, hH, h₀, he, h₂, hu, hv, hc₄, hc₆⟩
    exact ⟨hn, h₄, h₆, P, U, V, hH, h₀, he, hu, hv, transformed_graded P hu hv, h₂, hc₄, hc₆⟩
  · rintro ⟨hn, h₄, h₆, P, U, V, hH, h₀, he, hu, hv, _, h₂, hc₄, hc₆⟩
    exact ⟨hn, h₄, h₆, P, U, V, hH, h₀, he, h₂, hu, hv, hc₄, hc₆⟩

/-! ## The two Hamiltonians and their actual Taylor coefficients -/

def completionCoeff (c : Bool) : ℝ := if c then 1 else 0

theorem eval_factor_coordinates (x : PhasePoint 2) (j : Fin 2) :
    eval (coordinates x) (factorPoly j) = Elliptic.factor (x j) := by
  simp [coordinates, factorPoly, actionPoly, sinPoly, cosPoly, Elliptic.factor, act]
  ring

theorem eval_L_coordinates (x : PhasePoint 2) (a : ℝ) :
    eval (coordinates x) (LPoly a) = a * act (x 0) - act (x 1) := by
  simp [LPoly, eval_action_coordinates]

/-- Equality on all of phase space, prior to any truncation or change of coordinates. -/
theorem represents_two (a : ℝ) (c : Bool) (x : PhasePoint 2) :
    eval (coordinates x) (originalPoly a (completionCoeff c)) = two a c x := by
  cases c <;> simp [originalPoly, eval_factor_coordinates, eval_action_coordinates,
    eval_L_coordinates, completionCoeff, two, weight]
  ring

theorem component_original (a δ : ℝ) (r θ : Fin 2 → ℝ) (n : ℕ) :
    eval (polar r θ) (homogeneousComponent n (originalPoly a δ)) =
      homogeneous a δ n (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) :=
  eval_component_of_ray _ _ _ (eval_scaled_cartesian r θ a δ) n

theorem component_original_zero (a δ : ℝ) :
    homogeneousComponent 0 (originalPoly a δ) = 0 := by
  apply polar_ext
  intro r θ
  rw [component_original, map_zero]
  exact (cartesian_even _ 0).trans (scaledTwo_coeffs a δ _ _ _ _).1

theorem component_original_odd (a δ : ℝ) (n : ℕ) :
    homogeneousComponent (2*n+1) (originalPoly a δ) = 0 := by
  apply polar_ext
  intro r θ
  rw [component_original, (homogeneous_two a δ).2.2.2 n, map_zero]
  rfl

theorem component_original_two (a δ : ℝ) :
    homogeneousComponent 2 (originalPoly a δ) = LPoly a := by
  apply polar_ext
  intro r θ
  rw [component_original, (homogeneous_two a δ).1, eval_LPoly]
  rfl

def FPoly : CartPoly := C 2 * (sinPoly 0 + sinPoly 1)

theorem eval_FPoly (r θ : Fin 2 → ℝ) :
    eval (polar r θ) FPoly = F (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  simp [FPoly, eval_sinPoly, F]

theorem component_original_four (a δ : ℝ) :
    homogeneousComponent 4 (originalPoly a δ) =
      LPoly a * FPoly + C δ * LPoly a ^ 2 := by
  apply polar_ext
  intro r θ
  rw [component_original, (homogeneous_two a δ).2.1]
  simp [eval_LPoly, eval_FPoly, H4, LF]

theorem eval_component_original_six (a δ : ℝ) (r θ : Fin 2 → ℝ) :
    eval (polar r θ) (homogeneousComponent 6 (originalPoly a δ)) =
      H6 a δ (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  rw [component_original, (homogeneous_two a δ).2.2.1]

/-! ## The action polynomials of the family -/

def twoZ4 (a : ℝ) (c : Bool) : ActionPoly :=
  C (completionCoeff c) * (linearPart ![a,-1])^2

def twoZ6 (a : ℝ) (c : Bool) : ActionPoly :=
  (linearPart ![a,-1])^2 *
    (C (-2) * (C (1/a) * X 0 - X 1) +
      C (7 * completionCoeff c) * (C a * X 0 + X 1))

theorem linearPart_homogeneous (ω : Fin 2 → ℝ) : (linearPart ω).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X (ω 0) (0 : Fin 2)).add (isHomogeneous_C_mul_X (ω 1) 1)

theorem twoZ4_homogeneous (a : ℝ) (c : Bool) : (twoZ4 a c).IsHomogeneous 2 :=
  ((linearPart_homogeneous ![a,-1]).pow 2).C_mul _

theorem twoZ6_homogeneous (a : ℝ) (c : Bool) : (twoZ6 a c).IsHomogeneous 3 :=
  ((linearPart_homogeneous ![a,-1]).pow 2).mul
    ((((isHomogeneous_C_mul_X (1/a) (0 : Fin 2)).sub (isHomogeneous_X ℝ 1)).C_mul (-2)).add
      (((isHomogeneous_C_mul_X a 0).add (isHomogeneous_X ℝ 1)).C_mul (7 * completionCoeff c)))

theorem eval_linearPart_pair (a x y : ℝ) : eval ![x,y] (linearPart ![a,-1]) = L a x y := by
  simp [linearPart, L, sub_eq_add_neg]

theorem eval_twoZ4 (a : ℝ) (c : Bool) (x y : ℝ) :
    eval ![x,y] (twoZ4 a c) = completionCoeff c * L a x y ^ 2 := by
  rw [twoZ4, map_mul, eval_C, map_pow, eval_linearPart_pair]

theorem eval_twoZ6 (a : ℝ) (c : Bool) (x y : ℝ) :
    eval ![x,y] (twoZ6 a c) = Z6 a (completionCoeff c) x y := by
  simp only [twoZ6, map_mul, map_add, map_sub, map_pow, eval_linearPart_pair, eval_C, eval_X]
  simp [Z6, M, div_eq_mul_inv, mul_comm]

theorem inActions_linearPart_pair (a : ℝ) :
    inActions (linearPart ![a,-1]) = LPoly a := by
  apply polar_ext
  intro r θ
  rw [eval_inActions_polar, eval_linearPart_pair, eval_LPoly]

theorem two_nondegenerate6 {a : ℝ} (ha : 0 < a) (c : Bool)
    (hne : a^2 ≠ 1 / (1 + 7*completionCoeff c)) :
    Nondegenerate6 ![a,-1] (twoZ4 a c) (twoZ6 a c) := by
  intro p q h
  apply normalForm_nondegenerate ha hne
  unfold normalForm
  intro x y
  have he := congrArg (eval ![x,y]) h
  rw [eval_directional, map_zero] at he
  simpa only [map_add, eval_linearPart_pair, eval_twoZ4, eval_twoZ6] using he

/-! ## Formal Poisson calculations -/

theorem poisson_self (P : CartPoly) : poisson P P = 0 := by
  unfold poisson
  ring

theorem poisson_mul_left (P Q R : CartPoly) :
    poisson (P*Q) R = P * poisson Q R + Q * poisson P R := by
  simp only [poisson, pderiv_mul]
  ring

theorem poisson_mul_right (P Q R : CartPoly) :
    poisson P (Q*R) = Q * poisson P R + R * poisson P Q := by
  simp only [poisson, pderiv_mul]
  ring

theorem poisson_add_right (P Q R : CartPoly) :
    poisson P (Q+R) = poisson P Q + poisson P R := by
  simp only [poisson, map_add]
  ring

theorem poisson_C_mul_right (P : CartPoly) (b : ℝ) (Q : CartPoly) :
    poisson P (C b * Q) = C b * poisson P Q := by
  simp only [poisson, pderiv_C_mul]
  ring

theorem poisson_neg_right (P Q : CartPoly) : poisson P (-Q) = -poisson P Q := by
  simp only [poisson, map_neg]
  ring

theorem poisson_G_L {a : ℝ} (ha : 0 < a) : poisson (GPoly a) (LPoly a) = -FPoly := by
  apply MvPolynomial.funext
  intro s
  simp [poisson, GPoly, LPoly, FPoly, cosPoly, actionPoly, sinPoly]
  field_simp
  ring

theorem poisson_G_F (a : ℝ) : poisson (GPoly a) FPoly =
    -4 * (C (1/a) * actionPoly 0 - actionPoly 1) := by
  apply MvPolynomial.funext
  intro s
  simp [poisson, GPoly, FPoly, cosPoly, actionPoly, sinPoly]
  ring

theorem poisson_L_F (a : ℝ) : poisson (LPoly a) FPoly =
    -4 * (C a * cosPoly 0 - cosPoly 1) := by
  apply MvPolynomial.funext
  intro s
  simp [poisson, LPoly, FPoly, cosPoly, actionPoly, sinPoly]
  ring

theorem poisson_chi_L {a : ℝ} (ha : 0 < a) :
    poisson (chiPoly a) (LPoly a) = -(LPoly a * FPoly) := by
  rw [chiPoly, poisson_mul_left, poisson_G_L ha, poisson_self]
  ring

theorem poisson_chi_Lsq {a : ℝ} (ha : 0 < a) :
    poisson (chiPoly a) (LPoly a ^ 2) = -2 * LPoly a ^ 2 * FPoly := by
  rw [sq, poisson_mul_right, poisson_chi_L ha]
  ring

theorem poisson_chi_LF (a : ℝ) :
    poisson (chiPoly a) (LPoly a * FPoly) =
      LPoly a ^ 2 * poisson (GPoly a) FPoly +
      LPoly a * (GPoly a * poisson (LPoly a) FPoly + FPoly * poisson (GPoly a) (LPoly a)) := by
  rw [chiPoly, poisson_mul_right, poisson_mul_left, poisson_mul_left, poisson_self]
  ring

/-- Both coordinate descriptions give exactly the same first Lie bracket with LF. -/
theorem eval_poisson_chi_LF {a : ℝ} (ha : 0 < a) (r θ : Fin 2 → ℝ) :
    eval (polar r θ) (poisson (chiPoly a) (LPoly a * FPoly)) =
      bracket (chi a) (LF a) (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  rw [poisson_chi_LF, poisson_G_F, poisson_L_F, poisson_G_L ha, bracket_chi_LF,
    bracket_G_F, bracket_L_F, bracket_G_L ha]
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, eval_C, eval_LPoly, eval_GPoly,
    eval_FPoly, eval_actionPoly, eval_cosPoly, map_ofNat]
  ring

theorem cartLie4_two {a : ℝ} (ha : 0 < a) (c : Bool) :
    cartLie4 (originalPoly a (completionCoeff c)) (chiPoly a) = inActions (twoZ4 a c) := by
  rw [cartLie4, component_original_four, component_original_two, poisson_chi_L ha]
  rw [twoZ4, map_mul, map_pow, inActions_linearPart_pair]
  have hc (b : ℝ) : inActions (C b) = C b := by simp [inActions, algebraMap_eq]
  rw [hc]
  ring

theorem poisson_add_left (P Q R : CartPoly) :
    poisson (P+Q) R = poisson P R + poisson Q R := by
  simp only [poisson, map_add]
  ring

theorem poisson_sub_left (P Q R : CartPoly) :
    poisson (P-Q) R = poisson P R - poisson Q R := by
  simp only [poisson, map_sub]
  ring

theorem poisson_neg_left (P Q : CartPoly) : poisson (-P) Q = -poisson P Q := by
  simp only [poisson, map_neg]
  ring

theorem poisson_C_left (b : ℝ) (P : CartPoly) : poisson (C b) P = 0 := by
  simp [poisson]

theorem poisson_sq_self (P : CartPoly) : poisson (P^2) P = 0 := by
  rw [sq, poisson_mul_left, poisson_self]
  ring

theorem poisson_action_L (j : Fin 2) (a : ℝ) : poisson (actionPoly j) (LPoly a) = 0 := by
  apply MvPolynomial.funext
  intro s
  fin_cases j <;> simp [poisson, actionPoly, LPoly] <;> ring

theorem poisson_sin_L (j : Fin 2) (a : ℝ) :
    poisson (sinPoly j) (LPoly a) = 2 * C (![a,-1] j) * cosPoly j := by
  apply MvPolynomial.funext
  intro s
  fin_cases j <;> simp [poisson, actionPoly, sinPoly, cosPoly, LPoly] <;> ring

theorem poisson_cos_L (j : Fin 2) (a : ℝ) :
    poisson (cosPoly j) (LPoly a) = -2 * C (![a,-1] j) * sinPoly j := by
  apply MvPolynomial.funext
  intro s
  fin_cases j <;> simp [poisson, actionPoly, sinPoly, cosPoly, LPoly] <;> ring

theorem eval_poisson_eta_L {a : ℝ} (ha : 0 < a) (hres : a^2 ≠ 1)
    (δ : ℝ) (r θ : Fin 2 → ℝ) :
    eval (polar r θ) (poisson (etaPoly a δ) (LPoly a)) =
      bracket (eta a δ) (H2 a) (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1) := by
  rw [bracket_eta_L ha hres]
  simp only [etaPoly, poisson_sub_left, poisson_add_left, poisson_mul_left,
    poisson_neg_left, poisson_C_left, poisson_sq_self, poisson_self, poisson_G_L ha,
    poisson_sin_L, poisson_cos_L, poisson_action_L, mul_zero, neg_zero, add_zero]
  simp [eval_LPoly, eval_FPoly, eval_cosPoly, eval_sinPoly, eval_actionPoly, oscillation, F]
  have hn := sub_ne_zero.mpr hres
  field_simp
  ring

theorem cartLie6_two {a : ℝ} (ha : 0 < a) (hres : a^2 ≠ 1) (c : Bool) :
    cartLie6 (originalPoly a (completionCoeff c)) (chiPoly a)
      (etaPoly a (completionCoeff c)) = inActions (twoZ6 a c) := by
  apply polar_ext
  intro r θ
  rw [cartLie6, component_original_four, component_original_two, poisson_chi_L ha,
    poisson_neg_right, poisson_add_right, poisson_C_mul_right, poisson_chi_Lsq ha,
    eval_inActions_polar, eval_twoZ6]
  simp only [map_mul, map_add, map_neg, map_pow, map_ofNat, eval_C, eval_component_original_six,
    eval_poisson_chi_LF ha, eval_poisson_eta_L ha hres, eval_LPoly, eval_FPoly]
  have h := normalized_six ha hres (completionCoeff c)
    (r 0 ^ 2 / 2) (r 1 ^ 2 / 2) (θ 0) (θ 1)
  rw [lieSix_reduced ha, bracket_chi_Lsq ha] at h
  linear_combination h

theorem pair_sq_ne_one {a : ℝ} (ha : 0 < a) (hn : Nonresonant ![a,-1]) : a^2 ≠ 1 := by
  intro he
  have h : a = 1 := by nlinarith
  have hk : (![1,1] : Fin 2 → ℤ) = 0 := hn _ (by simp [Fin.sum_univ_two, h])
  have := congrFun hk 0
  norm_num at this

/-- Exact finite Birkhoff relation for both cases, with full nonresonance supplied
by the caller. No nondegeneracy assumption is needed for the normalization. -/
theorem two_birkhoff6 {a : ℝ} (ha : 0 < a) (hn : Nonresonant ![a,-1]) (c : Bool) :
    Birkhoff6 (two a c) ![a,-1] (twoZ4 a c) (twoZ6 a c) := by
  refine ⟨hn, twoZ4_homogeneous a c, twoZ6_homogeneous a c,
    originalPoly a (completionCoeff c), chiPoly a, etaPoly a (completionCoeff c),
    represents_two a c, component_original_zero _ _, component_original_odd _ _, ?_,
    chiPoly_homogeneous a, etaPoly_homogeneous _ _, cartLie4_two ha c,
    cartLie6_two ha (pair_sq_ne_one ha hn) c⟩
  rw [component_original_two, inActions_linearPart_pair]

/-- The finite normal form and the independent frequency test together. -/
theorem two_certificate {a : ℝ} (ha : 0 < a) (hn : Nonresonant ![a,-1]) (c : Bool)
    (hne : a^2 ≠ 1 / (1 + 7*completionCoeff c)) :
    Birkhoff6 (two a c) ![a,-1] (twoZ4 a c) (twoZ6 a c) ∧
    Nondegenerate6 ![a,-1] (twoZ4 a c) (twoZ6 a c) :=
  ⟨two_birkhoff6 ha hn c, two_nondegenerate6 ha c hne⟩

/-- Convenient form when the two exceptional squares have been excluded together. -/
theorem two_certificate_of_exclusions {a : ℝ} (ha : 0 < a) (hn : Nonresonant ![a,-1])
    (c : Bool) (he : a^2 ≠ 1 ∧ a^2 ≠ 1 / 8) :
    Birkhoff6 (two a c) ![a,-1] (twoZ4 a c) (twoZ6 a c) ∧
    Nondegenerate6 ![a,-1] (twoZ4 a c) (twoZ6 a c) := by
  apply two_certificate ha hn
  cases c
  · simpa [completionCoeff] using he.1
  · norm_num [completionCoeff]
    exact he.2

theorem two_taylor_coefficient (a : ℝ) (c : Bool) (x : PhasePoint 2) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => two a c (t • x)) 0 =
      (n.factorial : ℝ) * eval (coordinates x)
        (homogeneousComponent n (originalPoly a (completionCoeff c))) :=
  taylor_coefficient (represents_two a c) x n

end Elliptic.Normal
