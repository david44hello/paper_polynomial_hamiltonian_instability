module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
@[expose] public section
noncomputable section
namespace Elliptic

/-- Each coordinate is a canonical pair (position, momentum). -/
abbrev PhasePoint (n : ℕ) := Fin n → ℝ × ℝ

variable {n : ℕ}

def act (x : ℝ × ℝ) : ℝ := (x.1 ^ 2 + x.2 ^ 2) / 2

def factor (x : ℝ × ℝ) : ℝ :=
  1 + 2 * act x ^ 2 - 2 * x.1 * x.2 + act x * (x.1 ^ 2 - x.2 ^ 2)

def weight (complete : Bool) (u v : ℝ) : ℝ :=
  if complete then (1 + u + v)^7 else 0

def two (a : ℝ) (complete : Bool) (x : PhasePoint 2) : ℝ :=
  let u := a * act (x 0)
  let v := act (x 1)
  (u - v) * (factor (x 0) * factor (x 1)) + weight complete u v * (u - v)^2

def three (a b w : ℝ) (complete : Bool) (x : PhasePoint 3) : ℝ :=
  let u := a * act (x 0)
  let v := b * act (x 1)
  let L := (1 + |w| * act (x 2)) * u - v
  w * act (x 2) + L * (factor (x 0) * factor (x 1)) +
    (if complete then weight true u v else 1) * L^2

def radiusSq (x : PhasePoint n) := ∑ i, 2 * act (x i)

def field (H : PhasePoint n → ℝ) (x : PhasePoint n) : PhasePoint n := fun i =>
  (fderiv ℝ H x (Pi.single i (0,1)), -fderiv ℝ H x (Pi.single i (1,0)))

def Arc (H : PhasePoint n → ℝ) (x : ℝ → PhasePoint n) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (field H (x t)) (Set.Icc 0 T) t

def Excursions (H : PhasePoint n → ℝ) : Prop :=
  ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ (T : ℝ) (x : ℝ → PhasePoint n), 0 < T ∧ Arc H x T ∧
    radiusSq (x 0) < ε^2 ∧ R^2 < radiusSq (x T)

def Stable (H : PhasePoint n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (T : ℝ) (x : ℝ → PhasePoint n),
    0 < T → Arc H x T → radiusSq (x 0) < δ^2 → radiusSq (x T) < ε^2

def CompleteFlow (H : PhasePoint n → ℝ) : Prop :=
  ∀ x₀ : PhasePoint n, ∃ x : ℝ → PhasePoint n, x 0 = x₀ ∧ ∀ t, HasDerivAt x (field H (x t)) t

def Exceptional (a : ℝ) : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ 0 < q ∧ ∃ p : ℤ,
    |(q:ℝ)*a-p| < Real.exp (-D*q)

def Nonresonant (ω : Fin n → ℝ) : Prop :=
  ∀ k : Fin n → ℤ, (∑ i, (k i : ℝ) * ω i) = 0 → k = 0

/-- The derivative at zero is a sum of planar rotation generators with
signed frequencies. Nonresonance excludes zero frequencies in applications. -/
def EllipticAtZero (H : PhasePoint n → ℝ) (ω : Fin n → ℝ) : Prop :=
  field H 0 = 0 ∧ DifferentiableAt ℝ (field H) 0 ∧
    ∀ v i, fderiv ℝ (field H) 0 v i = (ω i * (v i).2, -ω i * (v i).1)

end Elliptic

namespace Elliptic

/-- For irrational a and positive q each term in the limsup of Theorem 1.1(a) is finite.
When qa is an integer Lean assigns zero to this expression. Only positive
indices enter the limiting criterion for irrational ratios. -/
def logApproxRate (a : ℝ) (q : ℕ) : ℝ :=
  1 / (q : ℝ) * Real.log (1 / Metric.infDist ((q : ℝ) * a) (Set.range ((↑) : ℤ → ℝ)))

/-- Cartesian polynomials, with `false` for position and `true` for momentum. -/
abbrev PhasePoly (n : ℕ) := MvPolynomial (Fin n × Bool) ℝ

variable {n : ℕ}

/-- The assignment of the polynomial variables at a phase point. -/
def phaseCoords (x : PhasePoint n) (k : Fin n × Bool) : ℝ :=
  if k.2 then (x k.1).2 else (x k.1).1

def PolynomialOfDegree {n : ℕ} (H : PhasePoint n → ℝ) (m : ℕ) : Prop :=
  ∃ p : PhasePoly n, (∀ x, MvPolynomial.eval (phaseCoords x) p = H x) ∧ p.totalDegree = m

namespace Diophantine
open Real

/-- The signed frequency vector, for use with integer modes indexed by `Fin 3`. -/
def frequency : Fin 3 → ℝ := ![√2, -1, √3]

end Diophantine

namespace Rational

/-- The canonical one-form ∑ pᵢ dqᵢ evaluated at a tangent vector. -/
def liouville (x v : PhasePoint n) : ℝ := ∑ i, (x i).2 * (v i).1

/-- The symplectic form ∑ dqᵢ ∧ dpᵢ. -/
def symplectic (u v : PhasePoint n) : ℝ :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

open MvPolynomial

/-- Variable (i,0) is the position of pair i and (i,1) is its momentum. -/
abbrev Var := Fin 3 × Fin 2

def coords (x : PhasePoint 3) (j : Var) : ℝ :=
  if j.2 = 0 then (x j.1).1 else (x j.1).2

/-- In `threePoly`, the values 2, 1 and 3 of `d` are the squared frequency magnitudes. -/
def actionPoly (d : ℚ) (i : Fin 3) : MvPolynomial Var ℚ :=
  C (1/2) * (C d * X (i, 0)^2 + X (i, 1)^2)

/-- Group the quartic terms as twice the weighted action times q². -/
def factorPoly (d : ℚ) (i : Fin 3) : MvPolynomial Var ℚ :=
  (1 - C 2 * (X (i, 0) * X (i, 1))) + C 2 * X (i, 0)^2 * actionPoly d i

def linearPoly : MvPolynomial Var ℚ :=
  (1 + actionPoly 3 2) * actionPoly 2 0 - actionPoly 1 1

/-- The six-variable rational polynomial of §2, for the original flow. -/
def threePoly : MvPolynomial Var ℚ :=
  actionPoly 3 2 + linearPoly * (factorPoly 2 0 * factorPoly 1 1) + linearPoly^2

end Rational

namespace KAM

open Filter MeasureTheory Asymptotics
open scoped Topology

/-- Angles are measured in radians. We use the same real vector space for
actions, angles on the universal cover, tangent vectors and frequencies. -/
abbrev Coordinates (n : ℕ) := Fin n → ℝ

def actions (x : PhasePoint n) : Coordinates n := fun i => act (x i)

/-- The standard symplectic form in the ordering of `PhasePoint`. -/
def symplectic (u v : PhasePoint n) : ℝ :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- The lift descends to an injective map on (ℝ / 2πℤ)ⁿ. Injectivity of
the differential gives an immersion. Since the torus is compact, this
is an embedding. Isotropy in this dimension is the Lagrangian condition. -/
structure AnalyticTorusLift (K : Coordinates n → PhasePoint n) : Prop where
  analytic : ∀ θ, AnalyticAt ℝ K θ
  fibers : ∀ θ φ, K θ = K φ ↔
    ∃ k : Fin n → ℤ, ∀ i, θ i - φ i = 2 * Real.pi * (k i : ℝ)
  immersion : ∀ θ, Function.Injective (fderiv ℝ K θ)
  lagrangian : ∀ θ u v, symplectic (fderiv ℝ K θ u) (fderiv ℝ K θ v) = 0

/-- EFK (1.1), using the ℓ¹ norm on integer vectors. -/
def Diophantine (ω : Coordinates n) : Prop :=
  ∃ κ τ : ℝ, 0 < κ ∧ 0 < τ ∧ ∀ k : Fin n → ℤ, k ≠ 0 →
    κ / (∑ i, |(k i : ℝ)|) ^ τ ≤ |∑ i, (k i : ℝ) * ω i|

/-- The lifted trajectories follow the Cartesian Hamiltonian field
for all real times. This gives a conjugacy on an embedded torus when
combined with AnalyticTorusLift. -/
def Quasiperiodic (H : PhasePoint n → ℝ) (K : Coordinates n → PhasePoint n)
    (ω : Coordinates n) : Prop :=
  Nonresonant ω ∧ Diophantine ω ∧
    ∀ θ t, HasDerivAt (fun s : ℝ => K (θ + s • ω)) (field H (K (θ + t • ω))) t

def IsKAMTorus (H : PhasePoint n → ℝ) (K : Coordinates n → PhasePoint n) : Prop :=
  AnalyticTorusLift K ∧ ∃ ω, Quasiperiodic H K ω

/-- Union of whole analytic KAM tori contained in U. -/
def torusUnion (H : PhasePoint n → ℝ) (U : Set (PhasePoint n)) : Set (PhasePoint n) :=
  {x | ∃ K, IsKAMTorus H K ∧ Set.range K ⊆ U ∧ x ∈ Set.range K}

/-- Use outer measure of the uncovered part. This does not require
a measurability assumption on an arbitrary union of tori. -/
def DensityOneAtZero (S : Set (PhasePoint n)) : Prop :=
  Tendsto (fun r : ℝ => volume (Metric.ball 0 r \ S) / volume (Metric.ball (0 : PhasePoint n) r))
    (𝓝[>] 0) (𝓝 0)

def KAMStable (H : PhasePoint n → ℝ) : Prop :=
  ∀ U ∈ 𝓝 (0 : PhasePoint n), DensityOneAtZero (torusUnion H U)

abbrev ActionPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

def value (P : ActionPoly n) (I : Coordinates n) : ℝ := MvPolynomial.eval I P

/-- The diagonal quadratic Hamiltonian in real Cartesian coordinates. -/
def diagonalQuadratic (ω : Coordinates n) (x : PhasePoint n) : ℝ :=
  ∑ i, ω i * act (x i)

/-- For differentiable functions the canonical bracket has the convention {F,G} = dF(X_G).
The first entry of each pair is q and the second is p. -/
def cartesianBracket (F G : PhasePoint n → ℝ) (x : PhasePoint n) : ℝ :=
  ∑ i, (fderiv ℝ F x (Pi.single i (1, 0)) * fderiv ℝ G x (Pi.single i (0, 1)) -
    fderiv ℝ F x (Pi.single i (0, 1)) * fderiv ℝ G x (Pi.single i (1, 0)))

/-- False selects q and true selects p in the Cartesian polynomial ring. -/
def cartesianVars (x : PhasePoint n) (j : Fin n × Bool) : ℝ :=
  if j.2 then (x j.1).2 else (x j.1).1

/-- Representability by a polynomial with all monomials of total degree d. -/
def HomogeneousHamiltonian (d : ℕ) (F : PhasePoint n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n × Bool) ℝ, P.IsHomogeneous d ∧
    ∀ x, MvPolynomial.eval (cartesianVars x) P = F x

/-- Formal Birkhoff normalization through degree four for a Hamiltonian
with no cubic term. In exp({χ,·}) applied to H₂ + H₄, the sole correction
through degree four is {χ,H₂}. The first two lines bound the action degree by two
and specify the constant and linear parts. The remainder condition specifies the
actual Cartesian jet of H. There is no assumption of a convergent change
of coordinates or an infinite normal form. -/
def QuarticBNF (H : PhasePoint n → ℝ) (ω : Coordinates n) (P : ActionPoly n) : Prop :=
  P.totalDegree ≤ 2 ∧ value P 0 = 0 ∧
  (∀ v, fderiv ℝ (value P) 0 v = ∑ i, ω i * v i) ∧
  ∃ H₄ χ : PhasePoint n → ℝ, HomogeneousHamiltonian 4 H₄ ∧ HomogeneousHamiltonian 4 χ ∧
    (fun x => H x - (diagonalQuadratic ω x + H₄ x)) =O[𝓝 0] (fun x => ‖x‖ ^ 5) ∧
    ∀ x, diagonalQuadratic ω x + H₄ x + cartesianBracket χ (diagonalQuadratic ω) x =
      value P (actions x)

namespace ThreeNormal

/-- Matrix of the second derivative at zero in the standard action basis. -/
def actionHessian (P : ActionPoly n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun I => fderiv ℝ (value P) I (Pi.single i 1)) 0 (Pi.single j 1)

end ThreeNormal
end KAM

namespace Transport

variable (σ : Equiv.Perm (Fin n))

/-- Permute the physical canonical pairs, keeping each position and momentum together. -/
def change : PhasePoint n ≃L[ℝ] PhasePoint n where
  toFun x i := x (σ i)
  invFun x i := x (σ.symm i)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Transport

/-- The normal form can be computed in any order of the canonical pairs.
The action polynomial is returned in the original coordinate order. -/
def NonsingularActionHessian (H : PhasePoint 3 → ℝ) (ω : Fin 3 → ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (F : PhasePoint 3 → ℝ) (P : KAM.ActionPoly 3),
    H = F ∘ Transport.change σ ∧ KAM.QuarticBNF F (ω ∘ σ) P ∧
    (KAM.ThreeNormal.actionHessian (MvPolynomial.rename σ P)).det ≠ 0

namespace FormalSeries
open MvPolynomial

abbrev Cart (n : ℕ) := MvPolynomial (Fin n × Bool) ℝ
abbrev Act (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- The variables `(i,false)` and `(i,true)` represent qᵢ and pᵢ. -/
def actionPoly (i : Fin n) : Cart n :=
  C (1/2 : ℝ) * (X (i, false)^2 + X (i, true)^2)

def inActions (n : ℕ) : Act n →ₐ[ℝ] Cart n :=
  aeval (fun i : Fin n => actionPoly i)

/-- The Cartesian Poisson bracket on `n` canonical pairs. -/
def poisson (U P : Cart n) : Cart n :=
  ∑ i : Fin n,
    (pderiv (i, false) U * pderiv (i, true) P -
      pderiv (i, true) U * pderiv (i, false) P)

def Graded (K : ℕ → Cart n) : Prop :=
  ∀ j, (K j).IsHomogeneous (2*(j+1))

/-- Iterated Poisson bracket with a fixed generator. -/
def cartAd (U P : Cart n) : ℕ → Cart n
  | 0 => P
  | k+1 => poisson U (cartAd U P k)

/-- The coefficient of index `j` in the formal Lie exponential of a
homogeneous generator of positive index `d`. -/
def cartExp (d : ℕ) (U : Cart n) (K : ℕ → Cart n) (j : ℕ) : Cart n :=
  ∑ k ∈ Finset.range (j/d+1),
    C ((k.factorial : ℝ)⁻¹) * cartAd U (K (j-k*d)) k

/-- Stage `t` applies the generators of indices `1` through `t`, in
increasing order. Generators in the prescribed initial segment will
be chosen to vanish. -/
def lieStage (K U : ℕ → Cart n) : ℕ → ℕ → Cart n
  | 0 => K
  | t+1 => cartExp (t+1) (U (t+1)) (lieStage K U t)

/-- The coefficientwise formal limit of the successive Lie exponentials. -/
def lieSeries (K U : ℕ → Cart n) (j : ℕ) : Cart n :=
  lieStage K U j j

end FormalSeries

namespace BNF
open MvPolynomial FormalSeries

def linear (ω : Fin n → ℝ) : Act n := ∑ i, C (ω i) * X i

def parts (P : Cart n) (j : ℕ) := homogeneousComponent (2*(j+1)) P

/-- A full Birkhoff normalization of an even polynomial with zero constant
term, represented by homogeneous parts in
ascending degree. Each stage is an exponential of a Hamiltonian derivation.
Generators of degrees four and six may be supplied separately. All terms of
the resulting series must be functions of actions only. -/
def FormalForm (H : PhasePoint n → ℝ) (ω : Fin n → ℝ) (Z : ℕ → Act n) : Prop :=
  Z 0 = linear ω ∧ (∀ j, (Z j).IsHomogeneous (j+1)) ∧
  ∃ (P U V : Cart n) (G : ℕ → Cart n),
    (∀ x, eval (phaseCoords x) P = H x) ∧
    homogeneousComponent 0 P = 0 ∧ (∀ j, homogeneousComponent (2*j+1) P = 0) ∧
    homogeneousComponent 2 P = inActions n (linear ω) ∧
    U.IsHomogeneous 4 ∧ V.IsHomogeneous 6 ∧ Graded G ∧
    ∀ j, lieSeries (cartExp 2 V (cartExp 1 U (parts P))) G j = inActions n (Z j)

/-- The gradient of the full action series is killed formally by a constant
direction exactly when all its finite truncations are killed. -/
def Nondegenerate (Z : ℕ → Act n) : Prop :=
  ∀ v : Fin n → ℝ, (∀ m : ℕ, ∀ I : Fin n → ℝ,
    fderiv ℝ (KAM.value (∑ j ∈ Finset.range (m+1), Z j)) I v = 0) → v = 0

/-- Eliasson, Fayad and Krikorian, Theorem 1.4. We use the case of an
even polynomial at an elliptic equilibrium with formal normal form exhibited
by homogeneous Lie transformations. The conclusion is local density one.

The convention for the formal coordinate change is its pullback on
Hamiltonians. For the bracket used here exp(ad G) is the pullback for the
negative generator. Leibniz and Jacobi make this a formal symplectic
automorphism, with inverse exp(ad (-G)). The standard identification of
this representation with the formally exact changes in §3.2 of the cited
paper is part of the interpretation of the input. Stabilization and the
construction of all homogeneous terms are proved in this library. -/
def External : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (H : PhasePoint n → ℝ) (ω : Fin n → ℝ) (Z : ℕ → Act n),
    AnalyticAt ℝ H 0 → Nonresonant ω → FormalForm H ω Z → Nondegenerate Z →
    KAM.KAMStable H

end BNF

namespace Moser

open Set Filter Topology

abbrev SectionMap := ℝ × ℝ → ℝ × ℝ
abbrev ComplexMap := ℂ × ℂ → ℂ × ℂ

abbrev τ : ℝ := 2 * Real.pi

/-! ## The external input

Legoll, Luskin and Moeckel, arXiv:math/0511178v2, p. 7, (3.6)–(3.8)
and Theorem 3.1. Angles are lifts in radians. The two components of F
are the holomorphic extensions of f and g. -/

def embed (p : ℝ × ℝ) : ℂ × ℂ := (p.1, p.2)

/-- The actual intersection property for continuous graphs in U. -/
def Intersects (U : Set (ℝ × ℝ)) (P : SectionMap) : Prop :=
  ∀ ψ : ℝ → ℝ, Continuous ψ → Function.Periodic ψ τ →
    (∀ x, (x, ψ x) ∈ U) → ∃ x, (P (x, ψ x)).2 = ψ (P (x, ψ x)).1

/-- Equation (3.6). -/
def twist (γ : ℝ) (F : ComplexMap) : SectionMap := fun p =>
  (p.1 + γ * p.2 + (F (embed p)).1.re, p.2 + (F (embed p)).2.re)

/-- Analytic on D, with real values at the real points of D. Angular
periodicity is imposed on real pairs of points in D separated by one turn. -/
def Perturbation (D : Set (ℂ × ℂ)) (F : ComplexMap) : Prop :=
  AnalyticOnNhd ℂ F D ∧
  (∀ p : ℝ × ℝ, embed p ∈ D → (F (embed p)).1.im = 0 ∧ (F (embed p)).2.im = 0) ∧
  ∀ x y : ℝ, embed (x, y) ∈ D → embed (x + τ, y) ∈ D →
    F (embed (x + τ, y)) = F (embed (x, y))

/-- (3.8) with strict slack on the *sum* of two separate uniform bounds. -/
def SupSmall (D : Set (ℂ × ℂ)) (F : ComplexMap) (t : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b < t ∧
    ∀ z ∈ D, ‖(F z).1‖ ≤ a ∧ ‖(F z).2‖ ≤ b

/-- Equation (3.7). -/
def Diophantine (γ c μ y : ℝ) : Prop :=
  ∀ k l : ℤ, 0 < l → γ*c / (l : ℝ)^μ ≤ |(l : ℝ) * (γ*y / τ) - k|

/-- On a continuous periodic graph, the lifted circle homeomorphism and
its rotation number in turns, using the limit preceding (3.7). -/
def Rotation (P : SectionMap) (ψ : ℝ → ℝ) (ω : ℝ) : Prop :=
  ∃ T : ℝ ≃ₜ ℝ, (∀ x, T (x + τ) = T x + τ) ∧
    (∀ x, P (x, ψ x) = (T x, ψ (T x))) ∧
    ∀ x, Tendsto (fun n : ℕ => (T^[n] x - x) / (τ * n)) atTop (𝓝 ω)

/-- Theorem 3.1 on a connected open complex neighborhood of the real band,
invariant under real translations of the angular coordinate. We use a fixed
positive twist and a rotation strictly inside the interval. -/
def External : Prop :=
  ∀ (a b : ℝ) (D : Set (ℂ × ℂ)), b - a = 1 → IsOpen D → IsConnected D →
    (∀ x y : ℝ, y ∈ Icc a b → embed (x, y) ∈ D) →
    (∀ (z : ℂ × ℂ) (s : ℝ), (z.1 + s, z.2) ∈ D ↔ z ∈ D) →
    ∀ c μ ε γ : ℝ, 0 < c → 2 ≤ μ → 0 < ε → 0 < γ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : ComplexMap,
      Perturbation D F → Intersects (embed ⁻¹' D) (twist γ F) →
      SupSmall D F (δ * γ) →
      ∀ y₀ ∈ Ioo a b, ε ≤ min (y₀ - a) (b - y₀) → Diophantine γ c μ y₀ →
        ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Function.Periodic ψ τ ∧
          (∀ x, |ψ x - y₀| < ε) ∧
          Rotation (twist γ F) ψ (γ*y₀ / τ)

end Moser
end Elliptic

namespace Elliptic.Paper
open Set Filter MeasureTheory
open MvPolynomial Rational
open scoped ContDiff

/-- For positive irrational a with infinite limsup of log(1/dist(qa, ℤ))/q,
both families with frequencies (a, −1) have arbitrarily large finite
excursions. Such parameters form a residual null set in (0, ∞).
The second flow is complete for every a > 0. The first system conserves
both actions at zero energy. The second does so on the invariant branch
where the weighted actions coincide, a proper part of its zero level. -/
theorem unstable_two :
    (∀ a : ℝ, 0 < a → Irrational a →
      limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤ → ∀ c : Bool,
        PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
        Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
        Excursions (two a c) ∧ ¬Stable (two a c)) ∧
    ({a : Ioi (0 : ℝ) | Irrational a.val ∧
      limsup (fun q : ℕ => (logApproxRate a.val q : EReal)) atTop = ⊤} ∈
      residual (Ioi (0 : ℝ))) ∧
    ({a : {x : ℝ // 0 < x ∧ Irrational x} |
      limsup (fun q : ℕ => (logApproxRate a.val q : EReal)) atTop = ⊤} ∈
      residual {x : ℝ // 0 < x ∧ Irrational x}) ∧
    (∀ u v : ℝ, 0 < u → u < v → ∃ a ∈ Ioo u v, Irrational a ∧
      limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    volume {a : ℝ | 0 < a ∧ Irrational a ∧
      limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤} = 0 ∧
    (∀ a : ℝ, 0 < a → CompleteFlow (two a true)) ∧
    (∀ (a T : ℝ) (x : ℝ → PhasePoint 2), Arc (two a false) x T → two a false (x 0) = 0 →
      ∀ t ∈ Icc 0 T, ∀ i, act (x t i) = act (x 0 i)) ∧
    (∀ (a T : ℝ) (x : ℝ → PhasePoint 2), Arc (two a true) x T →
      a * act (x 0 0) = act (x 0 1) → ∀ t ∈ Icc 0 T, ∀ i, act (x t i) = act (x 0 i)) ∧
    (∀ a : ℝ, ∃ x : PhasePoint 2, two a true x = 0 ∧ a * act (x 0) ≠ act (x 1)) := by sorry

/-- Excursions and nonsingular action Hessian for any prescribed nonresonant
mixed-sign vector in three degrees of freedom, in the prescribed order,
with a complete variant. -/
theorem unstable_three (freq : Fin 3 → ℝ) (hn : Nonresonant freq)
    (hp : ∃ i, 0 < freq i) (hm : ∃ i, freq i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H freq ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H freq ∧ (c = true → CompleteFlow H) := by sorry

/-- A rational polynomial of degree twelve with arbitrarily large excursions,
obtained by symplectic rescaling of the system with Diophantine frequencies
√2, −1, √3 and nonsingular action Hessian. -/
theorem rational_realization :
    KAM.Diophantine Diophantine.frequency ∧ Nonresonant Diophantine.frequency ∧
    EllipticAtZero (three (Real.sqrt 2) 1 (Real.sqrt 3) false) Diophantine.frequency ∧
    NonsingularActionHessian (three (Real.sqrt 2) 1 (Real.sqrt 3) false) Diophantine.frequency ∧
    Rational.threePoly.totalDegree = 12 ∧
    (∃ S : PhasePoint 3 ≃L[ℝ] PhasePoint 3,
      (∀ x v, liouville (S x) (S v) = liouville x v) ∧
      (∀ u v, symplectic (S u) (S v) = symplectic u v) ∧
      ∀ x, MvPolynomial.aeval (Rational.coords x) Rational.threePoly =
        three (Real.sqrt 2) 1 (Real.sqrt 3) false (S x)) ∧
    Excursions (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by sorry

/-- Given EFK Theorem 1.4, both systems with frequencies (a, −1) have
excursions and local density one of analytic KAM tori at zero for positive
irrational a with limsup log(1/dist(qa, ℤ))/q infinite. -/
theorem simultaneous_two (efk : BNF.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (he : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤)
    (c : Bool) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
    Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
    Excursions (two a c) ∧ ¬Stable (two a c) ∧ KAM.KAMStable (two a c) ∧
    (c = true → CompleteFlow (two a c)) := by sorry

/-- Given EFK Theorem 1.4, every nonresonant mixed-sign vector in three
degrees of freedom admits a realization with nonsingular action Hessian,
excursions and local density one of analytic KAM tori at zero. -/
theorem simultaneous_three (efk : BNF.External) (freq : Fin 3 → ℝ)
    (hn : Nonresonant freq) (hp : ∃ i, 0 < freq i) (hm : ∃ i, freq i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H freq ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H freq ∧ KAM.KAMStable H ∧ (c = true → CompleteFlow H) := by sorry

/-- Given EFK Theorem 1.4, the degree-twelve rational example obtained by
symplectic rescaling at Diophantine frequencies √2, −1, √3 has both
arbitrarily large excursions and local density one of analytic KAM tori at zero. -/
theorem simultaneous_rational (efk : BNF.External) :
    KAM.Diophantine Diophantine.frequency ∧ Nonresonant Diophantine.frequency ∧
    EllipticAtZero (three (Real.sqrt 2) 1 (Real.sqrt 3) false) Diophantine.frequency ∧
    NonsingularActionHessian (three (Real.sqrt 2) 1 (Real.sqrt 3) false) Diophantine.frequency ∧
    Rational.threePoly.totalDegree = 12 ∧
    (∃ S : PhasePoint 3 ≃L[ℝ] PhasePoint 3,
      (∀ x v, liouville (S x) (S v) = liouville x v) ∧
      (∀ u v, symplectic (S u) (S v) = symplectic u v) ∧
      ∀ x, MvPolynomial.aeval (Rational.coords x) Rational.threePoly =
        three (Real.sqrt 2) 1 (Real.sqrt 3) false (S x)) ∧
    Excursions (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) ∧
    KAM.KAMStable (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by sorry

/-- Given Moser’s invariant curve theorem, both systems with frequencies
(a, −1) are stable for positive irrational a with finite limsup of
log(1/dist(qa, ℤ))/q. -/
theorem stable_two (moser : Moser.External) {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (c : Bool) (hf : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop ≠ ⊤) :
    Stable (two a c) := by sorry

/-- Given Moser’s invariant curve theorem, in either family with signed
frequencies (a, −1) and positive irrational a, instability and excursions
are each equivalent to limsup log(1/dist(qa, ℤ))/q being infinite. -/
theorem arithmetic_criterion (moser : Moser.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (c : Bool) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) := by sorry

/-- Fix a positive rate ν, actions 0 < u < v, a smooth coefficient nonnegative
on the quadrant and a compact interval of positive ratios. For reduced p/q
with q sufficiently large and error at most exp(-8Dq), first hitting and
tracking at energy exp(-4Dq) hold uniformly on the interval. -/
theorem uniform_hit {r rMax u v ν : ℝ} {c : ℝ × ℝ → ℝ}
    (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v) (hν : 0 < ν)
    (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ c x) :
    ∃ D > 0, ∃ C > 0, ∃ N : ℕ, 8 ≤ N ∧
    ∀ α ∈ Icc r rMax, ∀ p q : ℕ, N ≤ q → Nat.Coprime p q →
      |α - (p:ℝ)/q| ≤ Real.exp (-(8*D)*q) →
      let H := fun x : PhasePoint 2 =>
        let L := ν * (α * act (x 0) - act (x 1))
        L * (factor (x 0) * factor (x 1)) + c (act (x 0), act (x 1)) * L ^ 2
      ∃ (T : ℝ) (x : ℝ → PhasePoint 2), 0 < T ∧ Arc H x T ∧
        act (x 0 0) = u ∧ act (x T 0) = v ∧ (∀ t ∈ Ico 0 T, act (x t 0) < v) ∧
        ∀ t ∈ Icc 0 T, H (x t) = Real.exp (-(4*D)*q) ∧
          |act (x t 1) - α * act (x t 0)| ≤ C * Real.exp (-(4*D)*q) := by sorry

end Elliptic.Paper
