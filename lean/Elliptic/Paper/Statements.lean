module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Sharp
public import Elliptic.Endpoints
public import Elliptic.Rate
public import Elliptic.ZeroBranch

@[expose] public section
noncomputable section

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
    (∀ a : ℝ, ∃ x : PhasePoint 2, two a true x = 0 ∧ a * act (x 0) ≠ act (x 1)) := by
  refine ⟨?_, ?_, residual_log_rate, fun _ _ hu huv => exists_log_rate_between hu huv,
    null_log_rate, fun _ => two_complete, fun _ _ _ => Elliptic.two_zero_actions,
    fun _ _ _ => complete_linear_actions, complete_extra_zero⟩
  · intro a ha hi he c
    obtain ⟨deg, nr, ell, exc, uns, _⟩ := Elliptic.unstable_two ha hi he c
    exact ⟨deg, nr, ell, exc, uns⟩
  · have h : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) (residual _) (residual ℝ) :=
      tendsto_residual_of_isOpenMap continuous_subtypeVal isOpen_Ioi.isOpenMap_subtypeVal
    exact mem_of_superset (h residual_irrational_exceptional)
      (fun _ ha => ⟨ha.1, (exceptional_iff_limsup_eq_top ha.1).mp ha.2⟩)

/-- Excursions and nonsingular action Hessian for any prescribed nonresonant
mixed-sign vector in three degrees of freedom, in the prescribed order,
with a complete variant. -/
theorem unstable_three (freq : Fin 3 → ℝ) (hn : Nonresonant freq)
    (hp : ∃ i, 0 < freq i) (hm : ∃ i, freq i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H freq ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H freq ∧ (c = true → CompleteFlow H) := by
  obtain ⟨H,deg,ell,out,uns,hess,_,comp⟩ := Elliptic.three_joint freq hn hp hm c
  exact ⟨H,deg,ell,out,uns,hess,comp⟩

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
    Excursions (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by
  refine ⟨Elliptic.diophantine_example, example_nonresonant, three_elliptic _ _ _ _, ?_,
    Rational.totalDegree_threePoly, ⟨Rational.change, Rational.change_liouville,
      Rational.change_symplectic, Rational.aeval_threePoly⟩, Elliptic.unstable_rational⟩
  have htwo : 0 < Real.sqrt 2 := by positivity
  have hthree : Real.sqrt 3 ≠ 0 := by positivity
  exact ⟨Equiv.refl _, _, _, rfl,
    KAM.three_quarticBNF htwo.ne' one_ne_zero (Real.sqrt 3) false,
    Transport.hessian_signed htwo one_pos hthree (Equiv.refl _)⟩

/-- Given EFK Theorem 1.4, both systems with frequencies (a, −1) have
excursions and local density one of analytic KAM tori at zero for positive
irrational a with limsup log(1/dist(qa, ℤ))/q infinite. -/
theorem simultaneous_two (efk : BNF.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (he : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤)
    (c : Bool) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
    Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
    Excursions (two a c) ∧ ¬Stable (two a c) ∧ KAM.KAMStable (two a c) ∧
    (c = true → CompleteFlow (two a c)) :=
  Elliptic.simultaneous_two efk ha hi he c

/-- Given EFK Theorem 1.4, every nonresonant mixed-sign vector in three
degrees of freedom admits a realization with nonsingular action Hessian,
excursions and local density one of analytic KAM tori at zero. -/
theorem simultaneous_three (efk : BNF.External) (freq : Fin 3 → ℝ)
    (hn : Nonresonant freq) (hp : ∃ i, 0 < freq i) (hm : ∃ i, freq i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H freq ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H freq ∧ KAM.KAMStable H ∧ (c = true → CompleteFlow H) :=
  Elliptic.simultaneous_three efk freq hn hp hm c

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
    KAM.KAMStable (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by
  obtain ⟨dio, nr, ell, hess, deg, change, exc⟩ := rational_realization
  exact ⟨dio, nr, ell, hess, deg, change, exc, (Elliptic.simultaneous_rational efk).2.2.2.2⟩

/-- Given Moser’s invariant curve theorem, both systems with frequencies
(a, −1) are stable for positive irrational a with finite limsup of
log(1/dist(qa, ℤ))/q. -/
theorem stable_two (moser : Moser.External) {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (c : Bool) (hf : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop ≠ ⊤) :
    Stable (two a c) :=
  Elliptic.stable_two moser ha hi c hf

/-- Given Moser’s invariant curve theorem, in either family with signed
frequencies (a, −1) and positive irrational a, instability and excursions
are each equivalent to limsup log(1/dist(qa, ℤ))/q being infinite. -/
theorem arithmetic_criterion (moser : Moser.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (c : Bool) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) :=
  Elliptic.arithmetic_criterion moser ha hi c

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
          |act (x t 1) - α * act (x t 0)| ≤ C * Real.exp (-(4*D)*q) :=
  Elliptic.Endpoints.uniform_hit hr hrMax hu hv hν hc hc0

end Elliptic.Paper
