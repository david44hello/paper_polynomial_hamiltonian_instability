module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Definitions
public import Elliptic.Hessian
public import Elliptic.DensityTransport
public import Elliptic.TorusTransport
@[expose] public section
noncomputable section
namespace Elliptic

open Filter

/-- Both two-degree systems, with the identical arithmetic hypothesis for
the excursion and the density-one conclusion. -/
theorem simultaneous_two (efk : BNF.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (he : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤)
    (c : Bool) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
    Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
    Excursions (two a c) ∧ ¬Stable (two a c) ∧ KAM.KAMStable (two a c) ∧
    (c = true → CompleteFlow (two a c)) := by
  obtain ⟨deg,nr,ell,exc,uns,comp⟩ := unstable_two ha hi he c
  exact ⟨deg,nr,ell,exc,uns,kam_two efk ha hi ((exceptional_iff_limsup_eq_top hi).mpr he) c,comp⟩

/-- The same system has prescribed signed frequencies, arbitrarily large
excursions and nonsingular action Hessian. Only the density assertion uses EFK. -/
theorem three_joint (ω : Fin 3 → ℝ)
    (hn : Nonresonant ω) (hp : ∃ i, 0 < ω i) (hm : ∃ i, ω i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H ω ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H ω ∧ (BNF.External → KAM.KAMStable H) ∧ (c = true → CompleteFlow H) := by
  obtain ⟨σ,a,b,w,ha,hb,he⟩ := mixed_order ω hp hm
  have h := hn.permute σ
  rw [he] at h
  have hw : w ≠ 0 := h.ne_zero 2
  obtain ⟨deg,ell,out,_,comp⟩ := three_results ha hb h c (all_three_turns ha hb hw c)
  have exc := (Transport.excursions_change_iff σ _).mpr out
  have torus (efk : BNF.External) := Transport.transportStable (Transport.change σ) (Transport.change_symplectic σ)
    (fun _ => Transport.density_preimage _) (kam_three efk ha hb h c)
  refine ⟨three a b w c ∘ Transport.change σ,Transport.polynomial_change σ deg,
    Transport.ellipticAtZero_change σ ?_,exc,excursions_unstable exc,?_,torus,?_⟩
  · rwa [he]
  · exact ⟨σ,three a b w c,KAM.normalThree a b w,rfl,
      by rw [he]; exact KAM.three_quarticBNF ha.ne' hb.ne' w c,
      Transport.hessian_signed ha hb hw σ⟩
  · exact fun hc => (Transport.completeFlow_change_iff σ _).mpr (comp hc)

theorem simultaneous_three (efk : BNF.External) (ω : Fin 3 → ℝ)
    (hn : Nonresonant ω) (hp : ∃ i, 0 < ω i) (hm : ∃ i, ω i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H ω ∧ Excursions H ∧ ¬Stable H ∧
      NonsingularActionHessian H ω ∧ KAM.KAMStable H ∧ (c = true → CompleteFlow H) := by
  obtain ⟨H,deg,ell,out,uns,hess,kam,comp⟩ := three_joint ω hn hp hm c
  exact ⟨H,deg,ell,out,uns,hess,kam efk,comp⟩

/-- The rational realization inherits the tori and the finite excursions
through the same symplectic rescaling. -/
theorem simultaneous_rational (efk : BNF.External) :
    KAM.Diophantine Diophantine.frequency ∧ Nonresonant Diophantine.frequency ∧
    Rational.threePoly.totalDegree = 12 ∧
    Excursions (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) ∧
    KAM.KAMStable (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by
  refine ⟨diophantine_example,example_nonresonant,Rational.totalDegree_threePoly,
    unstable_rational,?_⟩
  rw [show (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) =
      three (Real.sqrt 2) 1 (Real.sqrt 3) false ∘ Rational.change from
      funext Rational.aeval_threePoly]
  exact Transport.transportStable Rational.change Transport.rational_change_symplectic
    (fun _ => Transport.density_preimage _) (kam_three efk (by positivity) one_pos
      (show Nonresonant ![Real.sqrt 2,-1,Real.sqrt 3] from example_nonresonant) false)

end Elliptic
