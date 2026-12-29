module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Prepared
public import Elliptic.Physical
public import Elliptic.OrderTransport
public import Elliptic.Rational
@[expose] public section
noncomputable section
namespace Elliptic

open Active Averaging

theorem two_local {a : ℝ} (ha : 0 < a) (c : Bool) : TwoLocal a c := by
  intro u v hu hv
  obtain ⟨δ,hδ,R,hR,pre⟩ := prepare ha (le_refl a) hu hv one_pos (contDiff_c2 a c)
    (fun _ => c2_nonneg ha.le c)
  refine ⟨lower a u,upper a v,R,0,δ,lower_pos ha hu,hR,le_rfl,hδ,?_⟩
  intro p q h l hp hq cop hh _ small hl det
  obtain ⟨b⟩ := pre a ⟨le_rfl,by linarith⟩ p q hp hq cop h l hh hl small det
  obtain ⟨x,τ,h₀,ht,arc,init,fst,link⟩ := Arc.physical_two (a := a) (c := c)
    b.reducedArc b.pos b.actions hh hu b.initial b.second (sub_eq_zero.mpr b.root)
  exact ⟨b.motion x τ h₀ ht arc init fst link⟩

theorem three_local {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ≠ 0)
    (c : Bool) : ThreeLocal a b w c := by
  intro u v hu hv
  have hr := div_pos ha hb
  obtain ⟨δ,hδ,R,hR,pre⟩ := prepare hr (by linarith : a/b ≤ 2*(a/b)) hu hv hb (contDiff_c3 a b c)
    (fun _ => c3_nonneg ha.le hb.le c)
  refine ⟨lower (a/b) u,upper (2*(a/b)) v,R,0,δ,lower_pos hr hu,hR,le_rfl,hδ,?_⟩
  intro p q h l s hp hq cop hh _ small hl hs hs' he
  have hratio : (1+s)*(a/b) ∈ Set.Icc (a/b) (2*(a/b)) := by
    constructor
    · exact le_mul_of_one_le_left hr.le (by linarith)
    · exact mul_le_mul_of_nonneg_right (by linarith [(lt_min_iff.mp hs').1]) hr.le
  obtain ⟨m⟩ := pre _ hratio p q hp hq cop h l hh hl small (by rw [he]; simp [sq_nonneg])
  obtain ⟨x,τ,h₀,ht,arc,init,fst,link,third⟩ := Arc.physical_three (a := a) (b := b) (c := c)
    m.reducedArc m.pos m.actions hh hu m.initial m.second (sub_eq_zero.mpr m.root) hs hs' hw
  exact ⟨m.motion x τ h₀ ht arc init fst link,third⟩

theorem all_two_turns {a : ℝ} (ha : 0 < a) (c : Bool) : TwoTurns a c :=
  two_turns ha (two_local ha c)

theorem all_three_turns {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ≠ 0)
    (c : Bool) : ThreeTurns a b w c :=
  three_turns ha hb (three_local ha hb hw c)

open Filter in
/-- Section 2. The starting point of each excursion may depend on both radii. -/
theorem unstable_two {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (h : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) (c : Bool) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
    Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
    Excursions (two a c) ∧ ¬Stable (two a c) ∧ (c = true → CompleteFlow (two a c)) :=
  two_results ha hi c ((exceptional_iff_limsup_eq_top hi).mpr h) (all_two_turns ha c)

/-- Section 2. The prescribed signed frequencies retain their original order. -/
theorem unstable_three (ω : Fin 3 → ℝ) (hn : Nonresonant ω)
    (hp : ∃ i, 0 < ω i) (hm : ∃ i, ω i < 0) (c : Bool) :
    ∃ H : PhasePoint 3 → ℝ, PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H ω ∧ Excursions H ∧ ¬Stable H ∧
      (c = true → CompleteFlow H) :=
  Transport.every_mixed_vector_exact ω hn hp hm
    (fun _ _ _ ha hb hr => all_three_turns ha hb (hr.ne_zero 2)) c

theorem unstable_rational :
    Excursions (fun y => MvPolynomial.aeval (Rational.coords y) Rational.threePoly) := by
  have ha : 0 < Real.sqrt 2 := by positivity
  have hw : Real.sqrt 3 ≠ 0 := by positivity
  exact Rational.excursions_threePoly_iff.mpr
    (three_excursions ha one_pos hw (all_three_turns ha one_pos hw false))

end Elliptic
