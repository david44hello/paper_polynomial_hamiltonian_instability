module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.BNF
public import Elliptic.NormalCertificate
public import Elliptic.ThreeJet
@[expose] public section
noncomputable section
namespace Elliptic

namespace BNF
open MvPolynomial FormalSeries

theorem linear_two (ω : Fin 2 → ℝ) : linear ω = Normal.linearPart ω := by
  simp [linear, Normal.linearPart, Fin.sum_univ_two]

theorem linear_three (a b w : ℝ) : linear ![a,-b,w] = ThreeJet.q0 a b w := by
  simp [linear,ThreeJet.q0,Fin.sum_univ_three,sub_eq_add_neg,add_assoc]

theorem bracket_two (P Q : Cart 2) : poisson P Q = Normal.poisson P Q := by
  rw [poisson,Fin.sum_univ_two,Normal.poisson]
  abel

theorem degree_six (P U V : Cart 2) :
    cartExp 2 V (cartExp 1 U (parts P)) 2 = Normal.cartLie6 P U V := by
  rw [cartExp_self (by decide : 0 < 2),cartExp_of_lt (by decide : 0 < 1)]
  norm_num [cartExp,parts,cartAd,Finset.sum_range_succ,Nat.factorial,
    bracket_two,Normal.cartLie6]

theorem extend_two {H : PhasePoint 2 → ℝ} {ω : Fin 2 → ℝ} {Z₄ Z₆ : Act 2}
    (cert : Normal.Birkhoff6 H ω Z₄ Z₆) :
    ∃ Z, FormalForm H ω Z ∧
      ∑ j ∈ Finset.range (2+1), Z j = Normal.linearPart ω + Z₄ + Z₆ := by
  obtain ⟨hn,h₄,h₆,P,U,V,hp,hz,ho,hl,hu,hv,hu',hv'⟩ := cert
  let Q : ℕ → Act 2 := fun j => if j = 0 then linear ω else if j = 1 then Z₄ else Z₆
  have he : homogeneousComponent 2 P = inActions 2 (linear ω) := by
    rw [linear_two]
    exact hl
  have hs : NormalizedThrough 2 (cartExp 2 V (cartExp 1 U (parts P))) Q := by
    intro j hj
    interval_cases j
    · rw [cartExp_of_lt (by decide : 0 < 2),cartExp_of_lt (by decide : 0 < 1)]
      exact ⟨by rw [show Q 0 = linear ω from rfl,linear_two]; exact Normal.linearPart_homogeneous ω,he⟩
    · rw [cartExp_of_lt (by decide : 1 < 2),cartExp_self (by decide : 0 < 1),bracket_two]
      exact ⟨h₄,hu'⟩
    · rw [degree_six]
      exact ⟨h₆,hv'⟩
  obtain ⟨Z,hform,agree⟩ := extend_normalization hn hp hz ho he hu hv (Q := Q) rfl hs
  refine ⟨Z,hform,?_⟩
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
    agree 0 (by decide),agree 1 (by decide),agree 2 (by decide)]
  change linear ω + Z₄ + Z₆ = _
  rw [linear_two]

theorem two_sum (a : ℝ) (c : Bool) :
    Normal.linearPart ![a,-1] + Normal.twoZ4 a c + Normal.twoZ6 a c = KAM.normalTwo a c := by
  simp only [Normal.linearPart,Normal.twoZ4,Normal.twoZ6,Normal.completionCoeff,
    KAM.normalTwo,KAM.delta,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_neg,map_one,one_div]
  ring

theorem extend_three {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : Nonresonant ![a,-b,w]) (c : Bool) :
    ∃ Z, FormalForm (three a b w c) ![a,-b,w] Z ∧
      ∑ j ∈ Finset.range (1+1), Z j = KAM.normalThree a b w := by
  let Q : ℕ → Act 3 := fun j => if j = 0 then ThreeJet.q0 a b w else ThreeJet.q1 a b w
  have he : homogeneousComponent 2 (threePoly a b w c) = inActions 3 (linear ![a,-b,w]) := by
    rw [linear_three,ThreeJet.component_two]
  have hq : Q 0 = linear ![a,-b,w] := (linear_three a b w).symm
  have hs : NormalizedThrough 1 (cartExp 2 0
      (cartExp 1 (ThreeJet.U a b) (parts (threePoly a b w c)))) Q := by
    rw [cartExp_zero]
    exact ThreeJet.normalizedThrough_one ha hb w c rfl rfl
  obtain ⟨Z,hform,agree⟩ := extend_normalization hn (eval_threePoly a b w c)
    (ThreeJet.component_zero a b w c) (fun j => ThreeJet.component_odd a b w c ⟨j,rfl⟩)
    he (ThreeJet.U_homogeneous a b) (isHomogeneous_zero _ _ 6) hq hs
  refine ⟨Z,hform,?_⟩
  rw [Finset.sum_range_succ,Finset.sum_range_one,agree 0 (by decide),agree 1 (by decide)]
  exact ThreeJet.q0_add_q1 a b w

end BNF
end Elliptic
