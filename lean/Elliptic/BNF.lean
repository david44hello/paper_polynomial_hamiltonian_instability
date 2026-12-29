module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Definitions
public import Elliptic.FormalSeries
public import Elliptic.Split
public import Elliptic.Degree
public import Elliptic.KAM
@[expose] public section
noncomputable section
namespace Elliptic

namespace BNF
open MvPolynomial FormalSeries

variable {n : ℕ}

theorem graded_parts (P : Cart n) : Graded (parts P) :=
  fun j => homogeneousComponent_isHomogeneous (2*(j+1)) P

theorem harmonic_derivative (ω : Fin n → ℝ) (i : Fin n) (b : Bool) :
    pderiv (i,b) (inActions n (linear ω)) = C (ω i) * X (i,b) := by
  rw [linear,map_sum,map_sum,Finset.sum_eq_single i]
  · cases b <;> simp [inActions,FormalSeries.actionPoly,algebraMap_eq]
    all_goals
      left
      apply MvPolynomial.funext
      intro x
      simp
  · intro j _ hji
    cases b <;> simp [inActions,FormalSeries.actionPoly,algebraMap_eq,
      hji]
  · simp

theorem poisson_linear (ω : Fin n → ℝ) (P : Cart n) :
    poisson P (inActions n (linear ω)) = Split.rotation ω P := by
  unfold poisson Split.rotation
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [harmonic_derivative,harmonic_derivative]
  ring

theorem extend_normalization {H : PhasePoint n → ℝ} {ω : Fin n → ℝ}
    (hn : Nonresonant ω) {P U V : Cart n}
    (hp : ∀ x, eval (phaseCoords x) P = H x)
    (hz : homogeneousComponent 0 P = 0)
    (ho : ∀ j, homogeneousComponent (2*j+1) P = 0)
    (hl : homogeneousComponent 2 P = inActions n (linear ω))
    (hu : U.IsHomogeneous 4) (hv : V.IsHomogeneous 6)
    {d : ℕ} {Q : ℕ → Act n} (hq : Q 0 = linear ω)
    (hs : NormalizedThrough d (cartExp 2 V (cartExp 1 U (parts P))) Q) :
    ∃ Z, FormalForm H ω Z ∧ ∀ j ≤ d, Z j = Q j := by
  let K := cartExp 2 V (cartExp 1 U (parts P))
  have hg : Graded K := cartExp_graded (by decide : 0 < 2) hv
    (cartExp_graded (by decide : 0 < 1) hu (graded_parts P))
  have h0 : K 0 = inActions n (linear ω) := (hs 0 (Nat.zero_le _)).2.trans (congrArg _ hq)
  have split (j : ℕ) (_ : j > d) (A : Cart n) (ha : A.IsHomogeneous (2*(j+1))) :
      ∃ X : Cart n, ∃ B : Act n, X.IsHomogeneous (2*(j+1)) ∧ B.IsHomogeneous (j+1) ∧
        A + poisson X (K 0) = inActions n B := by
    obtain ⟨X,B,hX,hB,he⟩ := Split.split hn ha
    refine ⟨X,B,hX,hB,?_⟩
    rw [h0,poisson_linear]
    exact he
  obtain ⟨G,Z,h⟩ := formal_continuation hg hs split
  exact ⟨Z,⟨(h.agrees 0 (Nat.zero_le _)).trans hq,h.actions,P,U,V,G,hp,hz,ho,hl,
    hu,hv,h.generators,h.series_eq⟩,h.agrees⟩

theorem nondegenerate_of_truncation {Z : ℕ → Act n} {d : ℕ} {P : Act n}
    (he : ∑ j ∈ Finset.range (d+1), Z j = P) (h : KAM.NoAnnihilator P) :
    Nondegenerate Z := by
  intro v hv
  apply h v
  rw [← he]
  exact hv d

end BNF
end Elliptic
