module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Uniform
@[expose] public section
noncomputable section
namespace Elliptic

open Set
open scoped ContDiff

namespace Endpoints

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
          |act (x t 1) - α * act (x t 0)| ≤ C * Real.exp (-(4*D)*q) := by
  obtain ⟨D,hD,C,hC,N,hN,H⟩ := Active.uniform_hit hr hrMax hu hv hν hc hc0
  refine ⟨D,hD,C,hC,N,hN,?_⟩
  intro α hα p q hq hpq hd
  obtain ⟨T,z,ht,_,arc,ini,last,before,along⟩ := H α hα p q hq hpq hd
  have hz (t) (h : t ∈ Icc 0 T) (i : Fin 2) : 0 ≤ (z t i).2 :=
    (Active.lower_pos hr hu).le.trans ((along t h).1 i).1
  have he (t) (h : t ∈ Icc 0 T) (i : Fin 2) :
      act ((polar ∘ z) t i) = (z t i).2 := act_polar i (hz t h i)
  refine ⟨T,polar ∘ z,ht,arc,(he _ ⟨le_rfl,ht.le⟩ _).trans ini,
    (he _ ⟨ht.le,le_rfl⟩ _).trans last,fun t h => (he _ (Ico_subset_Icc_self h) _).trans_lt
      (before t h),?_⟩
  intro t h
  refine ⟨?_,?_⟩
  · change Active.cartesian c ν α (polar (z t)) = _
    simp only [Active.cartesian,act_polar _ (hz t h _),factor_polar _ (hz t h _)]
    exact (along t h).2.1
  · rw [he t h,he t h]
    exact (along t h).2.2

end Endpoints
end Elliptic
