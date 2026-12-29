module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Definitions
public import Elliptic.Criterion
public import Elliptic.Complete
public import Elliptic.Jets
public import Elliptic.Degree
public import Elliptic.Diophantine
public import Elliptic.Exclusion
@[expose] public section
noncomputable section
namespace Elliptic

theorem Nonresonant.permute {n : ℕ} {ω : Fin n → ℝ} (h : Nonresonant ω)
    (σ : Equiv.Perm (Fin n)) : Nonresonant (ω ∘ σ) := by
  intro k hk
  have hz : k ∘ σ.symm = 0 := by
    apply h
    rw [← Equiv.sum_comp σ]
    simpa [Function.comp_def] using hk
  funext i
  simpa using congrFun hz (σ i)

theorem Nonresonant.ne_zero {n : ℕ} {ω : Fin n → ℝ} (h : Nonresonant ω)
    (i : Fin n) : ω i ≠ 0 := by
  intro he
  have hz := h (Pi.single i 1) (by simp [Pi.single_apply,he])
  simpa using congrFun hz i

/-- Reordering the canonical pairs puts one positive and one negative
frequency first. The remaining frequency need not have either fixed sign. -/
theorem mixed_order (ω : Fin 3 → ℝ) (hp : ∃ i, 0 < ω i) (hn : ∃ j, ω j < 0) :
    ∃ (σ : Equiv.Perm (Fin 3)) (a b w : ℝ),
      0 < a ∧ 0 < b ∧ ω ∘ σ = ![a,-b,w] := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hne : j ≠ i := by rintro rfl; linarith
  let e := Equiv.swap (0:Fin 3) i
  have he : e 0 = i := Equiv.swap_apply_left _ _
  let k := e.symm j
  have hk : k ≠ 0 := by
    intro hz
    exact hne (by rw [← he,← hz]; exact (e.apply_symm_apply j).symm)
  let σ := (Equiv.swap (1:Fin 3) k).trans e
  have h0 : σ 0 = i := by
    change e (Equiv.swap (1:Fin 3) k 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hk),he]
  have h1 : σ 1 = j := by
    change e (Equiv.swap (1:Fin 3) k 1) = j
    rw [Equiv.swap_apply_left]
    exact e.apply_symm_apply j
  refine ⟨σ,ω i,-ω j,ω (σ 2),hi,neg_pos.mpr hj,?_⟩
  funext r
  fin_cases r <;> simp [h0,h1]

theorem example_nonresonant : Nonresonant Diophantine.frequency := by
  intro k hk
  by_contra h
  exact Diophantine.frequency_nonresonant k h hk

theorem two_polynomial (a : ℝ) (c : Bool) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) :=
  ⟨twoPoly a c,eval_twoPoly a c,totalDegree_twoPoly a c⟩

theorem three_polynomial {a b w : ℝ} (ha : 0 < a) (hn : Nonresonant ![a,-b,w]) (c : Bool) :
    PolynomialOfDegree (three a b w c) (if c then 22 else 12) :=
  ⟨threePoly a b w c,eval_threePoly a b w c,
    totalDegree_threePoly b ha.ne' (show w ≠ 0 from hn.ne_zero 2) c⟩

theorem two_results {a : ℝ} (ha : 0 < a) (hi : Irrational a) (c : Bool)
    (he : Exceptional a) (turns : TwoTurns a c) :
    PolynomialOfDegree (two a c) (if c then 18 else 10) ∧
    Nonresonant ![a,-1] ∧ EllipticAtZero (two a c) ![a,-1] ∧
    Excursions (two a c) ∧ ¬Stable (two a c) ∧ (c = true → CompleteFlow (two a c)) := by
  have exc := two_excursions ha hi turns he
  exact ⟨two_polynomial a c,pair_nonresonant hi,two_elliptic a c,
    exc,excursions_unstable exc,by rintro rfl; exact two_complete ha⟩

theorem three_results {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hn : Nonresonant ![a,-b,w])
    (c : Bool) (turns : ThreeTurns a b w c) :
    PolynomialOfDegree (three a b w c) (if c then 22 else 12) ∧
    EllipticAtZero (three a b w c) ![a,-b,w] ∧
    Excursions (three a b w c) ∧ ¬Stable (three a b w c) ∧
    (c = true → CompleteFlow (three a b w c)) := by
  have exc := three_excursions ha hb (show w ≠ 0 from hn.ne_zero 2) turns
  exact ⟨three_polynomial ha hn c,three_elliptic a b w c,
    exc,excursions_unstable exc,by rintro rfl; exact three_complete ha hb w⟩

theorem every_mixed_vector (ω : Fin 3 → ℝ) (hn : Nonresonant ω)
    (hp : ∃ i, 0 < ω i) (hm : ∃ i, ω i < 0)
    (turns : ∀ a b w, 0 < a → 0 < b → Nonresonant ![a,-b,w] →
      ∀ c, ThreeTurns a b w c) :
    ∃ (σ : Equiv.Perm (Fin 3)) (a b w : ℝ), 0 < a ∧ 0 < b ∧ ω ∘ σ = ![a,-b,w] ∧
      ∀ c : Bool, PolynomialOfDegree (three a b w c) (if c then 22 else 12) ∧
        EllipticAtZero (three a b w c) (ω ∘ σ) ∧
        Excursions (three a b w c) ∧ ¬Stable (three a b w c) ∧
        (c = true → CompleteFlow (three a b w c)) := by
  obtain ⟨σ,a,b,w,ha,hb,he⟩ := mixed_order ω hp hm
  have h := hn.permute σ
  rw [he] at h
  refine ⟨σ,a,b,w,ha,hb,he,fun c => ?_⟩
  rw [he]
  exact three_results ha hb h c (turns a b w ha hb h c)

end Elliptic
