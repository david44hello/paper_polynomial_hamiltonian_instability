module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Definitions
public import Elliptic.Families
@[expose] public section
noncomputable section
namespace Elliptic.Transport

section Permutation

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

theorem change_apply (x : PhasePoint n) (i : Fin n) :
    change σ x i = x (σ i) := rfl

theorem change_symm_apply (x : PhasePoint n) (i : Fin n) :
    (change σ).symm x i = x (σ.symm i) := rfl

theorem change_single (i : Fin n) (u : ℝ × ℝ) :
    change σ (Pi.single i u) = Pi.single (σ.symm i) u := by
  funext j
  simp only [change_apply, Pi.single_apply, ← σ.eq_symm_apply]

/-- The Hamiltonian field transforms by the inverse permutation. -/
theorem field_change (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    field (H ∘ change σ) x = field H (change σ x) ∘ σ.symm := by
  funext i
  simp only [Function.comp_apply, field, (change σ).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, change_single]

theorem change_field (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    change σ (field (H ∘ change σ) x) = field H (change σ x) := by
  rw [field_change]
  funext i
  simp only [change_apply, Function.comp_apply, Equiv.symm_apply_apply]

theorem radiusSq_change (x : PhasePoint n) :
    radiusSq (change σ x) = radiusSq x :=
  Equiv.sum_comp σ (fun i => 2 * act (x i))

theorem radiusSq_change_symm (x : PhasePoint n) :
    radiusSq ((change σ).symm x) = radiusSq x :=
  radiusSq_change σ.symm x

/-- The coordinate change preserves solution arcs with their original time parameter. -/
theorem arc_change_iff (H : PhasePoint n → ℝ) (x : ℝ → PhasePoint n) (T : ℝ) :
    Arc (H ∘ change σ) x T ↔ Arc H (change σ ∘ x) T := by
  constructor
  · intro hx t ht
    rw [Function.comp_apply, ← change_field]
    exact (change σ).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
  · intro hx t ht
    have hd := (change σ).symm.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    rw [Function.comp_apply, ← change_field] at hd
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hd

theorem excursions_change_iff (H : PhasePoint n → ℝ) :
    Excursions (H ∘ change σ) ↔ Excursions H := by
  constructor
  · intro he ε R hε hR
    obtain ⟨T, x, ht, hx, h₀, hT⟩ := he ε R hε hR
    refine ⟨T, change σ ∘ x, ht, (arc_change_iff σ H x T).mp hx, ?_, ?_⟩
    · simpa only [Function.comp_apply, radiusSq_change] using h₀
    · simpa only [Function.comp_apply, radiusSq_change] using hT
  · intro he ε R hε hR
    obtain ⟨T, x, ht, hx, h₀, hT⟩ := he ε R hε hR
    refine ⟨T, (change σ).symm ∘ x, ht, ?_, ?_, ?_⟩
    · apply (arc_change_iff σ H _ _).mpr
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hx
    · simpa only [Function.comp_apply, radiusSq_change_symm] using h₀
    · simpa only [Function.comp_apply, radiusSq_change_symm] using hT

theorem completeFlow_change_iff (H : PhasePoint n → ℝ) :
    CompleteFlow (H ∘ change σ) ↔ CompleteFlow H := by
  constructor
  · intro h x₀
    obtain ⟨x, h₀, hx⟩ := h ((change σ).symm x₀)
    refine ⟨change σ ∘ x, ?_, fun t => ?_⟩
    · simp only [Function.comp_apply, h₀, ContinuousLinearEquiv.apply_symm_apply]
    · rw [Function.comp_apply, ← change_field]
      exact (change σ).hasFDerivAt.comp_hasDerivAt t (hx t)
  · intro h x₀
    obtain ⟨x, h₀, hx⟩ := h (change σ x₀)
    refine ⟨(change σ).symm ∘ x, ?_, fun t => ?_⟩
    · simp only [Function.comp_apply, h₀, ContinuousLinearEquiv.symm_apply_apply]
    · rw [Function.comp_apply, field_change, ContinuousLinearEquiv.apply_symm_apply]
      exact (change σ).symm.hasFDerivAt.comp_hasDerivAt t (hx t)

/-- Conjugating the linearized field restores the prescribed ordering of signed frequencies. -/
theorem ellipticAtZero_change {H : PhasePoint n → ℝ} {ω : Fin n → ℝ}
    (h : EllipticAtZero H (ω ∘ σ)) :
    EllipticAtZero (H ∘ change σ) ω := by
  obtain ⟨hz, hd, hf⟩ := h
  have heq : field (H ∘ change σ) = (change σ).symm ∘ (field H ∘ change σ) := by
    funext x
    exact field_change σ H x
  rw [EllipticAtZero, heq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Function.comp_apply, map_zero, hz]
  · rw [(change σ).symm.comp_differentiableAt_iff,
      (change σ).comp_right_differentiableAt_iff, map_zero]
    exact hd
  · intro v i
    rw [(change σ).symm.comp_fderiv, (change σ).comp_right_fderiv, map_zero]
    change fderiv ℝ (field H) 0 (change σ v) (σ.symm i) = _
    simp only [hf, Function.comp_apply, change_apply, Equiv.apply_symm_apply]

/-- Rename both Cartesian variables of every pair by the same permutation. -/
theorem polynomial_change {H : PhasePoint n → ℝ} {m : ℕ}
    (h : PolynomialOfDegree H m) :
    PolynomialOfDegree (H ∘ change σ) m := by
  obtain ⟨p, hp, hm⟩ := h
  let τ : Equiv.Perm (Fin n × Bool) := Equiv.prodCongr σ (Equiv.refl Bool)
  refine ⟨MvPolynomial.renameEquiv ℝ τ p, ?_,
    (MvPolynomial.totalDegree_renameEquiv τ p).trans hm⟩
  intro x
  have hτ : phaseCoords x ∘ τ = phaseCoords (change σ x) := by
    funext ⟨i, b⟩
    rfl
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename, hτ]
  exact hp (change σ x)

end Permutation

/-- Every mixed nonresonant vector occurs in its prescribed physical coordinate order. -/
theorem every_mixed_vector_exact (ω : Fin 3 → ℝ) (hn : Nonresonant ω)
    (hp : ∃ i, 0 < ω i) (hm : ∃ i, ω i < 0)
    (turns : ∀ a b w, 0 < a → 0 < b → Nonresonant ![a,-b,w] →
      ∀ c, ThreeTurns a b w c) :
    ∀ c : Bool, ∃ H : PhasePoint 3 → ℝ,
      PolynomialOfDegree H (if c then 22 else 12) ∧
      EllipticAtZero H ω ∧ Excursions H ∧ ¬Stable H ∧
      (c = true → CompleteFlow H) := by
  obtain ⟨σ, a, b, w, _, _, _, h⟩ := every_mixed_vector ω hn hp hm turns
  intro c
  obtain ⟨hdeg, hell, hexc, _, hcomplete⟩ := h c
  have exc := (excursions_change_iff σ (three a b w c)).mpr hexc
  exact ⟨three a b w c ∘ change σ, polynomial_change σ hdeg,
    ellipticAtZero_change σ hell, exc, excursions_unstable exc,
    fun hc => (completeFlow_change_iff σ (three a b w c)).mpr (hcomplete hc)⟩

end Elliptic.Transport
