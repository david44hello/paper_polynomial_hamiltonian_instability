module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.OrderTransport
public import Elliptic.Rational
public import Elliptic.KAM

@[expose] public section
noncomputable section
namespace Elliptic.Transport

open scoped Topology

variable {n : ℕ}

/-- The Hamiltonian field represents the differential under the canonical
symplectic form, with the sign convention of `Elliptic.field`. -/
theorem symplectic_field (H : PhasePoint n → ℝ) (x v : PhasePoint n) :
    KAM.symplectic (field H x) v = fderiv ℝ H x v := by
  have hv : v = ∑ i : Fin n,
      ((v i).1 • (Pi.single i (1, 0) : PhasePoint n) +
       (v i).2 • (Pi.single i (0, 1) : PhasePoint n)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · apply Prod.ext <;> simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  conv_rhs => rw [hv, map_sum]
  unfold KAM.symplectic
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [field, map_add, map_smul, smul_eq_mul]
  ring

/-- Testing against the two coordinate directions in each canonical pair
gives nondegeneracy of the symplectic form. -/
theorem symplectic_ext {u w : PhasePoint n}
    (h : ∀ v, KAM.symplectic u v = KAM.symplectic w v) : u = w := by
  have hs (z : PhasePoint n) (i : Fin n) (p : ℝ × ℝ) :
      KAM.symplectic z (Pi.single i p) = (z i).1 * p.2 - (z i).2 * p.1 := by
    unfold KAM.symplectic
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  funext i
  apply Prod.ext
  · simpa [hs] using h (Pi.single i (0, 1))
  · simpa [hs] using h (Pi.single i (1, 0))

section Symplectic

variable (S : PhasePoint n ≃L[ℝ] PhasePoint n)
variable (hS : ∀ u v, KAM.symplectic (S u) (S v) = KAM.symplectic u v)

include hS

theorem symplectic_symm (u v : PhasePoint n) :
    KAM.symplectic (S.symm u) (S.symm v) = KAM.symplectic u v := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (hS (S.symm u) (S.symm v)).symm

/-- Pulling back a Hamiltonian transports its field by the inverse
linear symplectic equivalence. -/
theorem transportField (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    field (H ∘ S) x = S.symm (field H (S x)) := by
  apply symplectic_ext
  intro v
  rw [← hS (S.symm (field H (S x))) v, S.apply_symm_apply]
  simp only [symplectic_field, S.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem map_field (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    S (field (H ∘ S) x) = field H (S x) := by
  rw [transportField S hS, S.apply_symm_apply]

/-- The inverse change preserves analyticity, the exact period lattice,
immersion and the Lagrangian condition. -/
theorem transportLift {K : KAM.Coordinates n → PhasePoint n}
    (hK : KAM.AnalyticTorusLift K) :
    KAM.AnalyticTorusLift (S.symm ∘ K) := by
  have hd (θ v : KAM.Coordinates n) :
      fderiv ℝ (S.symm ∘ K) θ v = S.symm (fderiv ℝ K θ v) := by
    simp only [S.symm.comp_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    exact (S.symm.toContinuousLinearMap.analyticAt (K θ)).comp (hK.analytic θ)
  · intro θ φ
    rw [← hK.fibers θ φ]
    exact ⟨fun h => S.symm.injective h, fun h => congrArg S.symm h⟩
  · intro θ u v huv
    rw [hd, hd] at huv
    exact hK.immersion θ (S.symm.injective huv)
  · intro θ u v
    rw [hd, hd, symplectic_symm S hS]
    exact hK.lagrangian θ u v

/-- The transported parametrization has the same frequency vector and
the same time parameter. -/
theorem transportQuasiperiodic {H : PhasePoint n → ℝ}
    {K : KAM.Coordinates n → PhasePoint n} {ω : KAM.Coordinates n}
    (h : KAM.Quasiperiodic H K ω) :
    KAM.Quasiperiodic (H ∘ S) (S.symm ∘ K) ω := by
  obtain ⟨hn, hd, hf⟩ := h
  refine ⟨hn, hd, ?_⟩
  intro θ t
  simp only [Function.comp_apply, transportField S hS,
    ContinuousLinearEquiv.apply_symm_apply]
  exact S.symm.hasFDerivAt.comp_hasDerivAt t (hf θ t)

theorem transportTorus {H : PhasePoint n → ℝ} {K : KAM.Coordinates n → PhasePoint n}
    (hK : KAM.IsKAMTorus H K) :
    KAM.IsKAMTorus (H ∘ S) (S.symm ∘ K) := by
  obtain ⟨hl, ω, hω⟩ := hK
  exact ⟨transportLift S hS hl, ω, transportQuasiperiodic S hS hω⟩

/-- Transport identifies the unions of whole tori in corresponding
neighborhoods. -/
theorem transportUnion (H : PhasePoint n → ℝ) (U : Set (PhasePoint n)) :
    KAM.torusUnion (H ∘ S) U = S ⁻¹' KAM.torusUnion H (S.symm ⁻¹' U) := by
  apply Set.ext
  intro x
  change x ∈ KAM.torusUnion (H ∘ S) U ↔ S x ∈ KAM.torusUnion H (S.symm ⁻¹' U)
  constructor
  · rintro ⟨K, hK, hU, θ, rfl⟩
    have hT := transportTorus S.symm (symplectic_symm S hS) hK
    have he : (H ∘ S) ∘ S.symm = H := by
      funext y
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [he] at hT
    refine ⟨S ∘ K, hT, ?_, θ, rfl⟩
    rintro y ⟨φ, rfl⟩
    change S.symm (S (K φ)) ∈ U
    rw [S.symm_apply_apply]
    exact hU ⟨φ, rfl⟩
  · rintro ⟨K, hK, hU, θ, hθ⟩
    refine ⟨S.symm ∘ K, transportTorus S hS hK, ?_, θ, ?_⟩
    · rintro y ⟨φ, rfl⟩
      exact hU (show K φ ∈ Set.range K from ⟨φ, rfl⟩)
    · rw [Function.comp_apply, hθ, S.symm_apply_apply]

/-- KAM stability is preserved by a linear symplectic change of variables
whenever its preimages preserve density one at the origin. -/
theorem transportStable
    (hDensity : ∀ A : Set (PhasePoint n), KAM.DensityOneAtZero A →
      KAM.DensityOneAtZero (S ⁻¹' A))
    {H : PhasePoint n → ℝ} (hH : KAM.KAMStable H) :
    KAM.KAMStable (H ∘ S) := by
  intro U hU
  rw [transportUnion S hS H U]
  have hV : S.symm ⁻¹' U ∈ 𝓝 (0 : PhasePoint n) := by
    apply S.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [map_zero] using hU
  exact hDensity _ (hH _ hV)

end Symplectic

/-- Permuting whole canonical pairs preserves the KAM symplectic form. -/
theorem change_symplectic (σ : Equiv.Perm (Fin n)) (u v : PhasePoint n) :
    KAM.symplectic (change σ u) (change σ v) = KAM.symplectic u v :=
  Equiv.sum_comp σ (fun i => (u i).1 * (v i).2 - (u i).2 * (v i).1)

/-- The rational realization uses the same canonical symplectic form. -/
theorem rational_change_symplectic (u v : PhasePoint 3) :
    KAM.symplectic (Rational.change u) (Rational.change v) = KAM.symplectic u v :=
  Rational.change_symplectic u v

end Elliptic.Transport