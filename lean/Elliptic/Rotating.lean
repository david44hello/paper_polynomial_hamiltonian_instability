module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Branch
public import Elliptic.MeanField

/-!
# Subtracting the rational rotation (§2)

The arc and its rotating lift use the same reduced time.  The translation
has velocity given by the rational linear Hamiltonian, so the entire
remainder, including the detuning, is `Branch.detunedError`.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Rotating

open Set Branch
open scoped ContDiff

variable (p q : ℕ) (ν : ℝ) (x : ℝ → PhasePoint 2) (z : ℝ)

/-- The displacement of the free rational flow on the real angle lifts. -/
def translation (p q : ℕ) (ν z : ℝ) : PhasePoint 2 :=
  MeanField.rotate p q ν z 0

/-- State in the rotating frame at reduced time `z`. -/
def y (p q : ℕ) (ν : ℝ) (x : ℝ → PhasePoint 2) (z : ℝ) : PhasePoint 2 :=
  x z - translation p q ν z

theorem rotate_eq_add (u : PhasePoint 2) :
    MeanField.rotate p q ν z u = u + translation p q ν z := by
  simp [translation, MeanField.rotate]

@[simp] theorem actions_translation : actions (translation p q ν z) = 0 := by
  simp [actions, translation, Prod.ext_iff]

@[simp] theorem y_zero : y p q ν x 0 = x 0 := by
  have ht : translation p q ν 0 = 0 := by
    funext i
    simp [translation, MeanField.rotate, Prod.ext_iff]
  rw [y, ht, sub_zero]

@[simp] theorem y_snd (j : Fin 2) : (y p q ν x z j).2 = (x z j).2 := by
  simp [y, translation]

@[simp] theorem actions_y : actions (y p q ν x z) = actions (x z) := by
  simp only [actions, y_snd]

@[simp] theorem y_add_translation :
    y p q ν x z + translation p q ν z = x z :=
  sub_add_cancel _ _

@[simp] theorem rotate_y : MeanField.rotate p q ν z (y p q ν x z) = x z := by
  rw [rotate_eq_add, y_add_translation]

/-- The velocity being subtracted is evaluated at the original state. -/
theorem hasDerivAt_translation (u : PhasePoint 2) :
    HasDerivAt (translation p q ν) (field (angleL ν (p / (q : ℝ))) u) z := by
  have he : translation p q ν =
      fun s : ℝ => s • field (angleL ν (p / (q : ℝ))) u := by
    rw [field_angleL]
    funext s i
    fin_cases i <;> simp [translation, MeanField.rotate]
  rw [he]
  simpa only [one_smul] using
    (hasDerivAt_id' z).smul_const (field (angleL ν (p / (q : ℝ))) u)

theorem angleW_eq_W0 : angleW = MeanField.W0 := by
  funext u
  simp only [angleW, angleB, MeanField.W0, one_div, mul_inv]

/-- The minus sign in the Hamiltonian of the translated reciprocal is
the minus sign in the definition of the leading field. -/
theorem field_neg_angleW (u : PhasePoint 2) :
    field (fun w => -angleW (w + translation p q ν z)) u = MeanField.f p q ν z u := by
  simp only [MeanField.f, rotate_eq_add, angleW_eq_W0]
  funext i
  simp [field]

/-- The detuned error along the rotating lift. -/
def remainder (c : ℝ × ℝ → ℝ) (p q : ℕ) (ν α h : ℝ) (x : ℝ → PhasePoint 2)
    (z : ℝ) : PhasePoint 2 :=
  detunedError c ν α (p / (q : ℝ)) h (translation p q ν z) (y p q ν x z)

variable {ν x z} {c : ℝ × ℝ → ℝ} {α h t : ℝ} {s : Set (ℝ × ℝ)}

/-- Exact subtraction at all times of the arc, including the endpoints. -/
theorem ode (arc : Arc (fun u => angleL ν α u - angleRoot c h u) x t)
    (hz : z ∈ Icc 0 t) :
    HasDerivWithinAt (y p q ν x)
      (h • MeanField.f p q ν z (y p q ν x z) + remainder c p q ν α h x z)
      (Icc 0 t) z := by
  rw [remainder, detunedError, field_neg_angleW, add_comm, sub_add_cancel, y_add_translation]
  exact (arc z hz).sub (hasDerivAt_translation p q ν z (x z)).hasDerivWithinAt

/-- The `ode` and `rem` clauses of `Averaging.Motion` with constants fixed
before choosing the rational approximation, actual ratio, energy or arc. -/
theorem exists_remainder (hs : IsCompact s) (hc : ContDiff ℝ ∞ c) (ν : ℝ) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ (p q : ℕ) (α h : ℝ), |h| ≤ δ → |α - p / (q : ℝ)| ≤ h ^ 2 →
      ∀ (x : ℝ → PhasePoint 2) (t : ℝ), Arc (fun u => angleL ν α u - angleRoot c h u) x t →
      (∀ z ∈ Icc 0 t, actions (x z) ∈ s) →
      ∃ r : ℝ → PhasePoint 2,
        (∀ z ∈ Icc 0 t, HasDerivWithinAt (y p q ν x)
          (h • MeanField.f p q ν z (y p q ν x z) + r z) (Icc 0 t) z) ∧
        ∀ z ∈ Icc 0 t, ‖r z‖ ≤ R * h ^ 2 := by
  obtain ⟨δ, hd, A, ha, bound⟩ := detuned_error_C1 hs hc
  refine ⟨δ, hd, A + |ν|, add_nonneg ha (abs_nonneg _), ?_⟩
  intro p q α h hh hdet x t arc inside
  refine ⟨remainder c p q ν α h x, fun _ hz => ode p q arc hz, ?_⟩
  intro z hz
  have hy : actions (y p q ν x z) ∈ s := by
    rw [actions_y]
    exact inside z hz
  exact (bound h hh ν α _ hdet _ (actions_translation p q ν z) _ hy).2.1

end Elliptic.Rotating
