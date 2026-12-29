module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Energy
@[expose] public section
noncomputable section
namespace Elliptic
open Set

/-- For the complete variant the branch where the two weighted actions
agree is invariant. On the zero level the sign of B + 2CL separates it
from the second branch. -/
theorem complete_linear_actions {a T : ℝ} {x : ℝ → PhasePoint 2}
    (arc : Arc (two a true) x T) (h0 : a * act (x 0 0) = act (x 0 1))
    (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin 2) :
    act (x t i) = act (x 0 i) := by
  let L := fun z : PhasePoint 2 => a * act (z 0) - act (z 1)
  let B := fun z : PhasePoint 2 => factor (z 0) * factor (z 1)
  let C := fun z : PhasePoint 2 => weight true (a * act (z 0)) (act (z 1))
  let F := fun z => B z + 2 * C z * L z
  have pos (z) : 0 < B z := mul_pos (factor_pos _) (factor_pos _)
  have init : L (x 0) = 0 := sub_eq_zero.mpr h0
  have initial : 0 < F (x 0) := by simpa [F, init] using pos (x 0)
  have hd : Differentiable ℝ (two a true) :=
    fun z => (two_analytic a true z (mem_univ z)).differentiableAt
  have split (s : ℝ) (hs : s ∈ Icc 0 T) :
      L (x s) = 0 ∨ B (x s) + C (x s) * L (x s) = 0 := by
    apply mul_eq_zero.mp
    calc
      _ = two a true (x s) := by change L _ * _ = L (x s) * B (x s) + C (x s) * L (x s)^2; ring
      _ = two a true (x 0) := arc_energy hd arc s hs
      _ = 0 := by change L (x 0) * B (x 0) + C (x 0) * L (x 0)^2 = 0; rw [init]; ring
  have hc : Continuous F := by
    simp only [F, B, C, L, weight, factor, act, ite_true]
    fun_prop
  refine linear_actions arc t ht ?_ i
  intro s hs
  have sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right (hs.2.trans ht.2)
  rcases split s (sub ⟨hs.1, le_rfl⟩) with h | h
  · exact sub_eq_zero.mp h
  have neg : F (x s) < 0 := by unfold F; linarith [pos (x s)]
  have cx : ContinuousOn x (Icc 0 s) :=
    fun u hu => ((arc u (sub hu)).mono sub).continuousWithinAt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hs.1 (hc.comp_continuousOn cx)
    (show (0 : ℝ) ∈ Icc (F (x s)) (F (x 0)) from ⟨neg.le, initial.le⟩)
  change B (x u) + 2 * C (x u) * L (x u) = 0 at he
  rcases split u (sub hu) with hz | hz
  · rw [hz, mul_zero, add_zero] at he
    exact False.elim ((pos _).ne' he)
  · exfalso
    linarith [pos (x u)]

/-- On the second momentum axis the nontrivial zero is obtained by
crossing (1 + I)^7 I = 1 at a positive action. -/
theorem complete_extra_zero (a : ℝ) :
    ∃ x : PhasePoint 2, two a true x = 0 ∧ a * act (x 0) ≠ act (x 1) := by
  let f := fun p : ℝ => (1 + p^2 / 2)^7 * (p^2 / 2)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨p, hp, h⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hf.continuousOn
    (show (1 : ℝ) ∈ Icc (f 0) (f 2) by norm_num [f])
  have hn : p ≠ 0 := by rintro rfl; norm_num [f] at h
  refine ⟨![(0,0), (0,p)], ?_, ?_⟩
  · have hs : factor (0,p) = 1 := by simp [factor_squares]
    change two a true ![(0,0), (0,p)] = 0
    norm_num [two, weight, hs, show factor (0,0) = 1 by norm_num [factor_squares], act]
    unfold f at h
    linear_combination (p^2/2) * h
  · simp [act]
    exact (show 0 < p ^ 2 / 2 by positivity).ne

end Elliptic
