module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
@[expose] public section
noncomputable section
namespace Elliptic

theorem phase_retention (T l : ℝ) (A c s : ℝ → ℝ)
    (_ht : 0 ≤ T) (hl : 0 < l)
    (hs : ContinuousOn s (Set.Icc 0 T)) (hs0 : s 0 < 0)
    (ha : ∀ t ∈ Set.Icc 0 T, l ≤ A t ∧ A t ≤ 1/4)
    (hc : ∀ t ∈ Set.Icc 0 T, c t ^ 2 + s t ^ 2 = 1)
    (hw : ∀ t ∈ Set.Icc 0 T,
      |(1 - A t ^ 2) / (1 + A t ^ 2 - 2 * A t * c t) - 1| ≤ l/8) :
    ∀ t ∈ Set.Icc 0 T, s t ≤ -(1/2) ∧
      l / 4 ≤ -4 * A t * (1 - A t ^ 2) * s t /
        (1 + A t ^ 2 - 2 * A t * c t)^2 := by
  have control (t : ℝ) (ht' : t ∈ Set.Icc 0 T) :
      0 < 1 + A t ^ 2 - 2 * A t * c t ∧
      1 + A t ^ 2 - 2 * A t * c t ≤ 2 ∧ 1/4 ≤ s t ^ 2 := by
    have hcircle := hc t ht'
    obtain ⟨hlo,hhi⟩ := ha t ht'
    have hpos := hl.trans_le hlo
    have c1 : c t ≤ 1 := by nlinarith [sq_nonneg (s t)]
    have c2 : -1 ≤ c t := by nlinarith [sq_nonneg (s t)]
    have dp : 0 < 1 + A t ^ 2 - 2 * A t * c t := by
      nlinarith [mul_le_mul_of_nonneg_left c1 hpos.le]
    have du : 1 + A t ^ 2 - 2 * A t * c t ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left c2 hpos.le]
    refine ⟨dp, du, ?_⟩
    obtain ⟨lo,hi⟩ := abs_le.mp (hw t ht')
    have upper := (div_le_iff₀ dp).mp (show (1 - A t ^ 2) /
        (1 + A t ^ 2 - 2 * A t * c t) ≤ l/8 + 1 from by linarith)
    have lower := (le_div_iff₀ dp).mp (show -(l/8) + 1 ≤
        (1 - A t ^ 2) / (1 + A t ^ 2 - 2 * A t * c t) from by linarith)
    have small := mul_le_mul_of_nonneg_left du hl.le
    have cu : c t - A t ≤ 1/8 := by
      apply le_of_mul_le_mul_left _ hpos
      nlinarith
    have cl : -(1/8) ≤ c t - A t := by
      apply le_of_mul_le_mul_left _ hpos
      nlinarith
    have : -1/2 ≤ c t := by linarith
    have : c t ≤ 1/2 := by linarith
    nlinarith
  intro t ht'
  obtain ⟨dp,du,ss⟩ := control t ht'
  have neg : s t < 0 := by
    by_contra! hn
    have sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht'.2
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht'.1 (hs.mono sub)
      (show (0 : ℝ) ∈ Set.Icc (s 0) (s t) from ⟨hs0.le,hn⟩)
    have := (control r (sub hr)).2.2
    rw [he] at this
    norm_num at this
  have half : s t ≤ -(1/2) := by nlinarith
  obtain ⟨hlo,hhi⟩ := ha t ht'
  have hpos := hl.trans_le hlo
  have hsq : 1/2 ≤ 1 - A t ^ 2 := by nlinarith
  refine ⟨half, (le_div_iff₀ (sq_pos_of_pos dp)).mpr ?_⟩
  calc
    _ ≤ l / 4 * 2^2 := by gcongr
    _ = 4 * l * (1/2) * (1/2) := by ring
    _ ≤ 4 * A t * (1 - A t ^ 2) * (-s t) := by
      have : 1/2 ≤ -s t := by linarith
      gcongr
    _ = _ := by ring

end Elliptic
