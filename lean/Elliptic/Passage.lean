module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Basic
public import Elliptic.Graph
@[expose] public section
noncomputable section
namespace Elliptic

open Set

/-- Extract the last lower hit before the first upper hit. -/
theorem passage {f : ℝ → ℝ} {a b T : ℝ} (ht : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hab : a < b) (hf : f 0 < a) (hg : b ≤ f T) :
    ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ f s = a ∧ f t = b ∧
      ∀ r ∈ Icc s t, f r ∈ Icc a b := by
  have hb : (Icc 0 T ∩ f ⁻¹' {b}).Nonempty := by
    obtain ⟨t,hm,he⟩ := intermediate_value_Icc ht hc
      (show b ∈ Icc (f 0) (f T) from ⟨(hf.trans hab).le,hg⟩)
    exact ⟨t,hm,he⟩
  obtain ⟨t,⟨ht',het⟩,hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := b))) inter_subset_left).exists_isLeast hb
  change f t = b at het
  have hc' := hc.mono (Icc_subset_Icc_right ht'.2)
  have ha : (Icc 0 t ∩ f ⁻¹' {a}).Nonempty := by
    obtain ⟨s,hm,he⟩ := intermediate_value_Icc ht'.1 hc'
      (show a ∈ Icc (f 0) (f t) from ⟨hf.le, by linarith⟩)
    exact ⟨s,hm,he⟩
  obtain ⟨s,⟨hs,hes⟩,hmax⟩ :=
    (isCompact_Icc.of_isClosed_subset (hc'.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := a))) inter_subset_left).exists_isGreatest ha
  change f s = a at hes
  refine ⟨s,t,hs.1,hs.2.lt_of_ne (by rintro rfl; linarith),ht'.2,hes,het,?_⟩
  intro r hr
  have hr0 := hs.1.trans hr.1
  constructor
  · by_contra! hlo
    obtain ⟨z,hz,hze⟩ := intermediate_value_Icc hr.2
      (hc'.mono (Icc_subset_Icc_left hr0))
      (show a ∈ Icc (f r) (f t) from ⟨hlo.le,by linarith⟩)
    have hzr : z ≤ r := (hmax (show z ∈ Icc 0 t ∩ f ⁻¹' {a} from
      ⟨⟨hr0.trans hz.1,hz.2⟩,hze⟩)).trans hr.1
    exact hlo.ne (hz.1.antisymm hzr ▸ hze)
  · by_contra! hhi
    obtain ⟨z,hz,hze⟩ := intermediate_value_Icc hr0
      (hc'.mono (Icc_subset_Icc_right hr.2))
      (show b ∈ Icc (f 0) (f r) from ⟨by linarith,hhi.le⟩)
    have hrz : r ≤ z := hr.2.trans (hmin (show z ∈ Icc 0 T ∩ f ⁻¹' {b} from
      ⟨⟨hz.1,hz.2.trans (hr.2.trans ht'.2)⟩,hze⟩))
    exact hhi.ne' (hrz.antisymm hz.2 ▸ hze)

/-- First hitting a prescribed radius bounds the entire preceding arc. -/
theorem first_hit {f : ℝ → ℝ} {T b : ℝ} (ht : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T))
    (hf : f 0 < b) (hg : b ≤ f T) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ f t = b ∧ ∀ r ∈ Icc 0 t, f r ≤ b := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc ht hc (show b ∈ Icc (f 0) (f T) from ⟨hf.le,hg⟩)
  obtain ⟨t,⟨ht',het⟩,hmin⟩ :=
    (isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := b))) inter_subset_left).exists_isLeast
      (show (Icc 0 T ∩ f ⁻¹' {b}).Nonempty from ⟨z,hz,he⟩)
  refine ⟨t,ht'.1,ht'.2,het,?_⟩
  intro r hr
  by_contra! h
  obtain ⟨q,hq,hqe⟩ := intermediate_value_Icc hr.1
    (hc.mono (Icc_subset_Icc_right (hr.2.trans ht'.2)))
    (show b ∈ Icc (f 0) (f r) from ⟨hf.le,h.le⟩)
  have hrq := hr.2.trans (hmin (show q ∈ Icc 0 T ∩ f ⁻¹' {b} from
    ⟨⟨hq.1,hq.2.trans (hr.2.trans ht'.2)⟩,hqe⟩))
  exact h.ne' (hrq.antisymm hq.2 ▸ hqe)

theorem radius_controls_norm {n : ℕ} (x : PhasePoint n) {r : ℝ} (hr : 0 < r)
    (hx : radiusSq x < r^2) : ‖x‖ < r := by
  rw [pi_norm_lt_iff hr]
  intro i
  have hi : 2 * act (x i) ≤ radiusSq x :=
    Finset.single_le_sum (f := fun j => 2 * act (x j))
      (fun j _ => mul_nonneg (by norm_num) (act_nonneg _)) (Finset.mem_univ i)
  unfold act at hi
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff]
  constructor
  · nlinarith [sq_abs (x i).1, sq_nonneg (x i).2]
  · nlinarith [sq_abs (x i).2, sq_nonneg (x i).1]

theorem small_radius {n : ℕ} {f : PhasePoint n → ℝ} (hf : ContinuousAt f 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, radiusSq x ≤ d → |f x - f 0| < ε := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hf ε he
  refine ⟨r^2 / 2, by positivity, fun x hx => ?_⟩
  rw [← Real.dist_eq]
  apply h
  rw [dist_zero_right]
  exact radius_controls_norm x hr (by nlinarith)

end Elliptic
