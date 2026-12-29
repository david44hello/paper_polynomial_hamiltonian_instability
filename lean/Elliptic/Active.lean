module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Branch
public import Elliptic.Exit
public import Elliptic.Selection
@[expose] public section
noncomputable section
namespace Elliptic

namespace Active
open Set Branch
open scoped ContDiff Topology

def reduced (c : ℝ × ℝ → ℝ) (ν α h : ℝ) (x : PhasePoint 2) :=
  angleL ν α x - angleRoot c h x

def slab (a b l r : ℝ) : Set (PhasePoint 2) :=
  (fun x : PhasePoint 2 => ((x 0).2, (x 1).2)) ⁻¹' (Ioo a b ×ˢ Ioo l r)

theorem slab_open (a b l r : ℝ) : IsOpen (slab a b l r) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)

theorem slab_closure {a b l r : ℝ} {z : PhasePoint 2} (hz : z ∈ closure (slab a b l r)) :
    (z 0).2 ∈ Icc a b ∧ (z 1).2 ∈ Icc l r := by
  have hc : IsClosed (actions ⁻¹' (Icc a b ×ˢ Icc l r)) :=
    (isClosed_Icc.prod isClosed_Icc).preimage contDiff_actions.continuous
  have hs : slab a b l r ⊆ actions ⁻¹' (Icc a b ×ˢ Icc l r) :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  exact closure_minimal hs hc hz

theorem level_const {H : PhasePoint 2 → ℝ} {t : ℝ} {y : ℝ → PhasePoint 2}
    (arc : Arc H y t) (diff : ∀ r ∈ Icc 0 t, DifferentiableAt ℝ H (y r))
    (s : ℝ) (hs : s ∈ Icc 0 t) : H (y s) = H (y 0) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivWithinAt (H ∘ y) 0 (Icc 0 s) r := by
    have hr' : r ∈ Icc 0 t := ⟨hr.1,hr.2.trans hs.2⟩
    nth_rw 1 [← Continuation.fderiv_field_eq_zero H (y r)]
    exact (diff r hr').hasFDerivAt.comp_hasDerivWithinAt r
      ((arc r hr').mono (Icc_subset_Icc_right hs.2))
  have hb := (convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  simpa [sub_eq_zero] using hb

theorem field_bound {S : Set (ℝ × ℝ)} {c : ℝ × ℝ → ℝ}
    (hs : IsCompact S) (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ δ → ∀ ν α : ℝ,
    ∃ K ≥ 0, ∀ z : PhasePoint 2, actions z ∈ S →
      DifferentiableAt ℝ (reduced c ν α h) z ∧
      ContDiffAt ℝ 1 (field (reduced c ν α h)) z ∧ ‖field (reduced c ν α h) z‖ ≤ K := by
  obtain ⟨d,hd,R,hR,he⟩ := rotating_error_C1 hs hc
  obtain ⟨M,hM,hf⟩ := leading_field_C1 hs
  obtain ⟨e,he₀,hreg⟩ := angle_regular hs hc.continuous
  refine ⟨min d e,lt_min hd he₀,?_⟩
  intro h hh hsmall ν α
  let v : PhasePoint 2 := ![(ν * α, 0), (-ν, 0)]
  let g := fun y => -angleW (y + (0 : PhasePoint 2))
  let E := rotatingError c (angleL ν α) h 0
  have hid : field (reduced c ν α h) = fun y => E y + v + h • field g y := by
    funext y
    unfold E rotatingError g reduced v
    rw [add_zero,field_angleL]
    abel
  refine ⟨R*h^2+‖v‖+h*M, by positivity,?_⟩
  intro z hz
  obtain ⟨hd',he'⟩ := le_min_iff.mp hsmall
  obtain ⟨de,be,_⟩ := he h (by rwa [abs_of_pos hh]) _ (differentiable_angleL ν α) 0
    rfl z hz
  obtain ⟨df,bf,_⟩ := hf 0 rfl z hz
  have discr := hreg h (by rwa [abs_of_pos hh]) z hz
  have dr : DifferentiableAt ℝ (angleRoot c h) z :=
    differentiableAt_smallRoot (contDiff_angleB.differentiable (by simp) z)
      ((hc.comp contDiff_actions).differentiable (by simp) z) (angleB_pos _) discr
  refine ⟨(differentiable_angleL ν α z).sub dr,?_⟩
  rw [hid]
  constructor
  · have de' : ContDiffAt ℝ ∞ E z := de
    have df' : ContDiffAt ℝ ∞ (field g) z := df
    have hh' : ContDiffAt ℝ ∞ (fun y => E y + v + h • field g y) z :=
      (de'.add contDiffAt_const).add ((contDiffAt_const (c := h)).smul df')
    exact hh'.of_le (by simp)
  · calc
      _ ≤ ‖E z + v‖ + ‖h • field g z‖ := norm_add_le _ _
      _ ≤ (‖E z‖ + ‖v‖) + ‖h • field g z‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
        exact add_le_add (add_le_add be le_rfl) (mul_le_mul_of_nonneg_left bf hh.le)

theorem root_bound (lo hi : ℝ) : ∃ M ≥ 0, ∀ c : ℝ × ℝ → ℝ, ∀ h : ℝ, 0 < h →
    ∀ z ∈ Averaging.box lo hi, 0 < angleRoot c h z ∧ angleRoot c h z ≤ M*h := by
  obtain ⟨C,hC,b⟩ := MeanField.uniform_W0_bounds (fun _ => lo) (fun _ => hi)
  refine ⟨2*C,by positivity,?_⟩
  intro c h hh z hz
  have hp := smallRoot_pos (angleB_pos z) (c (actions z)) hh
  have hb := (b z hz).1
  have he : MeanField.W0 z = 1 / angleB z := by
    unfold MeanField.W0 angleB
    rw [div_mul_div_comm,one_mul]
  rw [he,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (angleB_pos z))] at hb
  refine ⟨hp,?_⟩
  have ha := abs_smallRoot_le (angleB_pos z) le_rfl (c (actions z)) h
  rw [abs_of_pos hp,abs_of_pos hh] at ha
  have hb' : 2 / angleB z ≤ 2*C := by
    rw [show 2 / angleB z = 2 * (1 / angleB z) by ring]
    gcongr
  exact ha.trans (mul_le_mul_of_nonneg_right hb' hh.le)

end Active
end Elliptic
