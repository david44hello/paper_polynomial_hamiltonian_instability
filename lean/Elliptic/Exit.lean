module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Basic
public import Elliptic.Continuation

/-!
# A Hamiltonian arc up to first exit or a prescribed time

For the reduced flow in §2 the speed bound and regularity are only available
on the closure of the region of interest. Until exit, a finite time horizon
therefore confines the solution to a compact set even for unbounded regions.
-/

@[expose] public section
noncomputable section
namespace Elliptic

open Set Metric

namespace Exit

variable {E : Type*} {u : ℝ → E} {a : ℝ}

/-- The first time outside an open set still maps into its closure. -/
private theorem first_exit [TopologicalSpace E] {U : Set E} (hU : IsOpen U)
    (hu : ContinuousOn u (Icc 0 a)) (h0 : u 0 ∈ U)
    (hout : ∃ s ∈ Icc 0 a, u s ∉ U) :
    ∃ t ∈ Ioc 0 a, u t ∉ U ∧ MapsTo u (Icc 0 t) (closure U) := by
  have hc : IsCompact (Icc 0 a ∩ u ⁻¹' Uᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hu.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  obtain ⟨s, hs, hs'⟩ := hout
  obtain ⟨t, ⟨⟨ht₀, hta⟩, htout⟩, hmin⟩ := hc.exists_isLeast ⟨s, hs, hs'⟩
  have ht : 0 < t := ht₀.lt_of_ne (by rintro rfl; exact htout h0)
  refine ⟨t, ⟨ht, hta⟩, htout, ?_⟩
  have hbefore : MapsTo u (Ico 0 t) U := by
    intro r hr
    by_contra hrout
    exact hr.2.not_ge (hmin ⟨⟨hr.1, hr.2.le.trans hta⟩, hrout⟩)
  rw [← closure_Ico ht.ne]
  apply hbefore.closure_of_continuousOn
  rw [closure_Ico ht.ne]
  exact hu.mono (Icc_subset_Icc_right hta)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E}

/-- Join a segment to a solution based at its endpoint. Both derivatives at
the join equal the vector field there. -/
private theorem extend_segment {w : ℝ → E} {δ : ℝ} (ha : 0 ≤ a)
    (hu : ∀ t ∈ Icc 0 a, HasDerivAt u (v (u t)) t)
    (hw₀ : w 0 = u a) (hw : ∀ t ∈ Icc 0 δ, HasDerivAt w (v (w t)) t) :
    ∃ y : ℝ → E, y 0 = u 0 ∧ ∀ t ∈ Icc 0 (a + δ), HasDerivAt y (v (y t)) t := by
  let z := w ∘ (fun t => t - a)
  let y := fun t => if t ≤ a then u t else z t
  have el : EqOn y u (Iic a) := fun _ h => ite_eq_left h
  have er : EqOn y z (Ici a) := by
    intro s hs
    rcases (mem_Ici.mp hs).eq_or_lt with h | h
    · subst s
      simp [y, z, hw₀]
    · exact ite_eq_right h.not_ge
  refine ⟨y, el ha, ?_⟩
  intro t ht
  have dl (h : t ≤ a) : HasDerivWithinAt y (v (y t)) (Iic a) t := by
    rw [el h]
    exact (hu t ⟨ht.1, h⟩).hasDerivWithinAt.congr_of_mem (fun _ hs => el hs) h
  have dr (h : a ≤ t) : HasDerivWithinAt y (v (y t)) (Ici a) t := by
    have hmem : t - a ∈ Icc 0 δ := ⟨sub_nonneg.mpr h, by linarith [ht.2]⟩
    have hz : HasDerivAt z (v (z t)) t := by
      simpa [z] using (hw (t - a) hmem).scomp t ((hasDerivAt_id' t).sub_const a)
    rw [er h]
    exact hz.hasDerivWithinAt.congr_of_mem (fun _ hs => er hs) h
  rcases lt_trichotomy t a with h | h | h
  · exact (dl h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (dl h.le).union (dr h.ge)
  · exact (dr h.le).hasDerivAt (Ici_mem_nhds h)

variable [CompleteSpace E] {C : Set E}

/-- Variant of `Continuation.uniform_local_time` requiring regularity only
at the points of the compact set. -/
private theorem uniform_time (hc : IsCompact C) (hv : ∀ z ∈ C, ContDiffAt ℝ 1 v z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ C, ∃ u : ℝ → E, u 0 = y ∧
      ∀ t ∈ Icc 0 δ, HasDerivAt u (v (u t)) t := by
  refine hc.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, by simp⟩
  · rintro A B hAB ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun y hy => h y (hAB hy)⟩
  · rintro A B ⟨a, ha, hA⟩ ⟨b, hb, hB⟩
    refine ⟨min a b, lt_min ha hb, ?_⟩
    rintro y (hy | hy)
    · obtain ⟨u, h0, hu⟩ := hA y hy
      exact ⟨u, h0, fun t ht => hu t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    · obtain ⟨u, h0, hu⟩ := hB y hy
      exact ⟨u, h0, fun t ht => hu t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩
  · intro z hz
    obtain ⟨r, hr, ε, hε, h⟩ :=
      (hv z hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr),
      ε / 2, half_pos hε, ?_⟩
    intro y hy
    obtain ⟨u, h0, hu⟩ := h y hy
    refine ⟨u, h0, fun t ht => hu t ?_⟩
    rcases ht with ⟨ht₁, ht₂⟩
    constructor <;> linarith

/-- The supremum argument of `Continuation.exists_segment` for a fixed
horizon. Only endpoints reachable by that horizon need to lie in `C`. -/
private theorem segment_to {x : E} {T : ℝ} (hc : IsCompact C)
    (hv : ∀ z ∈ C, ContDiffAt ℝ 1 v z) (hx : x ∈ C)
    (hb : ∀ a ∈ Icc 0 T, ∀ u : ℝ → E, u 0 = x →
      (∀ t ∈ Icc 0 a, HasDerivAt u (v (u t)) t) → u a ∈ C) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivAt u (v (u t)) t := by
  let S : Set ℝ := {a | 0 ≤ a ∧ ∃ u : ℝ → E, u 0 = x ∧
    ∀ t ∈ Icc 0 a, HasDerivAt u (v (u t)) t}
  obtain ⟨δ, hδ, hlocal⟩ := uniform_time hc hv
  have hne : S.Nonempty := ⟨δ, hδ.le, hlocal x hx⟩
  by_contra h
  have hbound : T ∈ upperBounds S := by
    rintro a ⟨_, u, h0, hu⟩
    by_contra! ha
    exact h ⟨u, h0, fun t ht => hu t ⟨ht.1, ht.2.trans ha.le⟩⟩
  obtain ⟨a, ha, hnear⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hδ)
  have haT := hbound ha
  obtain ⟨ha₀, u, hu₀, hu⟩ := ha
  obtain ⟨w, hw₀, hw⟩ := hlocal _ (hb a ⟨ha₀, haT⟩ u hu₀ hu)
  obtain ⟨y, hy₀, hy⟩ := extend_segment ha₀ hu hw₀ hw
  have hext : a + δ ∈ S := ⟨add_nonneg ha₀ hδ.le, y, hy₀.trans hu₀, hy⟩
  exact (sub_lt_iff_lt_add.mp hnear).not_ge (le_csSup ⟨T, hbound⟩ hext)

end Exit

/-- Starting in an open set with bounded, locally C¹ Hamiltonian field on
its closure, a solution exists until it reaches the boundary or time `T`. -/
theorem arc_until_exit {n : ℕ} {H : PhasePoint n → ℝ} {U : Set (PhasePoint n)}
    (hU : IsOpen U) (hv : ∀ z ∈ closure U, ContDiffAt ℝ 1 (field H) z)
    (K : ℝ) (hk : 0 ≤ K) (hB : ∀ z ∈ closure U, ‖field H z‖ ≤ K)
    {x : PhasePoint n} (hx : x ∈ U) {T : ℝ} (ht : 0 < T) :
    ∃ (t : ℝ) (y : ℝ → PhasePoint n), 0 < t ∧ t ≤ T ∧ y 0 = x ∧ Arc H y t ∧
      (∀ s ∈ Set.Icc 0 t, y s ∈ closure U) ∧ (y t ∉ U ∨ t = T) := by
  by_contra hstop
  -- A departure on any segment of length at most T gives a stopped arc.
  have stay {a : ℝ} (ha : a ≤ T) {u : ℝ → PhasePoint n} (hu₀ : u 0 = x)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (field H (u s)) s) : MapsTo u (Icc 0 a) U := by
    intro s hs
    by_contra hout
    obtain ⟨t, ⟨ht₀, hta⟩, hexit, hcl⟩ := Exit.first_exit hU (HasDerivAt.continuousOn hu)
      (hu₀.symm ▸ hx) ⟨s, hs, hout⟩
    exact hstop ⟨t, u, ht₀, hta.trans ha, hu₀,
      fun r hr => (hu r ⟨hr.1, hr.2.trans hta⟩).hasDerivWithinAt,
      fun _ hr => hcl hr, Or.inl hexit⟩
  let C := closedBall x (K * T) ∩ closure U
  have hc : IsCompact C := (isCompact_closedBall _ _).inter_right isClosed_closure
  have hxC : x ∈ C := ⟨mem_closedBall_self (mul_nonneg hk ht.le), subset_closure hx⟩
  have endpoints (a : ℝ) (ha : a ∈ Icc 0 T) (u : ℝ → PhasePoint n) (hu₀ : u 0 = x)
      (hu : ∀ s ∈ Icc 0 a, HasDerivAt u (field H (u s)) s) : u a ∈ C := by
    have hstay := stay ha.2 hu₀ hu
    refine ⟨?_, subset_closure (hstay ⟨ha.1, le_rfl⟩)⟩
    have hdist := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hu s hs).hasDerivWithinAt)
      (fun s hs => hB _ (subset_closure (hstay (Ico_subset_Icc_self hs)))) a ⟨ha.1, le_rfl⟩
    rw [hu₀, sub_zero] at hdist
    rw [mem_closedBall, dist_eq_norm]
    exact hdist.trans (mul_le_mul_of_nonneg_left ha.2 hk)
  obtain ⟨y, hy₀, hy⟩ := Exit.segment_to hc (fun z hz => hv z hz.2) hxC endpoints
  exact hstop ⟨T, y, ht, le_rfl, hy₀, fun s hs => (hy s hs).hasDerivWithinAt,
    fun _ hs => subset_closure (stay le_rfl hy₀ hy hs), Or.inr rfl⟩

end Elliptic
