module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs

/-!
# Completeness by control of the squared radius on energy levels

We first obtain a bound for every finite solution segment. A uniform local
existence time on the resulting compact ball rules out a finite supremum
of reachable times. Uniqueness makes the segments agree, and the same
argument for the negative vector field supplies the other half of the flow.
-/

@[expose] public section
noncomputable section
namespace Elliptic

open Set Filter Metric
open scoped Topology

namespace Continuation

variable {n : ℕ} {H : PhasePoint n → ℝ}

/-- The canonical Hamiltonian vector field is tangent to each energy level. -/
theorem fderiv_field_eq_zero (H : PhasePoint n → ℝ) (x : PhasePoint n) :
    fderiv ℝ H x (field H x) = 0 := by
  let L := fderiv ℝ H x
  have hsplit : field H x = ∑ i : Fin n,
      (L (Pi.single i (0, 1)) • (Pi.single i (1, 0) : PhasePoint n) -
       L (Pi.single i (1, 0)) • (Pi.single i (0, 1) : PhasePoint n)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · ext <;> simp [field, L]
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  rw [hsplit, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp only [map_sub, map_smul, smul_eq_mul, L]
  ring

theorem contDiff_field (hH : AnalyticOnNhd ℝ H univ) : ContDiff ℝ 1 (field H) := by
  have hL : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv.contDiff
  apply contDiff_pi.mpr
  intro i
  exact (hL.clm_apply (contDiff_const (c := Pi.single i (0, 1)))).prodMk
    (hL.clm_apply (contDiff_const (c := Pi.single i (1, 0)))).neg

private theorem differentiable_radiusSq : Differentiable ℝ (radiusSq (n := n)) := by
  unfold radiusSq act
  fun_prop

private theorem radiusSq_nonneg (x : PhasePoint n) : 0 ≤ radiusSq x := by
  unfold radiusSq act
  positivity

/-- The product sup norm is controlled even if there are no coordinates. -/
theorem norm_le_one_add_radiusSq (x : PhasePoint n) : ‖x‖ ≤ 1 + radiusSq x := by
  refine (pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (radiusSq_nonneg x))).2 ?_
  intro i
  have hi : 2 * act (x i) ≤ radiusSq x :=
    Finset.single_le_sum (f := fun j => 2 * act (x j))
      (fun j _ => by unfold act; positivity) (Finset.mem_univ i)
  unfold act at hi
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have aux (a : ℝ) : |a| ≤ 1 + a ^ 2 := by
    nlinarith [sq_nonneg (|a| - 1), sq_abs a]
  exact max_le ((aux _).trans (by nlinarith [sq_nonneg (x i).2]))
    ((aux _).trans (by nlinarith [sq_nonneg (x i).1]))

variable {V : PhasePoint n → PhasePoint n} {x : ℝ → PhasePoint n} {T : ℝ}

/-- Conservation for either time direction, including the endpoints. -/
theorem energy_eq (hH : Differentiable ℝ H)
    (hV : ∀ y, fderiv ℝ H y (V y) = 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (V (x t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : H (x t) = H (x 0) := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (H ∘ x) 0 s := by
    rw [← hV (x s)]
    exact (hH (x s)).hasFDerivAt.comp_hasDerivAt s (hx s ⟨hs.1, hs.2.trans ht.2⟩)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (H ∘ x) (fun _ => 0) h
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact sub_eq_zero.mp (by simpa using (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hc |>.symm)

/-- Grönwall on a solution segment with fixed initial energy. -/
theorem radiusSq_le_exp (hH : Differentiable ℝ H)
    (hV : ∀ y, fderiv ℝ H y (V y) = 0) {K : ℝ}
    (hb : ∀ y, H y = H (x 0) →
      |fderiv ℝ radiusSq y (V y)| ≤ K * (1 + radiusSq y))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (V (x t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    1 + radiusSq (x t) ≤ (1 + radiusSq (x 0)) * Real.exp (K * t) := by
  let r := fun s => 1 + radiusSq (x s)
  let d := fun s => fderiv ℝ radiusSq (x s) (V (x s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt r (d s) s :=
    ((differentiable_radiusSq (x s)).hasFDerivAt.comp_hasDerivAt s (hx s hs)).const_add 1
  have hn (s : ℝ) : ‖r s‖ = 1 + radiusSq (x s) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (add_nonneg zero_le_one (radiusSq_nonneg _)))
  have hbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖d s‖ ≤ K * ‖r s‖ + 0 := by
    rw [hn, Real.norm_eq_abs, add_zero]
    exact hb _ (energy_eq hH hV hx (Ico_subset_Icc_self hs))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (HasDerivAt.continuousOn hd)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    le_rfl hbound t ht
  rwa [hn, gronwallBound_ε0, hn, sub_zero] at h

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → E} {u w : ℝ → E} {a t : ℝ}

private def splice (a : ℝ) (u w : ℝ → E) (s : ℝ) : E :=
  if s ≤ a then u s else w s

/-- At the join the two one-sided derivatives agree because the values agree. -/
private theorem hasDerivAt_splice (heq : u a = w a)
    (hl : t ≤ a → HasDerivWithinAt u (v (u t)) (Iic a) t)
    (hr : a ≤ t → HasDerivWithinAt w (v (w t)) (Ici a) t) :
    HasDerivAt (splice a u w) (v (splice a u w t)) t := by
  have el (s : ℝ) (hs : s ∈ Iic a) : splice a u w s = u s := ite_eq_left hs
  have er (s : ℝ) (hs : s ∈ Ici a) : splice a u w s = w s := by
    rcases (mem_Ici.mp hs).eq_or_lt with h | h
    · subst s
      exact (el a self_mem_Iic).trans heq
    · exact ite_eq_right h.not_ge
  have dl (h : t ≤ a) : HasDerivWithinAt (splice a u w) (v (splice a u w t)) (Iic a) t := by
    rw [el t h]
    exact (hl h).congr_of_mem el h
  have dr (h : a ≤ t) : HasDerivWithinAt (splice a u w) (v (splice a u w t)) (Ici a) t := by
    rw [er t h]
    exact (hr h).congr_of_mem er h
  rcases lt_trichotomy t a with h | h | h
  · exact (dl h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (dl h.le).union (dr h.ge)
  · exact (dr h.le).hasDerivAt (Ici_mem_nhds h)

/-- On a compact set of initial points, Picard–Lindelöf gives a common
positive time of existence. We retain full derivatives at both endpoints. -/
theorem uniform_local_time [CompleteSpace E] (hv : ContDiff ℝ 1 v)
    {C : Set E} (hc : IsCompact C) :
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
  · intro z _
    obtain ⟨r, hr, ε, hε, h⟩ :=
      (hv.contDiffAt (x := z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall z r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr),
      ε / 2, half_pos hε, ?_⟩
    intro y hy
    obtain ⟨u, h0, hu⟩ := h y hy
    refine ⟨u, h0, fun t ht => hu t ?_⟩
    rcases ht with ⟨ht₁, ht₂⟩
    constructor <;> linarith

/-- A compact set contains every endpoint reachable from `y` by time `B`.
The compact set is allowed to depend on both `y` and `B`. -/
def CompactEndpoints (v : E → E) (y : E) : Prop :=
  ∀ B : ℝ, ∃ C : Set E, IsCompact C ∧ ∀ (T : ℝ) (u : ℝ → E), T ∈ Icc 0 B → u 0 = y →
    (∀ t ∈ Icc 0 T, HasDerivAt u (v (u t)) t) → u T ∈ C

/-- A finite upper bound on the maximal forward time contradicts the
uniform extension time at all reachable endpoints. -/
theorem exists_segment [CompleteSpace E] (hv : ContDiff ℝ 1 v) {y : E}
    (hb : CompactEndpoints v y) (b : ℝ) :
    ∃ u : ℝ → E, u 0 = y ∧ ∀ t ∈ Icc 0 b, HasDerivAt u (v (u t)) t := by
  let S : Set ℝ := {T | 0 ≤ T ∧ ∃ u : ℝ → E, u 0 = y ∧
    ∀ t ∈ Icc 0 T, HasDerivAt u (v (u t)) t}
  have hne : S.Nonempty := by
    obtain ⟨u, h0, ε, hε, hu⟩ :=
      (hv.contDiffAt (x := y)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    refine ⟨0, le_rfl, u, h0, fun t ht => hu t ?_⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact ⟨by linarith, by linarith⟩
  suffices h : ¬ BddAbove S by
    obtain ⟨T, ⟨_, u, h0, hu⟩, hT⟩ := not_bddAbove_iff.mp h b
    exact ⟨u, h0, fun t ht => hu t ⟨ht.1, ht.2.trans hT.le⟩⟩
  intro hbounded
  obtain ⟨C, hc, hc'⟩ := hb (sSup S)
  obtain ⟨δ, hδ, hlocal⟩ := uniform_local_time hv hc
  obtain ⟨T, hT, hnear⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hδ)
  have hle := le_csSup hbounded hT
  obtain ⟨hT₀, u, hu₀, hu⟩ := hT
  obtain ⟨w, hw₀, hw⟩ := hlocal _ (hc' T u ⟨hT₀, hle⟩ hu₀ hu)
  let z := w ∘ (fun t => t - T)
  have heq : u T = z T := by simp [z, hw₀]
  have hz (t : ℝ) (ht : t ∈ Icc T (T + δ)) : HasDerivAt z (v (z t)) t := by
    have hmem : t - T ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    simpa [z] using (hw (t - T) hmem).scomp t ((hasDerivAt_id' t).sub_const T)
  have hext : T + δ ∈ S := by
    refine ⟨add_nonneg hT₀ hδ.le, splice T u z, (ite_eq_left hT₀).trans hu₀, ?_⟩
    intro t ht
    exact hasDerivAt_splice heq (fun h => (hu t ⟨ht.1, h⟩).hasDerivWithinAt)
      (fun h => (hz t ⟨h, ht.2⟩).hasDerivWithinAt)
  exact (not_lt.mpr (le_csSup hbounded hext)) (sub_lt_iff_lt_add.mp hnear)

/-- Local Lipschitz continuity suffices for uniqueness on a closed segment
because the union of the two images is compact. -/
theorem eqOn_segment (hv : ContDiff ℝ 1 v) (h0 : u 0 = w 0)
    (hu : ∀ t ∈ Icc 0 a, HasDerivAt u (v (u t)) t)
    (hw : ∀ t ∈ Icc 0 a, HasDerivAt w (v (w t)) t) : EqOn u w (Icc 0 a) := by
  have cu := HasDerivAt.continuousOn hu
  have cw := HasDerivAt.continuousOn hw
  let C := u '' Icc 0 a ∪ w '' Icc 0 a
  have hc : IsCompact C := (isCompact_Icc.image_of_continuousOn cu).union
    (isCompact_Icc.image_of_continuousOn cw)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hv.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => v) (s := fun _ => C)
    (fun _ _ => hK) cu (fun t ht => (hu t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ht)))
    cw (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ ht => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ht))) h0

/-- Take the value at time `t` from a segment of length `t + 1`.
By uniqueness it agrees locally with a single solution segment. -/
theorem exists_forward [CompleteSpace E] (hv : ContDiff ℝ 1 v) {y : E}
    (hb : CompactEndpoints v y) :
    ∃ u : ℝ → E, u 0 = y ∧ ∀ t ≥ 0, HasDerivWithinAt u (v (u t)) (Ici 0) t := by
  choose γ h0 hγ using exists_segment hv hb
  let u := fun t : ℝ => γ (t + 1) t
  have agree (b : ℝ) : EqOn u (γ b) (Icc 0 b) := by
    intro t ht
    exact eqOn_segment (a := t) hv ((h0 (t + 1)).trans (h0 b).symm)
      (fun s hs => hγ _ s ⟨hs.1, hs.2.trans (lt_add_one t).le⟩)
      (fun s hs => hγ _ s ⟨hs.1, hs.2.trans ht.2⟩) ⟨ht.1, le_rfl⟩
  refine ⟨u, h0 _, ?_⟩
  intro t ht
  have he : u =ᶠ[𝓝[Ici 0] t] γ (t + 1) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one t))] with s hs hs'
    exact agree _ ⟨hs, hs'⟩
  exact (hγ (t + 1) t ⟨ht, (lt_add_one t).le⟩).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    he ht

/-- Time reversal for the negative field, followed by gluing the half-lines.
The resulting curve has a two-sided derivative also at the initial time. -/
theorem exists_global [CompleteSpace E] (hv : ContDiff ℝ 1 v) {y : E}
    (hp : CompactEndpoints v y) (hm : CompactEndpoints (-v) y) :
    ∃ u : ℝ → E, u 0 = y ∧ ∀ t, HasDerivAt u (v (u t)) t := by
  obtain ⟨u, hu₀, hu⟩ := exists_forward hv hp
  obtain ⟨w, hw₀, hw⟩ := exists_forward hv.neg hm
  have hrev (t : ℝ) (ht : t ≤ 0) :
      HasDerivWithinAt (w ∘ Neg.neg) (v ((w ∘ Neg.neg) t)) (Iic 0) t := by
    have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic 0) (Ici 0) := fun _ h => neg_nonneg.mpr h
    simpa [Function.comp_def] using
      (hw (-t) (neg_nonneg.mpr ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmap
  have heq : (w ∘ Neg.neg) 0 = u 0 := by simp [hw₀, hu₀]
  exact ⟨splice 0 (w ∘ Neg.neg) u, by simp [splice, hw₀],
    fun t => hasDerivAt_splice heq (hrev t) (hu t)⟩

end ODE

/-- The energy-specific constant `K` gives compact endpoint bounds on every
finite time interval. -/
theorem compactEndpoints_of_radiusSq_bound (hH : Differentiable ℝ H)
    (hV : ∀ y, fderiv ℝ H y (V y) = 0) {y : PhasePoint n} {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z, H z = H y → |fderiv ℝ radiusSq z (V z)| ≤ K * (1 + radiusSq z)) :
    CompactEndpoints V y := by
  intro B
  refine ⟨closedBall 0 ((1 + radiusSq y) * Real.exp (K * B)), isCompact_closedBall _ _, ?_⟩
  intro T u hT hu₀ hu
  rw [mem_closedBall, dist_zero_right]
  have h := radiusSq_le_exp hH hV (K := K) (x := u) (by rwa [hu₀]) hu
    (t := T) ⟨hT.1, le_rfl⟩
  rw [hu₀] at h
  exact (norm_le_one_add_radiusSq _).trans (h.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT.2 hK))
      (add_nonneg zero_le_one (radiusSq_nonneg _))))

end Continuation

/-- The growth constant may depend on any differentiable first integral.
This allows the reduced energy in the three-degree construction. -/
theorem completeFlow_of_firstIntegral_radiusSq_bound {n : ℕ} {H J : PhasePoint n → ℝ}
    (hH : AnalyticOnNhd ℝ H univ) (hJ : Differentiable ℝ J)
    (hcons : ∀ x, fderiv ℝ J x (field H x) = 0)
    (hb : ∀ h : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : PhasePoint n, J x = h →
      |fderiv ℝ radiusSq x (field H x)| ≤ K * (1 + radiusSq x)) : CompleteFlow H := by
  intro y
  obtain ⟨K, hK, hk⟩ := hb (J y)
  apply Continuation.exists_global (Continuation.contDiff_field hH)
  · exact Continuation.compactEndpoints_of_radiusSq_bound hJ hcons hK hk
  · refine Continuation.compactEndpoints_of_radiusSq_bound hJ ?_ hK ?_
    · intro x
      simp [hcons]
    · intro x hx
      simpa using hk x hx

/-- An analytic Hamiltonian is complete if the absolute rate of change of
the squared radius grows at most linearly in `1 + radiusSq` on each energy
level. The constant may depend arbitrarily on the energy. -/
theorem completeFlow_of_radiusSq_bound {n : ℕ} {H : PhasePoint n → ℝ}
    (hH : AnalyticOnNhd ℝ H univ)
    (hb : ∀ h : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : PhasePoint n, H x = h →
      |fderiv ℝ radiusSq x (field H x)| ≤ K * (1 + radiusSq x)) : CompleteFlow H := by
  exact completeFlow_of_firstIntegral_radiusSq_bound hH
    (fun x => (hH x (mem_univ x)).differentiableAt)
    (Continuation.fderiv_field_eq_zero H) hb

end Elliptic
