module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Prepared
public import Elliptic.Physical

/-!
# Uniform hitting on a fixed action rectangle (§2)

The rate, threshold and error constant are chosen before the ratio and
reduced fraction. The time parameter of the final arc is Hamiltonian time.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Active

open Set Branch Averaging
open scoped ContDiff

/-- The original active Hamiltonian on lifted angle-action pairs. -/
def physical (c : ℝ × ℝ → ℝ) (ν α : ℝ) (z : PhasePoint 2) : ℝ :=
  angleL ν α z * angleB z + c (actions z) * angleL ν α z ^ 2

/-- The same Hamiltonian in Cartesian coordinates. -/
def cartesian (c : ℝ × ℝ → ℝ) (ν α : ℝ) (x : PhasePoint 2) : ℝ :=
  let L := ν * (α * act (x 0) - act (x 1))
  L * (factor (x 0) * factor (x 1)) + c (act (x 0), act (x 1)) * L ^ 2

variable {r rMax u v ν α h l R T : ℝ} {c : ℝ × ℝ → ℝ} {p q : ℕ}
  {z : ℝ → PhasePoint 2}

theorem physical_cartesian (arc : Arc (physical c ν α) z T)
    (hz : ∀ t ∈ Icc 0 T, ∀ i, 0 < (z t i).2) :
    Arc (cartesian c ν α) (polar ∘ z) T := by
  apply arc.polar_of_eqOn hz
  intro y hy
  simp only [physical, angleL, angleB, actions, cartesian, act_polar _ (hy _).le,
    factor_polar _ (hy _).le]

/-- Transfer the entire prepared arc. The bijection of closed intervals
lets us retain the level and the action box at *every* physical time. -/
private theorem Prepared.transfer (a : Prepared r rMax u v ν α c p q h l R)
    (hh : 0 < h) (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ c x) :
    ∃ (T : ℝ) (z : ℝ → PhasePoint 2) (τ : ℝ → ℝ), 0 < T ∧ Arc (physical c ν α) z T ∧
      τ 0 = 0 ∧ τ a.t = T ∧ MapsTo τ (Icc 0 a.t) (Icc 0 T) ∧
      (∀ s ∈ Icc 0 a.t, z (τ s) = a.z s) ∧
      ∀ t ∈ Icc 0 T, z t ∈ box (lower r u) (upper rMax v) ∧
        physical c ν α (z t) = h ∧ angleL ν α (z t) = angleRoot c h (z t) := by
  let g := fun x => Real.sqrt (angleB x ^ 2 + 4 * c (Branch.actions x) * h)
  have dB := contDiff_angleB.differentiable (by simp)
  have dC := (hc.comp contDiff_actions).differentiable (by simp)
  have dL := differentiable_angleL ν α
  have disc (s : ℝ) (hs : s ∈ Icc 0 a.t) :
      0 < angleB (a.z s) ^ 2 + 4 * c (Branch.actions (a.z s)) * h := by
    have hb := angleB_pos (a.z s)
    have hn := hc0 (Branch.actions (a.z s)) (a.actions s hs 0).le (a.actions s hs 1).le
    positivity
  have dk (s : ℝ) (hs : s ∈ Icc 0 a.t) :
      DifferentiableAt ℝ (reduced c ν α h) (a.z s) :=
    (dL _).sub (differentiableAt_smallRoot (dB _) (dC _) (angleB_pos _) (disc s hs))
  have level (s : ℝ) (hs : s ∈ Icc 0 a.t) :
      angleL ν α (a.z s) = angleRoot c h (a.z s) :=
    sub_eq_zero.mp ((a.reducedArc.energy_local dk s hs).trans (sub_eq_zero.mpr a.root))
  have pos (s : ℝ) (hs : s ∈ Icc 0 a.t) : 0 < g (a.z s) := Real.sqrt_pos.mpr (disc s hs)
  have cg : Continuous g :=
    ((dB.continuous.pow 2).add ((dC.continuous.const_mul 4).mul_const h)).sqrt
  have cz : ContinuousOn a.z (Icc 0 a.t) := fun s hs => (a.reducedArc s hs).continuousWithinAt
  have speed (s : ℝ) (hs : s ∈ Icc 0 a.t) :
      field (reduced c ν α h) (a.z s) = (g (a.z s))⁻¹ • field (physical c ν α) (a.z s) := by
    have he : field (physical c ν α) (a.z s) = g (a.z s) • field (reduced c ν α h) (a.z s) :=
      (field_energy (dL _) (dB _) (dC _) (angleB_pos _) (disc s hs) (level s hs)).2
    rw [he, inv_smul_smul₀ (pos s hs).ne']
  obtain ⟨T, z, τ, hT, arc, hτ, link⟩ := a.reducedArc.timeChange a.pos
    ((cg.comp_continuousOn cz).inv₀ fun s hs => (pos s hs).ne')
    (fun s hs => inv_pos.mpr (pos s hs)) speed
  refine ⟨T, z, τ, hT, arc, hτ.zero, hτ.last, hτ.bijOn.mapsTo, link, ?_⟩
  intro t ht
  obtain ⟨s, hs, rfl⟩ := hτ.bijOn.surjOn ht
  rw [link s hs]
  refine ⟨?_, ((eq_smallRoot_iff (angleB_pos _) (disc s hs) _).mp (level s hs)).1, level s hs⟩
  intro i
  simpa only [Rotating.y_snd] using a.inside hs i

/-- The stopping theorem identifies the Cartesian path but leaves its
final time existential. Extend the path constantly at each end so that a
hit on this total function always gives a hit on the given closed arc. -/
private theorem Prepared.reaches (a : Prepared r rMax u v ν α c p q h l R)
    {τ : ℝ → ℝ} (hT : 0 < T) (arc : Arc (physical c ν α) z T)
    (hz : ∀ t ∈ Icc 0 T, ∀ i, 0 < (z t i).2)
    (h0 : τ 0 = 0) (ht : τ a.t = T) (hτ : MapsTo τ (Icc 0 a.t) (Icc 0 T))
    (link : ∀ s ∈ Icc 0 a.t, z (τ s) = a.z s)
    (run : ∀ m : Motion (0 : Fin 2) (cartesian c ν α) u v (2 + 2*α)
        (box (lower r u) (upper rMax v)) p q ν h l R 0,
      ∃ A : Stopped (0 : Fin 2) (cartesian c ν α) u v (2 + 2*α), A.x = m.x) :
    ∃ t ∈ Icc 0 T, v ≤ (z t 0).2 := by
  let clip := fun s => (projIcc 0 T hT.le s).val
  let x := fun s => polar (z (clip s))
  have eq (s : ℝ) (hs : s ∈ Icc 0 T) : x s = polar (z s) := by
    simp only [x, clip, projIcc_of_mem _ hs]
  have hx : Arc (cartesian c ν α) x (τ a.t) := by
    rw [ht]
    intro s hs
    rw [eq s hs]
    exact (physical_cartesian arc hz s hs).congr_of_mem eq hs
  have match0 : x 0 = polar (a.z 0) := by
    have hi := link 0 (left_mem_Icc.mpr a.pos.le)
    rw [h0] at hi
    rw [eq 0 (left_mem_Icc.mpr hT.le), hi]
  have pos0 := a.actions 0 (left_mem_Icc.mpr a.pos.le)
  have ini : radiusSq (x 0) ≤ (2 + 2*α) * u := by
    rw [match0, radiusSq_polar (fun i => (pos0 i).le), Fin.sum_univ_two, a.initial]
    linarith only [a.second]
  have fst : act (x 0 0) = u := by rw [match0, act_polar 0 (pos0 0).le, a.initial]
  have acteq (s : ℝ) (hs : s ∈ Icc 0 a.t) : act (x (τ s) 0) = (a.z s 0).2 := by
    rw [eq _ (hτ hs), link s hs, act_polar 0 (a.actions s hs 0).le]
  obtain ⟨A, hA⟩ := run (a.motion x τ h0 (by rwa [ht]) hx ini fst acteq)
  have hit := A.hit
  rw [hA] at hit
  let s := clip (A.τ A.T)
  have hs : s ∈ Icc 0 T := (projIcc 0 T hT.le (A.τ A.T)).property
  exact ⟨s, hs, hit.trans_eq (act_polar 0 (hz s hs 0).le)⟩

/-- Select the first time at the upper action, including that endpoint. -/
private theorem first_crossing {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (h0 : f 0 < v) (reach : ∃ t ∈ Icc 0 T, v ≤ f t) :
    ∃ t ∈ Ioc 0 T, f t = v ∧ ∀ s ∈ Ico 0 t, f s < v := by
  obtain ⟨b, hb, hv⟩ := reach
  have compact : IsCompact (Icc 0 T ∩ f ⁻¹' Ici v) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, htv⟩, least⟩ := compact.exists_isLeast ⟨b, hb, hv⟩
  have pos : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact h0.not_ge htv)
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2))
    (show v ∈ Icc (f 0) (f t) from ⟨h0.le, htv⟩)
  have est : s = t := hs.2.antisymm (least ⟨⟨hs.1, hs.2.trans ht.2⟩, he.ge⟩)
  refine ⟨t, ⟨pos, ht.2⟩, est ▸ he, ?_⟩
  intro r hr
  exact lt_of_not_ge fun h => hr.2.not_ge (least ⟨⟨hr.1, hr.2.le.trans ht.2⟩, h⟩)

/-- On the small branch the action error is the root divided by the rate.
The same constant works for the whole box and for every ratio. -/
private theorem error_bound (lo hi : ℝ) (hν : 0 < ν) :
    ∃ C > 0, ∀ (c : ℝ × ℝ → ℝ) (α h : ℝ), 0 < h → ∀ y ∈ box lo hi,
      angleL ν α y = angleRoot c h y →
      |(y 1).2 - α * (y 0).2| ≤ C * h := by
  obtain ⟨M, hm, bound⟩ := root_bound lo hi
  refine ⟨(M + 1) / ν, by positivity, ?_⟩
  intro c α h hh y hy level
  obtain ⟨pos, small⟩ := bound c h hh y hy
  rw [← level, angleL] at pos small
  rw [abs_sub_comm, abs_of_pos (pos_of_mul_pos_right pos hν.le), div_mul_eq_mul_div,
    le_div_iff₀ hν, mul_comm]
  linarith only [small, hh]

private theorem energy_eq (D : ℝ) (q : ℕ) :
    Real.exp (-(4*D)*(q:ℝ)) = Real.exp (-D*q)^4 := by
  rw [← Real.exp_natCast_mul]
  congr 1
  norm_num
  ring

/-- Uniform excursion estimate of §2. The physical arc starts at action
`u` and stops at its first hit of `v`. The energy and the transverse
action estimate hold throughout the closed interval. -/
theorem uniform_hit (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v) (hν : 0 < ν)
    (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x : ℝ × ℝ, 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ c x) :
    ∃ D > 0, ∃ C > 0, ∃ N : ℕ, 8 ≤ N ∧
    ∀ α ∈ Icc r rMax, ∀ p q : ℕ, N ≤ q → Nat.Coprime p q →
      |α - (p:ℝ)/q| ≤ Real.exp (-(8*D)*q) →
      ∃ (T : ℝ) (z : ℝ → PhasePoint 2), 0 < T ∧ Arc (physical c ν α) z T ∧
        Arc (cartesian c ν α) (polar ∘ z) T ∧
        (z 0 0).2 = u ∧ (z T 0).2 = v ∧ (∀ t ∈ Ico 0 T, (z t 0).2 < v) ∧
        ∀ t ∈ Icc 0 T, z t ∈ box (lower r u) (upper rMax v) ∧
          physical c ν α (z t) = Real.exp (-(4*D)*q) ∧
          |(z t 1).2 - α * (z t 0).2| ≤ C * Real.exp (-(4*D)*q) := by
  obtain ⟨δ, hδ, R, hR, prep⟩ := prepare hr hrMax hu hv hν hc hc0
  have hmax := hr.trans_le hrMax
  -- Selection supplies Motion.stopped for every admissible motion on this box.
  obtain ⟨D, N, hD, sel⟩ := Averaging.select (hi := upper rMax v) (lower_pos hr hu)
    (show 0 ≤ rMax+1 by positivity) hν hR (le_refl 0) hδ hu hv
  obtain ⟨C, hC, err⟩ := error_bound (lower r u) (upper rMax v) hν
  refine ⟨D, hD, C, hC, max 8 N, le_max_left _ _, ?_⟩
  intro α hα p q hq cop det
  rw [detuning_eq] at det
  obtain ⟨hh, h₁, small, h8, run⟩ := sel q ((le_max_right _ _).trans hq)
  have hp : 0 < p := by
    by_contra! h
    have hz : p = 0 := by omega
    rw [hz, Nat.coprime_zero_left] at cop
    omega
  have hpq : (p:ℝ)/q ≤ rMax+1 := by nlinarith only [hα.2, (abs_le.mp det).1, hh, h₁]
  obtain ⟨a⟩ := prep α hα p q hp h8 cop _ _ hh (Real.exp_pos (-D*q)) small det
  obtain ⟨S, z, τ, hS, arc, h0, ht, hτ, link, along⟩ := a.transfer hh hc hc0
  have hz (t : ℝ) (ht : t ∈ Icc 0 S) (i : Fin 2) : 0 < (z t i).2 :=
    (lower_pos hr hu).trans_le ((along t ht).1 i).1
  have reach := a.reaches hS arc hz h0 ht hτ link (by
    intro m
    obtain ⟨A, _, _, hA⟩ := run p hp cop hpq m
    exact ⟨A, hA⟩)
  have init : (z 0 0).2 = u := by
    have hi := link 0 (left_mem_Icc.mpr a.pos.le)
    rw [h0] at hi
    rw [hi, a.initial]
  have cz : ContinuousOn z (Icc 0 S) := fun t h => (arc t h).continuousWithinAt
  have cf : ContinuousOn (fun t => (z t 0).2) (Icc 0 S) := (continuousOn_pi.mp cz 0).snd
  obtain ⟨T, hT, last, before⟩ := first_crossing cf (init.trans_lt hv) reach
  have sub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hT.2
  have short : Arc (physical c ν α) z T := fun t ht => (arc t (sub ht)).mono sub
  refine ⟨T, z, hT.1, short, physical_cartesian short (fun t ht => hz t (sub ht)),
    init, last, before, ?_⟩
  intro t ht
  obtain ⟨inside, energy, level⟩ := along t (sub ht)
  rw [energy_eq]
  exact ⟨inside, energy, err c α _ hh _ inside level⟩

end Elliptic.Active
