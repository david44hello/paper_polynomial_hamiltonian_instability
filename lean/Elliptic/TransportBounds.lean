module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.OriginLift

/-!
# Real orbit bounds for the change of variables in §4

The distance in state space controls both real actions. All the estimates
are uniform in the angles, since period translations fix the actions.
-/

@[expose] public section
noncomputable section
namespace Elliptic.TransportBounds

open Set Filter Metric
open scoped Topology

variable {a u C δ ρ ε R h : ℝ}

theorem action_dist_le (x y : Ray.State) :
    dist x.2.1 y.2.1 ≤ dist x y := by
  calc
    _ ≤ dist x.2 y.2 := by rw [Prod.dist_eq (x := x.2)]; exact le_max_left _ _
    _ ≤ dist x y := by rw [Prod.dist_eq (x := x)]; exact le_max_right _ _

/-- Both real action errors are bounded by the change in state. -/
theorem real_action_bounds {p z : PhasePoint 2} {d : ℝ}
    (hd : dist (Tube.realState h z) (Tube.realState h p) ≤ d) :
    |(z 0).2 - (p 0).2| ≤ d ∧ |(z 1).2 - (p 1).2| ≤ d := by
  have hb := (action_dist_le _ _).trans hd
  simpa only [Tube.realState, Prod.dist_eq, max_le_iff, Complex.isometry_ofReal.dist_eq,
    Real.dist_eq] using hb

/-- A displacement of at most `d` costs at most `(1+a)*d` in the equation
of the ray. The energy shift contributes one further `|h|`. -/
theorem transport_of_bounds {p z : PhasePoint 2} {d : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hδ : d + 2*|h| < δ) (hd : d < u/2)
    (hε : 3*|h| + (1+a)*d < ε)
    (hJ : (p 0).2 ∈ Icc (3*u/4) (9*u/4))
    (hI : |(p 1).2 - a*(p 0).2| ≤ 2*|h|)
    (hz : dist (Tube.realState h z) (Tube.realState h p) ≤ d) :
    Tube.realState h z ∈ Tube.near a u δ ∧
      (z 0).2 ∈ Ioo (u/4) (4*u) ∧ |(z 1).2 - (a*(z 0).2 - h)| < ε := by
  obtain ⟨h₀, h₁⟩ := real_action_bounds hz
  refine ⟨?_, ?_, ?_⟩
  · have hJ' : (p 0).2 ∈ Icc (u/4) (4*u) := by
      constructor <;> linarith only [hu, hJ.1, hJ.2]
    have hp := OriginLift.realState_mem_near hJ' hI (r := δ - d) (by linarith only [hδ])
    obtain ⟨w, hw, hpw⟩ := mem_thickening_iff.mp hp
    refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
    exact (dist_triangle _ (Tube.realState h p) _).trans_lt (by linarith only [hz, hpw])
  · constructor <;> linarith only [hu, hd, hJ.1, hJ.2, abs_le.mp h₀]
  · have hmul : |a*((z 0).2 - (p 0).2)| ≤ a*d := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left h₀ ha.le
    apply lt_of_le_of_lt _ hε
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁, abs_le.mp hI, abs_le.mp hmul,
      neg_le_abs h, le_abs_self h]

/-- The cutoff works for both signs of the energy and includes zero.
It is independent of both the original and the transported point. -/
theorem eventually_transport (ha : 0 < a) (hu : 0 < u) (hC : 0 < C)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, |h| < ρ ∧ ∀ p z : PhasePoint 2,
      (p 0).2 ∈ Icc (3*u/4) (9*u/4) →
      |(p 1).2 - a*(p 0).2| ≤ 2*|h| →
      dist (Tube.realState h z) (Tube.realState h p) ≤ 2*C*|h| →
      Tube.realState h z ∈ Tube.near a u δ ∧
        (z 0).2 ∈ Ioo (u/4) (4*u) ∧ |(z 1).2 - (a*(z 0).2 - h)| < ε := by
  have small (k : ℝ) (hk : 0 < k) {b : ℝ} (hb : 0 < b) :
      ∀ᶠ h : ℝ in 𝓝 0, k * |h| < b := by
    refine Metric.eventually_nhds_iff.mpr ⟨b/k, div_pos hb hk, fun h hh => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hh
  filter_upwards [ball_mem_nhds (0 : ℝ) hρ, small (2*C+2) (by positivity) hδ,
    small (2*C) (by positivity) (half_pos hu),
    small (3+(1+a)*(2*C)) (by positivity) hε] with h hh hnear hJ hI
  refine ⟨by simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using hh, ?_⟩
  intro p z hp hIp hz
  exact transport_of_bounds ha hu (by rwa [add_mul] at hnear) hJ
    (by rwa [add_mul, mul_assoc (1+a)] at hI) hp hIp hz

/-- The complex actions of the entire tube obey the same bound regardless
of the angular period chosen for the representative. -/
theorem near_action_bound (ha : 0 < a) (hu : 0 < u) {z : Ray.State}
    (hz : z ∈ Tube.near a u δ) :
    ‖z.2.1‖ < δ + max (4*u) (4*a*u) := by
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp hz
  have hw' : ‖w.2.1‖ ≤ max (4*u) (4*a*u) := by
    obtain ⟨x, hx, l, hl, rfl⟩ := hw
    obtain ⟨k, rfl⟩ := hl
    obtain ⟨_, ⟨⟨t, θ, φ⟩, ht, rfl⟩, rfl⟩ := hx
    have ht₁ : u/4 ≤ t := ht.1.1
    have ht₂ : t ≤ 4*u := ht.1.2
    have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht₁
    simp only [Ray.base, Tube.shift, Prod.snd_add, Prod.fst_add, add_zero, Prod.norm_def,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos ht₀]
    exact max_le_max ht₂ (by linarith only [mul_le_mul_of_nonneg_left ht₂ ha.le])
  rw [← dist_zero_right] at hw' ⊢
  exact (dist_triangle _ w.2.1 _).trans_lt
    (add_lt_add_of_lt_of_le ((action_dist_le z w).trans_lt hzw) hw')

/-- The margin of the larger of the two endpoint actions suffices as
a tube radius for the Fourier action ball. -/
theorem exists_near_action_ball (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) :
    ∃ δ > 0, ∀ z ∈ Tube.near a u δ, z.2.1 ∈ ball (0 : Fourier.V) R := by
  refine ⟨R - max (4*u) (4*a*u), sub_pos.mpr (max_lt h₁ h₂), fun z hz => ?_⟩
  rw [mem_ball_zero_iff]
  simpa only [sub_add_cancel] using near_action_bound ha hu hz

/-- In real coordinates the same radius controls both actions directly. -/
theorem real_actions_lt {z : PhasePoint 2} (ha : 0 < a) (hu : 0 < u)
    (hz : Tube.realState h z ∈ Tube.near a u (R - max (4*u) (4*a*u))) :
    |(z 0).2| < R ∧ |(z 1).2| < R := by
  simpa only [Tube.realState, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs,
    sub_add_cancel, max_lt_iff] using near_action_bound ha hu hz

/-- Choose the action scale first, then a positive tube radius. -/
theorem eventually_near_action_ball (ha : 0 < a) (hR : 0 < R) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), 4*u < R ∧ 4*a*u < R ∧
      ∃ δ > 0, ∀ z ∈ Tube.near a u δ, z.2.1 ∈ ball (0 : Fourier.V) R := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R/4 by positivity),
    Ioo_mem_nhdsGT (show 0 < R/(4*a) by positivity)] with u hu hv
  have h₁ : 4*u < R := by linarith only [hu.2]
  have h₂ : 4*a*u < R := by
    rw [mul_comm (4*a)]
    exact (lt_div_iff₀ (by positivity : 0 < 4*a)).mp hv.2
  exact ⟨h₁, h₂, exists_near_action_ball ha hu.1 h₁ h₂⟩

end Elliptic.TransportBounds
