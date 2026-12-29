module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Physical
public import Elliptic.InversePolar
public import Elliptic.Generating
public import Elliptic.Tube
public import Elliptic.Sampling
public import Elliptic.Canonical

/-!
# Old action-angle dynamics near the origin (§4)

`lift` and `eventually_lift` give the physical-time curve on the small branch.
`LiftAt.real_eq` identifies its Hamiltonian locally with the real restriction
of `Generating.K`. The branch selection uses the slope at the physical
solution, so no division by the energy or by the completion coefficient occurs.
-/

@[expose] public section
noncomputable section
namespace Elliptic.OriginLift

open Set Filter Branch
open scoped Topology

/-- The small-branch Hamiltonian in the old angle-action pairs. -/
def K (a : ℝ) (c : Bool) (h : ℝ) (z : PhasePoint 2) : ℝ :=
  angleL 1 a z - angleRoot (c2 a c) h z

variable {a u h r : ℝ} {c : Bool} {z : PhasePoint 2}

/-- The derivative of the energy polynomial with respect to its level variable. -/
def speed (a : ℝ) (c : Bool) (z : PhasePoint 2) : ℝ :=
  angleB z + 2 * c2 a c (actions z) * angleL 1 a z

/-- The discriminant before the division by the square of the angular factor. -/
def disc (a : ℝ) (c : Bool) (h : ℝ) (z : PhasePoint 2) : ℝ :=
  angleB z ^ 2 + 4 * c2 a c (actions z) * h

/-- `Generating.K` with the energy, actions and angles in `Ray.State` order. -/
def generatingK (a : ℝ) (c : Bool) (w : Ray.State) : ℂ :=
  Generating.K a c w.2.1 w.2.2 w.1

theorem K_zero (a : ℝ) (c : Bool) : K a c 0 = angleL 1 a := by
  funext y
  simp [K, angleRoot]

/-- With the pairs ordered as (angle, action), the second angle runs backwards. -/
theorem field_K_zero (a : ℝ) (c : Bool) (z : PhasePoint 2) :
    field (K a c 0) z = ![(a, 0), (-1, 0)] := by
  rw [K_zero, field_angleL, one_mul]

theorem rate_K_zero (a : ℝ) (c : Bool) (z : PhasePoint 2) :
    Canonical.rate (K a c 0) z = 1 := by
  change -(field (K a c 0) z 1).1 = 1
  simp [field_K_zero]

/-! ### Compatibility with the holomorphic branch -/

open scoped ComplexOrder in
theorem smallRoot_real {b k h : ℝ} (hb : 0 < b) (hd : 0 ≤ b ^ 2 + 4 * k * h) :
    Generating.smallRoot b k h = ↑(smallRoot b k h) := by
  have hd' : Generating.disc b k h = Complex.ofReal ((b ^ 2 + 4 * k * h) / b ^ 2) := by
    unfold Generating.disc
    push_cast
    rw [add_div, div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hb.ne'))]
  have hp : (0 : ℂ) ≤ Complex.ofReal ((b ^ 2 + 4 * k * h) / b ^ 2) :=
    Complex.zero_le_real.mpr (div_nonneg hd (sq_nonneg b))
  have he : Generating.denom b k h = Complex.ofReal (b + Real.sqrt (b ^ 2 + 4 * k * h)) := by
    rw [Generating.denom, hd', Complex.sqrt_of_nonneg hp, Complex.ofReal_re,
      Real.sqrt_div hd, Real.sqrt_sq hb.le]
    push_cast
    rw [mul_add, mul_one, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]
  simp [Generating.smallRoot, Generating.rootScale, he, smallRoot, scale]

/-- The positive sign of the sine term comes from position minus i times
momentum. Each pair in `z` is ordered as angle then action. -/
theorem generatingK_real (hd : 0 ≤ disc a c h z) :
    generatingK a c (Tube.realState h z) = ↑(K a c h z) := by
  have hb : Generating.B ((z 0).2, (z 1).2) ((z 0).1, (z 1).1) = ↑(angleB z) :=
    Generating.B_real _ _ _ _
  have hc : Fourier.C a c ((z 0).2, (z 1).2) = ↑(c2 a c (actions z)) := by
    cases c <;> simp [Fourier.C, c2, actions, weight]
  simp only [generatingK, Tube.realState, Generating.K, hb, hc,
    smallRoot_real (angleB_pos z) hd, K, angleRoot, angleL, Generating.pair, Fourier.omega,
    one_mul, neg_one_mul, sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul]

theorem continuous_disc (a : ℝ) (c : Bool) (h : ℝ) : Continuous (disc a c h) :=
  (contDiff_angleB.continuous.pow 2).add
    ((continuous_const.mul ((contDiff_c2 a c).continuous.comp contDiff_actions.continuous)).mul
      continuous_const)

theorem generatingK_real_nhds (hd : 0 < disc a c h z) :
    ∀ᶠ y in 𝓝 z, generatingK a c (Tube.realState h y) = ↑(K a c h y) := by
  filter_upwards [(continuous_disc a c h).continuousAt.eventually (lt_mem_nhds hd)]
    with y hy
  exact generatingK_real (le_of_lt hy)

/-- Equality on a neighborhood, as required when differentiating a chart identity. -/
theorem generatingK_eventuallyEq (hd : 0 < disc a c h z) :
    Tube.atReal (generatingK a c) h =ᶠ[𝓝 z] K a c h := by
  filter_upwards [generatingK_real_nhds hd] with y hy
  rw [Tube.atReal, hy, Complex.ofReal_re]

theorem differentiableAt_K (hd : 0 < disc a c h z) : DifferentiableAt ℝ (K a c h) z :=
  (differentiable_angleL 1 a z).sub (differentiableAt_smallRoot
    (contDiff_angleB.differentiable (by simp) z)
    (((contDiff_c2 a c).comp contDiff_actions).differentiable (by simp) z) (angleB_pos z) hd)

/-! ### Selecting the branch and the direction of time -/

theorem angleH_eq (a : ℝ) (c : Bool) :
    InversePolar.angleH a c =
      fun y => angleL 1 a y * angleB y + c2 a c (actions y) * angleL 1 a y ^ 2 := by
  funext y
  simp only [angleL, one_mul]
  rfl

theorem disc_eq_sq (he : InversePolar.angleH a c z = h) :
    disc a c h z = speed a c z ^ 2 := by
  rw [disc, ← he, angleH_eq, speed]
  ring

/-- On the positive-slope part of the energy level the physical field is
`speed` times the field of the reduced Hamiltonian, also for negative energy. -/
theorem on_branch (he : InversePolar.angleH a c z = h) (hs : 0 < speed a c z) :
    K a c h z = 0 ∧ field (InversePolar.angleH a c) z = speed a c z • field (K a c h) z := by
  have hd : 0 < disc a c h z := by rw [disc_eq_sq he]; exact sq_pos_of_pos hs
  have hroot : angleL 1 a z = angleRoot (c2 a c) h z :=
    (eq_smallRoot_iff (angleB_pos z) hd _).mpr ⟨by rwa [angleH_eq] at he, hs⟩
  refine ⟨sub_eq_zero.mpr hroot, ?_⟩
  have hf := (field_energy (differentiable_angleL 1 a z)
    (contDiff_angleB.differentiable (by simp) z)
    (((contDiff_c2 a c).comp contDiff_actions).differentiable (by simp) z)
    (angleB_pos z) hd hroot).2
  rw [angleH_eq, ← Real.sqrt_sq hs.le, ← disc_eq_sq he]
  exact hf

/-! ### The tube and its translates -/

/-- Unbounded real angles are allowed because the core is translated by the
full period lattice. The first action stays unchanged in the representative. -/
theorem base_mem_lifts {J : ℝ} (hJ : J ∈ Icc (u/4) (4*u)) (θ φ : ℝ) :
    Ray.base a (J, θ, φ) ∈ Charts.lifts Tube.lattice (Tube.core a u) := by
  have ht : 0 < Tube.τ := by unfold Tube.τ; positivity
  let k (x : ℝ) := toIcoDiv ht 0 x
  have hm (x : ℝ) : x - k x * Tube.τ ∈ Icc (0 : ℝ) Tube.τ := by
    apply Ico_subset_Icc_self
    simpa [k, zsmul_eq_mul] using sub_toIcoDiv_zsmul_mem_Ico ht 0 x
  refine ⟨Ray.base a (J, ↑(θ - k θ * Tube.τ), ↑(φ - k φ * Tube.τ)),
    ⟨_, ⟨(J, θ - k θ * Tube.τ, φ - k φ * Tube.τ), ⟨hJ, hm θ, hm φ⟩, rfl⟩, rfl⟩,
    Tube.shift (k θ, k φ), ⟨(k θ, k φ), rfl⟩, ?_⟩
  simp [Ray.base, Tube.shift, Tube.periods]

/-- There is no angle loss. In the product metric the deviations from the
lifted core are exactly the energy and the second-action error. -/
theorem realState_mem_near (hJ : (z 0).2 ∈ Icc (u/4) (4*u))
    (hI : |(z 1).2 - a * (z 0).2| ≤ 2 * |h|) (hr : 2 * |h| < r) :
    Tube.realState h z ∈ Tube.near a u r := by
  refine Metric.mem_thickening_iff.mpr
    ⟨_, base_mem_lifts hJ (z 0).1 (z 1).1, ?_⟩
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr
  simp only [Tube.realState, Ray.base, Prod.dist_eq, dist_self, dist_zero_right,
    Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
    Complex.isometry_ofReal.dist_eq, Real.dist_eq]
  exact max_lt (by linarith [abs_nonneg h])
    (max_lt (max_lt hr' (hI.trans_lt hr)) hr')

theorem near_of_tube {x : PhasePoint 2} (hx : x ∈ Sampling.tube a u h)
    (hz : ∀ i, (z i).2 = act (x i)) (hr : 2 * |h| < r) :
    Tube.realState h z ∈ Tube.near a u r := by
  apply realState_mem_near _ _ hr
  · rw [hz]
    constructor <;> linarith [hx.1.1, hx.1.2]
  · rw [hz, hz]
    exact hx.2

/-! ### Uniform bounds near the origin -/

/-- The correction to `activeMultiplier` in the energy derivative. -/
def correction (a : ℝ) (c : Bool) (x : PhasePoint 2) : ℝ :=
  weight c (a * act (x 0)) (act (x 1)) * (a * act (x 0) - act (x 1))

theorem speed_eq (a : ℝ) (c : Bool) (hz : ∀ i, 0 ≤ (z i).2) :
    speed a c z = activeMultiplier a c (polar z) + correction a c (polar z) := by
  simp only [speed, angleB, c2, actions, angleL, activeMultiplier, correction,
    act_polar _ (hz _), factor_polar _ (hz _)]
  ring

/-- Both the factor `B + C L` and the slope `B + 2 C L` are positive on
a single small action box. This excludes the other root for the completion. -/
theorem exists_radius (a : ℝ) (c : Bool) :
    ∃ d > 0, ∀ x : PhasePoint 2, radiusSq x ≤ d →
      1/2 < activeMultiplier a c x ∧ 1/4 < activeMultiplier a c x + correction a c x := by
  obtain ⟨b, hb, hm⟩ := multiplier_lower a c
  have hc : ContinuousAt (correction a c) 0 := by
    unfold correction weight act
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  obtain ⟨e, he, hk⟩ := small_radius hc (show (0 : ℝ) < 1/4 by norm_num)
  refine ⟨min b e, lt_min hb he, fun x hx => ?_⟩
  have hm' := hm x (hx.trans (min_le_left _ _))
  have hk' := hk x (hx.trans (min_le_right _ _))
  rw [show correction a c 0 = 0 by simp [correction, act], sub_zero] at hk'
  exact ⟨hm', by linarith [(abs_lt.mp hk').1]⟩

theorem radiusSq_le_of_tube {x : PhasePoint 2} (ha : 0 < a)
    (hh : 2 * |h| < a * (3*u/4)) (hx : x ∈ Sampling.tube a u h) :
    radiusSq x ≤ 6 * (1 + a) * u := by
  rw [radiusSq, Fin.sum_univ_two]
  have hu : 0 ≤ u := by linarith [hx.1.1, hx.1.2]
  linarith only [hu, hh, hx.1.2, (abs_le.mp hx.2).2, mul_le_mul_of_nonneg_left hx.1.2 ha.le]

/-! ### Arcs in the sampling tube -/

/-- Pointwise conclusions for a lift, with the original physical time.
The multiplier and the derivative are evaluated even at the two endpoints. -/
structure LiftAt (a : ℝ) (c : Bool) (u h r : ℝ) (x p : ℝ → PhasePoint 2)
    (ρ : ℝ → ℝ) (D : Set ℝ) (q : ℝ) : Prop where
  polar_eq : polar (p q) = x q
  act_eq : ∀ i, (p q i).2 = act (x q i)
  actions_pos : ∀ i, 0 < (p q i).2
  multiplier : 1/2 < activeMultiplier a c (x q)
  near : Tube.realState h (p q) ∈ Tube.near a u r
  zero : K a c h (p q) = 0
  speed_eq : ρ q = speed a c (p q)
  speed_lower : 1/4 < ρ q
  deriv : HasDerivWithinAt p (ρ q • field (K a c h) (p q)) D q
  disc_pos : 0 < disc a c h (p q)

namespace LiftAt

variable {x p : ℝ → PhasePoint 2} {ρ : ℝ → ℝ} {D : Set ℝ} {q : ℝ}

theorem pos (H : LiftAt a c u h r x p ρ D q) : 0 < ρ q :=
  lt_trans (by norm_num) H.speed_lower

theorem real_eq (H : LiftAt a c u h r x p ρ D q) :
    Tube.atReal (generatingK a c) h =ᶠ[𝓝 (p q)] K a c h :=
  generatingK_eventuallyEq H.disc_pos

theorem generating_zero (H : LiftAt a c u h r x p ρ D q) :
    generatingK a c (Tube.realState h (p q)) = 0 := by
  rw [generatingK_real H.disc_pos.le, H.zero, Complex.ofReal_zero]

theorem generating_deriv (H : LiftAt a c u h r x p ρ D q) :
    HasDerivWithinAt p (ρ q • field (Tube.atReal (generatingK a c) h) (p q)) D q := by
  unfold field
  rw [H.real_eq.fderiv_eq (𝕜 := ℝ)]
  exact H.deriv

end LiftAt

/-- Input quantifiers as in `Sampling.Normalization.lift`, before applying
the canonical chart or changing to the negative second angle as clock. -/
def Lifts (a : ℝ) (c : Bool) (u h r : ℝ) : Prop :=
  ∀ (T : ℝ) (x : ℝ → PhasePoint 2), Arc (two a c) x T → two a c (x 0) = h →
    ∀ s t, 0 ≤ s → s < t → t ≤ T → MapsTo x (Icc s t) (Sampling.tube a u h) →
      ∃ (p : ℝ → PhasePoint 2) (ρ : ℝ → ℝ), ∀ q ∈ Icc s t,
        LiftAt a c u h r x p ρ (Icc s t) q

theorem lift_of_bounds {d : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hd : ∀ x : PhasePoint 2, radiusSq x ≤ d →
      1/2 < activeMultiplier a c x ∧ 1/4 < activeMultiplier a c x + correction a c x)
    (hud : 6 * (1 + a) * u ≤ d) (hh : 2 * |h| < a * (3*u/4)) (hr : 2 * |h| < r) :
    Lifts a c u h r := by
  intro T x arc energy s t hs hst ht hx
  have hp (q : ℝ) (hq : q ∈ Icc s t) : ∀ i, 0 < act (x q i) :=
    InversePolar.actions_pos_of_tube ha hu hh (hx hq)
  obtain ⟨p, hl⟩ := InversePolar.lift_two arc energy hs hst.le ht hp
  refine ⟨p, fun q => speed a c (p q), fun q hq => ?_⟩
  obtain ⟨hpolar, hact, he, hder⟩ := hl q hq
  have hpos (i : Fin 2) : 0 < (p q i).2 := by rw [hact]; exact hp q hq i
  obtain ⟨hm, hm'⟩ := hd (x q) ((radiusSq_le_of_tube ha hh (hx hq)).trans hud)
  have hspeed : 1/4 < speed a c (p q) := by
    rw [speed_eq a c (fun i => (hpos i).le), hpolar]
    exact hm'
  have hv : 0 < speed a c (p q) := lt_trans (by norm_num) hspeed
  obtain ⟨hzero, hf⟩ := on_branch he hv
  rw [hf] at hder
  exact ⟨hpolar, hact, hpos, hm, near_of_tube (hx hq) hact hr, hzero, rfl, hspeed, hder,
    by rw [disc_eq_sq he]; exact sq_pos_of_pos hv⟩

/-- For every sufficiently small positive annulus, any fixed tube radius
is allowed. Only the two-sided energy cutoff depends on that radius. -/
theorem lift (ha : 0 < a) (c : Bool) :
    ∃ ε > 0, ∀ u ∈ Ioo (0 : ℝ) ε, ∀ r > 0, ∃ η > 0, ∀ h : ℝ, |h| < η →
      Lifts a c u h r := by
  obtain ⟨d, hd, hm⟩ := exists_radius a c
  refine ⟨d / (6 * (1 + a)), by positivity, ?_⟩
  intro u hu r hr
  have hu' := hu.1
  have hud : 6 * (1 + a) * u ≤ d := by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 6 * (1 + a))).mp hu.2).le
  refine ⟨min (a * (3*u/4)) r / 2, by positivity, fun h hh => ?_⟩
  have hsmall : 2 * |h| < min (a * (3*u/4)) r := by linarith
  exact lift_of_bounds ha hu.1 hm hud (lt_min_iff.mp hsmall).1 (lt_min_iff.mp hsmall).2

/-- Filter form of `lift`, including zero energy. -/
theorem eventually_lift (ha : 0 < a) (c : Bool) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ r > 0, ∀ᶠ h in 𝓝 (0 : ℝ), Lifts a c u h r := by
  obtain ⟨ε, hε, H⟩ := lift ha c
  filter_upwards [Ioo_mem_nhdsGT hε] with u hu
  intro r hr
  obtain ⟨η, hη, Hη⟩ := H u hu r hr
  exact Metric.eventually_nhds_iff.mpr ⟨η, hη, fun h hh => Hη h
    (by simpa only [dist_zero_right, Real.norm_eq_abs] using hh)⟩

end Elliptic.OriginLift
