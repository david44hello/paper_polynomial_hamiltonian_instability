module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Return
public import Elliptic.Exact

@[expose] public section
noncomputable section
namespace Elliptic.Velocity

open Set Filter Topology
open Moser (τ embed)
open Return (horizontal twistVelocity)
open Exact (SpaceTime)

/-!
# From the solved energy graph to the cylinder equation (§4)

The energy graph has coordinates `(h,J,(θ₁,θ₂))`. In the reduced system
`z = (θ₁,J)` and the clock is `t = -θ₂`. Only the graph and its germs on
the lifted domain are inputs. In particular the cubic bound below uses
the derivative of the scalar remainder in the full graph coordinates.
-/

/-- The argument of the solved action and of its analytic remainder. -/
abbrev Point := ℂ × ℂ × (ℂ × ℂ)

def point (h t : ℝ) (z : Return.Point) : Point :=
  (h, z.2, z.1, -(t : ℂ))

def eJ : Point := (0, 1, 0, 0)
def eθ : Point := (0, 0, 1, 0)

def period₁ : Point := (0, 0, τ, 0)
def period₂ : Point := (0, 0, 0, τ)

/-- The two spatial derivatives in Hamilton's equations. -/
def velocity (I₂ : Point → ℂ) (p : Point) : Return.Point :=
  (fderiv ℂ I₂ p eJ, -fderiv ℂ I₂ p eθ)

/-- Complex phase coordinates, with a real clock. -/
def f (I₂ : Point → ℂ) (h : ℝ) : Return.Field := fun t z =>
  velocity I₂ (point h t z)

/-- The real Hamiltonian in the space-time order used for exactness. -/
def G (I₂ : Point → ℂ) (h : ℝ) (w : SpaceTime) : ℝ :=
  (I₂ (point h w.2 (embed w.1))).re

def g (I₂ : Point → ℂ) (h : ℝ) : Sampling.ReducedField := fun t z =>
  Exact.hamiltonian (G I₂ h) (z,t)

/-- Clock-first convention for the real solved action. -/
def solved (I₂ : Point → ℂ) (h t : ℝ) (z : SectionPoint) : ℝ :=
  G I₂ h (z,t)

/-- Uniform horizontal domain and graph data at a fixed real energy.
The hypotheses on the lifts apply for all real times. Both periods act
on the graph as identities of germs in all four complex variables. -/
structure AtEnergy (α h B M : ℝ) (U : Set Return.Point)
    (Z₀ : ℂ → ℂ) (I₂ Q : Point → ℂ) : Prop where
  isOpen : IsOpen U
  translate : ∀ z ∈ U, ∀ a : ℝ, z + horizontal a ∈ U
  bound : 0 ≤ B
  error : 0 ≤ M
  rayAnalytic : ∀ z ∈ U, AnalyticAt ℂ Z₀ z.2
  size : ∀ z ∈ U, ‖deriv Z₀ z.2‖ ≤ B
  analytic : ∀ t, ∀ z ∈ U, AnalyticAt ℂ I₂ (point h t z)
  remainder : ∀ t, ∀ z ∈ U, AnalyticAt ℂ Q (point h t z)
  series : ∀ t, ∀ z ∈ U, ∀ᶠ p in 𝓝 (point h t z),
    I₂ p = (α:ℂ)*p.2.1 - p.1 + p.1^2 * Z₀ p.2.1 + p.1^3 * Q p
  derivative : ∀ t, ∀ z ∈ U, ‖fderiv ℂ Q (point h t z)‖ ≤ M
  real : ∀ t z, embed z ∈ U → (I₂ (point h t (embed z))).im = 0
  angle : ∀ t, ∀ z ∈ U, ∀ᶠ p in 𝓝 (point h t z), I₂ (p + period₁) = I₂ p
  clock : ∀ t, ∀ z ∈ U, ∀ᶠ p in 𝓝 (point h t z), I₂ (p + period₂) = I₂ p

/-- The same domain and constants work for all sufficiently small real energies. -/
def Hypotheses (α B M : ℝ) (U : Set Return.Point)
    (Z₀ : ℂ → ℂ) (I₂ Q : Point → ℂ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝 0, AtEnergy α h B M U Z₀ I₂ Q

variable {α h B M : ℝ} {U : Set Return.Point} {Z₀ : ℂ → ℂ} {I₂ Q : Point → ℂ}

/-! ## Complex regularity and periodicity -/

theorem analytic_velocity {p : Point} (ha : AnalyticAt ℂ I₂ p) :
    AnalyticAt ℂ (velocity I₂) p := by
  have hD (v : Point) : AnalyticAt ℂ (fun q => fderiv ℂ I₂ q v) p :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ha.fderiv
  exact (hD eJ).prod (hD eθ).neg

private theorem velocity_shift {p d : Point} (he : ∀ᶠ q in 𝓝 p, I₂ (q + d) = I₂ q) :
    velocity I₂ (p + d) = velocity I₂ p := by
  have he' : (fun q => I₂ (q + d)) =ᶠ[𝓝 p] I₂ := he
  have hd := he'.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp_add_right] at hd
  unfold velocity
  rw [hd]

private theorem point_angle (h t : ℝ) (z : Return.Point) :
    point h t (z + horizontal τ) = point h t z + period₁ := by
  simp [point, horizontal, period₁]

private theorem point_clock (h t : ℝ) (z : Return.Point) :
    point h (t + τ) z + period₂ = point h t z := by
  simp [point, period₂, neg_add_rev]

namespace AtEnergy

variable (H : AtEnergy α h B M U Z₀ I₂ Q)

include H

theorem analytic_f (t : ℝ) : AnalyticOnNhd ℂ (f I₂ h t) U := by
  intro z hz
  have hp : AnalyticAt ℂ (point h t) z :=
    analyticAt_const.prod (analyticAt_snd.prod (analyticAt_fst.prod analyticAt_const))
  exact (analytic_velocity (H.analytic t z hz)).comp hp

theorem continuous_f : ContinuousOn (Function.uncurry (f I₂ h)) (univ ×ˢ U) := by
  rintro ⟨t,z⟩ ⟨_,hz⟩
  have hc : Continuous (fun x : ℝ × Return.Point => point h x.1 x.2) := by
    unfold point
    fun_prop
  exact ((analytic_velocity (H.analytic t z hz)).continuousAt.comp
    (f := fun x : ℝ × Return.Point => point h x.1 x.2)
    (hc.continuousAt (x := (t,z)))).continuousWithinAt

theorem deck (t : ℝ) {z : Return.Point} (hz : z ∈ U) :
    f I₂ h t (z + horizontal τ) = f I₂ h t z := by
  unfold f
  rw [point_angle]
  exact velocity_shift (H.angle t z hz)

theorem time {z : Return.Point} (hz : z ∈ U) :
    Function.Periodic (fun t => f I₂ h t z) τ := by
  intro t
  have he := velocity_shift (H.clock (t + τ) z hz)
  rw [point_clock] at he
  exact he.symm

/-! ## Differentiation of the graph at fixed energy -/

/-- All three parameter derivatives at once. Restrict the graph identity
to the fixed-energy slice before differentiating, keeping the cubic factor. -/
theorem parameter_deriv (t : ℝ) {z : Return.Point} (hz : z ∈ U) (v : ℂ × ℂ × ℂ) :
    fderiv ℂ I₂ (point h t z) (0,v) =
      ((α:ℂ) + (h:ℂ)^2 * deriv Z₀ z.2) * v.1 +
        (h:ℂ)^3 * fderiv ℂ Q (point h t z) (0,v) := by
  let x := (z.2,z.1,-(t:ℂ))
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℂ) (h:ℂ) x
  have hj := hasFDerivAt_fst (𝕜 := ℂ) (p := x)
  have hI := (H.analytic t z hz).differentiableAt.hasFDerivAt.comp x hi
  have hQ := (H.remainder t z hz).differentiableAt.hasFDerivAt.comp x hi
  have hZ := (H.rayAnalytic z hz).differentiableAt.hasDerivAt.comp_hasFDerivAt_of_eq x hj rfl
  have hs := (((hj.const_mul (α:ℂ)).sub_const (h:ℂ)).fun_add
    (hZ.const_mul ((h:ℂ)^2))).fun_add (hQ.const_mul ((h:ℂ)^3))
  have he := hI.unique (hs.congr_of_eventuallyEq (hi.continuousAt.eventually (H.series t z hz)))
  have hv := DFunLike.congr_fun he v
  simpa [x, point, add_mul, mul_assoc] using hv

/-- The exact cubic coefficient of the complex velocity on the lifted strip. -/
theorem velocity_expansion (t : ℝ) {z : Return.Point} (hz : z ∈ U) :
    f I₂ h t z - horizontal α - twistVelocity h (deriv Z₀) z =
      (h:ℂ)^3 • velocity Q (point h t z) := by
  have hJ := H.parameter_deriv t hz (1,0,0)
  have hθ := H.parameter_deriv t hz (0,1,0)
  apply Prod.ext
  · simp [f, velocity, horizontal, twistVelocity, eJ, hJ]
    ring
  · simp [f, velocity, horizontal, twistVelocity, eθ, hθ]

theorem velocity_bound (t : ℝ) {z : Return.Point} (hz : z ∈ U) :
    ‖velocity Q (point h t z)‖ ≤ M := by
  have aux (v : Point) (hv : ‖v‖ = 1) : ‖fderiv ℂ Q (point h t z) v‖ ≤ M := by
    apply ((fderiv ℂ Q (point h t z)).le_opNorm v).trans
    rw [hv, mul_one]
    exact H.derivative t z hz
  rw [norm_prod_le_iff]
  exact ⟨aux eJ (by simp [eJ, Prod.norm_def]),
    by simpa only [velocity, norm_neg] using aux eθ (by simp [eθ, Prod.norm_def])⟩

theorem cubic (t : ℝ) {z : Return.Point} (hz : z ∈ U) :
    ‖f I₂ h t z - horizontal α - twistVelocity h (deriv Z₀) z‖ ≤ M * |h|^3 := by
  rw [H.velocity_expansion t hz, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, mul_comm M]
  exact mul_le_mul_of_nonneg_left (H.velocity_bound t hz) (by positivity)

end AtEnergy

/-! ## The real Hamiltonian and its derivatives -/

private def realPoint (h : ℝ) (w : SpaceTime) : Point := point h w.2 (embed w.1)

private theorem analytic_realPoint (h : ℝ) (w : SpaceTime) :
    AnalyticAt ℝ (realPoint h) w := by
  have hc {a : SpaceTime → ℝ} (ha : AnalyticAt ℝ a w) :
      AnalyticAt ℝ (fun x => (a x : ℂ)) w :=
    (Complex.ofRealCLM.analyticAt _).comp ha
  exact analyticAt_const.prod ((hc (analyticAt_snd.comp analyticAt_fst)).prod
    ((hc (analyticAt_fst.comp analyticAt_fst)).prod (hc analyticAt_snd).neg))

private theorem embed_shift (z : SectionPoint) :
    embed (z + Exact.shift) = embed z + horizontal τ := by
  simp [embed, Exact.shift, horizontal]

namespace AtEnergy

variable (H : AtEnergy α h B M U Z₀ I₂ Q) {z : SectionPoint}

include H

theorem analytic_G (t : ℝ) (hz : embed z ∈ U) :
    AnalyticAt ℝ (G I₂ h) (z,t) := by
  have ha : AnalyticAt ℝ I₂ (realPoint h (z,t)) := (H.analytic t _ hz).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (analytic_realPoint h (z,t)))

theorem smooth (t : ℝ) (hz : embed z ∈ U) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (G I₂ h) (z,t) :=
  (H.analytic_G t hz).contDiffAt

theorem real_germ (t : ℝ) (hz : embed z ∈ U) :
    (fun w : SpaceTime => I₂ (point h w.2 (embed w.1))) =ᶠ[𝓝 (z,t)]
      fun w => (G I₂ h w : ℂ) := by
  have hc : Continuous (fun w : SpaceTime => embed w.1) := by unfold embed; fun_prop
  filter_upwards [hc.continuousAt.eventually (H.isOpen.eventually_mem hz)] with w hw
  exact Complex.ext rfl (H.real w.2 w.1 hw)

/-- Differentiation commutes with passage to the real slice, including the clock.
The energy coordinate has zero variation. -/
theorem real_derivative (t : ℝ) (hz : embed z ∈ U) (v : SpaceTime) :
    fderiv ℂ I₂ (point h t (embed z)) (0, v.1.2, v.1.1, -(v.2 : ℂ)) =
      (fderiv ℝ (G I₂ h) (z,t) v : ℂ) := by
  have hw := hasFDerivAt_id (𝕜 := ℝ) (z,t)
  have hJ := Complex.ofRealCLM.hasFDerivAt.comp (z,t) hw.fst.snd
  have hθ := Complex.ofRealCLM.hasFDerivAt.comp (z,t) hw.fst.fst
  have ht := Complex.ofRealCLM.hasFDerivAt.comp (z,t) hw.snd
  have hp := (hasFDerivAt_const (𝕜 := ℝ) (h:ℂ) (z,t)).prodMk
    (hJ.prodMk (hθ.prodMk ht.neg))
  have hI := ((H.analytic t _ hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp (z,t) hp
  have hG := Complex.ofRealCLM.hasFDerivAt.comp (z,t)
    (H.analytic_G t hz).differentiableAt.hasFDerivAt
  have he := hI.unique (hG.congr_of_eventuallyEq (H.real_germ t hz))
  exact DFunLike.congr_fun he v

theorem real_form (t : ℝ) (hz : embed z ∈ U) :
    f I₂ h t (embed z) = embed (g I₂ h t z) := by
  apply Prod.ext
  · simpa [f, velocity, eJ, embed, g, Exact.hamiltonian] using
      H.real_derivative t hz ((0,1),0)
  · simpa [f, velocity, eθ, embed, g, Exact.hamiltonian] using
      congrArg Neg.neg (H.real_derivative t hz ((1,0),0))

/-! ## The two real conventions and periodicity -/

/-- Joint regularity of the real Hamiltonian vector field. -/
theorem analytic_hamiltonian (t : ℝ) (hz : embed z ∈ U) :
    AnalyticAt ℝ (Exact.hamiltonian (G I₂ h)) (z,t) := by
  have hD (v : SpaceTime) : AnalyticAt ℝ (fun w => fderiv ℝ (G I₂ h) w v) (z,t) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp (H.analytic_G t hz).fderiv
  exact (hD ((0,1),0)).prod (hD ((1,0),0)).neg

theorem analytic_g (t : ℝ) (hz : embed z ∈ U) :
    AnalyticAt ℝ (Function.uncurry (g I₂ h)) (t,z) := by
  have ha : AnalyticAt ℝ (fun w : ℝ × SectionPoint => (w.2,w.1)) (t,z) :=
    analyticAt_snd.prod analyticAt_fst
  exact (H.analytic_hamiltonian t hz).comp
    (f := fun w : ℝ × SectionPoint => (w.2,w.1)) ha

theorem analytic_solved_joint (t : ℝ) (hz : embed z ∈ U) :
    AnalyticAt ℝ (Function.uncurry (solved I₂ h)) (t,z) :=
  (H.analytic_G t hz).comp (f := fun w : ℝ × SectionPoint => (w.2,w.1))
    (analyticAt_snd.prod analyticAt_fst)

theorem analytic_solved (t : ℝ) (hz : embed z ∈ U) :
    AnalyticAt ℝ (solved I₂ h t) z := by
  have ha : AnalyticAt ℝ (fun y : SectionPoint => (y,t)) z :=
    analyticAt_id.prod analyticAt_const
  exact (H.analytic_G t hz).comp (f := fun y : SectionPoint => (y,t)) ha

/-- The right hand side unfolds `Canonical.reducedField (solved I₂ h) t z`.
This comparison needs only the chain rule for insertion of a fixed clock. -/
theorem reducedField (t : ℝ) (hz : embed z ∈ U) :
    g I₂ h t z =
      (fderiv ℝ (solved I₂ h t) z (0,1), -fderiv ℝ (solved I₂ h t) z (1,0)) := by
  have hd := (H.analytic_G t hz).differentiableAt.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)
  have he : fderiv ℝ (solved I₂ h t) z =
      (fderiv ℝ (G I₂ h) (z,t)).comp (ContinuousLinearMap.inl ℝ SectionPoint ℝ) :=
    hd.fderiv
  rw [he]
  rfl

/-- Spatial periodicity in a real space-time neighborhood, as used by exactness. -/
theorem angle_G (t : ℝ) (hz : embed z ∈ U) :
    ∀ᶠ w in 𝓝 (z,t), G I₂ h (w + (Exact.shift,0)) = G I₂ h w := by
  have hp := (analytic_realPoint h (z,t)).continuousAt
  filter_upwards [hp.eventually (H.angle t _ hz)] with w hw
  change (I₂ (point h (w.2 + 0) (embed (w.1 + Exact.shift)))).re = _
  rw [add_zero, embed_shift, point_angle]
  exact congrArg Complex.re hw

theorem periodicAlong {u : ℝ} {Φ : SpaceTime → SectionPoint}
    (stay : ∀ y ∈ Sampling.wideBand u, ∀ t ∈ Icc 0 τ, embed (Φ (y,t)) ∈ U) :
    Exact.PeriodicAlong u (G I₂ h) Φ :=
  fun y hy t ht => H.angle_G t (stay y hy t ht)

theorem angle_g (t : ℝ) (hz : embed z ∈ U) :
    g I₂ h t (z + Exact.shift) = g I₂ h t z := by
  have hm : embed (z + Exact.shift) ∈ U := (embed_shift z).symm ▸ H.translate _ hz τ
  apply Return.embed_injective
  rw [← H.real_form t hm, ← H.real_form t hz, embed_shift, H.deck t hz]

theorem time_G (hz : embed z ∈ U) :
    Function.Periodic (fun t => G I₂ h (z,t)) τ := by
  intro t
  have he := (H.clock (t + τ) _ hz).self_of_nhds
  rw [point_clock] at he
  exact congrArg Complex.re he.symm

theorem time_g (hz : embed z ∈ U) :
    Function.Periodic (fun t => g I₂ h t z) τ := by
  intro t
  apply Return.embed_injective
  rw [← H.real_form (t + τ) hz, ← H.real_form t hz]
  exact H.time hz t

/-- The field hypotheses for the analytic one-turn construction, at one energy. -/
theorem normalField :
    Return.NormalField α h B M U (deriv Z₀) (f I₂ h) (g I₂ h) where
  bound := H.bound
  error := H.error
  continuous := H.continuous_f.mono (prod_mono (subset_univ _) Subset.rfl)
  analytic t _ := H.analytic_f t
  real t _ hz := H.real_form t hz
  time _ hz := H.time hz
  deck t _ _ hz := H.deck t hz
  size := H.size
  remainder t _ hz := H.cubic t hz

end AtEnergy

/-- A punctured neighborhood suffices for the return family. -/
theorem family_of_eventually
    (H : ∀ᶠ h : ℝ in 𝓝[≠] 0, AtEnergy α h B M U Z₀ I₂ Q) :
    Return.Family α B M U (deriv Z₀) (f I₂) (g I₂) :=
  H.mono fun _ hE => hE.normalField

/-- From the periodic solved energy graph to the vector fields of §4. -/
theorem Hypotheses.family (H : Hypotheses α B M U Z₀ I₂ Q) :
    Return.Family α B M U (deriv Z₀) (f I₂) (g I₂) :=
  family_of_eventually (H.filter_mono nhdsWithin_le_nhds)

/-- When the domain contains the wide real band, the same hypotheses
give a positive uniform margin for the one-turn construction. -/
theorem Hypotheses.cylinder (H : Hypotheses α B M U Z₀ I₂ Q) {u : ℝ}
    (hu : 0 < u) (hw : MapsTo embed (Sampling.wideBand u) U) :
    ∃ ρ, Return.Cylinder u ρ U := by
  have H₀ : AtEnergy α 0 B M U Z₀ I₂ Q := H.self_of_nhds
  exact Return.cylinder_exists hu H₀.isOpen H₀.translate hw

end Elliptic.Velocity
