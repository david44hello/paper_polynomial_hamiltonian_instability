module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Intersection
public import Elliptic.Sampling

@[expose] public section
noncomputable section
namespace Elliptic.Exact

open Set Filter Topology MeasureTheory
open Moser (τ tau_pos turns SectionMap)
open Sampling (wideBand Step)
open Moser.Cylinder (Deck ExactEdge)

/-! # Exactness of a finite block of Hamiltonian returns (§4)

Space-time points are `((q,p),t)`. The joint derivatives below are evaluated
only on one turn. The two closed strips have different roles: the flow is
given for starts in `Sampling.wideBand u`; only `band u` is iterated. -/

abbrev SpaceTime := SectionPoint × ℝ

/-- Hamilton's equations with `t = -θ₂`. -/
def hamiltonian (H : SpaceTime → ℝ) (w : SpaceTime) : SectionPoint :=
  (fderiv ℝ H w ((0,1),0), -fderiv ℝ H w ((1,0),0))

/-- One turn with C² dependence on the starting point and time. No
differentiated ODE, Jacobian, or action identity is part of this data. -/
structure Flow (u : ℝ) (H : SpaceTime → ℝ) (Φ : SpaceTime → SectionPoint)
    (S : SectionMap) : Prop where
  regular : ∀ z ∈ wideBand u, ∀ t ∈ Icc 0 τ, ContDiffAt ℝ 2 Φ (z,t)
  smooth : ∀ z ∈ wideBand u, ∀ t ∈ Icc 0 τ, ContDiffAt ℝ 2 H (Φ (z,t),t)
  initial : ∀ z ∈ wideBand u, Φ (z,0) = z
  final : ∀ z ∈ wideBand u, Φ (z,τ) = S z
  solves : ∀ z ∈ wideBand u, Sampling.Solves (fun t y => hamiltonian H (y,t))
    (fun t => Φ (z,t)) (Icc 0 τ)

/-- The displacement of the lifted angle by one spatial period. -/
def shift : SectionPoint := (τ,0)

/-- Only periodicity in a neighborhood of each visited point is needed.
No time periodicity is used in the proof for a single turn. -/
def PeriodicAlong (u : ℝ) (H : SpaceTime → ℝ) (Φ : SpaceTime → SectionPoint) : Prop :=
  ∀ z ∈ wideBand u, ∀ t ∈ Icc 0 τ, ∀ᶠ w in 𝓝 (Φ (z,t),t), H (w + (shift,0)) = H w

/-- The Lagrangian evaluated along the solution. -/
def lagrangian (H : SpaceTime → ℝ) (Φ : SpaceTime → SectionPoint) (w : SpaceTime) : ℝ :=
  (Φ w).2 * (hamiltonian H (Φ w,w.2)).1 - H (Φ w,w.2)

/-- Hamilton's principal action over one turn. -/
def action (H : SpaceTime → ℝ) (Φ : SpaceTime → SectionPoint) (z : SectionPoint) : ℝ :=
  ∫ t in (0:ℝ)..τ, lagrangian H Φ (z,t)

/-- First variation in a fixed initial direction. -/
def variation (Φ : SpaceTime → SectionPoint) (z v : SectionPoint) (t : ℝ) : SectionPoint :=
  fderiv ℝ Φ (z,t) (v,0)

/-- The linearized Hamiltonian field, evaluated on a spatial vector. -/
def linearized (H : SpaceTime → ℝ) (w : SpaceTime) (v : SectionPoint) : SectionPoint :=
  (fderiv ℝ (fderiv ℝ H) w (v,0) ((0,1),0),
   -fderiv ℝ (fderiv ℝ H) w (v,0) ((1,0),0))

variable {u ε : ℝ} {S : SectionMap} {Φ : SpaceTime → SectionPoint}
  {H : SpaceTime → ℝ} {z v : SectionPoint} {t : ℝ}

private theorem zero_mem : (0:ℝ) ∈ Icc 0 τ := left_mem_Icc.mpr tau_pos.le
private theorem tau_mem : τ ∈ Icc 0 τ := right_mem_Icc.mpr tau_pos.le

private theorem fst_deriv {γ : ℝ → SectionPoint} {s : ℝ} (hg : HasDerivAt γ v s) :
    HasDerivAt (fun r => (γ r).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg

private theorem snd_deriv {γ : ℝ → SectionPoint} {s : ℝ} (hg : HasDerivAt γ v s) :
    HasDerivAt (fun r => (γ r).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hg

private theorem d_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {γ : ℝ → SpaceTime} {a : SpaceTime} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f (γ s)) (hg : HasDerivAt γ a s) (b : SpaceTime) :
    HasDerivAt (fun r => fderiv ℝ f (γ r) b) (fderiv ℝ (fderiv ℝ f) (γ s) a b) s := by
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    ).hasFDerivAt.comp_hasDerivAt s hg
  simpa only [Function.comp_def, map_zero, zero_add, add_zero] using
    hd.clm_apply (hasDerivAt_const s b)

private theorem d_hamiltonian {γ : ℝ → SpaceTime} {s : ℝ}
    (hf : ContDiffAt ℝ 2 H (γ s)) (hg : HasDerivAt γ (v,0) s) :
    HasDerivAt (fun r => hamiltonian H (γ r)) (linearized H (γ s) v) s :=
  (d_apply hf hg ((0,1),0)).prodMk (d_apply hf hg ((1,0),0)).neg

private theorem hamiltonian_regular {w : SpaceTime} (hh : ContDiffAt ℝ 2 H w) :
    ContDiffAt ℝ 1 (hamiltonian H) w := by
  have hd := hh.fderiv_right (m := 1) (by norm_num)
  exact (hd.clm_apply contDiffAt_const).prodMk (hd.clm_apply contDiffAt_const).neg

private theorem lagrangian_regular {w : SpaceTime} (h : ContDiffAt ℝ 2 Φ w)
    (hh : ContDiffAt ℝ 2 H (Φ w,w.2)) : ContDiffAt ℝ 1 (lagrangian H Φ) w := by
  have h1 := h.of_le (m := 1) (by norm_num)
  have hg : ContDiffAt ℝ 1 (fun y => (Φ y,y.2)) w := h1.prodMk contDiffAt_snd
  exact (h1.snd.mul ((hamiltonian_regular hh).comp w hg).fst).sub
    ((hh.of_le (by norm_num)).comp w hg)

namespace Flow

variable (F : Flow u H Φ S)

include F

/-- C² regularity upgrades the one-sided endpoint equations as well. -/
theorem ode (hz : z ∈ wideBand u) (ht : t ∈ Icc 0 τ) :
    HasDerivAt (fun r => Φ (z,r)) (hamiltonian H (Φ (z,t),t)) t := by
  have h := ((F.regular z hz t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
  have he := (h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc tau_pos t ht)).symm.trans
    ((F.solves z hz t ht).derivWithin (uniqueDiffOn_Icc tau_pos t ht))
  rw [he] at h
  exact h

theorem time_eq (hz : z ∈ wideBand u) (ht : t ∈ Icc 0 τ) :
    fderiv ℝ Φ (z,t) (0,1) = hamiltonian H (Φ (z,t),t) :=
  (((F.regular z hz t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))).unique (F.ode hz ht)

theorem action_eq (hz : z ∈ wideBand u) :
    action H Φ z = ∫ t in (0:ℝ)..τ,
      (Φ (z,t)).2 * deriv (fun r => (Φ (z,r)).1) t - H (Φ (z,t),t) := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le tau_pos.le] at ht
  dsimp only
  rw [(fst_deriv (F.ode hz ht)).deriv]
  rfl

/-- Derivatives of the actual section map at interior starts. -/
theorem regular_map (hz : wideBand u ∈ 𝓝 z) : ContDiffAt ℝ 2 S z := by
  have h := F.regular z (mem_of_mem_nhds hz) τ tau_mem
  exact (h.comp z (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
    (show S =ᶠ[𝓝 z] (fun p => Φ (p,τ)) from
      eventually_of_mem hz fun p hp => (F.final p hp).symm)

theorem variation_zero (hz : wideBand u ∈ 𝓝 z) (v : SectionPoint) :
    variation Φ z v 0 = v := by
  have hd := ((F.regular z (mem_of_mem_nhds hz) 0 zero_mem).differentiableAt (by norm_num)
    ).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z 0)
  have hi := hd.congr_of_eventuallyEq (f₁ := id)
    (eventually_of_mem hz fun p hp => (F.initial p hp).symm)
  exact DFunLike.congr_fun (hi.unique (hasFDerivAt_id (𝕜 := ℝ) z)) v

theorem variation_tau (hz : wideBand u ∈ 𝓝 z) (v : SectionPoint) :
    variation Φ z v τ = fderiv ℝ S z v := by
  have hd := ((F.regular z (mem_of_mem_nhds hz) τ tau_mem).differentiableAt (by norm_num)
    ).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z τ)
  have hi := hd.congr_of_eventuallyEq (f₁ := S)
    (eventually_of_mem hz fun p hp => (F.final p hp).symm)
  exact DFunLike.congr_fun hi.fderiv.symm v

/-- Commute the space and time derivatives of the flow and differentiate
the actual ODE in the starting point. -/
theorem variational (hz : wideBand u ∈ 𝓝 z) (v : SectionPoint) (ht : t ∈ Icc 0 τ) :
    HasDerivAt (variation Φ z v)
      (linearized H (Φ (z,t),t) (variation Φ z v t)) t := by
  have hφ := F.regular z (mem_of_mem_nhds hz) t ht
  have hH := F.smooth z (mem_of_mem_nhds hz) t ht
  have htime : HasDerivAt (variation Φ z v)
      (fderiv ℝ (fderiv ℝ Φ) (z,t) (0,1) (v,0)) t :=
    d_apply hφ ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t)) (v,0)
  rw [(hφ.isSymmSndFDerivAt (by simp)).eq] at htime
  let γ := fun s : ℝ => z + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : γ 0 = z := by simp [γ]
  have hspace := hγ.prodMk (hasDerivAt_const 0 t)
  have hvel : HasDerivAt (fun s => fderiv ℝ Φ (γ s,t) (0,1))
      (fderiv ℝ (fderiv ℝ Φ) (z,t) (v,0) (0,1)) 0 := by
    simpa only [he] using d_apply (f := Φ) (γ := fun s => (γ s,t))
      (by rw [he]; exact hφ) hspace (0,1)
  have hpath : HasDerivAt (fun s => Φ (γ s,t)) (variation Φ z v t) 0 := by
    have hh : DifferentiableAt ℝ Φ (γ 0,t) := by
      rw [he]
      exact hφ.differentiableAt (by norm_num)
    simpa only [he, Function.comp_def, variation] using hh.hasFDerivAt.comp_hasDerivAt 0 hspace
  have hfield : HasDerivAt (fun s => hamiltonian H (Φ (γ s,t),t))
      (linearized H (Φ (z,t),t) (variation Φ z v t)) 0 := by
    simpa only [he] using d_hamiltonian (H := H) (γ := fun s => (Φ (γ s,t),t))
      (by rw [he]; exact hH) (hpath.prodMk (hasDerivAt_const 0 t))
  have hagree : (fun s => hamiltonian H (Φ (γ s,t),t)) =ᶠ[𝓝 0]
      (fun s => fderiv ℝ Φ (γ s,t) (0,1)) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (show wideBand u ∈ 𝓝 (γ 0) by
      rwa [he])] with s hs
    exact (F.time_eq hs ht).symm
  rw [(hvel.congr_of_eventuallyEq hagree).unique hfield] at htime
  exact htime

end Flow

/-- Signed area of two tangent vectors in the section. -/
def wedge (a b : SectionPoint) : ℝ := a.1 * b.2 - b.1 * a.2

private theorem coordinates (D : SpaceTime →L[ℝ] ℝ) (a : SectionPoint) :
    D (a,0) = a.1 * D ((1,0),0) + a.2 * D ((0,1),0) := by
  have he : ((a,0) : SpaceTime) = a.1 • ((1,0),0) + a.2 • ((0,1),0) := by
    ext <;> simp
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem wedge_rate {w : SpaceTime} (h : ContDiffAt ℝ 2 H w) (a b : SectionPoint) :
    (linearized H w a).1 * b.2 + a.1 * (linearized H w b).2 -
    ((linearized H w b).1 * a.2 + b.1 * (linearized H w a).2) = 0 := by
  have hsymm := (h.isSymmSndFDerivAt (by simp)).eq (a,0) (b,0)
  rw [coordinates _ b, coordinates _ a] at hsymm
  unfold linearized
  dsimp only
  linear_combination hsymm

private theorem det_eq (A : SectionPoint →L[ℝ] SectionPoint) :
    A.det = wedge (A (1,0)) (A (0,1)) := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, wedge]

namespace Flow

variable (F : Flow u H Φ S)
include F

/-- The skew product of two variations is constant in time by symmetry
of the spatial Hessian of the Hamiltonian. -/
theorem symplectic (hz : wideBand u ∈ 𝓝 z) (a b : SectionPoint) :
    wedge (fderiv ℝ S z a) (fderiv ℝ S z b) = wedge a b := by
  let W := fun t => wedge (variation Φ z a t) (variation Φ z b t)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 τ) : HasDerivAt W 0 t := by
    rw [uIcc_of_le tau_pos.le] at ht
    have ha := F.variational hz a ht
    have hb := F.variational hz b ht
    have he := ((fst_deriv ha).mul (snd_deriv hb)).sub ((fst_deriv hb).mul (snd_deriv ha))
    rw [wedge_rate (F.smooth z (mem_of_mem_nhds hz) t ht)] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    hd intervalIntegrable_const
  simp only [W, F.variation_zero hz, F.variation_tau hz, intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

theorem det_one (hz : wideBand u ∈ 𝓝 z) : (fderiv ℝ S z).det = 1 := by
  rw [det_eq, F.symplectic hz]
  simp [wedge]

/-- Differentiate the action under the integral sign. -/
theorem deriv_action (hz : wideBand u ∈ 𝓝 z) :
    HasFDerivAt (action H Φ)
      (∫ t in (0:ℝ)..τ, fderiv ℝ (fun y => lagrangian H Φ (y,t)) z) z := by
  apply intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (f := fun y t => lagrangian H Φ (y,t)) hz
  rw [uIcc_of_le tau_pos.le]
  rintro ⟨y,t⟩ ⟨hy,ht⟩
  exact (lagrangian_regular (F.regular y hy t ht) (F.smooth y hy t ht)).contDiffWithinAt

private theorem d_lagrangian (hz : z ∈ wideBand u) (ht : t ∈ Icc 0 τ) :
    fderiv ℝ (fun y => lagrangian H Φ (y,t)) z =
      (fderiv ℝ (lagrangian H Φ) (z,t)).comp (ContinuousLinearMap.inl ℝ SectionPoint ℝ) :=
  (((lagrangian_regular (F.regular z hz t ht) (F.smooth z hz t ht)).differentiableAt
    one_ne_zero).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)).fderiv

private theorem continuous_d_lagrangian (hz : z ∈ wideBand u) :
    ContinuousOn (fun t => fderiv ℝ (fun y => lagrangian H Φ (y,t)) z) (uIcc 0 τ) := by
  rw [uIcc_of_le tau_pos.le]
  have hc : ContinuousOn (fun t => fderiv ℝ (lagrangian H Φ) (z,t)) (Icc 0 τ) := by
    intro t ht
    exact (((lagrangian_regular (F.regular z hz t ht) (F.smooth z hz t ht)
      ).continuousAt_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact (hc.clm_comp continuousOn_const).congr fun t ht => F.d_lagrangian hz ht

/-- Variation of the integrand with the initial condition, before
integrating by parts. -/
private theorem lagrangian_variation (hz : z ∈ wideBand u) (v : SectionPoint)
    (ht : t ∈ Icc 0 τ) :
    fderiv ℝ (fun y => lagrangian H Φ (y,t)) z v =
      (variation Φ z v t).2 * (hamiltonian H (Φ (z,t),t)).1 +
      (Φ (z,t)).2 * (linearized H (Φ (z,t),t) (variation Φ z v t)).1 -
      fderiv ℝ H (Φ (z,t),t) (variation Φ z v t,0) := by
  have hφ := F.regular z hz t ht
  have hH := F.smooth z hz t ht
  let γ := fun s : ℝ => z + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have he : γ 0 = z := by simp [γ]
  have hg := hγ.prodMk (hasDerivAt_const 0 t)
  have hpath : HasDerivAt (fun s => Φ (γ s,t)) (variation Φ z v t) 0 := by
    have hh : DifferentiableAt ℝ Φ (γ 0,t) := by
      rw [he]
      exact hφ.differentiableAt (by norm_num)
    simpa only [he, Function.comp_def, variation] using hh.hasFDerivAt.comp_hasDerivAt 0 hg
  have hpath' := hpath.prodMk (hasDerivAt_const 0 t)
  have hH' : ContDiffAt ℝ 2 H (Φ (γ 0,t),t) := by rwa [he]
  have hf := d_hamiltonian (γ := fun s => (Φ (γ s,t),t)) hH' hpath'
  have dd := (hH'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hpath'
  have hl : DifferentiableAt ℝ (lagrangian H Φ) (γ 0,t) := by
    rw [he]
    exact (lagrangian_regular hφ hH).differentiableAt one_ne_zero
  have hleft := hl.hasFDerivAt.comp_hasDerivAt 0 hg
  have hright := ((snd_deriv hpath).fun_mul (fst_deriv hf)).fun_sub dd
  have eq := hleft.unique hright
  rw [F.d_lagrangian hz ht]
  simpa only [he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using eq

/-- Euler-Lagrange cancellation. The derivative of the integrand in a
starting direction is the time derivative of the boundary term p δq. -/
theorem variation_boundary (hz : wideBand u ∈ 𝓝 z) (v : SectionPoint) (ht : t ∈ Icc 0 τ) :
    HasDerivAt (fun r => (Φ (z,r)).2 * (variation Φ z v r).1)
      (fderiv ℝ (fun y => lagrangian H Φ (y,t)) z v) t := by
  have hz' := mem_of_mem_nhds hz
  have hp := snd_deriv (F.ode hz' ht)
  have hq := fst_deriv (F.variational hz v ht)
  rw [F.lagrangian_variation hz' v ht, coordinates]
  convert hp.mul hq using 1
  simp only [hamiltonian]
  ring

/-- Differential of Hamilton's principal action, as an equality of
one-forms evaluated on any tangent vector. -/
theorem differential (hz : wideBand u ∈ 𝓝 z) (v : SectionPoint) :
    fderiv ℝ (action H Φ) z v = (S z).2 * (fderiv ℝ S z v).1 - z.2 * v.1 := by
  have hz' := mem_of_mem_nhds hz
  have hi := F.continuous_d_lagrangian hz'
  rw [(F.deriv_action hz).fderiv, ContinuousLinearMap.intervalIntegral_apply hi.intervalIntegrable v]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => (Φ (z,r)).2 * (variation Φ z v r).1)
    (f' := fun t => fderiv ℝ (fun y => lagrangian H Φ (y,t)) z v)
    (a := 0) (b := τ) (fun t ht => F.variation_boundary hz v (by
      rwa [uIcc_of_le tau_pos.le] at ht)) (hi.clm_apply continuousOn_const).intervalIntegrable
  rw [F.variation_zero hz, F.variation_tau hz, F.initial _ hz', F.final _ hz'] at h
  exact h

/-- Primitive of the change in p dq along any differentiable lifted curve. -/
theorem primitive {γ : ℝ → SectionPoint} {s : ℝ} (hz : wideBand u ∈ 𝓝 (γ s))
    (hg : HasDerivAt γ v s) :
    HasDerivAt (fun x => action H Φ (γ x))
      ((S (γ s)).2 * deriv (fun x => (S (γ x)).1) s - (γ s).2 * v.1) s := by
  have hγ := ((F.regular_map hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hg
  have h := (F.deriv_action hz).differentiableAt.hasFDerivAt.comp_hasDerivAt s hg
  rw [F.differential hz] at h
  have he : deriv (fun x => (S (γ x)).1) s = (fderiv ℝ S (γ s) v).1 := (fst_deriv hγ).deriv
  rw [he]
  exact h

end Flow

/-! ## Uniqueness on the two solution graphs

Only local regularity along the actual paths is used to get the Lipschitz
constant. In particular there is no need to truncate the Hamiltonian. -/

private def Solution (H : SpaceTime → ℝ) (f : ℝ → SectionPoint) : Prop :=
  ∀ t ∈ Icc 0 τ, HasDerivAt f (hamiltonian H (f t,t)) t ∧ ContDiffAt ℝ 2 H (f t,t)

private theorem solution_unique {f g : ℝ → SectionPoint}
    (hf : Solution H f) (hg : Solution H g) (he : f 0 = g 0 ∨ f τ = g τ) :
    EqOn f g (Icc 0 τ) := by
  let K := (fun t => (f t,t)) '' Icc 0 τ ∪ (fun t => (g t,t)) '' Icc 0 τ
  have cf : ContinuousOn f (Icc 0 τ) := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 τ) := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  have hk : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (cf.prodMk continuousOn_id)).union
      (isCompact_Icc.image_of_continuousOn (cg.prodMk continuousOn_id))
  have hloc : LocallyLipschitzOn K (hamiltonian H) := by
    intro w hw
    have hh : ContDiffAt ℝ 2 H w := by
      rcases hw with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (hf t ht).2
      · exact (hg t ht).2
    obtain ⟨L,s,hs,hl⟩ := (hamiltonian_regular hh).exists_lipschitzOnWith
    exact ⟨L,s,mem_nhdsWithin_of_mem_nhds hs,hl⟩
  obtain ⟨L,hl⟩ := hloc.exists_lipschitzOnWith_of_compact hk
  let U := fun t : ℝ => {p : SectionPoint | (p,t) ∈ K}
  have hv (t : ℝ) : LipschitzOnWith (L*1) (fun p => hamiltonian H (p,t)) (U t) :=
    hl.comp (LipschitzWith.prodMk_right t).lipschitzOnWith (fun _ h => h)
  have fs (t) (ht : t ∈ Icc 0 τ) : f t ∈ U t := Or.inl ⟨t,ht,rfl⟩
  have gs (t) (ht : t ∈ Icc 0 τ) : g t ∈ U t := Or.inr ⟨t,ht,rfl⟩
  rcases he with he | he
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun t p => hamiltonian H (p,t))
      (fun t _ => hv t) cf (fun t ht => (hf t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => fs t (Ico_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => gs t (Ico_subset_Icc_self ht)) he
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun t p => hamiltonian H (p,t))
      (fun t _ => hv t) cf (fun t ht => (hf t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => fs t (Ioc_subset_Icc_self ht)) cg
      (fun t ht => (hg t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => gs t (Ioc_subset_Icc_self ht)) he

private theorem translate {w d : SpaceTime} (h : ContDiffAt ℝ 2 H w)
    (hp : ∀ᶠ x in 𝓝 w, H (x+d) = H x) :
    ContDiffAt ℝ 2 H (w+d) ∧ hamiltonian H (w+d) = hamiltonian H w := by
  have hsub : ContDiffAt ℝ 2 (fun y => y-d) (w+d) := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ 2 H (w+d) := by
    have hg : ContDiffAt ℝ 2 H ((w+d)-d) := by rwa [add_sub_cancel_right]
    apply (hg.comp (w+d) (f := fun y => y-d) hsub).congr_of_eventuallyEq
    have he : Tendsto (fun y => y-d) (𝓝 (w+d)) (𝓝 w) := by
      simpa only [add_sub_cancel_right] using hsub.continuousAt.tendsto
    filter_upwards [he.eventually hp] with y hy
    simpa only [sub_add_cancel,Function.comp_apply] using hy
  have hd := ((hc.differentiableAt (by norm_num)).hasFDerivAt.comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).add_const d)).congr_of_eventuallyEq
      (f₁ := H) (show H =ᶠ[𝓝 w] (fun y => H (y+d)) from hp.mono fun _ he => he.symm)
  have he : fderiv ℝ H w = fderiv ℝ H (w+d) := by simpa using hd.fderiv
  exact ⟨hc,by unfold hamiltonian; rw [he]⟩

namespace Flow

variable (F : Flow u H Φ S)
include F

private theorem solution (hz : z ∈ wideBand u) : Solution H (fun t => Φ (z,t)) :=
  fun t ht => ⟨F.ode hz ht,F.smooth z hz t ht⟩

/-- Uniqueness back to time zero gives injectivity throughout the large strip. -/
theorem injective : InjOn S (wideBand u) := by
  intro p hp q hq he
  have h := solution_unique (F.solution hp) (F.solution hq)
    (Or.inr ((F.final p hp).trans (he.trans (F.final q hq).symm))) zero_mem
  exact (F.initial p hp).symm.trans (h.trans (F.initial q hq))

theorem continuous : ContinuousOn S (wideBand u) := by
  have h : ContinuousOn (fun p => Φ (p,τ)) (wideBand u) := by
    intro p hp
    exact ((F.regular p hp τ tau_mem).continuousAt.comp (f := fun y => (y,τ))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  exact h.congr fun p hp => (F.final p hp).symm

theorem step (hm : ∀ z ∈ wideBand u, |(S z).2 - z.2| ≤ ε) : Step u ε S :=
  ⟨F.continuous,F.injective,hm⟩

variable (hp : PeriodicAlong u H Φ)
include hp

theorem shifted (hz : z ∈ wideBand u) (ht : t ∈ Icc 0 τ) :
    Φ (z + shift,t) = Φ (z,t) + shift := by
  have hz' : z + shift ∈ wideBand u := by simpa [wideBand,shift] using hz
  have hs : Solution H (fun r => Φ (z,r) + shift) := by
    intro r hr
    obtain ⟨hc,he⟩ := translate (F.smooth z hz r hr) (hp z hz r hr)
    simp only [Prod.mk_add_mk, add_zero] at hc he
    exact ⟨he.symm ▸ (F.ode hz hr).add_const shift,hc⟩
  exact solution_unique (F.solution hz') hs
    (Or.inl (by rw [F.initial _ hz',F.initial _ hz])) ht

theorem deck (hz : z ∈ wideBand u) : S (z + shift) = S z + shift := by
  have hz' : z + shift ∈ wideBand u := by simpa [wideBand,shift] using hz
  rw [← F.final _ hz', ← F.final _ hz]
  exact F.shifted hp hz tau_mem

/-- Equality of the two endpoint actions for an input loop. -/
theorem action_periodic (hz : z ∈ wideBand u) : action H Φ (z + shift) = action H Φ z := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le tau_pos.le] at ht
  have he := (hp z hz t ht).self_of_nhds
  have hv := (translate (F.smooth z hz t ht) (hp z hz t ht)).2
  simp only [Prod.mk_add_mk, add_zero] at he hv
  dsimp only [lagrangian]
  rw [F.shifted hp hz ht, he, hv]
  simp [shift]

end Flow

/-! ## Composition of returns on their actual domains -/

/-- The action over a finite block, as the sum of one-turn actions on
the successive starts. -/
def blockAction (H : SpaceTime → ℝ) (Φ : SpaceTime → SectionPoint)
    (S : SectionMap) (m : ℕ) (z : SectionPoint) : ℝ :=
  ∑ i ∈ Finset.range m, action H Φ (S^[i] z)

/-- Results at just one start, suitable for the induction along an orbit. -/
structure ExactAt (P : SectionMap) (A : SectionPoint → ℝ) (z : SectionPoint) : Prop where
  regular : ContDiffAt ℝ 1 P z
  jacobian : (fderiv ℝ P z).det = 1
  deck : P (z + shift) = P z + shift
  periodic : A (z + shift) = A z
  diff : DifferentiableAt ℝ A z
  differential : ∀ v, fderiv ℝ A z v = (P z).2 * (fderiv ℝ P z v).1 - z.2 * v.1

namespace ExactAt

variable {P Q : SectionMap} {A B : SectionPoint → ℝ}

theorem identity (z : SectionPoint) : ExactAt id (fun _ => 0) z := by
  refine ⟨contDiffAt_id, ?_, rfl, rfl, differentiableAt_const _, ?_⟩
  · rw [det_eq, fderiv_id]
    simp [wedge]
  · intro v
    simp

theorem comp (hQ : ExactAt Q B (P z)) (hP : ExactAt P A z) :
    ExactAt (Q ∘ P) (fun w => A w + B (P w)) z := by
  have hp := hP.regular.differentiableAt one_ne_zero
  have hq := hQ.regular.differentiableAt one_ne_zero
  refine ⟨hQ.regular.comp _ hP.regular, ?_, ?_, ?_, hP.diff.add (hQ.diff.comp _ hp), ?_⟩
  · rw [fderiv_comp z hq hp]
    change LinearMap.det ((fderiv ℝ Q (P z)).toLinearMap.comp (fderiv ℝ P z).toLinearMap) = 1
    rw [LinearMap.det_comp]
    change (fderiv ℝ Q (P z)).det * (fderiv ℝ P z).det = 1
    rw [hQ.jacobian,hP.jacobian,one_mul]
  · simp only [Function.comp_apply,hP.deck,hQ.deck]
  · rw [hP.periodic,hP.deck,hQ.periodic]
  · intro v
    have hd := hP.diff.hasFDerivAt.add (hQ.diff.hasFDerivAt.comp _ hp.hasFDerivAt)
    change fderiv ℝ (A + B ∘ P) z v = _
    rw [hd.fderiv, fderiv_comp z hq hp]
    change fderiv ℝ A z v + fderiv ℝ B (P z) (fderiv ℝ P z v) =
      (Q (P z)).2 * (fderiv ℝ Q (P z) (fderiv ℝ P z v)).1 - z.2 * v.1
    rw [hP.differential, hQ.differential]
    ring

/-- Along a differentiable curve the sum of the one-turn actions is a
primitive for the whole change of the Liouville form. -/
theorem primitive {γ : ℝ → SectionPoint} {s : ℝ} (h : ExactAt P A (γ s))
    (hg : DifferentiableAt ℝ γ s) :
    HasDerivAt (fun x => A (γ x))
      ((P (γ s)).2 * deriv (fun x => (P (γ x)).1) s -
        (γ s).2 * deriv (fun x => (γ x).1) s) s := by
  have hγ := (h.regular.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt
  have he : deriv (fun x => (P (γ x)).1) s = (fderiv ℝ P (γ s) (deriv γ s)).1 :=
    (fst_deriv hγ).deriv
  rw [he,(fst_deriv hg.hasDerivAt).deriv,← h.differential]
  exact h.diff.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt

end ExactAt

namespace Flow

variable (F : Flow u H Φ S) (hp : PeriodicAlong u H Φ)
include F hp

theorem exactAt (hz : wideBand u ∈ 𝓝 z) : ExactAt S (action H Φ) z :=
  ⟨(F.regular_map hz).of_le (by norm_num), F.det_one hz,
    F.deck hp (mem_of_mem_nhds hz), F.action_periodic hp (mem_of_mem_nhds hz),
    (F.deriv_action hz).differentiableAt, F.differential hz⟩

/-- Iteration requires the domain condition only for the inputs to actual
steps, and nowhere beyond the end of the block. -/
theorem iterate {m : ℕ} (stay : ∀ i < m, wideBand u ∈ 𝓝 (S^[i] z)) :
    ExactAt (S^[m]) (blockAction H Φ S m) z := by
  induction m with
  | zero =>
    unfold blockAction
    simpa only [Finset.range_zero, Finset.sum_empty, Function.iterate_zero] using
      ExactAt.identity z
  | succ m ih =>
    have h := (F.exactAt hp (stay m m.lt_succ_self)).comp (ih fun i hi => stay i
      (hi.trans m.lt_succ_self))
    have he : blockAction H Φ S (m+1) =
        fun w => blockAction H Φ S m w + action H Φ (S^[m] w) := by
      funext w
      exact Finset.sum_range_succ _ _
    rw [he,Function.iterate_succ']
    exact h

end Flow

/-- All intermediate inputs lie strictly inside the wider domain. The
one-eighth displacement is smaller than either margin of the band. -/
theorem stay {m : ℕ} (step : Step u ε S) (hu : 0 < u) (hε : 0 ≤ ε)
    (hm : (m:ℝ) * ε ≤ u/8) (hz : z ∈ band u) {i : ℕ} (hi : i ≤ m) :
    wideBand u ∈ 𝓝 (S^[i] z) := by
  have hsm : (i:ℝ) * ε ≤ u/8 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε).trans hm
  obtain ⟨hl,hr⟩ := abs_le.mp ((step.returnBounds hu hε hsm).moves z hz)
  exact continuous_snd.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (show u/3 < (S^[i] z).2 by linarith [hz.1])
      (show (S^[i] z).2 < 3*u by linarith [hz.2]))

/-- The line integral of p dq in real lifted coordinates. -/
def lineAction (γ : ℝ → SectionPoint) : ℝ :=
  ∫ t in (0:ℝ)..τ, (γ t).2 * deriv (fun s => (γ s).1) t

/-- The integral is unchanged on any C¹ lifted loop of degree one.
Intermediate curves are not required to be graphs. -/
theorem lineAction_eq {P : SectionMap} {A : SectionPoint → ℝ} {γ : ℝ → SectionPoint}
    (h : ∀ s, ExactAt P A (γ s)) (hg : ContDiff ℝ 1 γ) (he : γ τ = γ 0 + shift) :
    lineAction (P ∘ γ) = lineAction γ := by
  have hi (f : ℝ → SectionPoint) (hf : ContDiff ℝ 1 f) :
      IntervalIntegrable (fun t => (f t).2 * deriv (fun s => (f s).1) t) volume 0 τ :=
    (hf.continuous.snd.mul hf.fst.continuous_deriv_one).intervalIntegrable _ _
  have hc : ContDiff ℝ 1 (P ∘ γ) :=
    contDiff_iff_contDiffAt.mpr fun s => (h s).regular.comp s hg.contDiffAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (h s).primitive (hg.differentiable one_ne_zero s))
    ((hi _ hc).sub (hi _ hg))
  rw [he, (h 0).periodic, sub_self] at hd
  exact sub_eq_zero.mp ((intervalIntegral.integral_sub (hi _ hc) (hi _ hg)).symm.trans hd)

/-- Positivity of the derivative of the output angle on just the two
horizontal lines used in the intersection criterion. -/
def EdgeAngles (u : ℝ) (P : SectionMap) : Prop :=
  ∀ c : ℝ, c = u/2 ∨ c = 5*u/2 → ∀ x, 0 < deriv (fun t => (P (t,c)).1) x

theorem exactEdge {P : SectionMap} {A : SectionPoint → ℝ} {c : ℝ}
    (h : ∀ x, ExactAt P A (x,c)) (ha : ∀ x, 0 < deriv (fun t => (P (t,c)).1) x) :
    ExactEdge P c := by
  let γ : ℝ → SectionPoint := fun x => (x,c)
  have hc : ContDiff ℝ 1 γ := contDiff_id.prodMk contDiff_const
  have hr : ContDiff ℝ 1 (P ∘ γ) :=
    contDiff_iff_contDiffAt.mpr fun x => (h x).regular.comp x hc.contDiffAt
  refine ⟨hr.fst,strictMono_of_deriv_pos ha,?_⟩
  have he : γ τ = γ 0 + shift := by simp [γ,shift]
  change lineAction (P ∘ γ) = _
  rw [lineAction_eq (γ := γ) h hc he]
  simp [lineAction,γ,intervalIntegral.integral_const]

namespace Flow

variable (F : Flow u H Φ S) (hp : PeriodicAlong u H Φ)
include F hp

/-- Exactness on the entire testing strip, obtained by composing the
differential and the periodic primitive over successive turns. -/
theorem block {m : ℕ} (step : Step u ε S) (hu : 0 < u) (hε : 0 ≤ ε)
    (hm : (m:ℝ) * ε ≤ u/8) (hz : z ∈ band u) :
    ExactAt (S^[m]) (blockAction H Φ S m) z :=
  F.iterate hp fun _ hi => stay step hu hε hm hz hi.le

/-- The inputs to the real-lift intersection theorem, with no integral,
Jacobian, or global map hypothesis. -/
theorem returnData {m : ℕ} (step : Step u ε S) (hu : 0 < u) (hε : 0 ≤ ε)
    (hm : (m:ℝ) * ε ≤ u/8) (ha : EdgeAngles u (S^[m])) :
    ReturnBounds u (S^[m]) ∧ Deck (u/2) (5*u/2) (S^[m]) ∧
    (∀ z ∈ band u, (fderiv ℝ (S^[m]) z).det = 1) ∧
    ExactEdge (S^[m]) (u/2) ∧ ExactEdge (S^[m]) (5*u/2) := by
  have h (z) (hz : z ∈ band u) := F.block hp step hu hε hm hz
  refine ⟨step.returnBounds hu hε hm, ?_, fun z hz => (h z hz).jacobian, ?_, ?_⟩
  · intro x J hJ
    have he := (h (x,J) hJ).deck
    simp only [shift, Prod.mk_add_mk, add_zero] at he
    rw [he]
    exact Prod.ext rfl (add_zero _)
  · exact exactEdge (fun x => h (x,u/2) ⟨le_rfl,by dsimp; linarith⟩) (ha _ (.inl rfl))
  · exact exactEdge (fun x => h (x,5*u/2) ⟨by dsimp; linarith,le_rfl⟩) (ha _ (.inr rfl))

theorem smoothIntersects {m : ℕ} (step : Step u ε S) (hu : 0 < u) (hε : 0 ≤ ε)
    (hm : (m:ℝ) * ε ≤ u/8) (ha : EdgeAngles u (S^[m])) :
    Moser.SmoothIntersects u (S^[m]) := by
  obtain ⟨hr,hd,hj,hl,hh⟩ := F.returnData hp step hu hε hm ha
  exact Moser.smoothIntersects_of_returnBounds hu hr hd hj hl hh

end Flow

/-- One-turn Hamiltonian data for the family at any single energy. -/
def HamiltonianReturn (u : ℝ) (S : SectionMap) : Prop :=
  ∃ H Φ, Flow u H Φ S ∧ PeriodicAlong u H Φ

/-- The small-energy intersection hypothesis of `Moser.exists_graph_of_one_turn`.
Only the derivative sign on the two output edges concerns the full iterate. -/
theorem eventually_smoothIntersects (hu : 0 < u) {E : ℝ} (hE : 0 ≤ E) {S : ℝ → SectionMap}
    (step : ∀ᶠ h in 𝓝[≠] 0, Step u (E*|h|^3) (S h))
    (flow : ∀ᶠ h in 𝓝[≠] 0, HamiltonianReturn u (S h))
    (angles : ∀ᶠ h in 𝓝[≠] 0, EdgeAngles u ((S h)^[turns h])) :
    ∀ᶠ h in 𝓝[≠] 0, Moser.SmoothIntersects u ((S h)^[turns h]) := by
  filter_upwards [flow,step,angles,Sampling.eventually_turns hE (show 0 < u/8 by positivity)]
    with h hf hs ha hm
  obtain ⟨H,Φ,F,hp⟩ := hf
  exact F.smoothIntersects hp hs hu (by positivity) hm.2 ha

variable {α d r E K B : ℝ} {V : Set ℂ} {Ω : Set (ℂ × ℂ)}
  {Z : ℂ → ℂ} {S : ℝ → SectionMap} {A : ℝ → Moser.ComplexMap}

/-- The ODE supplies the injectivity required by the real one-step estimate. -/
theorem eventually_step (series : Moser.Expansion α d r E K B V Ω Z S A)
    (wide : MapsTo Moser.embed (wideBand u) Ω)
    (flow : ∀ᶠ h in 𝓝[≠] 0, HamiltonianReturn u (S h)) :
    ∀ᶠ h in 𝓝[≠] 0, Step u (E*|h|^3) (S h) := by
  apply Sampling.eventually_step_of_expansion series wide
  filter_upwards [flow] with h hf
  obtain ⟨H,Φ,F,_⟩ := hf
  exact F.injective

/-! ## The edge derivatives from the complex one-turn estimates -/

open Metric
open Moser (strip model embed ComplexMap)

/-- A perturbation of a translation which is small on a strip has
increasing real part along the real axis. Only one complex variable is
differentiated, with the starting action fixed. -/
theorem angle_deriv_pos {f : ℂ → ℂ} {g : ℝ → ℝ} {a : ℂ} {δ : ℝ}
    (hd : 0 < d) (hδ : δ < d/2)
    (hf : ∀ z ∈ strip d, DifferentiableAt ℂ f z)
    (herr : ∀ z ∈ strip d, ‖f z - (z + a)‖ ≤ δ)
    (hr : ∀ x : ℝ, (f x).re = g x) (x : ℝ) : 0 < deriv g x := by
  let e := fun z => f z - (z + a)
  have sub : closedBall (x:ℂ) (d/2) ⊆ strip d := by
    intro z hz
    have he := (Complex.abs_im_le_norm (z-x)).trans (mem_closedBall_iff_norm.mp hz)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at he
    exact abs_lt.mp (he.trans_lt (by linarith))
  have hc : DifferentiableOn ℂ e (strip d) := fun z hz =>
    ((hf z hz).sub (differentiableAt_id.add_const a)).differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (half_pos hd) (hc.diffContOnCl_ball sub)
    (fun z hz => herr z (sub (sphere_subset_closedBall hz)))
  have ha := (hf x (Moser.ofReal_mem_strip hd x)).hasDerivAt
  have he : deriv e x = deriv f x - 1 := (ha.sub ((hasDerivAt_id' (x:ℂ)).add_const a)).deriv
  have hreal : deriv g x = (deriv f x).re :=
    (ha.real_of_complex.congr_of_eventuallyEq (Eventually.of_forall fun y => (hr y).symm)).deriv
  rw [he] at hb
  have hlt := (Complex.abs_re_le_norm _).trans_lt
    (hb.trans_lt ((div_lt_one (half_pos hd)).mpr hδ))
  rw [Complex.sub_re,Complex.one_re] at hlt
  rw [hreal]
  linarith [(abs_lt.mp hlt).1]

/-- Fix a real starting action whose complex embedding belongs to `V`.
For sufficiently small nonzero energies the output angle of the block has
strictly positive derivative at every real angle. -/
theorem eventually_angle_of_mem (series : Moser.Expansion α d r E K B V Ω Z S A)
    {c : ℝ} (hc : (c:ℂ) ∈ V) :
    ∀ᶠ h in 𝓝[≠] 0, ∀ x, 0 < deriv (fun t => ((S h)^[turns h] (t,c)).1) x := by
  obtain ⟨turnsOk,C,estimate⟩ := series.iterates
  have hwidth := half_pos series.width
  have small : ∀ᶠ h : ℝ in 𝓝 0, C * |h| < d/2/2 :=
    (show Continuous (fun h : ℝ => C * |h|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hwidth))
  filter_upwards [turnsOk,estimate,small.filter_mono nhdsWithin_le_nhds] with h ho he hs
  apply angle_deriv_pos (f := fun z => ((A h)^[turns h] (z,c)).1)
    (a := (τ:ℂ) * ((Moser.phase α h : ℂ) + Z c)) hwidth hs
  · intro z hz
    exact ((ho.analytic (z,c) ⟨hz,hc⟩).differentiableAt.comp
      (f := fun w => (w,(c:ℂ))) z (by fun_prop)).fst
  · intro z hz
    have hb := he (z,c) ⟨hz,hc⟩
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm_sub] at hb
    exact hb.1
  · intro x
    have hx := (ho.lift hwidth x c hc).1
    exact congrArg (fun p : ℂ × ℂ => p.1.re) hx

/-- Only a complex disk of uniform radius above each point of an edge is
needed. In particular, the expansion set V used for the invariant curve
need not contain the edges of the testing strip. -/
def ThickLine (Ω : Set (ℂ × ℂ)) (c ρ : ℝ) : Prop :=
  ∀ x : ℝ, closedBall (embed (x,c)) ρ ⊆ Ω

variable {c ρ : ℝ}

private theorem ThickLine.strip_subset (h : ThickLine Ω c ρ) {x y : ℂ}
    (hx : |x.im| < ρ) (hy : ‖y - (c:ℂ)‖ < ρ) : (x,y) ∈ Ω := by
  apply h x.re
  rw [mem_closedBall, Prod.dist_eq]
  refine max_le ?_ (by simpa only [embed,dist_eq_norm] using hy.le)
  change dist x (x.re:ℂ) ≤ ρ
  rw [dist_eq_norm, ← Complex.abs_im_eq_norm.mpr (show (x - (x.re:ℂ)).re = 0 by simp)]
  simpa using hx.le

/-- The coefficient of the angular shift is a uniform limit on any open
action disk covered by the one-turn domain at angle zero. This recovers its
regularity even on lines outside the original set V. -/
private theorem coefficient (series : Moser.Expansion α d r E K B V Ω Z S A)
    (hr : 0 < ρ) (thick : ThickLine Ω c ρ) :
    DifferentiableAt ℂ (fun y => (τ:ℂ)*Z y) (c:ℂ) ∧ ((τ:ℂ)*Z c).im = 0 := by
  let T := fun y => (τ:ℂ)*Z y
  let f := fun (h : ℝ) (y : ℂ) => ((A h (0,y)).1 - ((τ*α:ℝ):ℂ)) / ((|h|:ℝ):ℂ)^2
  have inside (y : ℂ) (hy : y ∈ ball (c:ℂ) ρ) : ((0:ℂ),y) ∈ Ω :=
    thick.strip_subset (by simpa using hr) (mem_ball_iff_norm.mp hy)
  have ht : TendstoUniformlyOn f T (𝓝[≠] (0:ℝ)) (ball (c:ℂ) ρ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have small : ∀ᶠ h : ℝ in 𝓝 0, E * |h| < δ :=
      (show Continuous (fun h : ℝ => E * |h|) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using hδ))
    filter_upwards [series.step,small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with h hs he hn
    intro y hy
    have est := (hs (0,y) (inside y hy)).2
    dsimp only at est
    rw [sub_zero] at est
    have hne := abs_pos.mpr (show h ≠ 0 from hn)
    have hpow := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hne.ne')
    rw [dist_comm,dist_eq_norm]
    unfold f T
    rw [div_sub' hpow,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_abs]
    apply lt_of_le_of_lt _ he
    rw [div_le_iff₀ (pow_pos hne 2)]
    convert est using 1
    ring
  constructor
  · have hd : DifferentiableOn ℂ T (ball (c:ℂ) ρ) := by
      apply ht.tendstoLocallyUniformlyOn.differentiableOn _ isOpen_ball
      filter_upwards [series.extend] with h hs
      intro y hy
      have ha : DifferentiableAt ℂ (fun z => A h (0,z)) y :=
        (hs.1 _ (inside y hy)).differentiableAt.comp (f := fun z => (0,z)) y (by fun_prop)
      exact ((ha.fst.sub_const _).div_const _).differentiableWithinAt
    exact hd.differentiableAt (ball_mem_nhds _ hr)
  · have him : Tendsto (fun h => (f h c).im) (𝓝[≠] 0) (𝓝 (T c).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp (ht.tendsto_at (mem_ball_self hr))
    refine tendsto_nhds_unique him (tendsto_const_nhds.congr' ?_)
    filter_upwards [series.extend] with h he
    have hr' : A h (0,c) = embed (S h (0,c)) := by
      simpa [embed] using he.2.1 (0,c) (by simpa [embed] using inside _ (mem_ball_self hr))
    simp [f,hr',embed,← Complex.ofReal_pow]

/-- Recenter the expansion on a single real action. The auxiliary complex
radius is chosen locally, independently of the small energy. -/
theorem eventually_angle_of_thickLine
    (series : Moser.Expansion α d r E K B V Ω Z S A)
    (hr : 0 < ρ) (thick : ThickLine Ω c ρ) :
    ∀ᶠ h in 𝓝[≠] 0, ∀ x, 0 < deriv (fun t => ((S h)^[turns h] (t,c)).1) x := by
  let T := fun y : ℂ => (τ:ℂ)*Z y
  obtain ⟨ht,hre⟩ := coefficient series hr thick
  change DifferentiableAt ℂ T (c:ℂ) at ht
  change (T c).im = 0 at hre
  have hi : ∀ᶠ y in 𝓝 (c:ℂ), |(T y).im| < ρ/8 :=
    (Complex.continuous_im.continuousAt.comp ht.continuousAt).abs.eventually
      (gt_mem_nhds (by
        change |(T c).im| < ρ/8
        rw [hre,abs_zero]
        positivity))
  obtain ⟨L,hL,hbound⟩ := ht.isBigO_sub.exists_nonneg
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (c:ℂ) hr) (hi.and hbound.bound))
  have sub' (y : ℂ) (hy : ‖y - (c:ℂ)‖ < δ) := sub (mem_ball_iff_norm.mpr hy)
  have localSeries : Moser.Expansion α ρ δ E L ‖T c‖ {(c:ℂ)} Ω Z S A := by
    refine ⟨hr,hδ,series.error,hL,?_,?_,?_,?_,series.extend,series.step⟩
    · rintro v (rfl : v = (c:ℂ))
      exact le_rfl
    · rintro v (rfl : v = (c:ℂ)) y hy
      exact (sub' y hy).2.1.le
    · rintro v (rfl : v = (c:ℂ)) y hy
      exact (sub' y hy).2.2
    · rintro v (rfl : v = (c:ℂ)) x y hx hy
      exact thick.strip_subset hx (mem_ball_iff_norm.mp (sub' y hy).1)
  exact eventually_angle_of_mem localSeries (mem_singleton _)

/-- Both needed derivatives. A uniform complex neighborhood of the two
lines suffices, with no hypothesis about their membership in V. -/
theorem eventually_edgeAngles (series : Moser.Expansion α d r E K B V Ω Z S A)
    (hr : 0 < ρ) (lower : ThickLine Ω (u/2) ρ) (upper : ThickLine Ω (5*u/2) ρ) :
    ∀ᶠ h in 𝓝[≠] 0, EdgeAngles u ((S h)^[turns h]) := by
  filter_upwards [eventually_angle_of_thickLine series hr lower,
    eventually_angle_of_thickLine series hr upper] with h hl hu
  rintro c (rfl | rfl)
  · exact hl
  · exact hu

/-- A uniform complex margin for all real starting points supplies
the required complex disks on both boundary lines. -/
theorem eventually_edgeAngles_of_wide (hu : 0 < u)
    (series : Moser.Expansion α d r E K B V Ω Z S A)
    (hr : 0 < ρ) (wide : ∀ p ∈ wideBand u, closedBall (embed p) ρ ⊆ Ω) :
    ∀ᶠ h in 𝓝[≠] 0, EdgeAngles u ((S h)^[turns h]) :=
  eventually_edgeAngles series hr
    (fun x => wide (x,u/2) ⟨by dsimp; linarith,by dsimp; linarith⟩)
    (fun x => wide (x,5*u/2) ⟨by dsimp; linarith,by dsimp; linarith⟩)

/-- The small-energy intersection property with only one-turn inputs. -/
theorem eventually_smoothIntersects_of_expansion (hu : 0 < u)
    (series : Moser.Expansion α d r E K B V Ω Z S A)
    (hr : 0 < ρ) (wide : ∀ p ∈ wideBand u, closedBall (embed p) ρ ⊆ Ω)
    (flow : ∀ᶠ h in 𝓝[≠] 0, HamiltonianReturn u (S h)) :
    ∀ᶠ h in 𝓝[≠] 0, Moser.SmoothIntersects u ((S h)^[turns h]) :=
  eventually_smoothIntersects hu series.error
    (eventually_step series (fun p hp => wide p hp (mem_closedBall_self hr.le)) flow) flow
    (eventually_edgeAngles_of_wide hu series hr wide)

/-- The four-radius margin in the ambient set leaves a one-radius margin
in its three-radius core. This is the domain used for the one-turn series. -/
theorem wide_of_thick {U : Set (ℂ × ℂ)}
    (thick : ∀ p ∈ wideBand u, closedBall (embed p) (4*ρ) ⊆ U) :
    ∀ p ∈ wideBand u, closedBall (embed p) ρ ⊆ {z | closedBall z (3*ρ) ⊆ U} := by
  intro p hp z hz
  exact (closedBall_subset_closedBall' (by
    linarith [mem_closedBall.mp hz] : 3*ρ + dist z (embed p) ≤ 4*ρ)).trans (thick p hp)

end Elliptic.Exact
