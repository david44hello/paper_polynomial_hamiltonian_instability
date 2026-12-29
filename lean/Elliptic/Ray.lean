module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Fourier
public import Elliptic.Expansion

/-!
# The twist and analytic energy graph in §4

* `exists_disc` restricts the analytic zero Fourier mode to the ray. The
  results `Disc.onRay`, `Disc.compatible`, `Disc.bounds` and `Disc.section_bounds`
  supply the twist inputs to the real and complex one-turn estimates.
* `energy_graph` solves the normalized energy equation near any compact set
  of (J, θ) in the domain. The remainder is analytic jointly in the complex
  energy, action and two angles. The input R takes arguments (h, (J,I₂), θ).
* `energy_graph_in` and `regular_graph_in` allow a prescribed ambient
  neighborhood. The latter also bounds the velocity of the time coordinate.
* `EnergyGraph.expansion` and `EnergyGraph.parameter_deriv` give the solved
  Hamiltonian and its derivatives at fixed energy, with uniform estimates
  in `EnergyGraph.error` and `EnergyGraph.parameter_error`.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Ray

open Set Filter Metric Topology

/-- The angular average and lattice sum on the zero-energy ray. -/
def ray (a : ℝ) (c : Bool) : ℝ → ℝ :=
  Twist.spectralRay a (if c then Twist.completeC a else fun _ _ => 0)

def Z (a : ℝ) (c : Bool) : Fourier.V → ℂ := Fourier.H₂ a c 0

def Z₀ (a : ℝ) (c : Bool) (J : ℂ) : ℂ := Z a c (J, a * J)

def twist (a : ℝ) (c : Bool) : ℂ → ℂ := deriv (Z₀ a c)

variable {a D ρ b : ℝ} {c : Bool}

/-- A complex disc on which the averaged coefficient is analytic and agrees
with the spectral formula on the real axis. -/
structure Disc (a : ℝ) (c : Bool) (b : ℝ) : Prop where
  pos : 0 < b
  analytic : AnalyticOnNhd ℂ (Z₀ a c) (ball 0 b)
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) b → Z₀ a c x = ray a c x

theorem Z₀_analytic (H : Fourier.Divisions a D ρ c) {z : ℂ}
    (hz : (z, (a : ℂ) * z) ∈ ball (0 : Fourier.V) ρ) :
    AnalyticAt ℂ (Z₀ a c) z :=
  (H.Z_analytic _ hz).comp (f := fun w : ℂ => (w,(a:ℂ)*w))
    (analyticAt_id.prod (analyticAt_const.mul analyticAt_id))

theorem Z₀_real (H : Fourier.Divisions a D ρ c) {x : ℝ}
    (hx : ((x : ℂ), (a : ℂ) * x) ∈ ball (0 : Fourier.V) ρ) :
    Z₀ a c x = ray a c x := by
  unfold Z₀ Z
  rw [← Complex.ofReal_mul] at hx ⊢
  rw [H.Z hx]
  cases c <;> rfl

theorem exists_disc (H : Fourier.Divisions a D ρ c) : ∃ b, Disc a c b := by
  have ht : ContinuousAt (fun z : ℂ => (z, (a : ℂ) * z)) 0 := by fun_prop
  have h0 : ((0 : ℂ), (a : ℂ) * 0) ∈ ball (0 : Fourier.V) ρ := by
    simpa using H.Rpos
  obtain ⟨b,hb,h⟩ := Metric.mem_nhds_iff.mp (ht.preimage_mem_nhds (isOpen_ball.mem_nhds h0))
  exact ⟨b,hb,fun _ hz => Z₀_analytic H (h hz),fun _ hx => Z₀_real H (h hx)⟩

theorem disc_of_not_exceptional (ha : ¬ Exceptional a) (c : Bool) : ∃ b, Disc a c b := by
  obtain ⟨_,h⟩ := Fourier.divisions_of_not_exceptional ha
  obtain ⟨_,H⟩ := h c
  exact exists_disc H

/-- Compatibility of both derivatives follows from uniqueness of the
complex-valued derivative along the real axis. -/
theorem real_derivative {f : ℂ → ℂ} {g : ℝ → ℝ} {x : ℝ}
    (ha : AnalyticAt ℂ f x) (he : ∀ᶠ t : ℝ in 𝓝 x, f t = (g t : ℂ)) :
    HasDerivAt g (deriv f x).re x ∧ deriv f x = ((deriv g x : ℝ) : ℂ) := by
  have hd := ha.differentiableAt.hasDerivAt
  have hg : HasDerivAt g (deriv f x).re x := by
    apply hd.real_of_complex.congr_of_eventuallyEq
    filter_upwards [he] with t ht
    simp [ht]
  refine ⟨hg,?_⟩
  rw [hg.deriv]
  exact hd.comp_ofReal.unique (hg.ofReal_comp.congr_of_eventuallyEq he)

namespace Disc

variable (H : Disc a c b) {x : ℝ}
include H

theorem twist_analytic : AnalyticOnNhd ℂ (twist a c) (ball 0 b) :=
  fun z hz => (H.analytic z hz).deriv

omit H in
theorem near_real (hx : (x : ℂ) ∈ ball (0 : ℂ) b) :
    ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (0 : ℂ) b :=
  Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.eventually_mem hx)

theorem hasDerivAt_ray (hx : (x : ℂ) ∈ ball (0 : ℂ) b) :
    HasDerivAt (ray a c) (twist a c x).re x ∧ twist a c x = ((deriv (ray a c) x : ℝ) : ℂ) :=
  real_derivative (H.analytic _ hx) ((near_real hx).mono H.real)

theorem onRay (hx : (x : ℂ) ∈ ball (0 : ℂ) b) :
    ∀ᶠ t : ℝ in 𝓝 x, twist a c t = ((deriv (ray a c) t : ℝ) : ℂ) :=
  (near_real hx).mono fun _ ht => (H.hasDerivAt_ray ht).2

theorem hasDerivAt_twist (hx : (x : ℂ) ∈ ball (0 : ℂ) b) :
    HasDerivAt (deriv (ray a c)) (deriv (twist a c) x).re x ∧
      deriv (twist a c) x = ((deriv (deriv (ray a c)) x : ℝ) : ℂ) :=
  real_derivative (H.twist_analytic _ hx) (H.onRay hx)

end Disc

/-- Real and complex shift functions have the same derivative at real actions. -/
theorem Disc.compatible (H : Disc a c b) {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) b) :
    HasDerivAt (deriv (ray a c)) (deriv (deriv (ray a c)) x) x ∧
    HasDerivAt (twist a c) (↑(deriv (deriv (ray a c)) x : ℝ)) (x : ℂ) := by
  obtain ⟨hd,he⟩ := H.hasDerivAt_twist hx
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  rw [← he]
  exact (H.twist_analytic _ hx).differentiableAt.hasDerivAt

/-- The complex twist is nondegenerate at every sufficiently small
positive real action, in both examples. -/
theorem twist_interval (H : Fourier.Divisions a D ρ c) (ha : 0 < a) :
    ∃ ε > 0, ∀ x ∈ Ioo (0 : ℝ) ε, deriv (twist a c) (x : ℂ) ≠ 0 := by
  have hd : Twist.Denominators a D := by
    apply Twist.Denominators.of_lattice
    intro m n h
    have hne : (m,n) ≠ (0 : Fourier.Mode) := by
      intro he
      exact h.elim (· (congrArg Prod.fst he)) (· (congrArg Prod.snd he))
    simpa only [Fourier.length, Fourier.divisor,neg_mul] using H.lower (m,n) hne
  obtain ⟨ε,hε,ht⟩ := Twist.spectral_twist_interval ha hd
  obtain ⟨b,hb⟩ := exists_disc H
  refine ⟨min ε b,lt_min hε hb.pos,?_⟩
  intro x hx
  obtain ⟨hε',hb'⟩ := lt_min_iff.mp hx.2
  have hx' : (x : ℂ) ∈ ball (0 : ℂ) b := by
    simpa [mem_ball_zero_iff,abs_of_pos hx.1] using hb'
  rw [(hb.hasDerivAt_twist hx').2]
  apply Complex.ofReal_ne_zero.mpr
  cases c
  · exact (ht x hx.1 hε').1
  · exact (ht x hx.1 hε').2

open Moser (τ)

/-- The fields involving the twist in `Moser.Expansion`. -/
structure TwistBounds (a : ℝ) (c : Bool) (d r K B : ℝ) (V : Set ℂ) : Prop where
  width : 0 < d
  radius : 0 < r
  lip : 0 ≤ K
  analytic : AnalyticOnNhd ℂ (twist a c) V
  size : ∀ v ∈ V, ‖(τ:ℂ)*twist a c v‖ ≤ B
  imag : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r → |((τ:ℂ)*twist a c y).im| ≤ d/8
  lipschitz : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r →
    ‖(τ:ℂ)*twist a c y - (τ:ℂ)*twist a c v‖ ≤ K * ‖y-v‖

/-- For any prescribed width and compact real set in the disc one can take
every sufficiently small tube, with constants independent of further shrinking. -/
theorem Disc.bounds (H : Disc a c b) {s : Set ℝ} (hs : IsCompact s)
    (hsb : ∀ x ∈ s, (x : ℂ) ∈ ball (0 : ℂ) b) {d : ℝ} (hd : 0 < d) :
    ∃ ε > 0, ∃ K B : ℝ, ∀ r : ℝ, 0 < r → r ≤ ε →
      TwistBounds a c d r K B (thickening r (Complex.ofReal '' s)) := by
  let f := fun z : ℂ => (τ : ℂ) * twist a c z
  let S := Complex.ofReal '' s
  have hS : IsCompact S := hs.image Complex.continuous_ofReal
  have ha : AnalyticOnNhd ℂ f (ball 0 b) := fun z hz =>
    analyticAt_const.mul (H.twist_analytic z hz)
  let U := {z : ℂ | z ∈ ball (0 : ℂ) b ∧ |(f z).im| < d/8}
  have hu : S ⊆ interior U := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hsb x hx
    have hi : |(f x).im| < d/8 := by
      simp only [f,(H.hasDerivAt_ray h).2,← Complex.ofReal_mul,Complex.ofReal_im,abs_zero]
      positivity
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (isOpen_ball.mem_nhds h)
      ((ha _ h).continuousAt.im.abs.eventually (gt_mem_nhds hi)))
  obtain ⟨δ,hδ,hinc⟩ := hS.exists_cthickening_subset_open isOpen_interior hu
  have hc : IsCompact (cthickening δ S) := hS.cthickening
  have hall : cthickening δ S ⊆ U := hinc.trans interior_subset
  have han : AnalyticOnNhd ℂ f (cthickening δ S) := fun z hz => ha z (hall hz).1
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn han.continuousOn
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn
    (show AnalyticOnNhd ℂ (deriv f) (cthickening δ S) from fun z hz => (han z hz).deriv).continuousOn
  refine ⟨δ/2,half_pos hδ,max K 0,B,?_⟩
  intro r hr hsmall
  have hball (v : ℂ) (hv : v ∈ thickening r S) : ball v r ⊆ cthickening δ S := by
    obtain ⟨x,hx,hvx⟩ := mem_thickening_iff.mp hv
    intro y hy
    apply thickening_subset_cthickening
    exact mem_thickening_iff.mpr ⟨x,hx,(dist_triangle y v x).trans_lt
      ((add_lt_add (mem_ball.mp hy) hvx).trans_le (by linarith))⟩
  refine ⟨hd,hr,le_max_right _ _,fun v hv =>
    H.twist_analytic v (hall (hball v hv (mem_ball_self hr))).1,
    fun v hv => hB v (hball v hv (mem_ball_self hr)),?_,?_⟩
  · intro v hv y hy
    exact (hall (hball v hv (mem_ball_iff_norm.mpr hy))).2.le
  · intro v hv y hy
    exact (convex_ball v r).norm_image_sub_le_of_norm_deriv_le (f := f)
      (fun z hz => (han z (hball v hv hz)).differentiableAt)
      (fun z hz => (hK z (hball v hv hz)).trans (le_max_left _ _))
      (mem_ball_self hr) (mem_ball_iff_norm.mpr hy)



/-- Specialization to the interval in §4. The same open V covers the
interval and is a neighborhood of each proposed center. -/
theorem Disc.section_bounds (H : Disc a c b) {u d : ℝ} (hu : 0 < u)
    (hb : 2*u < b) (hd : 0 < d) :
    ∃ ε > 0, ∃ K B : ℝ, ∀ r : ℝ, 0 < r → r ≤ ε →
      let V := thickening r (Complex.ofReal '' Icc u (2*u))
      TwistBounds a c d r K B V ∧
      (∀ J ∈ Ioo u (2*u), (J : ℂ) ∈ V) ∧
      ∀ v ∈ Ioo u (2*u), V ∈ 𝓝 (v : ℂ) ∧ AnalyticAt ℂ (twist a c) (v : ℂ) ∧
        ∀ᶠ x : ℝ in 𝓝 v, twist a c x = ((deriv (ray a c) x : ℝ) : ℂ) := by
  have hi (x : ℝ) (hx : x ∈ Icc u (2*u)) : (x : ℂ) ∈ ball (0 : ℂ) b := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans_le hx.1)]
    exact hx.2.trans_lt hb
  obtain ⟨ε,hε,K,B,h⟩ := H.bounds isCompact_Icc hi hd
  refine ⟨ε,hε,K,B,?_⟩
  intro r hr hr'
  have hV (x : ℝ) (hx : x ∈ Ioo u (2*u)) :
      (x : ℂ) ∈ thickening r (Complex.ofReal '' Icc u (2*u)) :=
    self_subset_thickening hr _ ⟨x,Ioo_subset_Icc_self hx,rfl⟩
  exact ⟨h r hr hr',hV,fun v hv => ⟨isOpen_thickening.mem_nhds (hV v hv),
    (h r hr hr').analytic _ (hV v hv), H.onRay (hi v (Ioo_subset_Icc_self hv))⟩⟩

/-! ### A common analytic inverse near a compact set of fixed points -/

section Inverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- At a point where the derivative is the identity, the inverse theorem
and reversion of the convergent power series give an analytic local inverse. -/
private theorem local_inverse {f : E → E} {x : E} (ha : AnalyticAt ℂ f x)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℂ E) x) (he : f x = x) :
    ∃ g : E → E, AnalyticAt ℂ g x ∧ g x = x ∧
      (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ (∀ᶠ y in 𝓝 x, f (g y) = y) := by
  let i := ContinuousLinearEquiv.refl ℂ E
  have h : HasStrictFDerivAt f i.toContinuousLinearMap x := by
    rw [show i.toContinuousLinearMap = fderiv ℂ f x from hd.fderiv.symm]
    exact ha.hasStrictFDerivAt
  let e := h.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := ha
  have hp₁ : p 1 = (continuousMultilinearCurryFin1 ℂ E E).symm i := by
    apply (continuousMultilinearCurryFin1 ℂ E E).injective
    exact hp.fderiv_eq.symm.trans (hd.fderiv.trans
      ((continuousMultilinearCurryFin1 ℂ E E).apply_symm_apply i.toContinuousLinearMap).symm)
  have hinv : AnalyticAt ℂ e.symm (f x) :=
    (e.hasFPowerSeriesAt_symm hx hp hp₁).analyticAt
  have hright : ∀ᶠ y in 𝓝 (f x), f (e.symm y) = y := e.eventually_right_inverse' hx
  have hpt : e.symm (f x) = x := e.left_inv hx
  rw [he] at hinv hright hpt
  exact ⟨e.symm,hinv,hpt,e.eventually_left_inverse hx,hright⟩

/-- The local inverses all agree near the compact set. Uniform injectivity
follows by applying compactness to *pairs* of points of the fixed set. -/
theorem inverse_near_compact {f : E → E} {S : Set E} (hS : IsCompact S)
    (ha : AnalyticOnNhd ℂ f S)
    (hd : ∀ x ∈ S, HasFDerivAt f (ContinuousLinearMap.id ℂ E) x)
    (he : ∀ x ∈ S, f x = x) :
    ∃ δ > 0, ∃ g : E → E, LeftInvOn g f (thickening δ S) ∧
      AnalyticOnNhd ℂ g S ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f (g y) = y := by
  let U := {p : E × E | f p.1 = f p.2 → p.1 = p.2}
  have hu : S ×ˢ S ⊆ interior U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ z : E × E in 𝓝 (x,y), f z.1 = f z.2 → z.1 = z.2
    by_cases hxy : x = y
    · subst y
      obtain ⟨g,_,_,hl,_⟩ := local_inverse (ha x hx) (hd x hx) (he x hx)
      filter_upwards [hl.prod_nhds hl] with z hz
      exact fun h => hz.1.symm.trans ((congrArg g h).trans hz.2)
    · have h1 : ContinuousAt (fun z : E × E => f z.1) (x,y) :=
        (ha x hx).continuousAt.comp continuousAt_fst
      have h2 : ContinuousAt (fun z : E × E => f z.2) (x,y) :=
        (ha y hy).continuousAt.comp continuousAt_snd
      have hne : f x ≠ f y := by rwa [he x hx, he y hy]
      filter_upwards [(h1.sub h2).eventually_ne (sub_ne_zero.mpr hne)] with z hz
      exact fun h => (hz (sub_eq_zero.mpr h)).elim
  obtain ⟨δ,hδ,hsub⟩ := (hS.prod hS).exists_thickening_subset_open isOpen_interior hu
  let T := thickening δ S
  have hinj : InjOn f T := by
    intro x hx y hy
    obtain ⟨u,hu,hxu⟩ := mem_thickening_iff.mp hx
    obtain ⟨v,hv,hyv⟩ := mem_thickening_iff.mp hy
    have hz : (x,y) ∈ thickening δ (S ×ˢ S) :=
      mem_thickening_iff.mpr ⟨(u,v),⟨hu,hv⟩,by rw [Prod.dist_eq]; exact max_lt hxu hyv⟩
    exact show (x,y) ∈ U from interior_subset (hsub hz)
  let g := Function.invFunOn f T
  have hl : LeftInvOn g f T := hinj.leftInvOn_invFunOn
  have hg (x : E) (hx : x ∈ S) : AnalyticAt ℂ g x ∧ ∀ᶠ y in 𝓝 x, f (g y) = y := by
    obtain ⟨k,hk,hkx,_,hr⟩ := local_inverse (ha x hx) (hd x hx) (he x hx)
    have ht : T ∈ 𝓝 (k x) := by
      rw [hkx]
      exact isOpen_thickening.mem_nhds (self_subset_thickening hδ S hx)
    have heq : k =ᶠ[𝓝 x] g := by
      filter_upwards [hr,hk.continuousAt.preimage_mem_nhds ht] with y hy hy'
      exact (hl hy').symm.trans (congrArg g hy)
    refine ⟨hk.congr heq,?_⟩
    filter_upwards [hr,heq] with y hy hy' using (congrArg f hy'.symm).trans hy
  exact ⟨δ,hδ,g,hl,fun x hx => (hg x hx).1,fun x hx => (hg x hx).2⟩

end Inverse

/-! ### Division by the energy parameter, with analytic parameters

The Taylor expansion here is one-dimensional only in the summation
index. Its coefficients are analytic functions of all other variables.
Cauchy's bounds and `Fourier.analytic_tsum` give joint analyticity of the
sum, including on the entire slice h = 0.
-/
section Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : ℂ × E → ℂ} {x : E}

def partialH (F : ℂ × E → ℂ) (n : ℕ) (p : ℂ × E) : ℂ :=
  iteratedDeriv n (fun t => F (t,p.2)) p.1

private theorem partialH_analytic {p : ℂ × E} (ha : AnalyticAt ℂ F p) (n : ℕ) :
    AnalyticAt ℂ (partialH F n) p := by
  induction n with
  | zero =>
    have h0 : partialH F 0 = F := by ext p; simp [partialH]
    rwa [h0]
  | succ n ih =>
    let v : ℂ × E := (1,0)
    have hd : AnalyticAt ℂ (fun q => fderiv ℂ (partialH F n) q v) p :=
      (ContinuousLinearMap.apply ℂ ℂ v).analyticAt _ |>.comp ih.fderiv
    apply hd.congr
    filter_upwards [ih.eventually_analyticAt] with q hq
    have hline : HasDerivAt (fun t : ℂ => (t,q.2)) v q.1 :=
      (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
    have h := hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hline
    unfold partialH
    rw [iteratedDeriv_succ]
    exact h.deriv.symm

def quotientTerm (F : ℂ × E → ℂ) (n : ℕ) (p : ℂ × E) : ℂ :=
  ((n+1).factorial : ℂ)⁻¹ * partialH F (n+1) (0,p.2) * p.1^n

/-- Taylor series of the removable quotient (F(h,x) - F(0,x))/h. -/
def quotientH (F : ℂ × E → ℂ) (p : ℂ × E) : ℂ := ∑' n, quotientTerm F n p

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem quotientTerm_bound {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (n : ℕ) (p : ℂ × E) (hp : ‖p.1‖ < r/2)
    (hd : DifferentiableOn ℂ (fun t => F (t,p.2)) (closedBall (0 : ℂ) r))
    (hb : ∀ t ∈ closedBall (0 : ℂ) r, ‖F (t,p.2)‖ ≤ M) :
    ‖quotientTerm F n p‖ ≤ (M/r) * (1/2 : ℝ)^n := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (n+1) hr (hd.diffContOnCl_ball (Subset.refl _))
      (fun t ht => hb t (sphere_subset_closedBall ht))
  rw [quotientTerm, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  have hfac : 0 < ((n+1).factorial : ℝ) := by positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
    (pow_le_pow_left₀ (norm_nonneg _) hp.le n) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ, div_pow, div_pow, one_pow]
  field_simp

theorem quotientH_spec (ha : AnalyticAt ℂ F (0,x)) :
    AnalyticAt ℂ (quotientH F) (0,x) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ),x), F p = F (0,p.2) + p.1 * quotientH F p := by
  let M := ‖F (0,x)‖ + 1
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one ‖F (0,x)‖))))
  let U := ball (0 : ℂ) (r/2) ×ˢ ball x r
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hx : ((0 : ℂ),x) ∈ U := ⟨mem_ball_self (half_pos hr),mem_ball_self hr⟩
  have h (p : ℂ × E) (hp : p ∈ U) (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) :
      AnalyticAt ℂ F (t,p.2) ∧ ‖F (t,p.2)‖ < M := by
    apply hsub
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp ht) (mem_ball.mp hp.2).le
  have hd (p : ℂ × E) (hp : p ∈ U) :
      DifferentiableOn ℂ (fun t => F (t,p.2)) (closedBall (0 : ℂ) r) := by
    intro t ht
    exact ((h p hp t ht).1.comp (f := fun t : ℂ => (t,p.2))
      (analyticAt_id.prod analyticAt_const)).differentiableWithinAt
  constructor
  · have hgeom : Summable fun n : ℕ => (M/r) * (1/2 : ℝ)^n :=
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
    refine Fourier.analytic_tsum (G := quotientTerm F) hU hgeom ?_ ?_ _ hx
    · intro n p hp
      have hc := partialH_analytic (h p hp 0 (mem_closedBall_self hr.le)).1 (n+1)
      exact (analyticAt_const.mul (hc.comp (f := fun q : ℂ × E => (0,q.2))
        (analyticAt_const.prod analyticAt_snd))).mul (analyticAt_fst.pow n)
    · intro n p hp
      exact quotientTerm_bound hr hM n p (mem_ball_zero_iff.mp hp.1) (hd p hp)
        fun t ht => (h p hp t ht).2.le
  · filter_upwards [hU.mem_nhds hx] with p hp
    have ht := Complex.hasSum_taylorSeries_on_ball
      ((hd p hp).mono ball_subset_closedBall)
      (ball_subset_ball (half_le_self hr.le) hp.1)
    have hs := (hasSum_nat_add_iff' 1).mpr ht
    simp only [Finset.range_one,Finset.sum_singleton,Nat.factorial_zero,Nat.cast_one,
      inv_one,pow_zero,one_mul,iteratedDeriv_zero,sub_zero,smul_eq_mul] at hs
    rw [quotientH,← tsum_mul_left,← sub_eq_iff_eq_add',← hs.tsum_eq]
    apply tsum_congr
    intro n
    simp only [quotientTerm,partialH,pow_succ]
    ring

end Division

/-! ### Implicit equation for the shift from the first-order graph -/

section Quadratic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A : (ℂ × E) × ℂ → ℂ} {x : E}

private def shear (A : (ℂ × E) × ℂ → ℂ) (u : (ℂ × E) × ℂ) :
    (ℂ × E) × ℂ := (u.1,u.2 - u.1.1 * (u.1.1 * A u))

private theorem shear_at (ha : AnalyticAt ℂ A ((0,x),0)) :
    AnalyticAt ℂ (shear A) ((0,x),0) ∧
    HasFDerivAt (shear A) (ContinuousLinearMap.id ℂ _) ((0,x),0) := by
  have hh : AnalyticAt ℂ (fun u : (ℂ × E) × ℂ => u.1.1) ((0,x),0) :=
    analyticAt_fst.comp analyticAt_fst
  constructor
  · exact analyticAt_fst.prod (analyticAt_snd.sub (hh.mul (hh.mul ha)))
  · have h := hh.differentiableAt.hasFDerivAt
    have h₀ : HasFDerivAt (fun u : (ℂ × E) × ℂ => u.1.1 * (u.1.1 * A u))
        (0 : ((ℂ × E) × ℂ) →L[ℂ] ℂ) ((0,x),0) := by
      convert h.fun_mul (h.fun_mul ha.differentiableAt.hasFDerivAt) using 1
      apply ContinuousLinearMap.ext
      intro z
      simp
    have hp := (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ × E) ((0,x), (0:ℂ))).prodMk h₀
    have hd := (hasFDerivAt_id ((0,x),(0:ℂ))).sub hp
    have hfun : shear A = id - (fun u : (ℂ × E) × ℂ => ((0 : ℂ × E), u.1.1 * (u.1.1 * A u))) := by
      funext u
      apply Prod.ext <;> simp [shear]
    rw [hfun]
    convert hd using 1
    ext <;> simp

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem shear_zero (A : (ℂ × E) × ℂ → ℂ) (x : E) :
    shear A ((0,x),0) = ((0,x),0) := by simp [shear]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem shear_solve {p : ℂ × E} {y : ℂ} :
    shear A (p,y) = (p,0) ↔ y = p.1^2 * A (p,y) := by
  simp [shear, sub_eq_zero, sq, mul_assoc]

variable [CompleteSpace E]

/-- A common analytic solution of y = h² A(h,x,y), with a joint cubic
remainder and a uniform uniqueness neighborhood. -/
theorem quadratic_graph {K : Set E} (hK : IsCompact K)
    (ha : ∀ x ∈ K, AnalyticAt ℂ A ((0,x),0)) :
    ∃ δ > 0, ∃ u Q : ℂ × E → ℂ,
      (∀ x ∈ K, u (0,x) = 0 ∧ AnalyticAt ℂ u (0,x) ∧ AnalyticAt ℂ Q (0,x) ∧
        ∀ᶠ p in 𝓝 ((0 : ℂ),x), u p = p.1^2 * A (p,u p) ∧
          u p = p.1^2 * A ((0,p.2),0) + p.1^3 * Q p) ∧
      ∀ p : ℂ × E, ‖p.1‖ < δ → p.2 ∈ thickening δ K →
        ∀ y : ℂ, ‖y‖ < δ → y = p.1^2 * A (p,y) → y = u p := by
  let S := (fun x : E => (((0 : ℂ),x),(0 : ℂ))) '' K
  have hS : IsCompact S := hK.image (by fun_prop)
  have hs : AnalyticOnNhd ℂ (shear A) S := by
    rintro _ ⟨x,hx,rfl⟩
    exact (shear_at (ha x hx)).1
  have hd : ∀ z ∈ S, HasFDerivAt (shear A) (ContinuousLinearMap.id ℂ _) z := by
    rintro _ ⟨x,hx,rfl⟩
    exact (shear_at (ha x hx)).2
  have he : ∀ z ∈ S, shear A z = z := by
    rintro _ ⟨x,_,rfl⟩
    exact shear_zero A x
  obtain ⟨δ,hδ,g,hl,hg,hr⟩ := inverse_near_compact hS hs hd he
  let u := fun p : ℂ × E => (g (p,0)).2
  let F := fun p : ℂ × E => A (p,u p)
  refine ⟨δ,hδ,u,quotientH F,?_,?_⟩
  · intro x hx
    have hx' : (((0 : ℂ),x),(0 : ℂ)) ∈ S := ⟨x,hx,rfl⟩
    have ha₀ : AnalyticAt ℂ (fun p : ℂ × E => (p,(0 : ℂ))) (0,x) :=
      analyticAt_id.prod analyticAt_const
    have hg' := (hg _ hx').comp (f := fun p : ℂ × E => (p,0)) ha₀
    have hu : AnalyticAt ℂ u (0,x) := analyticAt_snd.comp hg'
    have hu' : ∀ᶠ p in 𝓝 ((0 : ℂ),x), u p = p.1^2 * A (p,u p) := by
      filter_upwards [ha₀.continuousAt.eventually (hr _ hx')] with p hp
      have h1 : (g (p,0)).1 = p := congrArg Prod.fst hp
      have h2 : g (p,0) = (p,u p) := Prod.ext h1 rfl
      apply shear_solve.mp
      rwa [← h2]
    have hzero : ∀ᶠ p in 𝓝 ((0 : ℂ),x), u (0,p.2) = 0 := by
      have ht : ContinuousAt (fun p : ℂ × E => ((0 : ℂ),p.2)) (0,x) := by fun_prop
      filter_upwards [ht.eventually hu'] with p hp
      simpa using hp
    have hux : u (0,x) = 0 := hzero.self_of_nhds
    have hF : AnalyticAt ℂ F (0,x) := by
      have ha' : AnalyticAt ℂ A ((0,x),u (0,x)) := by rw [hux]; exact ha x hx
      exact ha'.comp (f := fun p => (p,u p)) (analyticAt_id.prod hu)
    obtain ⟨hq,hq'⟩ := quotientH_spec hF
    refine ⟨hux,hu,hq,?_⟩
    filter_upwards [hu',hzero,hq'] with p hp hz hq
    refine ⟨hp,?_⟩
    calc
      u p = p.1^2 * F p := hp
      _ = _ := by rw [hq]; simp only [F,hz]; ring
  · intro p hp hpk y hy hy'
    obtain ⟨x,hx,hpx⟩ := mem_thickening_iff.mp hpk
    have hmem : (p,y) ∈ thickening δ S := by
      refine mem_thickening_iff.mpr ⟨((0,x),0),⟨x,hx,rfl⟩,?_⟩
      simp only [Prod.dist_eq,dist_zero_right]
      exact max_lt (max_lt hp hpx) hy
    have hi : g (shear A (p,y)) = (p,y) := hl hmem
    rw [shear_solve.mpr hy'] at hi
    exact congrArg Prod.snd hi.symm

end Quadratic

/-! ### Compact interior neighborhoods -/

section Tube

variable {E : Type} [NormedAddCommGroup E] {K : Set E} {r : ℝ}

/-- A closed energy disc times a closed neighborhood of the compact set. -/
def tube (K : Set E) (r : ℝ) : Set (ℂ × E) := closedBall 0 r ×ˢ cthickening r K

theorem tube_compact [ProperSpace E] (hK : IsCompact K) (r : ℝ) :
    IsCompact (tube K r) :=
  (isCompact_closedBall _ _).prod hK.cthickening

theorem tube_nhds (hr : 0 < r) {x : E} (hx : x ∈ K) : tube K r ∈ 𝓝 ((0 : ℂ),x) := by
  apply prod_mem_nhds (closedBall_mem_nhds _ hr)
  exact mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hr K hx))
    (thickening_subset_cthickening _ _)

theorem exists_tube (hK : IsCompact K) {P : ℂ × E → Prop}
    (hp : ∀ x ∈ K, ∀ᶠ p in 𝓝 ((0 : ℂ),x), P p) :
    ∃ r > 0, ∀ p ∈ tube K r, P p := by
  have hS : IsCompact ((fun x : E => ((0 : ℂ),x)) '' K) := hK.image (by fun_prop)
  have hu : (fun x : E => ((0 : ℂ),x)) '' K ⊆ interior {p | P p} := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hp x hx)
  obtain ⟨δ,hδ,hs⟩ := hS.exists_thickening_subset_open isOpen_interior hu
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro p hp
  obtain ⟨x,hx,hpx⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K hp.2)
  apply interior_subset (hs _)
  exact mem_thickening_iff.mpr ⟨(0,x),⟨x,hx,rfl⟩,
    by rw [Prod.dist_eq]; exact max_lt ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hδ)) hpx⟩

end Tube

/-! ### The normalized energy graph -/

/-- Parameters at fixed energy, in the order (J, (θ₁, θ₂)). -/
abbrev Parameters := ℂ × Fourier.V
/-- The three independent inputs (h, J, (θ₁, θ₂)) of the solved action. -/
abbrev Point := ℂ × Parameters
/-- Arguments of the normalized Hamiltonian, ordered (h, (J,I₂), (θ₁,θ₂)). -/
abbrev State := ℂ × Fourier.V × Fourier.V

def state (p : Point) (I₂ : ℂ) : State := (p.1,(p.2.1,I₂),p.2.2)

def base (a : ℝ) (x : Parameters) : State := (0,(x.1,(a:ℂ)*x.1),x.2)

def energy (a : ℝ) (c : Bool) (R : State → ℂ) (z : State) : ℂ :=
  (a:ℂ)*z.2.1.1 - z.2.1.2 - z.1 + z.1^2 * Z a c z.2.1 + z.1^3 * R z

private def shifted (a : ℝ) (v : Point × ℂ) : State :=
  state v.1 ((a:ℂ)*v.1.2.1 - v.1.1 + v.2)

private def correction (a : ℝ) (c : Bool) (R : State → ℂ) (v : Point × ℂ) : ℂ :=
  Z a c (shifted a v).2.1 + v.1.1 * R (shifted a v)

variable {R : State → ℂ} {x : Parameters} {K : Set Parameters}

private theorem correction_at (hZ : AnalyticAt ℂ (Z a c) (x.1,(a:ℂ)*x.1))
    (hR : AnalyticAt ℂ R (base a x)) :
    AnalyticAt ℂ (correction a c R) ((0,x),0) := by
  have hh : AnalyticAt ℂ (fun v : Point × ℂ => v.1.1) ((0,x),0) :=
    analyticAt_fst.comp analyticAt_fst
  have hJ : AnalyticAt ℂ (fun v : Point × ℂ => v.1.2.1) ((0,x),0) :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hθ : AnalyticAt ℂ (fun v : Point × ℂ => v.1.2.2) ((0,x),0) :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hs : AnalyticAt ℂ (shifted a) ((0,x),0) :=
    hh.prod ((hJ.prod (((analyticAt_const.mul hJ).sub hh).add analyticAt_snd)).prod hθ)
  have h0 : shifted a ((0,x),0) = base a x := by simp [shifted, state, base]
  have hz : AnalyticAt ℂ (Z a c) (shifted a ((0,x),0)).2.1 := by rw [h0]; exact hZ
  rw [← h0] at hR
  exact (hz.comp (f := fun v => (shifted a v).2.1)
      (analyticAt_fst.comp (analyticAt_snd.comp hs))).add (hh.mul (hR.comp hs))

private theorem correction_zero (a : ℝ) (c : Bool) (R : State → ℂ) (x : Parameters) :
    correction a c R ((0,x),0) = Z₀ a c x.1 := by
  simp [correction, shifted, state, Z₀]

private theorem energy_iff {p : Point} {y : ℂ} :
    energy a c R (state p ((a:ℂ)*p.2.1 - p.1 + y)) = 0 ↔
      y = p.1^2 * correction a c R (p,y) := by
  rw [← sub_eq_zero (a := y), ← neg_eq_zero]
  simp only [energy, correction, shifted, state]
  ring_nf

/-- The second action on the normalized zero set, with the cubic Taylor
remainder. All estimates are uniform on a closed neighborhood. The
equalities are valid as germs even at its boundary, for differentiation. -/
structure EnergyGraph (a : ℝ) (c : Bool) (R : State → ℂ) (K : Set Parameters) where
  I₂ : Point → ℂ
  Q : Point → ℂ
  r : ℝ
  δ : ℝ
  M : ℝ
  radius : 0 < r
  window : 0 < δ
  nonneg : 0 ≤ M
  analytic : AnalyticOnNhd ℂ I₂ (tube K r)
  remainder : AnalyticOnNhd ℂ Q (tube K r)
  rayAnalytic : ∀ p ∈ tube K r, AnalyticAt ℂ (Z₀ a c) p.2.1
  within : ∀ p ∈ tube K r, ‖I₂ p - ((a:ℂ)*p.2.1 - p.1)‖ < δ
  solves : ∀ p ∈ tube K r, ∀ᶠ q in 𝓝 p, energy a c R (state q (I₂ q)) = 0
  series : ∀ p ∈ tube K r, ∀ᶠ q in 𝓝 p,
    I₂ q = (a:ℂ)*q.2.1 - q.1 + q.1^2 * Z₀ a c q.2.1 + q.1^3 * Q q
  unique : ∀ p ∈ tube K r, ∀ y : ℂ, ‖y - ((a:ℂ)*p.2.1 - p.1)‖ < δ →
    energy a c R (state p y) = 0 → y = I₂ p
  size : ∀ p ∈ tube K r, ‖Q p‖ ≤ M
  derivative : ∀ p ∈ tube K r, ‖fderiv ℂ Q p‖ ≤ M

private structure GraphAt (a : ℝ) (c : Bool) (R : State → ℂ) (K : Set Parameters)
    (U : Set State) (I₂ Q : Point → ℂ) (δ : ℝ) (p : Point) : Prop where
  solution : AnalyticAt ℂ I₂ p
  remainder : AnalyticAt ℂ Q p
  ray : AnalyticAt ℂ (Z₀ a c) p.2.1
  within : ‖I₂ p - ((a:ℂ)*p.2.1 - p.1)‖ < δ
  solves : ∀ᶠ q in 𝓝 p, energy a c R (state q (I₂ q)) = 0
  series : ∀ᶠ q in 𝓝 p, I₂ q = (a:ℂ)*q.2.1 - q.1 + q.1^2 * Z₀ a c q.2.1 + q.1^3 * Q q
  small : ‖p.1‖ < δ
  close : p.2 ∈ thickening δ K
  domain : state p (I₂ p) ∈ U

/-- Solve inside any prescribed neighborhood of the compact base graph.
Only analyticity at its points is required. -/
theorem energy_graph_in (hK : IsCompact K)
    (hZ : ∀ x ∈ K, AnalyticAt ℂ (Z a c) (x.1,(a:ℂ)*x.1))
    (hR : ∀ x ∈ K, AnalyticAt ℂ R (base a x))
    {U : Set State} (hU : ∀ x ∈ K, U ∈ 𝓝 (base a x)) :
    ∃ G : EnergyGraph a c R K, ∀ p ∈ tube K G.r, state p (G.I₂ p) ∈ U := by
  obtain ⟨δ,hδ,u,Q,hsol,huq⟩ := quadratic_graph (A := correction a c R) hK
    (fun x hx => correction_at (hZ x hx) (hR x hx))
  let L := fun p : Point => (a:ℂ)*p.2.1 - p.1
  let I₂ := fun p : Point => L p + u p
  let P := GraphAt a c R K U I₂ Q δ
  have hp (x : Parameters) (hx : x ∈ K) : ∀ᶠ p in 𝓝 ((0 : ℂ),x), P p := by
    obtain ⟨hu0,hu,hQ,h⟩ := hsol x hx
    have hJ : AnalyticAt ℂ (fun p : Point => p.2.1) (0,x) :=
      analyticAt_fst.comp analyticAt_snd
    have hl : AnalyticAt ℂ L (0,x) :=
      (analyticAt_const.mul hJ).sub analyticAt_fst
    have hi : AnalyticAt ℂ I₂ (0,x) := hl.add hu
    have hz : AnalyticAt ℂ (Z₀ a c) x.1 :=
      (hZ x hx).comp (f := fun z : ℂ => (z,(a:ℂ)*z))
        (analyticAt_id.prod (analyticAt_const.mul analyticAt_id))
    have hsmall : ∀ᶠ p in 𝓝 ((0 : ℂ),x), ‖I₂ p - L p‖ < δ :=
      (hi.continuousAt.sub hl.continuousAt).norm.eventually
        (gt_mem_nhds (by simpa [I₂,hu0] using hδ))
    have hdom : ∀ᶠ p in 𝓝 ((0 : ℂ),x), state p (I₂ p) ∈ U := by
      have ht : ContinuousAt (fun p : Point => state p (I₂ p)) (0,x) :=
        continuousAt_fst.prodMk ((hJ.continuousAt.prodMk hi.continuousAt).prodMk
          (continuousAt_snd.comp continuousAt_snd))
      apply ht.preimage_mem_nhds
      simpa [state,I₂,L,hu0,base] using hU x hx
    have hδ' : ∀ᶠ p in 𝓝 ((0 : ℂ),x), ‖p.1‖ < δ ∧ p.2 ∈ thickening δ K :=
      (show ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < δ from
        (isOpen_ball.eventually_mem (mem_ball_self hδ)).mono fun _ ht =>
          mem_ball_zero_iff.mp ht).prod_nhds
        (isOpen_thickening.eventually_mem (self_subset_thickening hδ K hx))
    filter_upwards [hi.eventually_analyticAt,hQ.eventually_analyticAt,
      hJ.continuousAt.eventually hz.eventually_analyticAt,hsmall,
      eventually_eventually_nhds.mpr h,hδ',hdom] with p hpi hpq hpz hs he hd hdu
    refine ⟨hpi,hpq,hpz,hs,?_,?_,hd.1,hd.2,hdu⟩
    · exact he.mono fun _ hq => energy_iff.mpr hq.1
    · filter_upwards [he] with q hq
      rw [show I₂ q = L q + u q from rfl,hq.2,correction_zero,add_assoc]
  obtain ⟨r,hr,hp'⟩ := exists_tube hK hp
  have hQ : AnalyticOnNhd ℂ Q (tube K r) := fun p hp => (hp' p hp).remainder
  have hc := tube_compact hK r
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hQ.continuousOn
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn
    (show AnalyticOnNhd ℂ (fderiv ℂ Q) (tube K r) from fun p hp =>
      (hQ p hp).fderiv).continuousOn
  refine ⟨⟨I₂,Q,r,δ,max (max B D) 0,hr,hδ,le_max_right _ _,
    fun p h => (hp' p h).solution,hQ,fun p h => (hp' p h).ray,
    fun p h => (hp' p h).within,fun p h => (hp' p h).solves,
    fun p h => (hp' p h).series,?_,
    fun p h => (hB p h).trans ((le_max_left B D).trans (le_max_left _ _)),
    fun p h => (hD p h).trans ((le_max_right B D).trans (le_max_left _ _))⟩,
    fun p h => (hp' p h).domain⟩
  intro p h y hy he
  have hu : y - L p = u p := by
    apply huq p (hp' p h).small (hp' p h).close _ hy
    apply energy_iff.mp
    change energy a c R (state p (L p + (y - L p))) = 0
    rwa [add_sub_cancel]
  exact (sub_eq_iff_eq_add'.mp hu)

theorem energy_graph (H : Fourier.Divisions a D ρ c) (hK : IsCompact K)
    (hact : ∀ x ∈ K, (x.1,(a:ℂ)*x.1) ∈ ball (0 : Fourier.V) ρ)
    (hR : ∀ x ∈ K, AnalyticAt ℂ R (base a x)) :
    Nonempty (EnergyGraph a c R K) := by
  obtain ⟨G,_⟩ := energy_graph_in hK (fun x hx => H.Z_analytic _ (hact x hx)) hR
    (U := univ) (fun _ _ => univ_mem)
  exact ⟨G⟩

namespace EnergyGraph

variable (G : EnergyGraph a c R K) {p : Point}

theorem equation (hp : p ∈ tube K G.r) :
    energy a c R (state p (G.I₂ p)) = 0 :=
  (G.solves p hp).self_of_nhds

theorem expansion (hp : p ∈ tube K G.r) :
    G.I₂ p = (a:ℂ)*p.2.1 - p.1 + p.1^2 * Z₀ a c p.2.1 + p.1^3 * G.Q p :=
  (G.series p hp).self_of_nhds

theorem error (hp : p ∈ tube K G.r) :
    ‖G.I₂ p - ((a:ℂ)*p.2.1 - p.1 + p.1^2 * Z₀ a c p.2.1)‖ ≤ G.M * ‖p.1‖^3 := by
  rw [G.expansion hp,add_sub_cancel_left,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (G.size p hp) (by positivity)

/-- Differentiate at fixed energy, simultaneously in J and both angles. -/
theorem parameter_deriv (hp : p ∈ tube K G.r) (v : Parameters) :
    fderiv ℂ G.I₂ p (0,v) =
      ((a:ℂ) + p.1^2 * twist a c p.2.1) * v.1 + p.1^3 * fderiv ℂ G.Q p (0,v) := by
  let j := fun t : ℂ => p.2.1 + t * v.1
  let γ := fun t : ℂ => (p.1,j t,p.2.2 + t • v.2)
  have hJ : HasDerivAt j v.1 0 := by
    simpa [j] using ((hasDerivAt_id' (0 : ℂ)).mul_const v.1).const_add p.2.1
  have hγ : HasDerivAt γ (0,v) 0 :=
    (hasDerivAt_const 0 p.1).prodMk (hJ.prodMk (Fourier.hasDerivAt_line p.2.2 v.2))
  have h0 : γ 0 = p := by simp [γ,j]
  have hi : HasDerivAt (G.I₂ ∘ γ) (fderiv ℂ G.I₂ p (0,v)) 0 := by
    have hi := (G.analytic p hp).differentiableAt.hasFDerivAt
    rw [← h0] at hi
    simpa only [h0] using hi.comp_hasDerivAt 0 hγ
  have hq : HasDerivAt (G.Q ∘ γ) (fderiv ℂ G.Q p (0,v)) 0 := by
    have hq := (G.remainder p hp).differentiableAt.hasFDerivAt
    rw [← h0] at hq
    simpa only [h0] using hq.comp_hasDerivAt 0 hγ
  have hz : HasDerivAt (Z₀ a c ∘ j) (twist a c p.2.1 * v.1) 0 := by
    have hj0 : j 0 = p.2.1 := by simp [j]
    have hz := (G.rayAnalytic p hp).differentiableAt.hasDerivAt
    rw [← hj0] at hz
    simpa only [twist,hj0] using hz.comp 0 hJ
  have hs := (((hJ.const_mul (a:ℂ)).sub_const p.1).add
    (hz.const_mul (p.1^2))).add (hq.const_mul (p.1^3))
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := h0 ▸ hγ.continuousAt.tendsto
  exact (hi.unique (hs.congr_of_eventuallyEq (ht.eventually (G.series p hp)))).trans (by ring)

/-- Uniform cubic estimate for the differentiated graph. -/
theorem parameter_error (hp : p ∈ tube K G.r) (v : Parameters) :
    ‖fderiv ℂ G.I₂ p (0,v) - ((a:ℂ) + p.1^2 * twist a c p.2.1) * v.1‖ ≤
      G.M * ‖p.1‖^3 * ‖v‖ := by
  rw [G.parameter_deriv hp,add_sub_cancel_left,norm_mul,norm_pow,mul_comm G.M,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ((fderiv ℂ G.Q p).le_opNorm (0,v)).trans (by
    simpa using mul_le_mul_of_nonneg_right (G.derivative p hp) (norm_nonneg v))

/-- Joint analytic coefficient of the cubic error in any fixed direction. -/
theorem analytic_parameter_remainder (v : Parameters) :
    AnalyticOnNhd ℂ (fun p => fderiv ℂ G.Q p (0,v)) (tube K G.r) :=
  fun p hp => (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),v)).analyticAt _ |>.comp
    (G.remainder p hp).fderiv

end EnergyGraph

/-! ### The time coordinate on the normalized energy surface -/

/-- The velocity of minus the second angle. -/
def speed (a : ℝ) (c : Bool) (R : State → ℂ) (z : State) : ℂ :=
  -fderiv ℂ (energy a c R) z (0,Fourier.e₂,0)

def speedCoeff (a : ℝ) (c : Bool) (R : State → ℂ) (z : State) : ℂ :=
  -(fderiv ℂ (Z a c) z.2.1 Fourier.e₂ + z.1 * fderiv ℂ R z (0,Fourier.e₂,0))

theorem speed_expansion {z : State} (hZ : AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticAt ℂ R z) :
    AnalyticAt ℂ (speedCoeff a c R) z ∧
      speed a c R z = 1 + z.1^2 * speedCoeff a c R z := by
  constructor
  · have hdZ : AnalyticAt ℂ (fun I => fderiv ℂ (Z a c) I Fourier.e₂) z.2.1 :=
      (ContinuousLinearMap.apply ℂ ℂ Fourier.e₂).analyticAt _ |>.comp hZ.fderiv
    have hdR : AnalyticAt ℂ (fun w => fderiv ℂ R w (0,Fourier.e₂,0)) z :=
      (ContinuousLinearMap.apply ℂ ℂ ((0:ℂ),Fourier.e₂,(0:Fourier.V))).analyticAt _ |>.comp hR.fderiv
    exact ((hdZ.comp (f := fun w : State => w.2.1)
      (analyticAt_fst.comp analyticAt_snd)).add (analyticAt_fst.mul hdR)).neg
  · have hh := (hasFDerivAt_id (𝕜 := ℂ) z).fst
    have hi := (hasFDerivAt_id (𝕜 := ℂ) z).snd.fst
    have hdZ := hZ.differentiableAt.hasFDerivAt.comp z hi
    have hd : HasFDerivAt (energy a c R) _ z :=
      ((((hi.fst.const_mul (a:ℂ)).sub hi.snd).sub hh).add
        ((hh.pow 2).mul hdZ)).add ((hh.pow 3).mul hR.differentiableAt.hasFDerivAt)
    rw [speed,hd.fderiv]
    simp [speedCoeff, Fourier.e₂]
    ring

/-- The graph can be taken so the second angle gives a regular time
coordinate, with a uniform quadratic estimate on the same tube. -/
theorem regular_graph_in (hK : IsCompact K)
    (hZ : ∀ x ∈ K, AnalyticAt ℂ (Z a c) (x.1,(a:ℂ)*x.1))
    (hR : ∀ x ∈ K, AnalyticAt ℂ R (base a x))
    {U : Set State} (hU : ∀ x ∈ K, U ∈ 𝓝 (base a x)) :
    ∃ G : EnergyGraph a c R K, ∃ B ≥ 0, ∀ p ∈ tube K G.r,
      let z := state p (G.I₂ p)
      z ∈ U ∧ 1/2 < (speed a c R z).re ∧ ‖speed a c R z - 1‖ ≤ B * ‖p.1‖^2 := by
  let V := {z : State | z ∈ U ∧ AnalyticAt ℂ (speedCoeff a c R) z ∧
    speed a c R z = 1 + z.1^2 * speedCoeff a c R z ∧ 1/2 < (speed a c R z).re}
  have hv (x : Parameters) (hx : x ∈ K) : V ∈ 𝓝 (base a x) := by
    have ha := (speed_expansion (z := base a x) (hZ x hx) (hR x hx)).1
    have hi : ContinuousAt (fun z : State => z.2.1) (base a x) := by fun_prop
    have hc : ContinuousAt (fun z : State => 1 + z.1^2 * speedCoeff a c R z) (base a x) :=
      continuousAt_const.add ((continuousAt_fst.pow 2).mul ha.continuousAt)
    have hpos : (1:ℝ)/2 < (1 + (base a x).1^2 * speedCoeff a c R (base a x)).re := by
      norm_num [base]
    filter_upwards [hU x hx,hi.eventually (hZ x hx).eventually_analyticAt,
      (hR x hx).eventually_analyticAt,hc.re.eventually (lt_mem_nhds hpos)] with z hu hz hr hp
    obtain ⟨h₁,h₂⟩ := speed_expansion hz hr
    exact ⟨hu,h₁,h₂,by rwa [h₂]⟩
  obtain ⟨G,hG⟩ := energy_graph_in hK hZ hR hv
  have hc : ContinuousOn (fun p => speedCoeff a c R (state p (G.I₂ p))) (tube K G.r) := by
    intro p hp
    have hs : ContinuousAt (fun q => state q (G.I₂ q)) p := by
      have hi := (G.analytic p hp).continuousAt
      unfold state
      fun_prop
    exact ((hG p hp).2.1.continuousAt.comp (f := fun q => state q (G.I₂ q)) hs).continuousWithinAt
  obtain ⟨B,hB⟩ := (tube_compact hK G.r).exists_bound_of_continuousOn hc
  refine ⟨G,max B 0,le_max_right _ _,?_⟩
  intro p hp
  obtain ⟨hu,_,he,hpos⟩ := hG p hp
  refine ⟨hu,hpos,?_⟩
  rw [he,add_sub_cancel_left,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB p hp).trans (le_max_left _ _)) (by positivity)

end Elliptic.Ray
