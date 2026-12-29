module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.GlobalGraph
public import Elliptic.Velocity
public import Elliptic.Canonical

/-!
# From a full-lift energy graph to the §4 velocity hypotheses

The graph controls all real angle lifts at once. Its closed complex tube
also controls the ray derivative on the compact thickening of the action
interval. We use the same radius for complex section data and real energies.
-/

@[expose] public section
noncomputable section
namespace Elliptic.LiftVelocity

open Set Metric Filter Topology
open Moser (embed)
open Sampling (wideBand)
open Return (horizontal)
open GlobalGraph (Graph Kfull)
open Ray (Z₀)

variable {a u ρ r h B : ℝ} {c : Bool} {R : Ray.State → ℂ}

/-- Uniform open complex neighborhood of the entire lifted section band. -/
def strip (u r : ℝ) : Set Return.Point := thickening r (embed '' wideBand u)

theorem isOpen_strip : IsOpen (strip u r) := isOpen_thickening

theorem translate {z : Return.Point} (hz : z ∈ strip u r) (t : ℝ) :
    z + horizontal t ∈ strip u r := by
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  refine mem_thickening_iff.mpr ⟨embed x + horizontal t, ?_, ?_⟩
  · exact ⟨(x.1+t,x.2),hx,by simp [embed,horizontal]⟩
  · rwa [dist_add_right]

theorem mapsTo_strip (hr : 0 < r) : MapsTo embed (wideBand u) (strip u r) :=
  fun _ hx => self_subset_thickening hr _ (mem_image_of_mem embed hx)

variable (G : Graph a u ρ c R)

/-- The clock has no width restriction along the real axis. -/
theorem point_mem (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    {z : Return.Point} (hz : z ∈ strip u G.r) :
    Velocity.point h t z ∈ Ray.tube (Kfull u) G.r := by
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  rw [Prod.dist_eq, max_lt_iff] at hd
  exact GlobalGraph.wideBand_mem hu hx (-t) (by simpa using hh)
    hd.2.le hd.1.le (by simpa using G.radius.le)

/-- Only the action coordinate needs a compact set. Analyticity there
follows by taking energy, angle and clock all zero in the graph tube. -/
theorem derivative_bound (hu : 0 < u) :
    ∃ B ≥ 0, ∀ z ∈ strip u G.r, ‖deriv (Z₀ a c) z.2‖ ≤ B := by
  let S := Complex.ofReal '' Icc (u/3) (3*u)
  have hc : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have ha : AnalyticOnNhd ℂ (deriv (Z₀ a c)) (cthickening G.r S) := by
    intro J hJ
    rw [hc.cthickening_eq_biUnion_closedBall G.radius.le] at hJ
    obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_iUnion₂.mp hJ
    have hp : ((0 : ℂ), J, (0 : ℂ), (0 : ℂ)) ∈ Ray.tube (Kfull u) G.r :=
      GlobalGraph.wideBand_mem hu (show (0,x) ∈ wideBand u from hx) 0
        (by simpa using G.radius.le) (mem_closedBall.mp hd)
        (by simpa using G.radius.le) (by simpa using G.radius.le)
    exact (G.rayAnalytic _ hp).deriv
  obtain ⟨D,hD⟩ := hc.cthickening.exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro z hz
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  rw [Prod.dist_eq, max_lt_iff] at hd
  exact (hD _ (mem_cthickening_of_dist_le _ _ _ _ ⟨x.2,hx,rfl⟩ hd.2.le)).trans (le_max_left _ _)

private theorem offset_angle : GlobalGraph.offset (1,0) = Velocity.period₁ := by
  simp [GlobalGraph.offset, Tube.periods, Velocity.period₁, Tube.τ, Moser.τ]

private theorem offset_clock : GlobalGraph.offset (0,1) = Velocity.period₂ := by
  simp [GlobalGraph.offset, Tube.periods, Velocity.period₂, Tube.τ, Moser.τ]

/-- Keep the original cubic derivative bound and both period germs. -/
theorem atEnergy (hu : 0 < u) (hh : |h| ≤ G.r) (hB : 0 ≤ B)
    (hb : ∀ z ∈ strip u G.r, ‖deriv (Z₀ a c) z.2‖ ≤ B) :
    Velocity.AtEnergy a h B G.M (strip u G.r) (Z₀ a c) G.I₂ G.Q where
  isOpen := isOpen_strip
  translate _ hz := translate hz
  bound := hB
  error := G.nonneg
  rayAnalytic _ hz := G.rayAnalytic _ (point_mem G hu hh 0 hz)
  size := hb
  analytic t _ hz := G.analytic _ (point_mem G hu hh t hz)
  remainder t _ hz := G.remainder _ (point_mem G hu hh t hz)
  series t _ hz := G.series _ (point_mem G hu hh t hz)
  derivative t _ hz := G.derivative _ (point_mem G hu hh t hz)
  real t z hz := by
    apply Complex.conj_eq_iff_im.mp
    have hp := point_mem G hu hh t hz
    simp only [Velocity.point,embed] at hp ⊢
    rw [← Complex.ofReal_neg] at hp ⊢
    exact G.real h z.2 z.1 (-t) hp
  angle t _ hz := by
    rw [← offset_angle]
    exact (G.periodic_germ _ (point_mem G hu hh t hz) (1,0)).mono fun _ hq => hq.1
  clock t _ hz := by
    rw [← offset_clock]
    exact (G.periodic_germ _ (point_mem G hu hh t hz) (0,1)).mono fun _ hq => hq.1

/-- One bound works on the full closed energy interval of the graph. -/
theorem uniform (hu : 0 < u) :
    ∃ B ≥ 0, ∀ h : ℝ, |h| ≤ G.r →
      Velocity.AtEnergy a h B G.M (strip u G.r) (Z₀ a c) G.I₂ G.Q := by
  obtain ⟨B,hB,hb⟩ := derivative_bound G hu
  exact ⟨B,hB,fun _ hh => atEnergy G hu hh hB hb⟩

/-- Keep the domain explicit when using the pointwise real lemmas below. -/
theorem hypotheses_on_strip (hu : 0 < u) :
    ∃ B ≥ 0, Velocity.Hypotheses a B G.M (strip u G.r) (Z₀ a c) G.I₂ G.Q := by
  obtain ⟨B,hB,hE⟩ := uniform G hu
  have hs : ∀ᶠ h : ℝ in 𝓝 0, |h| < G.r :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using G.radius))
  exact ⟨B,hB,hs.mono fun h hh => hE h hh.le⟩

/-- The §4 velocity hypotheses require no further smallness after the
full graph has been constructed. -/
theorem hypotheses (hu : 0 < u) :
    ∃ U : Set Return.Point, ∃ B ≥ 0, IsOpen U ∧
      (∀ z ∈ U, ∀ t : ℝ, z + horizontal t ∈ U) ∧
      MapsTo embed (wideBand u) U ∧
      Velocity.Hypotheses a B G.M U (Z₀ a c) G.I₂ G.Q := by
  obtain ⟨B,hB,hV⟩ := hypotheses_on_strip G hu
  exact ⟨strip u G.r,B,hB,isOpen_strip,fun _ hz => translate hz,
    mapsTo_strip G.radius,hV⟩

/-! ## The real clock and Hamiltonian -/

variable {z : SectionPoint}

/-- Comparison for any admissible open set, including the one produced
by `hypotheses`. The partial derivatives are at fixed clock time. -/
theorem g_eq_reducedField {M : ℝ} {U : Set Return.Point} {Z : ℂ → ℂ}
    {I₂ Q : Velocity.Point → ℂ} (H : Velocity.AtEnergy a h B M U Z I₂ Q)
    (t : ℝ) (hz : embed z ∈ U) :
    Velocity.g I₂ h t z = Canonical.reducedField (Velocity.solved I₂ h) t z :=
  H.reducedField t hz

/-- Pointwise regularity for exactness, with both space-time conventions
and the identification of the real ODE. -/
theorem real_regular (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    ContDiffAt ℝ 2 (Velocity.G G.I₂ h) (z,t) ∧
    AnalyticAt ℝ (Function.uncurry (Velocity.solved G.I₂ h)) (t,z) ∧
    AnalyticAt ℝ (Function.uncurry (Velocity.g G.I₂ h)) (t,z) ∧
    Velocity.g G.I₂ h t z = Canonical.reducedField (Velocity.solved G.I₂ h) t z := by
  obtain ⟨_,_,hE⟩ := uniform G hu
  have H := hE h hh
  exact ⟨H.smooth t hz,H.analytic_solved_joint t hz,H.analytic_g t hz,
    g_eq_reducedField H t hz⟩

/-- The real canonical graph is the real slice of the complex solved state. -/
theorem graph_state (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    Tube.realState h (Canonical.graph (Velocity.solved G.I₂ h) t z) =
      Ray.state (Velocity.point h t (embed z)) (G.I₂ (Velocity.point h t (embed z))) := by
  obtain ⟨_,_,hE⟩ := uniform G hu
  have he : (Velocity.solved G.I₂ h t z : ℂ) = G.I₂ (Velocity.point h t (embed z)) :=
    Complex.ext rfl ((hE h hh).real t z hz).symm
  change ((h : ℂ), ((z.2 : ℂ), (Velocity.solved G.I₂ h t z : ℂ)),
    (z.1 : ℂ), ((-t : ℝ) : ℂ)) = _
  rw [he,Complex.ofReal_neg]
  rfl

theorem level (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    Tube.atReal (Ray.energy a c R) h (Canonical.graph (Velocity.solved G.I₂ h) t z) = 0 := by
  unfold Tube.atReal
  rw [graph_state G hu hh t hz,G.toEnergyGraph.equation (point_mem G hu hh t hz)]
  rfl

/-- A nonzero complex speed forces differentiability at the state.
Restrict its derivative to variation in the real second action. -/
private theorem rate_of_speed {x : PhasePoint 2}
    (hs : 1/2 < (Ray.speed a c R (Tube.realState h x)).re) :
    DifferentiableAt ℝ (Tube.atReal (Ray.energy a c R) h) x ∧
    Canonical.rate (Tube.atReal (Ray.energy a c R) h) x =
      (Ray.speed a c R (Tube.realState h x)).re := by
  have hd : DifferentiableAt ℂ (Ray.energy a c R) (Tube.realState h x) := by
    by_contra hn
    rw [Ray.speed,fderiv_zero_of_not_differentiableAt hn] at hs
    norm_num at hs
  have hp (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ × ℝ) i x
  have hI (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp x (hp i).snd
  have hθ (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp x (hp i).fst
  have hx : HasFDerivAt (Tube.realState h) _ x :=
    (hasFDerivAt_const (𝕜 := ℝ) (h : ℂ) x).prodMk
      (((hI 0).prodMk (hI 1)).prodMk ((hθ 0).prodMk (hθ 1)))
  have hr : HasFDerivAt (Tube.atReal (Ray.energy a c R) h) _ x :=
    Complex.reCLM.hasFDerivAt.comp x ((hd.hasFDerivAt.restrictScalars ℝ).comp x hx)
  refine ⟨hr.differentiableAt,?_⟩
  rw [Canonical.rate,hr.fderiv,Ray.speed,Complex.neg_re]
  simp [Fourier.e₂]
  rfl

/-- The positive clock and its quadratic error hold at all real points
of the strip, with the speed constant from the original graph. -/
theorem clock_bounds (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    let x := Canonical.graph (Velocity.solved G.I₂ h) t z
    let H := Tube.atReal (Ray.energy a c R) h
    DifferentiableAt ℝ H x ∧ 1/2 < Canonical.rate H x ∧
      |Canonical.rate H x - 1| ≤ G.B * |h|^2 := by
  have hp := point_mem G hu hh t hz
  have hs := G.regular _ hp
  have hb := G.speed_bound _ hp
  rw [← graph_state G hu hh t hz] at hs hb
  obtain ⟨hd,he⟩ := rate_of_speed hs
  dsimp only
  rw [he]
  refine ⟨hd,hs,?_⟩
  simpa [Velocity.point] using (Complex.abs_re_le_norm _).trans hb

/-- Pointwise reduction for the normalized real energy on the solved graph. -/
theorem reductionAt (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    Canonical.ReductionAt (Tube.atReal (Ray.energy a c R) h) (Velocity.solved G.I₂ h)
      (Canonical.graph (Velocity.solved G.I₂ h) t z) := by
  obtain ⟨hd,hs,_⟩ := clock_bounds G hu hh t hz
  have hc : Canonical.clock (Canonical.graph (Velocity.solved G.I₂ h) t z) = t := neg_neg t
  refine ⟨?_,hd,?_,?_,lt_trans (by norm_num) hs⟩
  · rw [hc]
    rfl
  · rw [hc]
    obtain ⟨_,_,hE⟩ := uniform G hu
    exact ((hE h hh).analytic_solved t hz).differentiableAt
  · rw [hc]
    have he : Continuous embed := by unfold embed; fun_prop
    filter_upwards [he.continuousAt.eventually (isOpen_strip.eventually_mem hz)] with y hy
    exact level G hu hh t hy

/-- In normalized time the projected field is the clock rate times
the exact real field used by the return construction. -/
theorem projected_field (hu : 0 < u) (hh : |h| ≤ G.r) (t : ℝ)
    (hz : embed z ∈ strip u G.r) :
    let x := Canonical.graph (Velocity.solved G.I₂ h) t z
    let H := Tube.atReal (Ray.energy a c R) h
    field H x 0 = Canonical.rate H x • Velocity.g G.I₂ h t z := by
  have hc : Canonical.clock (Canonical.graph (Velocity.solved G.I₂ h) t z) = t := neg_neg t
  have hf := (reductionAt G hu hh t hz).field
  rw [hc] at hf
  dsimp only
  rw [(real_regular G hu hh t hz).2.2.2]
  exact hf

end Elliptic.LiftVelocity
