module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.GlobalGraph
public import Elliptic.Canonical
public import Elliptic.Velocity

@[expose] public section
noncomputable section
namespace Elliptic.GraphAt

open Set Filter Metric Topology Ray GlobalGraph

/-!
## Reduction on the real slice of the normalized zero set

The parameters use the second angle φ, whereas the solved Hamiltonian
uses the clock -φ. The tube margin at a real parameter gives a whole
neighborhood on which the complex graph restricts to this real graph.
-/

variable {a u ρ h φ : ℝ} {c : Bool} {R : State → ℂ}
  {z : PhasePoint 2} {x : SectionPoint}

/-- The complex parameters of a real section point at second angle φ. -/
def parameters (h φ : ℝ) (x : SectionPoint) : Point := (h, x.2, x.1, φ)

theorem solved_neg (I₂ : Point → ℂ) (h φ : ℝ) :
    Velocity.solved I₂ h (-φ) = fun x => (I₂ (parameters h φ x)).re := by
  funext x
  simp [Velocity.solved, Velocity.G, Velocity.point, Moser.embed, parameters]

theorem analytic_parameters (h φ : ℝ) (x : SectionPoint) :
    AnalyticAt ℝ (parameters h φ) x := by
  have hc {f : SectionPoint → ℝ} (hf : AnalyticAt ℝ f x) :
      AnalyticAt ℝ (fun y => (f y : ℂ)) x :=
    (Complex.ofRealCLM.analyticAt _).comp hf
  exact analyticAt_const.prod ((hc analyticAt_snd).prod
    ((hc analyticAt_fst).prod analyticAt_const))

/-- The action endpoints also have a complex neighborhood in the tube. -/
theorem parameters_interior {r : ℝ} (hx : x.2 ∈ Icc (u/4) (4*u)) (hh : |h| < r) (φ : ℝ) :
    parameters h φ x ∈ interior (tube (Kfull u) r) := by
  apply interior_mono (closedBall_subset_tube hx x.1 φ r)
  apply ball_subset_interior_closedBall
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [parameters] using hh, by simpa [parameters] using (abs_nonneg h).trans_lt hh⟩

/-- Restriction to real phase coordinates freezes the energy parameter,
so the lifted tangent vector has first coordinate zero. -/
theorem atReal_derivative {H : State → ℂ}
    (hH : DifferentiableAt ℂ H (Tube.realState h z)) :
    DifferentiableAt ℝ (Tube.atReal H h) z ∧ ∀ v : PhasePoint 2,
      fderiv ℝ (Tube.atReal H h) z v =
        (fderiv ℂ H (Tube.realState h z) (Tube.realState 0 v)).re := by
  have hp (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ × ℝ) i z
  have hJ (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp z (hp i).snd
  have hθ (i : Fin 2) := Complex.ofRealCLM.hasFDerivAt.comp z (hp i).fst
  have hs : HasFDerivAt (Tube.realState h) _ z :=
    (hasFDerivAt_const (𝕜 := ℝ) (h:ℂ) z).prodMk
      (((hJ 0).prodMk (hJ 1)).prodMk ((hθ 0).prodMk (hθ 1)))
  have hd : HasFDerivAt (Tube.atReal H h) _ z :=
    Complex.reCLM.hasFDerivAt.comp z ((hH.hasFDerivAt.restrictScalars ℝ).comp z hs)
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  rw [hd.fderiv]
  simp [Tube.realState]

/-- The real clock rate is the real part of the complex speed. -/
theorem rate_eq_speed (hH : DifferentiableAt ℂ (energy a c R) (Tube.realState h z)) :
    Canonical.rate (Tube.atReal (energy a c R) h) z =
      (speed a c R (Tube.realState h z)).re := by
  have he : Tube.realState 0 (Pi.single 1 (0,1)) = (0, Fourier.e₂, 0) := by
    simp [Tube.realState, Fourier.e₂]
  rw [Canonical.rate, (atReal_derivative hH).2, he, speed, Complex.neg_re]

variable (G : Graph a u ρ c R)

theorem analytic_solved (hp : parameters h φ x ∈ tube (Kfull u) G.r) :
    AnalyticAt ℝ (Velocity.solved G.I₂ h (-φ)) x := by
  rw [solved_neg]
  have ha : AnalyticAt ℝ G.I₂ (parameters h φ x) := (G.analytic _ hp).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (analytic_parameters h φ x))

/-- Evaluating the real canonical graph agrees with the complex graph
wherever the parameters are real and in the tube. -/
theorem state_graph (hp : parameters h φ x ∈ tube (Kfull u) G.r) :
    Tube.realState h (Canonical.graph (Velocity.solved G.I₂ h) (-φ) x) =
      state (parameters h φ x) (G.I₂ (parameters h φ x)) := by
  have hr : ((G.I₂ (parameters h φ x)).re : ℂ) = G.I₂ (parameters h φ x) :=
    Complex.conj_eq_iff_re.mp (G.real h x.2 x.1 φ hp)
  change ((h : ℂ), ((x.2 : ℂ), (Velocity.solved G.I₂ h (-φ) x : ℂ)),
    ((x.1 : ℂ), ((- -φ : ℝ) : ℂ))) = _
  rw [neg_neg, solved_neg, hr]
  rfl

/-- Transfer the complex zero germ to the real section at a fixed clock. -/
theorem solves (hp : parameters h φ x ∈ interior (tube (Kfull u) G.r)) :
    Tube.atReal (energy a c R) h ∘ Canonical.graph (Velocity.solved G.I₂ h) (-φ)
      =ᶠ[𝓝 x] fun _ => 0 := by
  have ht := (analytic_parameters h φ x).continuousAt.tendsto
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hp),
    ht.eventually (G.solves _ (interior_subset hp))] with y hy he
  rw [Function.comp_apply, Tube.atReal, state_graph G hy, he, Complex.zero_re]

/-- Inside the uniqueness window, a zero belongs to the same branch. -/
theorem on_graph (hp : parameters h (z 1).1 (z 0) ∈ tube (Kfull u) G.r)
    (hδ : |(z 1).2 - (a * (z 0).2 - h)| < G.δ)
    (he : energy a c R (Tube.realState h z) = 0) :
    (z 1).2 = Velocity.solved G.I₂ h (Canonical.clock z) (z 0) := by
  have hw : ‖((z 1).2 : ℂ) - ((a:ℂ) * ((z 0).2 : ℂ) - (h:ℂ))‖ < G.δ := by
    simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using hδ
  have hy := G.unique _ hp ((z 1).2 : ℂ) hw he
  rw [Canonical.clock, solved_neg]
  exact congrArg Complex.re hy

/-- The normalized real zero level reduces to the Hamiltonian given by the
solved second action, with forward clock -θ₂, on the entire closed band. -/
theorem reductionAt
    (hZ : ∀ w ∈ Tube.near a u ρ, AnalyticAt ℂ (Z a c) w.2.1)
    (hR : AnalyticOnNhd ℂ R (Tube.near a u ρ))
    (hJ : (z 0).2 ∈ Icc (u/4) (4*u)) (hh : |h| < G.r)
    (hδ : |(z 1).2 - (a * (z 0).2 - h)| < G.δ)
    (he : energy a c R (Tube.realState h z) = 0) :
    Canonical.ReductionAt (Tube.atReal (energy a c R) h) (Velocity.solved G.I₂ h) z := by
  have hi := parameters_interior hJ hh (z 1).1
  have hp := interior_subset hi
  have hg := on_graph G hp hδ he
  have hs := state_graph G hp
  rw [show -(z 1).1 = Canonical.clock z from rfl, Canonical.graph_eq hg] at hs
  have hm : Tube.realState h z ∈ Tube.near a u ρ := hs.symm ▸ G.domain _ hp
  have hd := (energy_analyticAt (hZ _ hm) (hR _ hm)).differentiableAt
  refine ⟨hg, (atReal_derivative hd).1, (analytic_solved G hp).differentiableAt,
    solves G hi, ?_⟩
  rw [rate_eq_speed hd, hs]
  exact lt_trans (by norm_num : (0:ℝ) < 1/2) (G.regular _ hp)

end Elliptic.GraphAt
