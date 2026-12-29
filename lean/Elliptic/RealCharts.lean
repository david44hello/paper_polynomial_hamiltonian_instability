module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Normalized
public import Elliptic.Canonical
public import Elliptic.OriginLift
@[expose] public section
noncomputable section
namespace Elliptic

namespace ChartEnergy
open Elliptic.Fourier Generating ShiftGen Set Metric Filter Topology
open Ray (State)
open Tube (realState near atReal)
open scoped ComplexConjugate

variable {a D R u r δ C₀ h : ℝ} {c : Bool} {p : PhasePoint 2} {g : State → State}

theorem realState_eq (h : ℝ) (x : PhasePoint 2) :
    realState h x = ((h:ℂ),ofRealPoint (mixedPoint x)) := rfl

@[fun_prop] theorem smooth_realState (h : ℝ) : ContDiff ℝ 1 (realState h) := by
  change ContDiff ℝ 1 (fun x => ((h:ℂ),ofRealPoint (mixedPoint x)))
  exact contDiff_const.prodMk (ofRealPoint.contDiff.comp mixedPoint.contDiff)

@[fun_prop] theorem continuous_realState (h : ℝ) : Continuous (realState h) :=
  (smooth_realState h).continuous

@[fun_prop] theorem smooth_realPart : ContDiff ℝ 1 Tube.realPart := by
  apply contDiff_pi.mpr
  intro i
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  fin_cases i <;> simp [Tube.realPart] <;> fun_prop

theorem mirror_real (h : ℝ) (x : PhasePoint 2) : mirror (realState h x) = realState h x := by
  simp [mirror,realState]

theorem real_of_mirror {z : State} (hz : mirror z = z) (hf : z.1 = h) :
    realState h (Tube.realPart z) = z := by
  obtain ⟨x,⟨y,w⟩,t,s⟩ := z
  simp only [mirror,Prod.mk.injEq] at hz
  have hr (z : ℂ) (e : conj z = z) : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      have he := congrArg Complex.im e
      rw [Complex.conj_im] at he
      linarith
  exact Prod.ext hf.symm (Prod.ext (Prod.ext (hr _ hz.2.1.1) (hr _ hz.2.1.2))
    (Prod.ext (hr _ hz.2.2.1) (hr _ hz.2.2.2)))

theorem real_retract (h : ℝ) (x : PhasePoint 2) : Tube.realPart (realState h x) = x := by
  funext i
  fin_cases i <;> simp [Tube.realPart,realState]

theorem small_actions (hp : (realState h p).2 ∈ domain D R) :
    ‖(mixedPoint p).1‖ < R := by
  have he := mem_ball_iff_norm.mp hp.1
  simpa [realState,Prod.norm_def,mixedPoint_apply] using he

theorem old_embed (H : Divisions a D R c) (hp : (realState h p).2 ∈ domain D R) :
    realState h (Canonical.old (phaseS a c h) p) = oldMap a c (realState h p) := by
  have he : Canonical.old (phaseS a c h) p =
      toPhase (realI a c h (mixedPoint p),(mixedPoint p).2) :=
    phaseS_old H (small_actions hp) h
  rw [he,realState_eq,mixedPoint_toPhase,realState_eq]
  exact Prod.ext rfl (Prod.ext (I_real a c h (mixedPoint p)) rfl)

theorem new_embed (H : Divisions a D R c) (hp : (realState h p).2 ∈ domain D R) :
    realState h (Canonical.new (phaseS a c h) p) = newMap a c (realState h p) := by
  have he : Canonical.new (phaseS a c h) p =
      toPhase ((mixedPoint p).1,realφ a c h (mixedPoint p)) :=
    phaseS_new H (small_actions hp) h
  rw [he,realState_eq,mixedPoint_toPhase,realState_eq]
  exact Prod.ext rfl (Prod.ext rfl (φ_real a c h (mixedPoint p)))

def mixed (g : State → State) (h : ℝ) (x : PhasePoint 2) : PhasePoint 2 :=
  Tube.realPart (g (realState h x))

theorem mixed_embed (H : Divisions a D R c)
    (ch : Chart a u D R (oldMap a c) (oldA a c) g r δ C₀)
    (hp : realState h p ∈ near a u δ) :
    realState h (mixed g h p) = g (realState h p) := by
  apply real_of_mirror _ (ch.inv_fst hp)
  rw [← inverse_mirror ch (fun _ => old_mirror H) hp,mirror_real]

theorem chartAt (H : Divisions a D R c)
    (ch : Chart a u D R (oldMap a c) (oldA a c) g r δ C₀)
    (hp : realState h p ∈ near a u δ) :
    Canonical.ChartAt (phaseS a c h) (mixed g h) p := by
  have dom (x : PhasePoint 2) (hx : realState h x ∈ near a u δ) :
      (realState h (mixed g h x)).2 ∈ domain D R := by
    rw [mixed_embed H ch hx]
    exact ch.domain _ (ch.maps hx)
  refine ⟨phaseS_contDiffAt H (small_actions (dom p hp)) h,?_,?_⟩
  · have hg := (ch.analytic _ hp).differentiableAt.restrictScalars ℝ
    exact (smooth_realPart.differentiable one_ne_zero _).comp p
      (hg.comp p ((smooth_realState h).differentiable one_ne_zero p))
  · have ht : ∀ᶠ x in 𝓝 p, realState h x ∈ near a u δ :=
      (continuous_realState h).continuousAt (isOpen_thickening.mem_nhds hp)
    filter_upwards [ht] with x hx
    have he := old_embed H (dom x hx)
    rw [mixed_embed H ch hx,ch.right hx] at he
    simpa only [real_retract, Function.comp_apply, id_eq] using congrArg Tube.realPart he

def normalizedH (a : ℝ) (c : Bool) (e : State → ℂ) (h : ℝ) :=
  atReal (Ray.energy a c e) h

theorem Normalized.canonical (m : Normalized a u D R c) (H : Divisions a D R c)
    (hp : realState h p ∈ near a u m.r)
    (hp' : newMap a c (realState h p) ∈ near a u m.δ) :
    normalizedH a c m.error h ∘ Canonical.new (phaseS a c h) =ᶠ[𝓝 p]
      atReal (OriginLift.generatingK a c) h ∘ Canonical.old (phaseS a c h) := by
  have h₁ : ∀ᶠ x in 𝓝 p, realState h x ∈ near a u m.r :=
    (continuous_realState h).continuousAt (isOpen_thickening.mem_nhds hp)
  have h₂ : ∀ᶠ x in 𝓝 p, newMap a c (realState h x) ∈ near a u m.δ :=
    ((m.chart.analyticMap _ hp).continuousAt.comp (continuous_realState h).continuousAt)
      (isOpen_thickening.mem_nhds hp')
  filter_upwards [h₁,h₂] with x hx hx'
  simp only [Function.comp_apply,normalizedH,atReal,new_embed H (m.chart.domain _ hx),
    old_embed H (m.chart.domain _ hx),m.pullback _ hx',m.chart.left hx]
  rfl

end ChartEnergy
end Elliptic
