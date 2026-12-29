module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Return
public import Elliptic.Exact
public import Elliptic.Criterion
public import Elliptic.Excursions
@[expose] public section
noncomputable section
namespace Elliptic

namespace Return
open Set Metric Filter Topology

/-- Data on a cylinder of the normalized differential equation. The estimate
is on its velocity. The one-turn map is constructed by Picard iteration. -/
structure Reduced (a : ℝ) (c : Bool) (u : ℝ) where
  B : ℝ
  C : ℝ
  L : ℝ
  U : Set Point
  Z : ℂ → ℂ
  f : ℝ → Field
  g : ℝ → Sampling.ReducedField
  fields : Family a B C U Z f g
  isOpen : IsOpen U
  translate : ∀ z ∈ U, ∀ s : ℝ, z + horizontal s ∈ U
  wide : MapsTo Moser.embed (Sampling.wideBand u) U
  onRay : ∀ J ∈ Ioo u (2*u), Z J = ((deriv (ray a c) J : ℝ) : ℂ)
  coordinates : ∀ᶠ h in 𝓝[≠] 0, ∃ J, Sampling.Normalization a c u h (L*|h|) J (g h)
  hamiltonian : ∀ ρ, Cylinder u ρ U →
    ∀ᶠ h in 𝓝[≠] 0, Exact.HamiltonianReturn u (sections a ρ U f h)

variable {a u : ℝ} {c : Bool}

theorem Reduced.sectionData (D : Reduced a c u) (hu : 0 < u) :
    Nonempty (SectionData a c u) := by
  obtain ⟨ρ,W⟩ := cylinder_exists hu D.isOpen D.translate D.wide
  let v := 3*u/2
  have hv : v ∈ Ioo u (2*u) := by unfold v; constructor <;> linarith
  have hz : (v:ℂ) ∈ Family.actions D.U :=
    W.action_ball hv (by simpa using W.radius.le) (mem_closedBall_self W.radius.le)
  have hg := Exact.eventually_smoothIntersects_of_expansion hu (D.fields.expansion W)
    W.radius (Exact.wide_of_thick W.thick) (D.hamiltonian _ W)
  have hc : ∀ᶠ x : ℝ in 𝓝 v, D.Z x = ((deriv (ray a c) x : ℝ) : ℂ) :=
    (isOpen_Ioo.eventually_mem hv).mono fun x hx => D.onRay x hx
  have hr := (D.fields.action_radius W.radius).1
  refine ⟨⟨v,hv,ρ,actionRadius ρ D.B,turnError ρ D.B D.C,twistLip ρ D.B,Moser.τ*D.B,
    actionTube u (actionRadius ρ D.B),core D.U (3*ρ),D.Z,
    sections a ρ D.U D.f,turnsC a ρ D.U D.f,actionTube_nhds hr hv,?_,
    D.fields.analytic D.isOpen _ hz,hc,D.fields.expansion W,hg,D.fields.samples W D.coordinates⟩⟩
  exact fun J hJ => ⟨J,hJ,by simpa using hr⟩

def Reduction (a : ℝ) (c : Bool) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ u : ℝ, 0 < u ∧ u < L ∧ Nonempty (Reduced a c u)

theorem Reduction.sections (h : Reduction a c) : SmallSections a c := by
  intro L hL
  obtain ⟨u,hu,hul,⟨D⟩⟩ := h L hL
  exact ⟨u,hu,hul,D.sectionData hu⟩

theorem stability_of_reduction (moser : Moser.External) (ha : 0 < a)
    (hl : ¬ Exceptional a) (h : Reduction a c) : Stable (two a c) :=
  stable_of_sections moser ha c (small_divisor_lower_bound_pair hl) h.sections

theorem criterion_of_reduction (moser : Moser.External) (ha : 0 < a)
    (hi : Irrational a) (h : ¬ Exceptional a → Reduction a c) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) := by
  rw [← exceptional_iff_limsup_eq_top hi]
  exact criterion a (two a c) (two_excursions ha hi (all_two_turns ha c))
    (fun hl => stability_of_reduction moser ha hl (h hl))

end Return
end Elliptic
