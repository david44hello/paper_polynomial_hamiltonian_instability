module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Coordinates
public import Elliptic.Family
public import Elliptic.LiftVelocity
public import Elliptic.Reduction
public import Elliptic.Coexistence
@[expose] public section
noncomputable section
namespace Elliptic

open Set Filter Topology

/-- At every sufficiently small positive action scale there is a regular
section for both signs of sufficiently small nonzero energy. -/
theorem reduction_of_nonexceptional {a : ℝ} (ha : 0 < a) (c : Bool)
    (hl : ¬ Exceptional a) : Return.Reduction a c := by
  obtain ⟨D,hd⟩ := Fourier.divisions_of_not_exceptional hl
  obtain ⟨R,H⟩ := hd c
  obtain ⟨b,disc⟩ := Ray.exists_disc H
  intro L hL
  have small : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < L ∧ 4*u < R ∧ 4*a*u < R ∧ 2*u < b := by
    have hb := disc.pos
    have hr := H.Rpos
    have e : 0 < min L (min (R/4) (min (R/(4*a)) (b/2))) := by positivity
    filter_upwards [Ioo_mem_nhdsGT e] with u hu
    obtain ⟨hu,hul,hu₁,hu₂,hu₃⟩ := (show 0 < u ∧ u < L ∧ u < R/4 ∧ u < R/(4*a) ∧ u < b/2 by
      simpa only [mem_Ioo,lt_min_iff] using hu)
    exact ⟨hu,hul,by linarith,by linarith [(lt_div_iff₀ (by positivity : 0 < 4*a)).mp hu₂],
      by linarith⟩
  obtain ⟨u,⟨hu,hul,h₁,h₂,hb⟩,lifts⟩ := (small.and (OriginLift.eventually_lift ha c)).exists
  obtain ⟨d⟩ := ChartEnergy.pair_exists H ha hu h₁ h₂
  obtain ⟨U,B,_,ho,ht,hw,hvel⟩ := LiftVelocity.hypotheses d.graph hu
  refine ⟨u,hu,hul,⟨⟨B,d.graph.M,d.C,U,deriv (Ray.Z₀ a c),Velocity.f d.graph.I₂,
    Velocity.g d.graph.I₂,hvel.family,ho,ht,hw,?_,
    d.coordinates ha hu (lifts d.δ d.hδ) hw hvel,
    fun ρ hρ => Family.eventually_hamiltonianReturn a B _ U _ _ _ hvel u ρ hρ⟩⟩⟩
  intro J hJ
  have hj : (J:ℂ) ∈ Metric.ball (0:ℂ) b := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hu.trans hJ.1)]
    exact hJ.2.trans hb
  exact (disc.hasDerivAt_ray hj).2

/-- Section 4. Legoll–Luskin–Moeckel, Theorem 3.1, is the only
external input. No family-specific normal form or barrier is assumed. -/
theorem stable_two (moser : Moser.External) {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (c : Bool) (hf : limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop ≠ ⊤) :
    Stable (two a c) := by
  have hl : ¬ Exceptional a := fun h => hf ((exceptional_iff_limsup_eq_top hi).mp h)
  exact Return.stability_of_reduction moser ha hl (reduction_of_nonexceptional ha c hl)

/-- Sharp arithmetic criterion for each of the two polynomial families.
The two radii in the excursion assertion are independently prescribed. -/
theorem arithmetic_criterion (moser : Moser.External) {a : ℝ} (ha : 0 < a)
    (hi : Irrational a) (c : Bool) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) :=
  Return.criterion_of_reduction moser ha hi (reduction_of_nonexceptional ha c)

end Elliptic
