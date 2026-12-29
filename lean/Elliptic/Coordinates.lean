module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Pair
public import Elliptic.GraphAt
public import Elliptic.TransportBounds
@[expose] public section
noncomputable section
namespace Elliptic

namespace ChartEnergy.Pair
open Elliptic.Fourier Generating ShiftGen Set Metric Filter Topology
open Tube (realState near)

variable {a u D R : ℝ} {c : Bool} (d : Pair a u D R c)
  {B : ℝ} {U : Set Return.Point}

theorem coordinates (ha : 0 < a) (hu : 0 < u)
    (hlift : ∀ᶠ h in 𝓝 (0:ℝ), OriginLift.Lifts a c u h d.δ)
    (wide : MapsTo Moser.embed (Sampling.wideBand u) U)
    (vel : Velocity.Hypotheses a B d.graph.M U (Ray.Z₀ a c) d.graph.I₂ d.graph.Q) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), ∃ J, Sampling.Normalization a c u h (d.C * |h|) J
      (Velocity.g d.graph.I₂ h) := by
  have hg := TransportBounds.eventually_transport ha hu d.bound_pos d.hρ d.graph.radius d.graph.window
  have small : ∀ᶠ h in 𝓝 (0:ℝ), d.C * |h| < u/8 := by
    have hc : Continuous (fun x : ℝ => d.C * |x|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using (show 0 < u/8 by positivity)))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hlift,hg,vel,small] with h lifts htr hv htiny
  obtain ⟨J,hclose,hJ⟩ := Observable.exists_J d.ch d.hC.le h
  refine ⟨J,hclose,?_⟩
  intro T x arc he s t hs hst ht tube
  obtain ⟨p,ρ,lift⟩ := lifts T x arc he s t hs hst ht tube
  let z := d.moved h ∘ p
  have hinside (q : ℝ) (hq : q ∈ Icc s t) :
      realState h (z q) ∈ near a u d.ρ ∧
      (z q 0).2 ∈ Ioo (u/4) (4*u) ∧
      |(z q 1).2 - (a*(z q 0).2 - h)| < d.graph.δ := by
    have hx := tube hq
    have l := lift q hq
    refine htr.2 (p q) (z q) ?_ ?_ (d.shift_bound l.near)
    · rw [l.act_eq]; exact hx.1
    · rw [l.act_eq,l.act_eq]; exact hx.2
  have hJ' (q : ℝ) (hq : q ∈ Icc s t) :
      (mixed d.g h (p q) 0).2 = J (x q) :=
    hJ _ (tube hq) _ (lift q hq).polar_eq (lift q hq).actions_pos (lift q hq).near
  have hred (q : ℝ) (hq : q ∈ Icc s t) :
      Canonical.ReductionAt (normalizedH a c d.m.error h) (Velocity.solved d.graph.I₂ h) (z q) := by
    obtain ⟨hn,hb,hd⟩ := hinside q hq
    exact GraphAt.reductionAt d.graph d.zed
      (d.m.analytic.mono (thickening_mono d.subset _)) (Ioo_subset_Icc_self hb)
      htr.1 hd (d.normalized_level (lift q hq).near hn (lift q hq).generating_zero)
  have hchart (q : ℝ) (hq : q ∈ Icc s t) :=
    chartAt d.H d.ch (lift q hq).near
  let σ := Canonical.clock ∘ z
  let v := fun q => ρ q * Canonical.rate (normalizedH a c d.m.error h) (z q)
  refine ⟨σ,v,fun q => z q 0,fun q hq => ?_⟩
  have l := lift q hq
  have hd : HasDerivWithinAt z (ρ q • field (normalizedH a c d.m.error h) (z q)) (Icc s t) q :=
    (hchart q hq).transport_derivWithin (d.identity l.near (hinside q hq).1) l.generating_deriv
  have feas : z q 0 ∈ Sampling.wideBand u := by
    have hj : (z q 0).2 = J (x q) := hJ' q hq
    have h := (tube hq).1
    have hc := abs_le.mp (hclose _ (tube hq))
    change (z q 0).2 ∈ Icc _ _
    constructor <;> linarith [h.1,h.2,hc.1,hc.2]
  refine ⟨mul_pos l.pos (hred q hq).forward,Canonical.clock_derivWithin hd,?_,hJ' q hq⟩
  rw [hv.reducedField _ (wide feas)]
  exact Canonical.pair_derivWithin (hred q hq) hd

end ChartEnergy.Pair
end Elliptic
