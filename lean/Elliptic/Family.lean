module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Ray
public import Elliptic.Return
public import Elliptic.Velocity
public import Elliptic.Regular

@[expose] public section
noncomputable section
namespace Elliptic.Family

open Filter Topology

/-- The solved action generates the one-turn section map for all sufficiently
small nonzero energies of either sign on a fixed cylinder. -/
theorem eventually_hamiltonianReturn (a B M : ℝ) (U : Set Return.Point)
    (Z₀ : ℂ → ℂ) (I₂ Q : Ray.Point → ℂ) (H : Velocity.Hypotheses a B M U Z₀ I₂ Q)
    (u ρ : ℝ) (D : Return.Cylinder u ρ U) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), Exact.HamiltonianReturn u (Return.sections a ρ U (Velocity.f I₂) h) := by
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,
    Return.eventually_small D.radius B M] with h E hs
  exact Regular.hamiltonianReturn (H := Velocity.G I₂ h) E.normalField D.window hs
    (fun t _ _ hz => E.real_form t hz)
    (fun t _ _ hz => E.smooth t hz)
    (fun q hq => (E.angle_G q.2 hq).self_of_nhds)

end Elliptic.Family
