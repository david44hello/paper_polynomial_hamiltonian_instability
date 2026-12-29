module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Tube
public import Elliptic.Generating
@[expose] public section
noncomputable section
namespace Elliptic

namespace ChartEnergy
open Set Metric Filter Topology Elliptic.Fourier Generating
open scoped ComplexConjugate
open Ray (State)

def mirror (z : State) : State :=
  (conj z.1,(conj z.2.1.1,conj z.2.1.2),(conj z.2.2.1,conj z.2.2.2))

theorem mirror_add (z x : State) : mirror (z+x) = mirror z + mirror x := by
  ext <;> simp [mirror]

theorem mirror_core {a u : ℝ} {z : State} (hz : z ∈ Tube.core a u) :
    mirror z = z := by
  obtain ⟨_,⟨x,_,rfl⟩,rfl⟩ := hz
  simp [Ray.base,mirror]

theorem mirror_period (k : ℤ × ℤ) : mirror (Tube.shift k) = Tube.shift k := by
  simp [mirror,Tube.shift,Tube.periods]

theorem mirror_dist (z x : State) : dist (mirror z) (mirror x) = dist z x := by
  simp [mirror,dist_eq_norm,Prod.norm_def,← map_sub]

theorem mirror_near {a u r : ℝ} {z : State} (hz : z ∈ Tube.near a u r) :
    mirror z ∈ Tube.near a u r := by
  obtain ⟨_,⟨x,hx,_,⟨k,rfl⟩,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  refine mem_thickening_iff.mpr ⟨x+Tube.shift k,⟨x,hx,Tube.shift k,⟨k,rfl⟩,rfl⟩,?_⟩
  have he := mirror_dist z (x + Tube.shift k)
  rw [mirror_add,mirror_core hx,mirror_period] at he
  exact he.trans_lt hd

theorem factor_period (x t : ℂ) (k : ℤ) :
    factorB x (t + ((k:ℂ)*(Tube.τ:ℂ))) = factorB x t := by
  have he : 2*(t + ((k:ℂ)*(Tube.τ:ℂ))) = 2*t + ((2*k:ℤ):ℂ)*(2*Real.pi) := by
    unfold Tube.τ
    push_cast
    ring
  rw [factorB, he,Complex.sin_add_int_mul_two_pi,Complex.cos_add_int_mul_two_pi]
  rfl

def original (a : ℝ) (c : Bool) (z : State) :=
  Generating.K a c z.2.1 z.2.2 z.1

theorem original_periods (a : ℝ) (c : Bool) (z : State) (k : ℤ × ℤ) :
    original a c (z + Tube.shift k) = original a c z := by
  simp [original,Generating.K,Tube.shift,Tube.periods,B,factor_period]

theorem mirror_sqrt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    Complex.sqrt (conj w) = conj (Complex.sqrt w) := by
  simpa [Complex.sqrt,map_ofNat] using Complex.conj_cpow w (1/2) (Complex.slitPlane_arg_ne_pi hw)

theorem original_mirror {a : ℝ} {c : Bool} {z : State}
    (hd : disc (B z.2.1 z.2.2) (C a c z.2.1) z.1 ∈ Complex.slitPlane) :
    original a c (mirror z) = conj (original a c z) := by
  have hb : B (mirror z).2.1 (mirror z).2.2 = conj (B z.2.1 z.2.2) := by
    simp [B,mirror,factorB,map_ofNat,← Complex.sin_conj,← Complex.cos_conj]
  have hc : C a c (mirror z).2.1 = conj (C a c z.2.1) := by
    cases c <;> simp [mirror,C]
  have he : disc (conj (B z.2.1 z.2.2)) (conj (C a c z.2.1)) (mirror z).1 =
      conj (disc (B z.2.1 z.2.2) (C a c z.2.1) z.1) := by simp [disc,mirror,map_ofNat]
  unfold original Generating.K smallRoot rootScale denom
  rw [hb,hc,he,mirror_sqrt hd]
  simp [pair,omega,mirror,map_ofNat]

end ChartEnergy
end Elliptic
