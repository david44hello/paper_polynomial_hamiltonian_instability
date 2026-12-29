module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Ray
public import Elliptic.Inverse
@[expose] public section
noncomputable section
namespace Elliptic

namespace Tube
open Set Metric
open Ray

def τ := 2*Real.pi

def periods (k : ℤ × ℤ) : Fourier.V :=
  (((k.1:ℝ)*τ : ℝ), ((k.2:ℝ)*τ : ℝ))

def shift (k : ℤ × ℤ) : State := (0,0,periods k)

def lattice : AddSubgroup State where
  carrier := range shift
  zero_mem' := ⟨0, by simp [shift,periods]⟩
  add_mem' := by
    rintro _ _ ⟨k,rfl⟩ ⟨j,rfl⟩
    exact ⟨k+j,by ext <;> simp [shift,periods,add_mul]⟩
  neg_mem' := by
    rintro _ ⟨k,rfl⟩
    exact ⟨-k,by ext <;> simp [shift,periods]⟩

def K (u : ℝ) : Set Parameters :=
  (fun z : ℝ × ℝ × ℝ => ((z.1:ℂ), (z.2.1:ℂ), (z.2.2:ℂ))) ''
    (Icc (u/4) (4*u) ×ˢ Icc 0 τ ×ˢ Icc 0 τ)

def core (a u : ℝ) := Ray.base a '' K u

def near (a u r : ℝ) := thickening r (Charts.lifts lattice (core a u))

def realState (h : ℝ) (z : PhasePoint 2) : State :=
  (h, ((z 0).2, (z 1).2), ((z 0).1, (z 1).1))

def realPart (z : State) : PhasePoint 2 :=
  ![(z.2.2.1.re, z.2.1.1.re), (z.2.2.2.re, z.2.1.2.re)]

def atReal (F : State → ℂ) (h : ℝ) (z : PhasePoint 2) := (F (realState h z)).re

theorem compact_K (u : ℝ) : IsCompact (K u) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)

theorem compact_core (a u : ℝ) : IsCompact (core a u) :=
  (compact_K u).image (by unfold Ray.base; fun_prop)

end Tube
end Elliptic
