module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.RealCharts
public import Elliptic.GlobalGraph
public import Elliptic.Observable
@[expose] public section
noncomputable section
namespace Elliptic

namespace ChartEnergy
open Elliptic.Fourier Generating ShiftGen Set Metric Filter Topology
open Ray (State)
open Tube (realState near atReal)

structure Pair (a u D R : ℝ) (c : Bool) where
  H : Divisions a D R c
  m : Normalized a u D R c
  r : ℝ
  hr : 0 < r
  fits : r ≤ m.r
  δ : ℝ
  hδ : 0 < δ
  g : State → State
  C : ℝ
  hC : 0 < C
  ch : Chart a u D R (oldMap a c) (oldA a c) g r δ C
  ρ : ℝ
  hρ : 0 < ρ
  subset : ρ ≤ m.δ
  zed : ∀ z ∈ near a u ρ, AnalyticAt ℂ (Ray.Z a c) z.2.1
  graph : GlobalGraph.Graph a u ρ c m.error

variable {a u D R h : ℝ} {c : Bool}

theorem pair_exists (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) : Nonempty (Pair a u D R c) := by
  obtain ⟨m⟩ := normalize H ha hu h₁ h₂
  obtain ⟨r,hr,hr',δ,hδ,g,C,hC,ch⟩ := old_inverse H ha hu h₁ h₂ m.r m.src
  obtain ⟨s,hs,hdom⟩ := near_domain H ha hu h₁ h₂
  let ρ := min m.δ s
  have hρ : 0 < ρ := lt_min m.tgt hs
  have sub : near a u ρ ⊆ near a u m.δ := thickening_mono (min_le_left _ _) _
  have hz (z : State) (hm : z ∈ near a u ρ) : AnalyticAt ℂ (Ray.Z a c) z.2.1 :=
    H.Z_analytic _ (hdom z (thickening_mono (min_le_right _ _) _ hm)).1
  obtain ⟨G⟩ := GlobalGraph.exists_graph_of_conj ha hu hρ hz
    (m.analytic.mono sub) (fun _ h => m.periodic H (sub h)) (fun _ h => m.real H (sub h))
  exact ⟨⟨H,m,r,hr,hr',δ,hδ,g,C,hC,ch,ρ,hρ,min_le_left _ _,hz,G⟩⟩

namespace Pair
variable (d : Pair a u D R c) {p : PhasePoint 2}

def moved (h : ℝ) (p : PhasePoint 2) := Canonical.new (phaseS a c h) (mixed d.g h p)

theorem source (hp : realState h p ∈ near a u d.δ) :
    realState h (mixed d.g h p) ∈ near a u d.m.r := by
  rw [mixed_embed d.H d.ch hp]
  exact thickening_mono d.fits _ (d.ch.maps hp)

theorem moved_eq (hp : realState h p ∈ near a u d.δ) :
    realState h (d.moved h p) = newMap a c (d.g (realState h p)) := by
  rw [moved,new_embed d.H (d.m.chart.domain _ (d.source hp)),mixed_embed d.H d.ch hp]

def bound := d.C + |d.m.C|

theorem bound_pos : 0 < d.bound := add_pos_of_pos_of_nonneg d.hC (abs_nonneg _)

theorem shift_bound (hp : realState h p ∈ near a u d.δ) :
    dist (realState h (d.moved h p)) (realState h p) ≤ 2*d.bound*|h| := by
  rw [d.moved_eq hp]
  have hm := d.source hp
  rw [mixed_embed d.H d.ch hp] at hm
  have hnew := d.m.chart.bound _ hm
  rw [d.ch.inv_fst hp] at hnew
  have hold := d.ch.inv_bound hp
  simp only [realState,Complex.norm_real,Real.norm_eq_abs] at hnew hold
  refine (dist_triangle _ (d.g (realState h p)) _).trans ?_
  refine (add_le_add hnew hold).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold bound
  linarith [le_abs_self d.m.C,abs_nonneg d.m.C,d.hC]

theorem normalized_level (hp : realState h p ∈ near a u d.δ)
    (hn : realState h (d.moved h p) ∈ near a u d.ρ)
    (hz : OriginLift.generatingK a c (realState h p) = 0) :
    Ray.energy a c d.m.error (realState h (d.moved h p)) = 0 := by
  have hm : d.g (realState h p) ∈ near a u d.m.r := thickening_mono d.fits _ (d.ch.maps hp)
  rw [d.m.pullback _ (thickening_mono d.subset _ hn),d.moved_eq hp,d.m.chart.left hm,d.ch.right hp]
  exact hz

theorem identity (hp : realState h p ∈ near a u d.δ)
    (hn : realState h (d.moved h p) ∈ near a u d.ρ) :
    normalizedH a c d.m.error h ∘ Canonical.new (phaseS a c h) =ᶠ[𝓝 (mixed d.g h p)]
      atReal (OriginLift.generatingK a c) h ∘ Canonical.old (phaseS a c h) := by
  refine d.m.canonical d.H (d.source hp) ?_
  rw [mixed_embed d.H d.ch hp, ← d.moved_eq hp]
  exact thickening_mono d.subset _ hn

end Pair
end ChartEnergy
end Elliptic
