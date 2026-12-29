module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.ShiftGen
public import Elliptic.ChartEnergy
public import Elliptic.RealGen
@[expose] public section
noncomputable section
namespace Elliptic

namespace ChartEnergy
open Elliptic.Fourier Generating ShiftGen Set Metric Filter Topology
open Ray (State)
open scoped ComplexConjugate

variable {a D R u r δ B₀ : ℝ} {c : Bool} {z : State}

theorem old_period (H : Divisions a D R c) (hz : z.2 ∈ domain D R)
    (l : State) (hl : l ∈ Tube.lattice) :
    oldMap a c (z+l) = oldMap a c z + l := by
  rw [oldMap_update H (domain_add hz hl),oldMap_update H hz,
    Charts.update,Charts.update,oldA_periodic a c l hl,
    map_add,lattice_zero hl,add_zero]
  abel

theorem old_mirror (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    oldMap a c (mirror z) = mirror (oldMap a c z) := by
  exact Prod.ext rfl (Prod.ext (I_conj H hz z.1) rfl)

theorem new_mirror (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    newMap a c (mirror z) = mirror (newMap a c z) := by
  exact Prod.ext rfl (Prod.ext rfl (φ_conj H hz z.1))

theorem inverse_mirror {F A g : State → State} (h : Chart a u D R F A g r δ B₀)
    (hf : ∀ z : State, z.2 ∈ domain D R → F (mirror z) = mirror (F z))
    (hz : z ∈ Tube.near a u δ) : g (mirror z) = mirror (g z) := by
  apply h.inj (h.maps (mirror_near hz)) (mirror_near (h.maps hz))
  rw [h.right (mirror_near hz),hf _ (h.domain _ (h.maps hz)),h.right hz]

theorem admissible_shift (H : Divisions a D R c)
    (hz : (z.2,z.1) ∈ admissible a D R c) (k : ℤ × ℤ) :
    ((z+Tube.shift k).2,(z+Tube.shift k).1) ∈ admissible a D R c := by
  have hl : Tube.shift k ∈ Tube.lattice := ⟨k,rfl⟩
  have hi : shift a c ((z+Tube.shift k).2,(z+Tube.shift k).1) =
      ((oldMap a c z)+Tube.shift k).2 := congrArg Prod.snd (old_period H hz.1 _ hl)
  refine ⟨domain_add hz.1 hl,?_,?_⟩
  · rw [hi]
    exact domain_add (z := oldMap a c z) hz.2.1 hl
  · have hB : shiftedB a c ((z+Tube.shift k).2,(z+Tube.shift k).1) =
        shiftedB a c (z.2,z.1) := by
      unfold shiftedB
      rw [hi]
      simp [oldMap,shift,Tube.shift,Tube.periods,Generating.B,factor_period]
    have hC : shiftedC a c ((z+Tube.shift k).2,(z+Tube.shift k).1) =
        shiftedC a c (z.2,z.1) := by
      unfold shiftedC
      rw [hi]
      simp [oldMap,shift,Tube.shift]
    rw [hB,hC,show (z+Tube.shift k).1 = z.1 by simp [Tube.shift]]
    exact hz.2.2

theorem near_admissible (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) :
    ∃ ε > 0, ∀ z ∈ Tube.near a u ε, (z.2,z.1) ∈ admissible a D R c := by
  obtain ⟨ε,hε,h⟩ := Charts.uniform (Tube.compact_core a u)
    (P := fun z => (z.2,z.1) ∈ admissible a D R c) (by
      intro x hx
      have hmem : (x.2,x.1) ∈ admissible a D R c := by
        rw [show x.1 = 0 from core_zero hx]
        exact admissible_zero H (core_domain H ha hu h₁ h₂ hx)
      exact (continuous_snd.prodMk continuous_fst).continuousAt ((admissible_open H).mem_nhds hmem))
  refine ⟨ε,hε,?_⟩
  intro y hy
  obtain ⟨_,⟨k,rfl⟩,hm⟩ := Charts.lift_thick.mp hy
  simpa only [sub_add_cancel] using admissible_shift H (z := y-Tube.shift k) (h _ hm) k

/-- The normalized Hamiltonian on the new-coordinate tube. -/
structure Normalized (a u D R : ℝ) (c : Bool) where
  r : ℝ
  δ : ℝ
  C : ℝ
  g : State → State
  error : State → ℂ
  src : 0 < r
  tgt : 0 < δ
  chart : Chart a u D R (newMap a c) (newA a c) g r δ C
  good : ∀ z ∈ Tube.near a u r, (z.2,z.1) ∈ admissible a D R c
  analytic : AnalyticOnNhd ℂ error (Tube.near a u δ)
  pullback : ∀ z ∈ Tube.near a u δ, Ray.energy a c error z =
    original a c (oldMap a c (g z))

theorem normalize (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) : Nonempty (Normalized a u D R c) := by
  obtain ⟨ε,hε,adm⟩ := near_admissible H ha hu h₁ h₂
  obtain ⟨r,hr,hle,δ,hδ,g,C,_,hc⟩ := new_inverse H ha hu h₁ h₂ ε hε
  obtain ⟨e,he,hk⟩ := normal_form H
  have good (z : State) (hz : z ∈ Tube.near a u r) := adm z (thickening_mono hle _ hz)
  let err := fun z => e ((g z).2,(g z).1)
  refine ⟨⟨r,δ,C,g,err,hr,hδ,hc,good,?_,?_⟩⟩
  · intro z hz
    have hg := hc.analytic z hz
    exact (he _ (good _ (hc.maps hz))).comp (f := fun z => ((g z).2,(g z).1))
      ((analyticAt_snd.comp hg).prod (analyticAt_fst.comp hg))
  · intro z hz
    have heq := congrArg (fun x : State => x.2.1) (hc.right hz)
    change (g z).2.1 = z.2.1 at heq
    have hb := hk _ (good _ (hc.maps hz))
    change _ = Generating.K a c (I a c (g z).1 (g z).2) (g z).2.2 (g z).1
    rw [hb]
    simp only [Ray.energy,Ray.Z,err,heq,hc.inv_fst hz,pair,omega]
    ring

theorem Normalized.periodic (m : Normalized a u D R c) (H : Divisions a D R c)
    (hz : z ∈ Tube.near a u m.δ) (k : ℤ × ℤ) :
    Ray.energy a c m.error (z+Tube.shift k) = Ray.energy a c m.error z := by
  have hl : Tube.shift k ∈ Tube.lattice := ⟨k,rfl⟩
  rw [m.pullback _ (Charts.shift_mem hz hl),m.pullback _ hz,m.chart.deck _ hz _ hl,
    old_period H (m.chart.domain _ (m.chart.maps hz)) _ hl,original_periods]

theorem Normalized.real (m : Normalized a u D R c) (H : Divisions a D R c)
    (hz : z ∈ Tube.near a u m.δ) :
    Ray.energy a c m.error (mirror z) = conj (Ray.energy a c m.error z) := by
  rw [m.pullback _ (mirror_near hz),m.pullback _ hz,
    inverse_mirror m.chart (fun _ => new_mirror H) hz,
    old_mirror H (m.chart.domain _ (m.chart.maps hz))]
  exact original_mirror (m.good _ (m.chart.maps hz)).2.2.1

end ChartEnergy
end Elliptic
