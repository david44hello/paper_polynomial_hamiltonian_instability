module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Charts
@[expose] public section
noncomputable section
namespace Elliptic

namespace Charts
open Set Metric Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {S : Set E} {π : E →L[ℂ] ℂ} {A : E → E} {L : AddSubgroup E}

/-- The base is compact modulo the periods. The update has the form
x ↦ x + π(x) A(x), with π the energy parameter. -/
structure Data (π : E →L[ℂ] ℂ) (A : E → E) (S : Set E) (L : AddSubgroup E) : Prop where
  compact : IsCompact S
  zero : ∀ x ∈ S, π x = 0
  fixed : ∀ x, π (A x) = 0
  analytic : AnalyticOnNhd ℂ A S
  shift : ∀ l ∈ L, π l = 0
  periodic : ∀ l ∈ L, ∀ x, A (x+l) = A x

namespace Data
variable (h : Data π A S L)
include h

omit [CompleteSpace E] in
theorem equivariant (l : E) (hl : l ∈ L) (x : E) :
    update π A (x+l) = update π A x + l := by
  rw [update,update,map_add,h.shift l hl,add_zero,h.periodic l hl]
  abel

omit [CompleteSpace E] in
theorem translate (l : E) (hl : l ∈ L) (x : E) :
    update π A (x-l) = update π A x - l := by
  simpa only [sub_eq_add_neg] using h.equivariant (-l) (L.neg_mem hl) x

omit [CompleteSpace E] in
theorem analytic_lift : AnalyticOnNhd ℂ A (lifts L S) := by
  rintro _ ⟨x,hx,l,hl,rfl⟩
  have he : A = fun z => A (z-l) := by
    funext z
    exact (by simpa using h.periodic l hl (z-l))
  have hd : AnalyticAt ℂ A (x+l-l) := by rw [add_sub_cancel_right]; exact h.analytic _ hx
  have ht := hd.comp (f := fun z => z-l) (analyticAt_id.sub analyticAt_const)
  change AnalyticAt ℂ (fun z => A (z-l)) (x+l) at ht
  rwa [← he] at ht

omit [CompleteSpace E] in
theorem close (b : ℝ) (hb : 0 < b) :
    ∃ r > 0, ∀ z ∈ thickening r (lifts L S), dist (update π A z) z < b := by
  obtain ⟨r,hr,small⟩ := uniform h.compact
    (P := fun z => dist (update π A z) z < b) (by
      intro x hx
      have hc : ContinuousAt (fun z => dist (update π A z) z) x :=
        (continuousAt_id.add (π.continuous.continuousAt.smul (h.analytic x hx).continuousAt)).dist
          continuousAt_id
      exact hc.eventually (gt_mem_nhds (by simpa [update,h.zero _ hx] using hb)))
  refine ⟨r,hr,?_⟩
  intro z hz
  obtain ⟨l,hl,hz'⟩ := lift_thick.mp hz
  have hdist := small _ hz'
  rwa [h.translate l hl,dist_sub_right] at hdist

theorem injective : ∃ r > 0, InjOn (update π A) (thickening r (lifts L S)) := by
  obtain ⟨d,hd,hdi⟩ := local_injection (f := update π A) h.compact (by
    intro x hx
    obtain ⟨g,_,_,hl,_⟩ := local_update π (h.analytic x hx) (h.zero _ hx) (h.fixed _)
    exact ⟨g,hl⟩)
  obtain ⟨δ,hδ,small⟩ := h.close (d/4) (by positivity)
  refine ⟨min δ (d/4),lt_min hδ (by positivity),?_⟩
  intro x hx y hy he
  have sx := small x (thickening_mono (min_le_left _ _) _ hx)
  have sy := small y (thickening_mono (min_le_left _ _) _ hy)
  have distxy : dist y x < d/2 := by
    rw [← he] at sy
    linarith [dist_triangle_left y x (update π A x)]
  obtain ⟨l,hl,hm⟩ := lift_thick.mp hx
  obtain ⟨u,hu,hxu⟩ := mem_thickening_iff.mp hm
  have lx : dist (x-l) u < d/4 := hxu.trans_le (min_le_right _ _)
  have ly : dist (y-l) u < d := by
    have tri := dist_triangle (y-l) (x-l) u
    rw [dist_sub_right] at tri
    linarith
  apply sub_left_injective (b := l)
  exact hdi u hu (show x-l ∈ ball u d by rw [mem_ball]; linarith) ly
    (by rw [h.translate l hl,h.translate l hl,he])

end Data
end Charts
end Elliptic
