module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Deck
@[expose] public section
noncomputable section
namespace Elliptic

namespace Charts
open Set Metric Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {S : Set E} {π : E →L[ℂ] ℂ} {A : E → E} {L : AddSubgroup E}

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem shift_mem {r : ℝ} {x : E} (hx : x ∈ thickening r (lifts L S))
    {l : E} (hl : l ∈ L) : x+l ∈ thickening r (lifts L S) := by
  obtain ⟨k,hk,h⟩ := lift_thick.mp hx
  exact lift_thick.mpr ⟨k+l,L.add_mem hk hl,by simpa using h⟩

/-- Inverse near a full periodic lift. The input radius r and output
radius δ may differ, and are uniform in all periods. -/
structure Inverse (F g : E → E) (L : AddSubgroup E) (S : Set E) (r δ : ℝ) : Prop where
  inj : InjOn F (thickening r (lifts L S))
  left : LeftInvOn g F (thickening r (lifts L S))
  right : RightInvOn g F (thickening δ (lifts L S))
  maps : MapsTo g (thickening δ (lifts L S)) (thickening r (lifts L S))
  analytic : AnalyticOnNhd ℂ g (thickening δ (lifts L S))
  deck : ∀ x ∈ thickening δ (lifts L S), ∀ l ∈ L, g (x+l) = g x + l

theorem Data.inverse (h : Data π A S L) (ε : ℝ) (he : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∃ g, Inverse (update π A) g L S r δ := by
  let F := update π A
  obtain ⟨η,hη,inj⟩ := h.injective
  let r := min η ε
  have hr : 0 < r := lt_min hη he
  let T := thickening r (lifts L S)
  have hi : InjOn F T := inj.mono (thickening_mono (min_le_left _ _) _)
  let g := Function.invFunOn F T
  have hleft : LeftInvOn g F T := hi.leftInvOn_invFunOn
  have hg (x : E) (hx : x ∈ S) : AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, F (g y) = y ∧ g y ∈ T := by
    have hxT : x ∈ T := mem_thickening_iff.mpr
      ⟨x,⟨x,hx,0,L.zero_mem,by simp⟩,by rwa [dist_self]⟩
    obtain ⟨k,hk,hkx,_,hkr⟩ := local_update π (h.analytic x hx) (h.zero x hx) (h.fixed _)
    have hkT : ∀ᶠ y in 𝓝 x, k y ∈ T :=
      hk.continuousAt.eventually (isOpen_thickening.mem_nhds (hkx.symm ▸ hxT))
    have heq : g =ᶠ[𝓝 x] k := by
      filter_upwards [hkr,hkT] with y hy ht
      have := hleft ht
      rw [show F (k y) = y from hy] at this
      exact this
    refine ⟨hk.congr heq.symm,?_⟩
    filter_upwards [heq,hkr,hkT] with y hy he' ht
    rw [hy]
    exact ⟨he',ht⟩
  obtain ⟨δ,hδ,hgood⟩ := uniform h.compact
    (P := fun y => AnalyticAt ℂ g y ∧ F (g y) = y ∧ g y ∈ T)
    (fun x hx => (hg x hx).1.eventually_analyticAt.and (hg x hx).2)
  have eq (y : E) (hy : F (g y) = y) (ht : g y ∈ T) (l : E) (hl : l ∈ L) :
      g (y+l) = g y + l := by
    have ht' : g y + l ∈ T := shift_mem ht hl
    have ha : F (g y + l) = y + l := (h.equivariant l hl _).trans (by rw [show update π A (g y) = y from hy])
    simpa only [ha] using hleft ht'
  have allgood (x : E) (hx : x ∈ thickening δ (lifts L S)) :
      AnalyticAt ℂ g x ∧ F (g x) = x ∧ g x ∈ T := by
    obtain ⟨l,hl,hy⟩ := lift_thick.mp hx
    obtain ⟨ha,hb,hc⟩ := hgood _ hy
    have hgx : g x = g (x-l) + l := by simpa using eq _ hb hc l hl
    have hg' : g =ᶠ[𝓝 x] fun z => g (z-l) + l := by
      have ht : ∀ᶠ z in 𝓝 x, z-l ∈ thickening δ S :=
        (continuousAt_id.sub continuousAt_const).eventually (isOpen_thickening.mem_nhds hy)
      filter_upwards [ht] with z hz
      simpa using eq _ (hgood _ hz).2.1 (hgood _ hz).2.2 l hl
    have had : AnalyticAt ℂ (fun z => g (z-l) + l) x :=
      (ha.comp (f := fun z => z-l) (analyticAt_id.sub analyticAt_const)).add analyticAt_const
    refine ⟨had.congr hg'.symm,?_⟩
    rw [hgx]
    exact ⟨(h.equivariant l hl _).trans (by rw [show update π A (g (x-l)) = x-l from hb,
      sub_add_cancel]),shift_mem hc hl⟩
  refine ⟨r,hr,min_le_right _ _,δ,hδ,g,hi,hleft,?_,?_,?_,?_⟩
  · exact fun x hx => (allgood x hx).2.1
  · exact fun _ hx => (allgood _ hx).2.2
  · exact fun x hx => (allgood x hx).1
  · exact fun x hx => eq _ (allgood x hx).2.1 (allgood x hx).2.2

end Charts
end Elliptic
