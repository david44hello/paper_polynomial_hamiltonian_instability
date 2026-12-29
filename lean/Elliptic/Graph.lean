module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Defs
@[expose] public section
noncomputable section
namespace Elliptic

abbrev SectionPoint := ℝ × ℝ

def band (u : ℝ) : Set SectionPoint := {z | u/2 ≤ z.2 ∧ z.2 ≤ 5*u/2}

/-- Each point of this continuous graph has a preimage on the graph under the sampling iterate. -/
def InvariantGraph (u : ℝ) (P : SectionPoint → SectionPoint) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, u < g x ∧ g x < 2*u) ∧
    ∀ x, ∃ y, P (y,g y) = (x,g x)

/-- A return may move an action, but cannot carry the lower boundary to the graph. -/
structure ReturnBounds (u : ℝ) (P : SectionPoint → SectionPoint) : Prop where
  continuous : ContinuousOn P (band u)
  injective : Set.InjOn P (band u)
  moves : ∀ z ∈ band u, |(P z).2 - z.2| ≤ u/8

/-- A partial block at each end may precede or follow the recorded points.
The first alternative includes a passage shorter than one sampling interval. -/
def Sampled (u : ℝ) (P : SectionPoint → SectionPoint) (a b : ℝ) : Prop :=
  |b-a| ≤ u/4 ∨ ∃ (m : ℕ) (z : SectionPoint),
    |z.2-a| ≤ u/8 ∧ |(P^[m] z).2-b| ≤ u/8 ∧ ∀ j ≤ m, P^[j] z ∈ band u

theorem below_of_below {u : ℝ} (hu : 0 < u) {P : SectionPoint → SectionPoint}
    (hp : ReturnBounds u P) (g : ℝ → ℝ) (hg : Continuous g)
    (hgt : ∀ x, u < g x ∧ g x < 2*u) (hinv : ∀ x, ∃ y, P (y,g y) = (x,g x))
    (z : SectionPoint) (hz : z ∈ band u) (hlo : z.2 < g z.1) :
    (P z).2 < g (P z).1 := by
  let V : ℝ → SectionPoint := fun y => (z.1,y)
  let F : ℝ → ℝ := fun y => (P (V y)).2 - g (P (V y)).1
  have hv : Set.MapsTo V (Set.Icc (u/2) z.2) (band u) :=
    fun _ h => ⟨h.1,h.2.trans hz.2⟩
  have hcomp : ContinuousOn (P ∘ V) (Set.Icc (u/2) z.2) :=
    hp.continuous.comp (by unfold V; fun_prop) hv
  have hcont : ContinuousOn F (Set.Icc (u/2) z.2) :=
    hcomp.snd.sub (hg.comp_continuousOn hcomp.fst)
  have hl : F (u/2) ≤ 0 := by
    have he := (abs_le.mp (hp.moves (V (u/2)) (hv ⟨le_rfl,hz.1⟩))).2
    have hlower := (hgt (P (V (u/2))).1).1
    change (P (V (u/2))).2 - u/2 ≤ _ at he
    unfold F
    linarith
  by_contra! hn
  have hr : 0 ≤ F z.2 := sub_nonneg.mpr hn
  obtain ⟨r, hmem, he⟩ := intermediate_value_Icc hz.1 hcont
    (show (0:ℝ) ∈ Set.Icc (F (u/2)) (F z.2) from ⟨hl,hr⟩)
  obtain ⟨y,hy⟩ := hinv (P (V r)).1
  have hyb : (y,g y) ∈ band u := by
    obtain ⟨hl',hr'⟩ := hgt y
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have eq : V r = (y,g y) := hp.injective (hv hmem) hyb (by
    rw [hy]
    exact Prod.ext rfl (sub_eq_zero.mp he))
  have hx : z.1 = y := congrArg Prod.fst eq
  have hr' : r = g y := congrArg Prod.snd eq
  rw [← hx] at hr'
  exact hlo.not_ge (hr' ▸ hmem.2)

theorem sampled_no_crossing {u : ℝ} (hu : 0 < u) {P : SectionPoint → SectionPoint}
    (hp : ReturnBounds u P) (hgraph : InvariantGraph u P) :
    ¬ Sampled u P (3*u/4) (9*u/4) := by
  obtain ⟨g,hg,hgt,hinv⟩ := hgraph
  rintro (short | ⟨m,z,hs,he,hband⟩)
  · linarith [(abs_le.mp short).2]
  have lower (j : ℕ) (hj : j ≤ m) : (P^[j] z).2 < g (P^[j] z).1 := by
    induction j with
    | zero =>
      change z.2 < g z.1
      linarith [(abs_le.mp hs).2, (hgt z.1).1]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact below_of_below hu hp g hg hgt hinv _ (hband j (by omega)) (ih (by omega))
  linarith [lower m le_rfl, (hgt (P^[m] z).1).2, (abs_le.mp he).1]

end Elliptic
