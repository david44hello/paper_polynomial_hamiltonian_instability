module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
@[expose] public section
noncomputable section
namespace Elliptic
namespace Charts
open Set Metric Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A chart of the form x + h A(x) fixing h has a triangular differential
at h = 0. Its linear correction squares to zero. -/
def shear (π : E →L[ℂ] ℂ) (a : E) (h : π a = 0) : E ≃L[ℂ] E where
  toLinearEquiv := {
    toFun := fun x => x + π x • a
    invFun := fun x => x - π x • a
    map_add' := by intro x y; rw [map_add,add_smul]; abel
    map_smul' := by intro c x; simp [smul_add,smul_smul]
    left_inv := by intro x; simp [h]
    right_inv := by intro x; simp [h] }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def update (π : E →L[ℂ] ℂ) (A : E → E) (x : E) := x + π x • A x

theorem local_update (π : E →L[ℂ] ℂ) {A : E → E} {x : E}
    (ha : AnalyticAt ℂ A x) (hz : π x = 0) (hA : π (A x) = 0) :
    ∃ g : E → E, AnalyticAt ℂ g x ∧ g x = x ∧
      (∀ᶠ y in 𝓝 x, g (update π A y) = y) ∧ (∀ᶠ y in 𝓝 x, update π A (g y) = y) := by
  let f := update π A
  let i := shear π (A x) hA
  have he : f x = x := by simp [f,update,hz]
  have hf : AnalyticAt ℂ f x := analyticAt_id.add ((π.analyticAt x).smul ha)
  have hd : HasFDerivAt f i.toContinuousLinearMap x := by
    have h := (hasFDerivAt_id (𝕜 := ℂ) x).add (π.hasFDerivAt.smul ha.differentiableAt.hasFDerivAt)
    convert h using 1 <;> try rfl
    ext y
    change y + π y • A x = _
    simp [hz]
  have h : HasStrictFDerivAt f i.toContinuousLinearMap x := by
    rw [← hd.fderiv]
    exact hf.hasStrictFDerivAt
  let e := h.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := hf
  have hp₁ : p 1 = (continuousMultilinearCurryFin1 ℂ E E).symm i := by
    apply (continuousMultilinearCurryFin1 ℂ E E).injective
    exact hp.fderiv_eq.symm.trans (hd.fderiv.trans
      ((continuousMultilinearCurryFin1 ℂ E E).apply_symm_apply i.toContinuousLinearMap).symm)
  have hinv : AnalyticAt ℂ e.symm (f x) :=
    (e.hasFPowerSeriesAt_symm hx hp hp₁).analyticAt
  have hright : ∀ᶠ y in 𝓝 (f x), f (e.symm y) = y := e.eventually_right_inverse' hx
  have hpt : e.symm (f x) = x := e.left_inv hx
  rw [he] at hinv hright hpt
  exact ⟨e.symm,hinv,hpt,e.eventually_left_inverse hx,hright⟩

/-- Points on the lift include all translates of the compact real set S. -/
def lifts (L : AddSubgroup E) (S : Set E) : Set E :=
  {x | ∃ a ∈ S, ∃ l ∈ L, x = a + l}

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem uniform {S : Set E} (hc : IsCompact S) {P : E → Prop}
    (hp : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y) :
    ∃ δ > 0, ∀ y ∈ thickening δ S, P y := by
  obtain ⟨δ, hd, hm⟩ := hc.exists_thickening_subset_open isOpen_interior
    (show S ⊆ interior {y | P y} from fun x hx => mem_interior_iff_mem_nhds.mpr (hp x hx))
  exact ⟨δ,hd, fun _ hy => interior_subset (hm hy)⟩

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem local_injection {f : E → E} {S : Set E} (hs : IsCompact S)
    (hf : ∀ x ∈ S, ∃ g : E → E, ∀ᶠ y in 𝓝 x, g (f y) = y) :
    ∃ δ > 0, ∀ x ∈ S, InjOn f (ball x δ) := by
  let P := fun z : E × E => f z.1 = f z.2 → z.1 = z.2
  have hc := hs.image (show Continuous (fun x : E => (x,x)) by fun_prop)
  obtain ⟨δ,hδ,h⟩ := uniform (P := P) hc (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,hg⟩ := hf x hx
    filter_upwards [hg.prod_nhds hg] with z hz
    exact fun he => hz.1.symm.trans ((congrArg g he).trans hz.2))
  refine ⟨δ,hδ,fun x hx y hy z hz => ?_⟩
  have hm : (y,z) ∈ thickening δ ((fun x : E => (x,x)) '' S) :=
    mem_thickening_iff.mpr ⟨(x,x),⟨x,hx,rfl⟩,by rw [Prod.dist_eq]; exact max_lt hy hz⟩
  exact h (y,z) hm

omit [NormedSpace ℂ E] [CompleteSpace E] in
theorem lift_thick {S : Set E} {L : AddSubgroup E} {δ : ℝ} {x : E} :
    x ∈ thickening δ (lifts L S) ↔ ∃ l ∈ L, x-l ∈ thickening δ S := by
  constructor
  · intro hx
    obtain ⟨_,⟨a,ha,l,hl,rfl⟩,hd⟩ := mem_thickening_iff.mp hx
    exact ⟨l,hl,mem_thickening_iff.mpr ⟨a,ha,by simpa [dist_eq_norm,sub_add_eq_sub_sub,
      sub_right_comm] using hd⟩⟩
  · rintro ⟨l,hl,hx⟩
    obtain ⟨a,ha,hd⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨a+l,⟨a,ha,l,hl,rfl⟩,by
      simpa [dist_eq_norm,sub_add_eq_sub_sub,sub_right_comm] using hd⟩

end Charts
end Elliptic
