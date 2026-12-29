module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Passage
public import Elliptic.Approx
@[expose] public section
noncomputable section
namespace Elliptic

open Set

def activeMultiplier (a : ℝ) (c : Bool) (x : PhasePoint 2) : ℝ :=
  factor (x 0) * factor (x 1) + weight c (a * act (x 0)) (act (x 1)) *
    (a * act (x 0) - act (x 1))

theorem energy_product (a : ℝ) (c : Bool) (x : PhasePoint 2) :
    two a c x = (a * act (x 0) - act (x 1)) * activeMultiplier a c x := by
  unfold two activeMultiplier
  ring

theorem multiplier_lower (a : ℝ) (c : Bool) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, radiusSq x ≤ r → 1/2 < activeMultiplier a c x := by
  have hc : ContinuousAt (activeMultiplier a c) 0 := by
    unfold activeMultiplier factor weight act
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  obtain ⟨r,hr,h⟩ := small_radius hc (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨r,hr,fun x hx => ?_⟩
  have he : activeMultiplier a c 0 = 1 := by
    norm_num [activeMultiplier, factor, act]
  linarith [(abs_lt.mp (h x hx)).1]

theorem energy_distance {a : ℝ} {c : Bool} {x : PhasePoint 2}
    (hm : 1/2 < activeMultiplier a c x) :
    |a * act (x 0) - act (x 1)| ≤ 2 * |two a c x| := by
  rw [energy_product, abs_mul, abs_of_pos (by linarith : 0 < activeMultiplier a c x)]
  nlinarith [abs_nonneg (a * act (x 0) - act (x 1))]

/-- The sampling estimate applies to *all* subarcs in the action band.
It includes the changes on passing between the original and normalized coordinates. -/
def SamplesOn (a₀ : ℝ) (H : PhasePoint 2 → ℝ) (u h : ℝ) (P : SectionPoint → SectionPoint) : Prop :=
  ∀ (T : ℝ) (x : ℝ → PhasePoint 2), Arc H x T → H (x 0) = h → ∀ s t,
    0 ≤ s → s < t → t ≤ T →
    (∀ r ∈ Icc s t, act (x r 0) ∈ Icc (3*u/4) (9*u/4) ∧
      |act (x r 1) - a₀ * act (x r 0)| ≤ 2*|h|) →
    Sampled u P (act (x s 0)) (act (x t 0))

def Barriers (a : ℝ) (c : Bool) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ u η : ℝ, 0 < u ∧ u < L ∧ 0 < η ∧
    ∀ h : ℝ, h ≠ 0 → |h| < η → ∃ P : SectionPoint → SectionPoint,
    ReturnBounds u P ∧ InvariantGraph u P ∧ SamplesOn a (two a c) u h P

theorem stable_of_barriers {a : ℝ} (ha : 0 < a) (c : Bool) (walls : Barriers a c)
    (conserve : ∀ {T : ℝ} {x : ℝ → PhasePoint 2}, Arc (two a c) x T →
      ∀ t ∈ Icc 0 T, two a c (x t) = two a c (x 0))
    (linear : ∀ {T : ℝ} {x : ℝ → PhasePoint 2}, Arc (two a c) x T →
      ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, a * act (x r 0) = act (x r 1)) →
      ∀ i, act (x t i) = act (x 0 i)) : Stable (two a c) := by
  intro ε hε
  obtain ⟨r,hr,hm⟩ := multiplier_lower a c
  let b := min r (ε^2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨u,η,hu,hub,hη,w⟩ := walls (b/(10*(1+a))) (by positivity)
  have hus := (lt_div_iff₀ (by positivity : 0 < 10*(1+a))).mp hub
  have ht : ContinuousAt (two a c) 0 := ((two_analytic a c) 0 (mem_univ _)).continuousAt
  obtain ⟨d,hd,hsmall⟩ := small_radius ht (show 0 < min η (b/10) by positivity)
  let δ := min d (min b u)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨Real.sqrt δ, Real.sqrt_pos.mpr hδ, ?_⟩
  intro T x hT arc hx
  rw [Real.sq_sqrt hδ.le] at hx
  obtain ⟨hxd,hxb,hxu⟩ := (show radiusSq (x 0) < d ∧ radiusSq (x 0) < b ∧
      radiusSq (x 0) < u by simpa only [δ, lt_min_iff] using hx)
  have he := hsmall _ hxd.le
  have hzero : two a c 0 = 0 := by norm_num [two, act]
  rw [hzero,sub_zero,lt_min_iff] at he
  have hc : ContinuousOn x (Icc 0 T) := fun t ht => (arc t ht).continuousWithinAt
  have hcR : Continuous (radiusSq (n := 2)) := by unfold radiusSq act; fun_prop
  by_contra! hout
  obtain ⟨t,ht0,htT,hend,before⟩ := first_hit hT.le (hcR.comp_continuousOn hc)
    hxb ((min_le_right _ _).trans hout)
  change radiusSq (x t) = b at hend
  have close (z : ℝ) (hz : z ∈ Icc 0 t) :
      |a * act (x z 0) - act (x z 1)| ≤ 2 * |two a c (x 0)| := by
    have hz' := energy_distance (hm (x z) ((before z hz).trans (min_le_left _ _)))
    rwa [conserve arc z ⟨hz.1,hz.2.trans htT⟩] at hz'
  by_cases h : two a c (x 0) = 0
  · have hlin (z : ℝ) (hz : z ∈ Icc 0 t) : a * act (x z 0) = act (x z 1) := by
      have hz' := close z hz
      simpa [h,sub_eq_zero] using hz'
    have eq := linear arc t ⟨ht0,htT⟩ hlin
    simp only [radiusSq, Fin.sum_univ_two, eq] at hend
    exact hxb.ne (by simpa only [radiusSq, Fin.sum_univ_two] using hend)
  have hI : act (x 0 0) < 3*u/4 := by
    simp only [radiusSq, Fin.sum_univ_two] at hxu
    linarith [act_nonneg (x 0 1)]
  have hJ : 9*u/4 ≤ act (x t 0) := by
    simp only [radiusSq, Fin.sum_univ_two] at hend
    have hlow := (abs_le.mp (close t ⟨ht0,le_rfl⟩)).1
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_left hlt ha, he.2]
  have hact : Continuous (fun y : PhasePoint 2 => act (y 0)) := by unfold act; fun_prop
  obtain ⟨s,z,hs,hsz,hzt,hleft,hright,inside⟩ := passage ht0
    (hact.comp_continuousOn (hc.mono (Icc_subset_Icc_right htT))) (by linarith) hI hJ
  obtain ⟨P,hp,hg,hsam⟩ := w _ h he.1
  apply sampled_no_crossing hu hp hg
  change act (x s 0) = _ at hleft
  change act (x z 0) = _ at hright
  have hsample := hsam T x arc rfl s z hs hsz (hzt.trans htT) (fun y hy =>
    ⟨inside y hy, by rw [abs_sub_comm]; exact close y ⟨hs.trans hy.1,hy.2.trans hzt⟩⟩)
  rwa [hleft,hright] at hsample

end Elliptic
