module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Active
public import Elliptic.Rotating
@[expose] public section
noncomputable section
namespace Elliptic

namespace Active
open Set Branch
open scoped ContDiff

def lower (r u : ℝ) := min (u/4) (r*u/8)
def upper (r v : ℝ) := v + 2*r*v + 1

theorem lower_pos {r u : ℝ} (hr : 0 < r) (hu : 0 < u) : 0 < lower r u :=
  lt_min (by positivity) (by positivity)

theorem bounds {r rMax u v α : ℝ} (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v)
    (hα : α ∈ Icc r rMax) :
    lower r u < u/2 ∧ v < upper rMax v ∧
    lower r u + lower r u ≤ α*u ∧ α*u ≤ upper rMax v - lower r u := by
  have h1 := min_le_left (u/4) (r*u/8)
  have h2 := min_le_right (u/4) (r*u/8)
  unfold lower upper
  have hra := hα.1
  have har := hα.2
  have hmax := hr.trans_le hrMax
  exact ⟨by linarith, by nlinarith, by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right har hu.le, mul_le_mul_of_nonneg_right hrMax hu.le, mul_lt_mul_of_pos_left hv hmax]⟩

variable {r rMax u v α ν h : ℝ} {c : ℝ × ℝ → ℝ}

theorem stays_in_box (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v)
    {z : PhasePoint 2} (hz : z ∈ closure (slab (u/2) v (lower r u) (upper rMax v))) :
    z ∈ Averaging.box (lower r u) (upper rMax v) := by
  have h := slab_closure hz
  have he := bounds hr hrMax hu hv (show r ∈ Icc r rMax from ⟨le_rfl,by linarith⟩)
  intro j
  fin_cases j
  · exact ⟨he.1.le.trans h.1.1,h.1.2.trans he.2.1.le⟩
  · exact h.2

/-- An initial point on the small branch can be followed to any positive
horizon unless the first action meets an endpoint first. The second
action cannot cause an earlier stop. -/
theorem stopped_arc (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v) (hν : 0 < ν)
    (hc : ContDiff ℝ ∞ c) :
    ∃ δ > 0, ∀ α ∈ Icc r rMax, ∀ h : ℝ, 0 < h → h ≤ δ → ∀ z : PhasePoint 2,
      (z 0).2 = u → (z 1).2 ∈ Ioo (lower r u) (upper rMax v) →
      angleL ν α z = angleRoot c h z → ∀ T : ℝ, 0 < T →
      ∃ (t : ℝ) (y : ℝ → PhasePoint 2), 0 < t ∧ t ≤ T ∧ y 0 = z ∧
        Arc (reduced c ν α h) y t ∧
        (∀ s ∈ Icc 0 t, y s ∈ Averaging.box (lower r u) (upper rMax v)) ∧
        ((y t 0).2 ≤ u/2 ∨ v ≤ (y t 0).2 ∨ t = T) := by
  let lo := lower r u
  let hi := upper rMax v
  let U := slab (u/2) v lo hi
  let S := Icc lo hi ×ˢ Icc lo hi
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨d,hd,fieldreg⟩ := field_bound hs hc
  obtain ⟨M,hm,root⟩ := root_bound lo hi
  have hlo : 0 < lo := lower_pos hr hu
  refine ⟨min d (ν*lo/(M+1)),lt_min hd (by positivity),?_⟩
  intro α hα h hh hδ z hz hy hl T hT
  obtain ⟨d₁,d₂⟩ := le_min_iff.mp hδ
  have hm' : M*h < ν*lo := by linarith [(le_div_iff₀ (by positivity : 0 < M+1)).mp d₂]
  obtain ⟨K,hK,speed⟩ := fieldreg h hh d₁ ν α
  have mem (x : PhasePoint 2) (hx : x ∈ closure U) : actions x ∈ S :=
    ⟨stays_in_box hr hrMax hu hv hx 0,stays_in_box hr hrMax hu hv hx 1⟩
  have hzU : z ∈ U := ⟨⟨by change u/2 < (z 0).2; linarith, hz.trans_lt hv⟩,hy⟩
  obtain ⟨t,y,ht,htT,hz₀,arc,inside,last⟩ := arc_until_exit (H := reduced c ν α h)
    (slab_open _ _ _ _) (fun x hx => (speed x (mem x hx)).2.1) K hK
    (fun x hx => (speed x (mem x hx)).2.2) hzU hT
  refine ⟨t,y,ht,htT,hz₀,arc,fun s hs => stays_in_box hr hrMax hu hv (inside s hs),?_⟩
  rcases last with hout | done
  · have hend : t ∈ Icc 0 t := ⟨ht.le,le_rfl⟩
    have level := level_const arc (fun s hs => (speed (y s) (mem _ (inside s hs))).1) t hend
    rw [hz₀] at level
    change angleL ν α (y t) - angleRoot c h (y t) = angleL ν α z - angleRoot c h z at level
    rw [hl,sub_self,sub_eq_zero] at level
    obtain ⟨rp,rb⟩ := root c h hh _ (stays_in_box hr hrMax hu hv (inside t hend))
    rw [← level,angleL] at rp rb
    by_contra! notend
    obtain ⟨h1,h2,_⟩ := notend
    have upper' : v < hi := (bounds hr hrMax hu hv hα).2.1
    have low' : lo ≤ r*u/8 := min_le_right _ _
    have hi' : 2*rMax*v < hi := by unfold hi upper; linarith
    have h₁ : lo + lo ≤ α * (y t 0).2 := by nlinarith [hα.1]
    have h₂ : α * (y t 0).2 < hi := by nlinarith [hα.1,hα.2]
    apply hout
    refine ⟨⟨h1,h2⟩,?_⟩
    change (y t 1).2 ∈ Ioo lo hi
    have h₃ := (mul_lt_mul_iff_right₀ hν).mp (rb.trans_lt hm')
    have h₄ := pos_of_mul_pos_right rp hν.le
    exact ⟨by linarith,by linarith⟩
  · exact Or.inr (Or.inr done)

end Active
end Elliptic
