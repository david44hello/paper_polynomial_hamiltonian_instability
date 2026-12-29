module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Averaging
@[expose] public section
noncomputable section
namespace Elliptic

namespace Averaging
open Set

/-- Bounds uniform in the denominator on a fixed convex rectangle. -/
structure Box (p q : ℕ) (ν T h l C : ℝ) where
  S : Set (PhasePoint 2)
  f : ℝ → PhasePoint 2 → PhasePoint 2
  M : ℝ
  L : ℝ
  R : ℝ
  G : ℝ
  K : ℝ
  hp : 0 < p
  hq : 8 ≤ q
  cop : Nat.Coprime p q
  freq : 0 < ν
  period : 1 ≤ T
  small : 0 < h
  size : 0 < l
  upper : l ≤ 1
  cost : 0 < C
  convex : Convex ℝ S
  actpos : ∀ y ∈ S, ∀ j, 0 ≤ (y j).2
  amplitudes : ∀ y ∈ S, l ≤ amp p q y ∧ amp p q y ≤ 1/4
  avg : ∀ y ∈ S, Block.average f T y = -field (W p q ν) y
  smooth : ∀ y ∈ S, DifferentiableAt ℝ (W p q ν) y
  smoothD : ∀ y ∈ S, DifferentiableAt ℝ (fderiv ℝ (W p q ν)) y
  grad : ∀ y ∈ S, ‖fderiv ℝ (W p q ν) y‖ ≤ G
  hessian : ∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ (W p q ν)) y‖ ≤ K
  nonneg : 0 ≤ K
  partCost : M + R ≤ C
  gradCost : G*(M+R) ≤ C
  turnCost : L*(M+R)/2+R ≤ C
  driftCost : K/2*(M+R)^2 + G*(L*(M+R)/2+R) ≤ C

variable {p q : ℕ} {ν T h l C : ℝ}

def piece (y : ℝ → PhasePoint 2) (T : ℝ) (j : ℕ) (s : ℝ) := y (j + s/T)

/-- Physical and rotating-frame paths up to the stopping time σ, in periods.
No accumulated drift or long-time change in action is postulated. -/
structure Segment {d : ℕ} (i : Fin d) (H : PhasePoint d → ℝ) (u v K₀ : ℝ)
    (B : Box p q ν T h l C) where
  y : ℝ → PhasePoint 2
  τ : ℝ → ℝ
  x : ℝ → PhasePoint d
  σ : ℝ
  pos : 0 ≤ σ
  start : τ 0 = 0
  time : 0 < τ σ
  arc : Arc H x (τ σ)
  initial : radiusSq (x 0) ≤ K₀*u
  first : act (x 0 i) = u
  action : ∀ t ∈ Icc 0 σ, act (x (τ t) i) = (y t 0).2
  inside : ∀ t ∈ Icc 0 σ, y t ∈ B.S
  cont : ContinuousOn y (Icc 0 σ)
  sign : Real.sin (ψ p q (y 0)) < 0
  startMean : |W p q ν (y 0) - 1| ≤ C*(h*T)
  localODE : ∀ (j : ℕ) (s : ℝ), 0 ≤ s → s ≤ T → (j:ℝ) + s/T ≤ σ →
    ∃ r, Block.Bounds (piece y T j) B.f r h s B.M B.L B.R
  limit : σ*(h*T*l) ≤ v-u+1
  stop : (y σ 0).2 ≤ u/2 ∨ v ≤ (y σ 0).2 ∨ v-u+1 ≤ σ*(h*T*l)

variable {d : ℕ} {i : Fin d} {H : PhasePoint d → ℝ} {u v K₀ : ℝ}
  {B : Box p q ν T h l C} (a : Segment i H u v K₀ B)

theorem Segment.partial_bound (t : ℝ) (ht : t ∈ Icc 0 a.σ) :
    |W p q ν (a.y t) - W p q ν (a.y ⌊t⌋₊)| ≤ C*(h*T) ∧
    |(a.y t 0).2 - (a.y ⌊t⌋₊ 0).2| ≤ C*(h*T) := by
  have hT := zero_lt_one.trans_le B.period
  let j := ⌊t⌋₊
  let s := (t-j)*T
  have hj : (j:ℝ) ≤ t := Nat.floor_le ht.1
  have hs : 0 ≤ s := mul_nonneg (sub_nonneg.mpr hj) hT.le
  have hs' : s ≤ T := by
    have he : t < (j:ℝ)+1 := Nat.lt_floor_add_one _
    exact mul_le_of_le_one_left hT.le (by linarith)
  have he : (j:ℝ)+s/T = t := by unfold s; field_simp; ring
  obtain ⟨r,b⟩ := a.localODE j s hs hs' (he ▸ ht.2)
  have h0 : piece a.y T j 0 = a.y j := by simp [piece]
  have h1 : piece a.y T j s = a.y t := by unfold piece; rw [he]
  have h0' : a.y j ∈ B.S := a.inside _ ⟨Nat.cast_nonneg _,hj.trans ht.2⟩
  have hb := b.partial_drift (right_mem_Icc.mpr hs) B.convex
    (h0.symm ▸ h0' : piece a.y T j 0 ∈ B.S) (h1.symm ▸ a.inside t ht)
    (fun z hz => (B.smooth z hz).hasFDerivAt.hasFDerivWithinAt) B.grad
  have ha := (coord_bound _).trans (b.displacement (right_mem_Icc.mpr hs))
  rw [h0,h1] at hb ha
  have aux (x : ℝ) (hx : x ≤ C) : x*h*s ≤ C*(h*T) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hx (mul_nonneg B.small.le hs)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' B.small.le) B.cost.le)
  exact ⟨hb.trans (aux _ B.gradCost),ha.trans (aux _ B.partCost)⟩

theorem Segment.full_bound (j : ℕ) (hj : j < ⌊a.σ⌋₊) :
    |W p q ν (a.y (j+1)) - W p q ν (a.y j)| ≤ C*(h*T)^2 ∧
    |(a.y (j+1) 0).2 - (a.y j 0).2 - h*T*q*slope (amp p q (a.y j))
      (Real.cos (ψ p q (a.y j))) (Real.sin (ψ p q (a.y j)))| ≤ C*(h*T)^2 := by
  have ht := zero_lt_one.trans_le B.period
  have ht' : (j:ℝ)+1 ≤ a.σ := by
    simpa using (Nat.cast_le.mpr (show j+1 ≤ ⌊a.σ⌋₊ from hj)).trans (Nat.floor_le a.pos)
  obtain ⟨r,b⟩ := a.localODE j T ht.le le_rfl (by rwa [div_self ht.ne'])
  have h0 : piece a.y T j 0 = a.y j := by simp [piece]
  have h1 : piece a.y T j T = a.y (j+1) := by simp [piece,ht.ne']
  have z0 : piece a.y T j 0 ∈ B.S := by
    rw [h0]
    exact a.inside _ ⟨Nat.cast_nonneg _,by linarith⟩
  have z1 : piece a.y T j T ∈ B.S := by
    rw [h1]
    exact a.inside _ ⟨by positivity,ht'⟩
  have hq : 0 < q := by have := B.hq; omega
  have he := full_turn B.hp hq B.cop B.freq b B.period (B.avg _ z0)
    B.convex z0 z1 (B.actpos _ z0) B.smooth B.smoothD (B.grad _ z0) B.nonneg B.hessian
  rw [h0,h1] at he
  rw [mul_pow, ← mul_assoc]
  exact ⟨he.1.trans (by gcongr; exact B.driftCost),he.2.trans (by gcongr; exact B.turnCost)⟩

end Averaging
end Elliptic
