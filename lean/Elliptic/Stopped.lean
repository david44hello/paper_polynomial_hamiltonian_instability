module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Basic
public import Elliptic.Phase
@[expose] public section
noncomputable section
namespace Elliptic

def average (A c : ℝ) : ℝ := (1 - A^2) / (1 + A^2 - 2*A*c)

def slope (A c s : ℝ) : ℝ := -4*A*(1-A^2)*s / (1 + A^2 - 2*A*c)^2

/-- Estimates for an orbit stopped at a boundary or at the time limit.
The map τ specifies the start, the physical endpoint and the times used in
the sampled action estimates. The record imposes no monotonicity on τ. -/
structure Stopped {d : ℕ} (i : Fin d) (H : PhasePoint d → ℝ) (u v K : ℝ) where
  x : ℝ → PhasePoint d
  τ : ℝ → ℝ
  T : ℝ
  m : ℕ
  q : ℕ
  A : ℝ → ℝ
  c : ℝ → ℝ
  s : ℝ → ℝ
  l : ℝ
  b : ℝ
  e₀ : ℝ
  e₁ : ℝ
  e₂ : ℝ
  start : τ 0 = 0
  time : 0 < τ T
  arc : Arc H x (τ T)
  initial : radiusSq (x 0) ≤ K*u
  first : act (x 0 i) = u
  blocks : (m : ℝ) ≤ T
  frac : T < (m : ℝ) + 1
  freq : 8 ≤ q
  small : 0 < l
  step : 0 < b
  budget : e₀ + m*e₂ + e₁ ≤ l/8
  cost : 0 ≤ e₂
  tolerance : e₂ ≤ b*l
  margin : e₁ < u/2
  amplitude : ∀ t ∈ Set.Icc 0 T, l ≤ A t ∧ A t ≤ 1/4
  unit : ∀ t ∈ Set.Icc 0 T, c t ^ 2 + s t ^ 2 = 1
  sign : s 0 < 0
  cont : ContinuousOn s (Set.Icc 0 T)
  initAvg : |average (A 0) (c 0) - 1| ≤ e₀
  drift : ∀ j : ℕ, j < m →
    |average (A (j+1)) (c (j+1)) - average (A j) (c j)| ≤ e₂
  partialAvg : ∀ t ∈ Set.Icc 0 T,
    |average (A t) (c t) - average (A ⌊t⌋₊) (c ⌊t⌋₊)| ≤ e₁
  increment : ∀ j : ℕ, j < m →
    |act (x (τ (j+1)) i) - act (x (τ j) i) - b*q*slope (A j) (c j) (s j)| ≤ e₂
  partialAct : |act (x (τ T) i) - act (x (τ m) i)| ≤ e₁
  stop : act (x (τ T) i) ≤ u/2 ∨ v ≤ act (x (τ T) i) ∨ v-u+e₁ ≤ m*(b*l)

namespace Stopped
variable {d : ℕ} {i : Fin d} {H : PhasePoint d → ℝ} {u v K : ℝ} (a : Stopped i H u v K)

theorem tracked : ∀ t ∈ Set.Icc 0 a.T, |average (a.A t) (a.c t) - 1| ≤ a.l/8 := by
  let W := fun t => average (a.A t) (a.c t)
  have full (n : ℕ) (hn : n ≤ a.m) : |W n - 1| ≤ a.e₀ + n*a.e₂ := by
    induction n with
    | zero => simpa [W] using a.initAvg
    | succ n ih =>
      have h := ih (by omega)
      have hd : |W (n+1) - W n| ≤ a.e₂ := a.drift n hn
      push_cast
      linarith [abs_sub_le (W (n+1)) (W n) 1]
  intro t ht
  have hn : ⌊t⌋₊ ≤ a.m := Nat.lt_succ_iff.mp (Nat.floor_lt ht.1 |>.mpr (by
    push_cast
    exact ht.2.trans_lt a.frac))
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) a.cost
  have hm : |W t - W ⌊t⌋₊| ≤ a.e₁ := a.partialAvg t ht
  change |W t - 1| ≤ _
  linarith [abs_sub_le (W t) (W ⌊t⌋₊) 1, full _ hn, a.budget]

theorem hit : v ≤ act (a.x (a.τ a.T) i) := by
  have hp := phase_retention a.T a.l a.A a.c a.s
    ((Nat.cast_nonneg a.m).trans a.blocks) a.small a.cont a.sign a.amplitude a.unit a.tracked
  let I := fun t => act (a.x (a.τ t) i)
  have full (n : ℕ) (hn : n ≤ a.m) : u + n*(a.b*a.l) ≤ I n := by
    induction n with
    | zero => simp [I, a.start, a.first]
    | succ n ih =>
      have h := ih (by omega)
      have ht : (n:ℝ) ∈ Set.Icc 0 a.T :=
        ⟨Nat.cast_nonneg n, (Nat.cast_le.mpr (by omega : n ≤ a.m)).trans a.blocks⟩
      have hs : a.l / 4 ≤ slope (a.A n) (a.c n) (a.s n) := (hp n ht).2
      have hq : (8:ℝ) ≤ a.q := by exact_mod_cast a.freq
      have hmain : 2*(a.b*a.l) ≤ a.b*a.q*slope (a.A n) (a.c n) (a.s n) := by
        calc
          _ = a.b*8*(a.l/4) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hq a.step.le) hs
            (by have := a.small; positivity) (by have := a.step; positivity)
      have hlow : -a.e₂ ≤ I (n+1) - I n - a.b*a.q*slope (a.A n) (a.c n) (a.s n) :=
        (abs_le.mp (a.increment n hn)).1
      push_cast
      linarith [a.tolerance]
  have hpartial : -a.e₁ ≤ I a.T - I a.m := (abs_le.mp a.partialAct).1
  have h := full _ le_rfl
  change v ≤ I a.T
  have hpos : 0 ≤ (a.m:ℝ)*(a.b*a.l) := by
    have := a.small
    have := a.step
    positivity
  have stop : I a.T ≤ u/2 ∨ v ≤ I a.T ∨ v-u+a.e₁ ≤ a.m*(a.b*a.l) := a.stop
  rcases stop with left | hit | elapsed
  · linarith [a.margin]
  · exact hit
  · linarith

end Stopped

theorem excursions_of_stopped {d : ℕ} (i : Fin d) (H : PhasePoint d → ℝ)
    (K : ℝ) (hk : 0 < K)
    (runs : ∀ u v : ℝ, 0 < u → u < v → Nonempty (Stopped i H u v K)) :
    Excursions H := by
  intro ε R hε hR
  let u := ε^2 / (2*K)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨a⟩ := runs u (u+R^2) hu (by nlinarith)
  refine ⟨a.τ a.T,a.x,a.time,a.arc,a.initial.trans_lt ?_,?_⟩
  · have he : K*u = ε^2/2 := by unfold u; field_simp
    rw [he]
    nlinarith
  · have he : 2 * act (a.x (a.τ a.T) i) ≤ radiusSq (a.x (a.τ a.T)) :=
      Finset.single_le_sum (f := fun j => 2 * act (a.x (a.τ a.T) j))
        (fun j _ => mul_nonneg (by norm_num) (act_nonneg _)) (Finset.mem_univ i)
    nlinarith [a.hit]

end Elliptic
