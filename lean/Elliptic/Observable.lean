module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Transfer
public import Elliptic.Sampling
public import Elliptic.ShiftGen

/-!
# The single-valued transformed actions on physical phase space (§4)

Use principal arguments to evaluate the inverse chart. The resulting actions
agree with those on every positive lift in the chart domain, including
when a continuous lift along an arc crosses the argument cut.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Observable

open Ray (State)

variable {a u D R r δ C h : ℝ} {c : Bool} {g : State → State}
variable {x p q : PhasePoint 2}

/-- At positive radius the action is fixed and the two trigonometric
coordinates determine the angle modulo a whole number of turns. -/
theorem polar_period {n : ℕ} {p q : PhasePoint n} (he : polar p = polar q) (i : Fin n)
    (hp : 0 < (p i).2) (hq : 0 < (q i).2) :
    (q i).2 = (p i).2 ∧ ∃ k : ℤ, (q i).1 = (p i).1 + k * Tube.τ := by
  have ha : (q i).2 = (p i).2 := by
    rw [← act_polar i hq.le, ← he, act_polar i hp.le]
  have hi := congrFun he i
  rw [polar_apply, polar_apply, ha] at hi
  unfold Polar.coord at hi
  have hr : √(2 * (p i).2) ≠ 0 := by positivity
  obtain ⟨hc, hs⟩ := Prod.mk.inj hi
  have hcos := mul_left_cancel₀ hr hc
  have hsin := mul_left_cancel₀ (neg_ne_zero.mpr hr) hs
  have hone : Real.cos ((q i).1 - (p i).1) = 1 := by
    rw [Real.cos_sub, hcos, hsin, ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hone
  exact ⟨ha, k, by rw [Tube.τ, hk, add_comm, sub_add_cancel]⟩

/-- The two lifts differ by precisely a translation in the chart lattice. -/
theorem realState_eq_add_shift (he : polar p = polar q)
    (hp : ∀ i, 0 < (p i).2) (hq : ∀ i, 0 < (q i).2) (h : ℝ) :
    ∃ k : ℤ × ℤ, Tube.realState h q = Tube.realState h p + Tube.shift k := by
  obtain ⟨ha, m, hm⟩ := polar_period he 0 (hp 0) (hq 0)
  obtain ⟨hb, n, hn⟩ := polar_period he 1 (hp 1) (hq 1)
  exact ⟨(m, n), by simp [Tube.realState, Tube.shift, Tube.periods, ha, hb, hm, hn]⟩

/-- A representative for evaluation at a single physical point. -/
def principal (x : PhasePoint 2) : PhasePoint 2 := fun i => ((Polar.z (x i)).arg, act (x i))

theorem polar_principal (x : PhasePoint 2) : polar (principal x) = x :=
  funext fun i => Polar.coord_act_arg (x i)

open scoped Classical in
/-- The transformed action, extended by the physical action when the
representative lies outside the domain of the inverse chart. -/
def action (a u δ h : ℝ) (g : State → State) (i : Fin 2) (x : PhasePoint 2) : ℝ :=
  if Tube.realState h (principal x) ∈ Tube.near a u δ then
    (Tube.realPart (g (Tube.realState h (principal x))) i).2
  else act (x i)

private theorem re_sub_le {w : ℂ} {t M : ℝ} (hb : dist w (t : ℂ) ≤ M) :
    |w.re - t| ≤ M := by
  rw [dist_eq_norm] at hb
  simpa only [Complex.sub_re, Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans hb

variable (hc : ShiftGen.Chart a u D R (ShiftGen.oldMap a c) (ShiftGen.oldA a c) g r δ C)
include hc

/-- Both action components have the same bound as the whole inverse chart. -/
theorem inv_action_bound (hn : Tube.realState h p ∈ Tube.near a u δ) (i : Fin 2) :
    |(Tube.realPart (g (Tube.realState h p)) i).2 - (p i).2| ≤ C * |h| := by
  have hd : dist (g (Tube.realState h p)) (Tube.realState h p) ≤ C * |h| := by
    simpa only [Tube.realState, Complex.norm_real, Real.norm_eq_abs] using hc.inv_bound hn
  simp only [Prod.dist_eq, max_le_iff] at hd
  fin_cases i
  · exact re_sub_le hd.2.1.1
  · exact re_sub_le hd.2.1.2

/-- The inverse chart commutes with period translations, which leave its
action components unchanged. No tube hypothesis on the physical point is needed. -/
theorem action_eq (he : polar p = x) (hp : ∀ i, 0 < (p i).2)
    (hn : Tube.realState h p ∈ Tube.near a u δ) (i : Fin 2) :
    (Tube.realPart (g (Tube.realState h p)) i).2 = action a u δ h g i x := by
  have hpos (j : Fin 2) : 0 < (principal x j).2 := by
    change 0 < act (x j)
    rw [← he, act_polar j (hp j).le]
    exact hp j
  obtain ⟨k, hk⟩ := realState_eq_add_shift (he.trans (polar_principal x).symm) hp hpos h
  have hl : Tube.shift k ∈ Tube.lattice := ⟨k, rfl⟩
  have hm : Tube.realState h (principal x) ∈ Tube.near a u δ := by
    rw [hk]
    exact Charts.shift_mem hn hl
  rw [action, ite_eq_left hm, hk, hc.deck _ hn _ hl]
  fin_cases i <;> simp [Tube.realPart, Tube.shift]

/-- The extension keeps the same bound everywhere when the tolerance is nonnegative. -/
theorem action_bound (hb : 0 ≤ C * |h|) (i : Fin 2) (x : PhasePoint 2) :
    |action a u δ h g i x - act (x i)| ≤ C * |h| := by
  unfold action
  split
  next hn => exact inv_action_bound hc hn i
  next => rwa [sub_self, abs_zero]

/-- The two properties used to assemble the observable in
`Sampling.Normalization` from a lifted trajectory. -/
abbrev IsObservable (a u δ C h : ℝ) (g : State → State) (J : PhasePoint 2 → ℝ) : Prop :=
  (∀ x ∈ Sampling.tube a u h, |J x - act (x 0)| ≤ C * |h|) ∧
  (∀ x ∈ Sampling.tube a u h, ∀ p : PhasePoint 2, polar p = x → (∀ i, 0 < (p i).2) →
    Tube.realState h p ∈ Tube.near a u δ →
    (Tube.realPart (g (Tube.realState h p)) 0).2 = J x)

/-- The bare chart structure does not require positive radii or a positive
constant. The sign of the tolerance on a nonempty tube is the exact condition. -/
theorem exists_J_iff (h : ℝ) :
    (∃ J : PhasePoint 2 → ℝ, IsObservable a u δ C h g J) ↔
      ((Sampling.tube a u h).Nonempty → 0 ≤ C * |h|) := by
  constructor
  · rintro ⟨J, hb, _⟩ ⟨x, hx⟩
    exact (abs_nonneg _).trans (hb x hx)
  · intro hb
    exact ⟨action a u δ h g 0, fun x hx => action_bound hc (hb ⟨x, hx⟩) 0 x,
      fun _ _ _ he hp hn => action_eq hc he hp hn 0⟩

/-- Use the bound constant supplied by `ShiftGen.old_inverse` or
`ShiftGen.simultaneous`. No smallness hypothesis on the energy is needed. -/
theorem exists_J (hC : 0 ≤ C) (h : ℝ) :
    ∃ J : PhasePoint 2 → ℝ, IsObservable a u δ C h g J :=
  (exists_J_iff hc h).mpr fun _ => mul_nonneg hC (abs_nonneg h)

/-- Even one input to the inverse chart at energy `h` guarantees the bound
for the observable on the entire physical tube at that energy. -/
theorem exists_J_of_near (hn : Tube.realState h p ∈ Tube.near a u δ) :
    ∃ J : PhasePoint 2 → ℝ, IsObservable a u δ C h g J :=
  (exists_J_iff hc h).mpr fun _ => (abs_nonneg _).trans (inv_action_bound hc hn 0)

/-- On a genuine inverse tube the bound at a nonzero energy forces the
constant to be nonnegative. The physical point ensures the core is nonempty. -/
theorem nonneg_of_tube (hδ : 0 < δ) (hx : x ∈ Sampling.tube a u h) : 0 ≤ C := by
  have hu : 0 ≤ u := by linarith [hx.1.1, hx.1.2]
  have hu' : u ∈ Set.Icc (u/4) (4*u) := ⟨by linarith, by linarith⟩
  have ht : (0 : ℝ) ∈ Set.Icc 0 Tube.τ := ⟨le_rfl, by unfold Tube.τ; positivity⟩
  let z := Ray.base a (u, 0, 0)
  have hz : z ∈ Tube.core a u :=
    ⟨(↑u, 0, 0), ⟨(u, 0, 0), ⟨hu', ht, ht⟩, by simp⟩, rfl⟩
  let y : State := (((δ/2 : ℝ) : ℂ), z.2)
  have hy : y ∈ Tube.near a u δ := by
    refine Metric.mem_thickening_iff.mpr ⟨z, ⟨z, hz, 0, Tube.lattice.zero_mem, by simp⟩, ?_⟩
    rw [Prod.dist_eq]
    change max (dist ((δ/2 : ℝ) : ℂ) 0) (dist z.2 z.2) < δ
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ), dist_self]
    exact max_lt (half_lt_self hδ) hδ
  apply nonneg_of_mul_nonneg_left (dist_nonneg.trans (hc.inv_bound hy))
  change 0 < ‖((δ/2 : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
  exact half_pos hδ

/-- For positive inverse radius, the chart alone suffices for every real energy. -/
theorem exists_J_of_pos (hδ : 0 < δ) (h : ℝ) :
    ∃ J : PhasePoint 2 → ℝ, IsObservable a u δ C h g J := by
  apply (exists_J_iff hc h).mpr
  rintro ⟨x, hx⟩
  exact mul_nonneg (nonneg_of_tube hc hδ hx) (abs_nonneg h)

end Elliptic.Observable
