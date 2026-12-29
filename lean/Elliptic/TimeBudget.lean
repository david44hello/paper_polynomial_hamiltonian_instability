module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Segment
@[expose] public section
noncomputable section
namespace Elliptic.Averaging

open Set

def Segment.stopped {p q : ℕ} {ν T h l C : ℝ} {d : ℕ} {i : Fin d}
    {H : PhasePoint d → ℝ} {u v K₀ : ℝ} {B : Box p q ν T h l C}
    (a : Segment i H u v K₀ B)
    (hbudget : C*(h*T)*(2+(v-u+1)) ≤ l^2/8)
    (htolerance : C*(h*T)^2 ≤ h*T*l)
    (hmargin : C*(h*T) < u/2)
    (hround : C*(h*T) + h*T*l < 1) :
    Stopped i H u v K₀ := by
  have hb : 0 < h*T := mul_pos B.small (zero_lt_one.trans_le B.period)
  have hbl : 0 < h*T*l := mul_pos hb B.size
  have hm : (⌊a.σ⌋₊ : ℝ) ≤ a.σ := Nat.floor_le a.pos
  have hfrac : a.σ < (⌊a.σ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq : 0 < q := by
    have := B.hq
    omega
  have hend : a.σ ∈ Icc 0 a.σ := right_mem_Icc.mpr a.pos
  have hfloor (t : ℝ) (ht : t ∈ Icc 0 a.σ) :
      (⌊t⌋₊ : ℝ) ∈ Icc 0 a.σ :=
    ⟨Nat.cast_nonneg _, (Nat.floor_le ht.1).trans ht.2⟩
  have hblock (j : ℕ) (hj : j < ⌊a.σ⌋₊) :
      (j : ℝ) ∈ Icc 0 a.σ ∧ (j : ℝ) + 1 ∈ Icc 0 a.σ := by
    have hnext : (j : ℝ) + 1 ≤ a.σ := by
      simpa using (Nat.cast_le.mpr (show j+1 ≤ ⌊a.σ⌋₊ from hj)).trans hm
    exact ⟨⟨Nat.cast_nonneg _, by linarith⟩, ⟨by positivity, hnext⟩⟩
  have hW (t : ℝ) (ht : t ∈ Icc 0 a.σ) :
      W p q ν (a.y t) =
        average (amp p q (a.y t)) (Real.cos (ψ p q (a.y t))) :=
    W_eq B.hp hq B.cop B.freq (B.actpos _ (a.inside t ht))
  exact {
    x := a.x
    τ := a.τ
    T := a.σ
    m := ⌊a.σ⌋₊
    q := q
    A := fun t => amp p q (a.y t)
    c := fun t => Real.cos (ψ p q (a.y t))
    s := fun t => Real.sin (ψ p q (a.y t))
    l := l
    b := h*T
    e₀ := C*(h*T)
    e₁ := C*(h*T)
    e₂ := C*(h*T)^2
    start := a.start
    time := a.time
    arc := a.arc
    initial := a.initial
    first := a.first
    blocks := hm
    frac := hfrac
    freq := B.hq
    small := B.size
    step := hb
    budget := Scales.budget hb B.size B.upper B.cost.le hbudget
      ((mul_le_mul_of_nonneg_right hm hbl.le).trans a.limit)
    cost := mul_nonneg B.cost.le (sq_nonneg _)
    tolerance := htolerance
    margin := hmargin
    amplitude := fun t ht => B.amplitudes _ (a.inside t ht)
    unit := fun t _ =>
      (add_comm _ _).trans (Real.sin_sq_add_cos_sq (ψ p q (a.y t)))
    sign := a.sign
    cont := (Real.continuous_sin.comp (phase_continuous p q)).comp_continuousOn a.cont
    initAvg := by
      have he := a.startMean
      rw [hW 0 (left_mem_Icc.mpr a.pos)] at he
      exact he
    drift := by
      intro j hj
      obtain ⟨hj₀, hj₁⟩ := hblock j hj
      have he := (a.full_bound j hj).1
      rw [hW _ hj₁, hW _ hj₀] at he
      exact he
    partialAvg := by
      intro t ht
      have he := (a.partial_bound t ht).1
      rw [hW t ht, hW _ (hfloor t ht)] at he
      exact he
    increment := by
      intro j hj
      obtain ⟨hj₀, hj₁⟩ := hblock j hj
      rw [a.action _ hj₁, a.action _ hj₀]
      exact (a.full_bound j hj).2
    partialAct := by
      rw [a.action _ hend, a.action _ (hfloor _ hend)]
      exact (a.partial_bound _ hend).2
    stop := by
      rw [a.action _ hend]
      rcases a.stop with hlo | hhi | htime
      · exact Or.inl hlo
      · exact Or.inr (Or.inl hhi)
      · refine Or.inr (Or.inr ?_)
        have hlt := mul_lt_mul_of_pos_right hfrac hbl
        rw [add_mul, one_mul] at hlt
        linarith only [htime, hlt, hround]
  }

end Elliptic.Averaging