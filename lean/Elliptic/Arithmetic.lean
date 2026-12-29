module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Stopped
public import Elliptic.Approx
public import Elliptic.Barrier
public import Elliptic.Energy
@[expose] public section
noncomputable section
namespace Elliptic

/-- Two consecutive numerators cannot both be divisible by a prime. -/
theorem coprime_above {q : ℕ} (hq : q.Prime) {x : ℝ} (hx : 0 < x) :
    ∃ p : ℕ, Nat.Coprime p q ∧ x < p ∧ (p:ℝ) ≤ x+2 := by
  let n := ⌊x⌋₊
  have h1 : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h0 : (n:ℝ) ≤ x := Nat.floor_le hx.le
  by_cases hd : q ∣ n+1
  · have hd' : ¬ q ∣ n+2 := by
      intro h
      have hq1 : q ∣ 1 := (Nat.dvd_add_right hd).mp h
      exact hq.ne_one (Nat.dvd_one.mp hq1)
    refine ⟨n+2,(hq.coprime_iff_not_dvd.mpr hd').symm,?_⟩
    push_cast
    constructor <;> linarith
  · refine ⟨n+1,(hq.coprime_iff_not_dvd.mpr hd).symm,?_⟩
    push_cast
    constructor <;> linarith

theorem tune_ratio {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) (N : ℕ) :
    ∃ (p q : ℕ) (s : ℝ), 0 < p ∧ 0 < q ∧ N ≤ q ∧ Nat.Coprime p q ∧
      0 < s ∧ s < ε ∧ (1+s)*r = (p:ℝ)/q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2/(ε*r))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max N n)
  have hq0 := hprime.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq0
  have hlarge := (div_lt_iff₀ (mul_pos he hr)).mp
    (hn.trans_le (Nat.cast_le.mpr (le_trans (le_max_right N n) hq)))
  obtain ⟨p, hpq, hl, hu⟩ := coprime_above hprime (mul_pos hr hq')
  have hp : (0:ℝ) < p := (mul_pos hr hq').trans hl
  refine ⟨p,q,(p:ℝ)/q/r-1,by exact_mod_cast hp,hq0,(le_max_left _ _).trans hq,hpq,?_,?_,?_⟩
  · apply sub_pos.mpr
    rw [lt_div_iff₀ hr, one_mul,lt_div_iff₀ hq']
    exact hl
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hr,div_lt_iff₀ hq']
    linarith
  · field_simp
    ring

/-- Uniform stopped-orbit estimates are needed for each fixed positive rectangle,
with the threshold allowed to depend on both of its endpoints. -/
def TwoTurns (a : ℝ) (c : Bool) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → ∃ (D : ℝ) (N : ℕ), 0 < D ∧
    ∀ p q : ℕ, 0 < p → 0 < q → N ≤ q → Nat.Coprime p q →
      |a - (p:ℝ)/q| ≤ Real.exp (-(8*D)*q) →
      ∃ A : Stopped 0 (two a c) u v (4+2*a), A.q = q ∧ A.l = Real.exp (-D*q)

/-- Exact resonances in three dimensions keep the third action fixed. -/
def ThreeTurns (a b w : ℝ) (c : Bool) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → ∃ N : ℕ,
    ∀ (p q : ℕ) (s : ℝ), 0 < p → 0 < q → N ≤ q → Nat.Coprime p q →
      0 < s → s < min 1 (|w| * u) → (1+s)*(a/b) = (p:ℝ)/q →
      ∃ A : Stopped 0 (three a b w c) u v (6+4*(a/b)), A.q = q ∧ |w| * act (A.x 0 2) = s

theorem two_excursions {a : ℝ} (ha : 0 < a) (hi : Irrational a) {c : Bool}
    (turns : TwoTurns a c) (he : Exceptional a) : Excursions (two a c) := by
  apply excursions_of_stopped 0 _ (4+2*a) (by positivity)
  intro u v hu huv
  obtain ⟨D,N,hD,estimate⟩ := turns u v hu huv
  obtain ⟨p,q,hp,hq,hN,hcop,hclose⟩ := he.exists_reduced_approx hi ha (8*D) (by positivity) N
  obtain ⟨A,_⟩ := estimate p q hp hq hN hcop hclose
  exact ⟨A⟩

theorem three_excursions {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w ≠ 0) {c : Bool}
    (turns : ThreeTurns a b w c) : Excursions (three a b w c) := by
  apply excursions_of_stopped 0 _ (6+4*(a/b)) (by positivity)
  intro u v hu huv
  obtain ⟨N,estimate⟩ := turns u v hu huv
  obtain ⟨p,q,s,hp,hq,hN,hcop,hs,hs',heq⟩ := tune_ratio (div_pos ha hb)
    (lt_min one_pos (mul_pos (abs_pos.mpr hw) hu)) N
  obtain ⟨A,_⟩ := estimate p q s hp hq hN hcop hs hs' heq
  exact ⟨A⟩

theorem stable_from_returns {a : ℝ} (ha : 0 < a) {c : Bool} (hw : Barriers a c) :
    Stable (two a c) := by
  apply stable_of_barriers ha c hw
  · exact fun arc => arc_energy (fun y => (two_analytic a c y (Set.mem_univ y)).differentiableAt) arc
  · exact fun arc => linear_actions arc

def ExponentialLower (a : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ k : ℤ × ℤ, k ≠ 0 →
    Real.exp (-D * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ≤ |(k.1 : ℝ) * a - k.2|

open Filter in
theorem sharp_of_turns_and_returns {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (c : Bool) (outward : TwoTurns a c) (inward : ExponentialLower a → Barriers a c) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) := by
  rw [← exceptional_iff_limsup_eq_top hi]
  exact criterion a (two a c) (two_excursions ha hi outward) fun hn =>
    stable_from_returns ha (inward (small_divisor_lower_bound_pair hn))

end Elliptic
