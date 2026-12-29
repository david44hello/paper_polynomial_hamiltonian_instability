module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Motion
public import Elliptic.Arithmetic
@[expose] public section
noncomputable section
namespace Elliptic

namespace Averaging
open Set

def box (lo hi : ℝ) : Set (PhasePoint 2) :=
  MeanField.rectangle (fun _ => lo) (fun _ => hi)

/-- Choose the rate before taking denominators. The estimate is uniform for
admissible motions on this box, with positive reduced ratios bounded by `P`
and the initial phase and mean conditions of `Motion`. -/
theorem select {lo hi P ν R I δ u v : ℝ} (hl : 0 < lo) (hp : 0 ≤ P)
    (hν : 0 < ν) (hr : 0 ≤ R) (hi₀ : 0 ≤ I) (hδ : 0 < δ) (hu : 0 < u) (hv : u < v) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ ∀ q : ℕ, N ≤ q →
      let l := Real.exp (-D*q)
      let h := l^4
      0 < h ∧ h ≤ 1 ∧ (q:ℝ)*h ≤ δ ∧ 8 ≤ q ∧
      ∀ p : ℕ, 0 < p → Nat.Coprime p q → (p:ℝ)/q ≤ P →
        ∀ {d : ℕ} {i : Fin d} {H : PhasePoint d → ℝ} {K : ℝ}
          (a : Motion i H u v K (box lo hi) p q ν h l R I),
        ∃ A : Stopped i H u v K, A.q = q ∧ A.l = l ∧ A.x = a.x := by
  obtain ⟨D,hD,Q,_,hamp⟩ := Polar.uniform_amplitude_bounds hl hi hp
  obtain ⟨M,hm⟩ := MeanField.uniform_bounds (fun _ => lo) (fun _ => hi)
  have hc := (cost_bounds hm.nonneg hr hi₀).1
  have hF : 0 < 2*Real.pi/ν := by positivity
  obtain ⟨N,hN⟩ := Scales.eventually_small hD hc hF (show 0 < v-u+1 by linarith) hu
  obtain ⟨A,hA⟩ := Scales.decay hD δ⁻¹ (by positivity)
  refine ⟨D,max Q (max N A),hD,fun q hq => ?_⟩
  obtain ⟨hq₀,hq₁,hq₂⟩ := (show Q ≤ q ∧ N ≤ q ∧ A ≤ q by omega)
  have turn := hN q hq₁
  have ht : 2*Real.pi/ν*q = Poisson.period q ν := by unfold Poisson.period; ring
  dsimp only at turn ⊢
  rw [ht] at turn
  obtain ⟨h8,hT,hl₁,budget,tol,margin,rounding⟩ := turn
  have hl₀ := Real.exp_pos (-D*q)
  have he : Real.exp (-D*q)^4 ≤ Real.exp (-D*q)^2 :=
    pow_le_pow_of_le_one hl₀.le hl₁ (by decide)
  have small : (q:ℝ)*Real.exp (-D*q)^4 ≤ δ := by
    refine (mul_le_mul_of_nonneg_left he q.cast_nonneg).trans ?_
    have h := hA q hq₂
    rw [mul_assoc, inv_mul_lt_iff₀ hδ, mul_one] at h
    exact h.le
  refine ⟨by positivity, pow_le_one₀ hl₀.le hl₁,small,h8,?_⟩
  intro p hp₀ hcop hpq d i H K a
  apply a.stopped hm (MeanField.convex_rectangle _ _) _ hr hi₀ hp₀ h8 hcop hν hT
    (by positivity) (pow_le_one₀ hl₀.le hl₁) hl₀ hl₁ _ budget tol margin rounding
  · exact fun y hy j => hl.le.trans (hy j).1
  · exact fun y hy => hamp q hq₀ p hpq _ (hy 0) _ (hy 1) _ _

theorem detuning_eq (D : ℝ) (q : ℕ) :
    Real.exp (-(8*D)*(q:ℝ)) = (Real.exp (-D*q)^4)^2 := by
  rw [← pow_mul, ← Real.exp_natCast_mul]
  congr 1
  norm_num
  ring

/-- Local existence, clock conversion and the equation in the rotating frame
on each fixed box are separated from the long-time drift estimates. -/
def TwoLocal (a : ℝ) (c : Bool) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v →
    ∃ lo hi R I δ : ℝ, 0 < lo ∧ 0 ≤ R ∧ 0 ≤ I ∧ 0 < δ ∧
      ∀ (p q : ℕ) (h l : ℝ), 0 < p → 8 ≤ q → Nat.Coprime p q → 0 < h → h ≤ 1 →
        q*h ≤ δ → 0 < l → |a - (p:ℝ)/q| ≤ h^2 →
        Nonempty (Motion 0 (two a c) u v (4+2*a) (box lo hi) p q 1 h l R I)

theorem two_turns {a : ℝ} {c : Bool} (ha : 0 < a) (hloc : TwoLocal a c) : TwoTurns a c := by
  intro u v hu hv
  obtain ⟨lo,hi,R,I,δ,hlo,hR,hI,hd,loc⟩ := hloc u v hu hv
  obtain ⟨D,N,hD,sel⟩ := select (hi := hi) hlo (show 0 ≤ a+1 by linarith) one_pos hR hI hd hu hv
  refine ⟨D,N,hD,?_⟩
  intro p q hp _ hq hc he
  rw [detuning_eq] at he
  obtain ⟨hh,h₁,hδ,h8,run⟩ := sel q hq
  have hpq : (p:ℝ)/q ≤ a+1 := by nlinarith [(abs_le.mp he).1]
  obtain ⟨m⟩ := loc p q _ _ hp h8 hc hh h₁ hδ (Real.exp_pos (-D*q)) he
  obtain ⟨b,bq,bl,_⟩ := run p hp hc hpq m
  exact ⟨b,bq,bl⟩

def ThreeLocal (a b w : ℝ) (c : Bool) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v →
    ∃ lo hi R I δ : ℝ, 0 < lo ∧ 0 ≤ R ∧ 0 ≤ I ∧ 0 < δ ∧
      ∀ (p q : ℕ) (h l s : ℝ), 0 < p → 8 ≤ q → Nat.Coprime p q → 0 < h → h ≤ 1 →
        q*h ≤ δ → 0 < l → 0 < s → s < min 1 (|w| * u) → (1+s)*(a/b) = (p:ℝ)/q →
        ∃ m : Motion 0 (three a b w c) u v (6+4*(a/b)) (box lo hi) p q b h l R I,
          |w| * act (m.x 0 2) = s

theorem three_turns {a b w : ℝ} {c : Bool} (ha : 0 < a) (hb : 0 < b)
    (hloc : ThreeLocal a b w c) : ThreeTurns a b w c := by
  intro u v hu hv
  obtain ⟨lo,hi,R,I,δ,hlo,hR,hI,hd,loc⟩ := hloc u v hu hv
  obtain ⟨D,N,hD,sel⟩ := select (hi := hi) hlo (show 0 ≤ 2*(a/b) by positivity) hb hR hI hd hu hv
  refine ⟨N,?_⟩
  intro p q s hp _ hq hc hs hs' he
  obtain ⟨hh,h₁,hδ,h8,run⟩ := sel q hq
  have hpq : (p:ℝ)/q ≤ 2*(a/b) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by linarith [(lt_min_iff.mp hs').1]) (by positivity)
  obtain ⟨m,hm⟩ := loc p q _ _ s hp h8 hc hh h₁ hδ (Real.exp_pos (-D*q)) hs hs' he
  obtain ⟨A,bq,_,bx⟩ := run p hp hc hpq m
  exact ⟨A,bq,by rwa [bx]⟩

end Averaging
end Elliptic
