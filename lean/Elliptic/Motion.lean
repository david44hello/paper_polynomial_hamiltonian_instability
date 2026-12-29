module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.TimeBudget
public import Elliptic.MeanField
@[expose] public section
noncomputable section
namespace Elliptic

namespace Averaging
open Set

/-- One bound for the partial and full blocks and the Taylor errors. -/
def cost (M R I : ℝ) : ℝ :=
  1 + I + (M+R) + M*(M+R) + (M*(M+R)/2+R) +
    (M/2*(M+R)^2 + M*(M*(M+R)/2+R))

theorem cost_bounds {M R I : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ R) (hi : 0 ≤ I) :
    0 < cost M R I ∧ I ≤ cost M R I ∧ M+R ≤ cost M R I ∧
      M*(M+R) ≤ cost M R I ∧ M*(M+R)/2+R ≤ cost M R I ∧
      M/2*(M+R)^2 + M*(M*(M+R)/2+R) ≤ cost M R I := by
  have h₁ : 0 ≤ M+R := by positivity
  have h₂ : 0 ≤ M*(M+R) := by positivity
  have h₃ : 0 ≤ M*(M+R)/2+R := by positivity
  have h₄ : 0 ≤ M/2*(M+R)^2 + M*(M*(M+R)/2+R) := by positivity
  unfold cost
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

variable {p q : ℕ} {ν h l : ℝ} {d : ℕ} {i : Fin d} {H : PhasePoint d → ℝ}
  {u v K₀ R I : ℝ} {S : Set (PhasePoint 2)}

/-- The only differential estimates here are local in time. The end time
is in reduced time and is not assumed to be a whole number of turns. -/
structure Motion (i : Fin d) (H : PhasePoint d → ℝ) (u v K₀ : ℝ) (S : Set (PhasePoint 2))
    (p q : ℕ) (ν h l R I : ℝ) where
  y : ℝ → PhasePoint 2
  τ : ℝ → ℝ
  x : ℝ → PhasePoint d
  r : ℝ → PhasePoint 2
  t : ℝ
  pos : 0 ≤ t
  start : τ 0 = 0
  time : 0 < τ t
  arc : Arc H x (τ t)
  initial : radiusSq (x 0) ≤ K₀*u
  first : act (x 0 i) = u
  action : ∀ s ∈ Icc 0 t, act (x (τ s) i) = (y s 0).2
  inside : MapsTo y (Icc 0 t) S
  ode : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (h • MeanField.f p q ν s (y s) + r s) (Icc 0 t) s
  rem : ∀ s ∈ Icc 0 t, ‖r s‖ ≤ R * h^2
  sign : Real.sin (ψ p q (y 0)) < 0
  startMean : |W p q ν (y 0) - 1| ≤ I*h
  limit : t*(h*l) ≤ v-u+1
  stop : (y t 0).2 ≤ u/2 ∨ v ≤ (y t 0).2 ∨ v-u+1 ≤ t*(h*l)

variable {M : ℝ} (a : Motion i H u v K₀ S p q ν h l R I)

theorem Motion.block (bounds : MeanField.UniformBounds S M) (convex : Convex ℝ S)
    (hh : h ∈ Icc (0:ℝ) 1) (hr : 0 ≤ R) (hq : 0 < q) (hν : 0 < ν)
    (j : ℕ) (s : ℝ) (hs : 0 ≤ s) (hjt : j * Poisson.period q ν + s ≤ a.t) :
    ∃ r, Block.Bounds (fun z => a.y (j * Poisson.period q ν + z))
      (MeanField.f p q ν) r h s M M R := by
  let f := fun z : ℝ => (j:ℝ) * Poisson.period q ν + z
  have ht := Poisson.period_pos hq hν
  have hmap : MapsTo f (Icc 0 s) (Icc 0 a.t) := by
    intro z hz
    exact ⟨add_nonneg (by positivity) hz.1, (add_le_add_right hz.2 _).trans hjt⟩
  refine ⟨a.r ∘ f,?_⟩
  refine bounds.block convex (τ := id) continuous_id hs (fun _ hz => a.inside (hmap hz)) hh hr ?_
    (fun z hz => a.rem _ (hmap hz))
  intro z hz
  have hd : HasDerivAt f 1 z := (hasDerivAt_id' z).const_add _
  have hsol := (a.ode _ (hmap hz)).scomp z hd.hasDerivWithinAt hmap
  have heq := (MeanField.periodic_f p (a.y (f z)) hq hν).nsmul j z
  rw [nsmul_eq_mul, add_comm] at heq
  change MeanField.f p q ν (f z) (a.y (f z)) = _ at heq
  rw [heq,one_smul] at hsol
  exact hsol

theorem Motion.stopped (bounds : MeanField.UniformBounds S M) (convex : Convex ℝ S)
    (hact : ∀ y ∈ S, ∀ j, 0 ≤ (y j).2)
    (hr : 0 ≤ R) (hi : 0 ≤ I) (hp : 0 < p) (hq : 8 ≤ q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (hT : 1 ≤ Poisson.period q ν)
    (hh : 0 < h) (hh' : h ≤ 1) (hl : 0 < l) (hl' : l ≤ 1)
    (hamp : ∀ y ∈ S, l ≤ amp p q y ∧ amp p q y ≤ 1/4)
    (budget : cost M R I*(h*Poisson.period q ν)*(2+(v-u+1)) ≤ l^2/8)
    (tol : cost M R I*(h*Poisson.period q ν)^2 ≤ h*Poisson.period q ν*l)
    (margin : cost M R I*(h*Poisson.period q ν) < u/2)
    (rounding : cost M R I*(h*Poisson.period q ν) + h*Poisson.period q ν*l < 1) :
    ∃ A : Stopped i H u v K₀, A.q = q ∧ A.l = l ∧ A.x = a.x := by
  let T := Poisson.period q ν
  have ht : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨hc,hI,c₁,c₂,c₃,c₄⟩ := cost_bounds bounds.nonneg hr hi
  let B : Box p q ν T h l (cost M R I) :=
    ⟨S,MeanField.f p q ν,M,M,R,M,M,hp,hq,hcop,hν,hT,hh,hl,hl',hc,
      convex,hact,hamp,(fun y _ => MeanField.average_f p q ν y),
      (fun y _ => MeanField.differentiable_W p q ν y),
      (fun y _ => MeanField.differentiable_DW p q ν y),bounds.DW_le p q ν,
      bounds.hessian_le p q ν,bounds.nonneg,c₁,c₂,c₃,c₄⟩
  let σ := a.t/T
  have hs : σ*T = a.t := div_mul_cancel₀ _ ht.ne'
  have hmap : MapsTo (fun s => s*T) (Icc 0 σ) (Icc 0 a.t) := by
    intro s hmem
    exact ⟨mul_nonneg hmem.1 ht.le,(mul_le_mul_of_nonneg_right hmem.2 ht.le).trans_eq hs⟩
  have hcY : ContinuousOn a.y (Icc 0 a.t) := fun t hmem => (a.ode t hmem).continuousWithinAt
  have hlim : σ*(h*T*l) = a.t*(h*l) := by rw [← hs]; ring
  let b : Segment i H u v K₀ B := {
    y := fun s => a.y (s*T)
    τ := fun s => a.τ (s*T)
    x := a.x
    σ := σ
    pos := div_nonneg a.pos ht.le
    start := by simpa using a.start
    time := by simpa only [hs] using a.time
    arc := by simpa only [hs] using a.arc
    initial := a.initial
    first := a.first
    action := fun s hmem => a.action _ (hmap hmem)
    inside := fun s hmem => a.inside (hmap hmem)
    cont := hcY.comp (by fun_prop) hmap
    sign := by simpa using a.sign
    startMean := by
      simp only [zero_mul]
      exact a.startMean.trans ((mul_le_mul_of_nonneg_right hI hh.le).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hh.le hT) hc.le))
    localODE := by
      intro j s hs₀ _ hjs
      have heq (z : ℝ) : ((j:ℝ) + z/T)*T = j*T + z := by rw [add_mul,div_mul_cancel₀ _ ht.ne']
      have hle := (mul_le_mul_of_nonneg_right hjs ht.le).trans_eq hs
      rw [heq] at hle
      have hpce : piece (fun s => a.y (s*T)) T j = fun z => a.y (j*T + z) := by
        funext z
        exact congrArg a.y (heq z)
      rw [hpce]
      exact a.block bounds convex ⟨hh.le,hh'⟩ hr (by omega) hν j s hs₀ hle
    limit := hlim.trans_le a.limit
    stop := by rw [hs,hlim]; exact a.stop
  }
  exact ⟨b.stopped budget tol margin rounding,rfl,rfl,rfl⟩

end Averaging
end Elliptic
