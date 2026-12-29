module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Slab
public import Elliptic.Initial
@[expose] public section
noncomputable section
namespace Elliptic

namespace Active
open Set Branch Averaging
open scoped ContDiff

structure Prepared (r rMax u v ν α : ℝ) (c : ℝ × ℝ → ℝ) (p q : ℕ) (h l R : ℝ) where
  z : ℝ → PhasePoint 2
  t : ℝ
  err : ℝ → PhasePoint 2
  pos : 0 < t
  reducedArc : Arc (reduced c ν α h) z t
  initial : (z 0 0).2 = u
  second : (z 0 1).2 ≤ α * u
  root : angleL ν α (z 0) = angleRoot c h (z 0)
  actions : ∀ s ∈ Icc 0 t, ∀ i, 0 < (z s i).2
  inside : MapsTo (Rotating.y p q ν z) (Icc 0 t) (box (lower r u) (upper rMax v))
  ode : ∀ s ∈ Icc 0 t, HasDerivWithinAt (Rotating.y p q ν z)
    (h • MeanField.f p q ν s (Rotating.y p q ν z s) + err s) (Icc 0 t) s
  rem : ∀ s ∈ Icc 0 t, ‖err s‖ ≤ R*h^2
  sign : Real.sin (Averaging.ψ p q (z 0)) < 0
  mean : Averaging.W p q ν (z 0) = 1
  limit : t*(h*l) ≤ v-u+1
  stop : (z t 0).2 ≤ u/2 ∨ v ≤ (z t 0).2 ∨ v-u+1 ≤ t*(h*l)

theorem prepare {r rMax u v ν : ℝ} {c : ℝ × ℝ → ℝ}
    (hr : 0 < r) (hrMax : r ≤ rMax) (hu : 0 < u) (hv : u < v) (hν : 0 < ν)
    (hc : ContDiff ℝ ∞ c) (hc0 : ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → 0 ≤ c z) :
    ∃ δ > 0, ∃ R ≥ 0, ∀ α ∈ Icc r rMax, ∀ p q : ℕ, 0 < p → 8 ≤ q → Nat.Coprime p q →
      ∀ h l : ℝ, 0 < h → 0 < l → q*h ≤ δ → |α - (p:ℝ)/q| ≤ h^2 →
      Nonempty (Prepared r rMax u v ν α c p q h l R) := by
  let lo := lower r u
  let hi := upper rMax v
  let S := Icc lo hi ×ˢ Icc lo hi
  have hs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hlo : 0 < lo := lower_pos hr hu
  have hlv := bounds hr hrMax hu hv (show r ∈ Icc r rMax from ⟨le_rfl, by linarith⟩)
  have h₁ : lo < u := hlv.1.trans (half_lt_self hu)
  have h₂ : u < hi := hv.trans hlv.2.1
  have hpos : ∀ z ∈ S, 0 ≤ c z := fun z hz =>
    hc0 z (hlo.le.trans hz.1.1) (hlo.le.trans hz.2.1)
  obtain ⟨d₁,hd₁,init⟩ := Initial.exists_exact hlo h₁ h₂ hν hlo hc.continuous.continuousOn hpos
  obtain ⟨d₂,hd₂,flow⟩ := stopped_arc hr hrMax hu hv hν hc
  obtain ⟨d₃,hd₃,R,hR,rest⟩ := Rotating.exists_remainder hs hc ν
  refine ⟨min d₁ (min d₂ d₃),lt_min hd₁ (lt_min hd₂ hd₃),R,hR,?_⟩
  intro α hα p q hp hq hcop h l hh hl hqh hdet
  have hle : h ≤ q*h := le_mul_of_one_le_left hh.le (by exact_mod_cast (by omega : 1 ≤ q))
  obtain ⟨hδ₁,hδ₂,hδ₃⟩ := (show h ≤ d₁ ∧ h ≤ d₂ ∧ h ≤ d₃ by
    simpa only [le_min_iff] using hle.trans hqh)
  obtain ⟨_,_,ha₁,ha₂⟩ := bounds hr hrMax hu hv hα
  obtain ⟨x,hx,hx₁,hx₂,he,hsg,hmean⟩ :=
    init α ha₁ ha₂ p q hp (by omega) hcop h hh hδ₁
  have hhl := mul_pos hh hl
  have htime : 0 < (v-u+1)/(h*l) := div_pos (by linarith) hhl
  obtain ⟨t,z,ht,ht',hz,arc,inbox,finish⟩ := flow α hα h hh hδ₂ x hx₁ (hx 1) he _ htime
  obtain ⟨err,hode,hrem⟩ := rest p q α h (by rwa [abs_of_pos hh]) hdet z t arc
    (fun s hs => ⟨inbox s hs 0, inbox s hs 1⟩)
  refine ⟨⟨z,t,err,ht,arc,by rwa [hz],by rwa [hz],by rwa [hz],
    fun s hs i => hlo.trans_le (inbox s hs i).1,?_,hode,hrem,by rwa [hz],by rwa [hz],
    (le_div_iff₀ hhl).mp ht',?_⟩⟩
  · intro s hs i
    rw [Rotating.y_snd]
    exact inbox s hs i
  · rcases finish with left | right | time
    · exact Or.inl left
    · exact Or.inr (Or.inl right)
    · exact Or.inr (Or.inr (by rw [time,div_mul_cancel₀ _ hhl.ne']))

variable {r rMax u v ν α h l R : ℝ} {c : ℝ × ℝ → ℝ} {p q : ℕ}

def Prepared.motion (a : Prepared r rMax u v ν α c p q h l R) {n : ℕ} {H : PhasePoint n → ℝ}
    {i : Fin n} {K : ℝ} (x : ℝ → PhasePoint n) (τ : ℝ → ℝ)
    (start : τ 0 = 0) (time : 0 < τ a.t) (arc : Arc H x (τ a.t))
    (ini : radiusSq (x 0) ≤ K*u) (fst : act (x 0 i) = u)
    (link : ∀ s ∈ Icc 0 a.t, act (x (τ s) i) = (a.z s 0).2) :
    Motion i H u v K (box (lower r u) (upper rMax v)) p q ν h l R 0 where
  y := Rotating.y p q ν a.z
  τ := τ
  x := x
  r := a.err
  t := a.t
  pos := a.pos.le
  start := start
  time := time
  arc := arc
  initial := ini
  first := fst
  action := by simpa only [Rotating.y_snd] using link
  inside := a.inside
  ode := a.ode
  rem := a.rem
  sign := by simpa only [Rotating.y_zero] using a.sign
  startMean := by simp [a.mean]
  limit := a.limit
  stop := by simpa only [Rotating.y_snd] using a.stop

end Active
end Elliptic
