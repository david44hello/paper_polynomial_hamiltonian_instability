module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Expansion
public import Elliptic.Arithmetic
public import Elliptic.Twist
@[expose] public section
noncomputable section
namespace Elliptic

open Set Filter Topology

/-- The angular average and lattice sum on the zero-energy ray. -/
def ray (a : ℝ) (c : Bool) : ℝ → ℝ :=
  Twist.spectralRay a (if c then Twist.completeC a else fun _ _ => 0)

theorem ray_twists {a : ℝ} (ha : 0 < a) (c : Bool) (lower : ExponentialLower a) :
    ∃ ε > 0, ∀ v ∈ Ioo (0:ℝ) ε, deriv (deriv (ray a c)) v ≠ 0 := by
  obtain ⟨D,_,hD⟩ := lower
  have hd : Twist.Denominators a D := by
    apply Twist.Denominators.of_lattice
    intro m n h
    have hne : (m,n) ≠ (0:ℤ × ℤ) := by
      rintro he
      have hm : m = 0 := congrArg Prod.fst he
      have hn : n = 0 := congrArg Prod.snd he
      exact h.elim (· hm) (· hn)
    simpa only [neg_mul] using hD (m,n) hne
  obtain ⟨ε,he,hw⟩ := Twist.spectral_twist_interval ha hd
  refine ⟨ε,he,fun v hv => ?_⟩
  cases c
  · exact (hw v hv.1 hv.2).1
  · exact (hw v hv.1 hv.2).2

/-- The analytic and geometric inputs still needed for the small-energy
section. There is no invariant graph or long-time complex approximation
in these hypotheses. -/
structure SectionData (a : ℝ) (c : Bool) (u : ℝ) where
  v : ℝ
  inner : v ∈ Ioo u (2*u)
  d : ℝ
  r : ℝ
  E : ℝ
  K : ℝ
  B : ℝ
  V : Set ℂ
  Ω : Set (ℂ × ℂ)
  Z : ℂ → ℂ
  S : ℝ → Moser.SectionMap
  A : ℝ → Moser.ComplexMap
  domain : V ∈ 𝓝 (v : ℂ)
  covers : ∀ J ∈ Ioo u (2*u), (J : ℂ) ∈ V
  analytic : AnalyticAt ℂ Z (v : ℂ)
  onRay : ∀ᶠ x : ℝ in 𝓝 v, Z x = ((deriv (ray a c) x : ℝ) : ℂ)
  series : Moser.Expansion a d r E K B V Ω Z S A
  intersects : ∀ᶠ h in 𝓝[≠] 0, Moser.SmoothIntersects u ((S h)^[Moser.turns h])
  real : ∀ᶠ h in 𝓝[≠] 0, ReturnBounds u ((S h)^[Moser.turns h]) ∧
    SamplesOn a (two a c) u h ((S h)^[Moser.turns h])

def SmallSections (a : ℝ) (c : Bool) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ u : ℝ, 0 < u ∧ u < L ∧ Nonempty (SectionData a c u)

theorem barriers_of_sections (moser : Moser.External) {a : ℝ} (ha : 0 < a)
    (c : Bool) (hl : ExponentialLower a) (sections : SmallSections a c) : Barriers a c := by
  obtain ⟨ε,he,htwist⟩ := ray_twists ha c hl
  intro L hL
  obtain ⟨u,hu,hub,⟨s⟩⟩ := sections (min L (ε/2)) (lt_min hL (half_pos he))
  obtain ⟨hul,hue⟩ := lt_min_iff.mp hub
  have ht := htwist s.v ⟨hu.trans s.inner.1, by linarith [s.inner.2]⟩
  have hdr := (differentiableAt_of_deriv_ne_zero ht).hasDerivAt
  obtain ⟨stays,estimate⟩ := s.series.iterates
  obtain ⟨η,hη,hg⟩ := Moser.exists_graph_of_one_turn moser s.inner
    (half_pos s.series.width) s.domain s.covers s.analytic s.onRay hdr ht
    stays s.intersects estimate
  obtain ⟨δ,hδ,hr⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp s.real)
  refine ⟨u,min η δ,hu,hul,lt_min hη hδ,?_⟩
  intro h h0 hh
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp hh
  obtain ⟨hm,hs⟩ := hr (y := h) (by simpa [Real.dist_eq] using hb') h0
  exact ⟨_,hm,hg h (abs_pos.mpr h0) ha',hs⟩

theorem stable_of_sections (moser : Moser.External) {a : ℝ} (ha : 0 < a)
    (c : Bool) (hl : ExponentialLower a) (sections : SmallSections a c) :
    Stable (two a c) :=
  stable_from_returns ha (barriers_of_sections moser ha c hl sections)

open Filter in
theorem sharp_criterion (moser : Moser.External) {a : ℝ}
    (ha : 0 < a) (hi : Irrational a) (c : Bool)
    (turns : TwoTurns a c) (sections : ExponentialLower a → SmallSections a c) :
    (¬ Stable (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) ∧
    (Excursions (two a c) ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤) :=
  sharp_of_turns_and_returns ha hi c turns fun hl =>
    barriers_of_sections moser ha c hl (sections hl)

end Elliptic
