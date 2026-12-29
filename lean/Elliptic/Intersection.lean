module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Moser
public import Elliptic.Graph

@[expose] public section
noncomputable section
namespace Elliptic.Moser

open Set MeasureTheory Filter Topology

/-! # Intersection property for the section map in §4

* `smoothIntersects_of_homeomorph` and `smoothIntersects_of_cutoff` are the
  global cylinder criteria. Open `Elliptic.Moser.Cylinder` for the positive
  period instance when using cylinder volume.
* `intersects_of_area` works locally with pullback area and one flux balance.
* `smoothIntersects_of_returnBounds` works entirely on the real strip.
  It uses the Jacobian and two boundary integrals. The more general
  `intersects_of_lift` takes planar area preservation directly.

The geometric argument works for continuous graphs throughout. -/

/-- The action cylinder, with angles in radians. -/
abbrev Cylinder := AddCircle τ × ℝ

namespace Cylinder

scoped instance tauPositive : Fact (0 < τ) := ⟨tau_pos⟩

/-- A closed strip on which the map is defined. -/
def slab (a b : ℝ) : Set Cylinder := univ ×ˢ Icc a b

theorem compact_slab (a b : ℝ) : IsCompact (slab a b) :=
  isCompact_univ.prod isCompact_Icc

/-- Closed lower side of a graph. -/
def below (g : AddCircle τ → ℝ) : Set Cylinder := {p | p.2 ≤ g p.1}

theorem closed_below {g : AddCircle τ → ℝ} (hg : Continuous g) :
    IsClosed (below g) :=
  isClosed_le continuous_snd (hg.comp continuous_fst)

/-- A neighborhood of a point on the graph contains positive area on each side. -/
private theorem both_sides {g : AddCircle τ → ℝ} (hg : Continuous g)
    {x : AddCircle τ} {s : Set Cylinder} (hs : s ∈ 𝓝 (x, g x)) :
    0 < volume (s ∩ below g) ∧ 0 < volume (s \ below g) := by
  have hn : ∀ᶠ y : ℝ in 𝓝 (g x), s ∈ 𝓝 (x, y) := by
    have hv : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
    exact (hv.tendsto _).eventually (eventually_eventually_nhds.mpr hs)
  constructor
  · obtain ⟨y, hy, hlt⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ y in 𝓝[<] (g x), y < g x from self_mem_nhdsWithin)).exists
    apply Measure.measure_pos_of_mem_nhds volume (x := (x,y))
    refine inter_mem hy ?_
    exact ((continuous_snd.continuousAt.eventually_lt (hg.comp continuous_fst).continuousAt
      (show (x,y).2 < g (x,y).1 from hlt))).mono fun _ h => h.le
  · obtain ⟨y, hy, hgt⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ y in 𝓝[>] (g x), g x < y from self_mem_nhdsWithin)).exists
    exact Measure.measure_pos_of_mem_nhds volume
      (inter_mem hy ((closed_below hg).isOpen_compl.mem_nhds (show (x,y) ∉ below g from hgt.not_ge)))

variable {a b u : ℝ} {g : AddCircle τ → ℝ} {F : Cylinder → Cylinder}

/-- At equal areas, neither closed side can be sent strictly into itself.
The comparison is made in the source, so the image curve need not be a graph. -/
private theorem opposite_points (hg : Continuous g) (hint : ∀ x, g x ∈ Ioo a b)
    (hc : ContinuousOn F (slab a b))
    (heq : volume (slab a b ∩ F ⁻¹' below g) = volume (slab a b ∩ below g)) :
    (∃ p ∈ slab a b, p.2 ≤ g p.1 ∧ g (F p).1 ≤ (F p).2) ∧
    (∃ p ∈ slab a b, g p.1 ≤ p.2 ∧ (F p).2 ≤ g (F p).1) := by
  let S := slab a b
  let A := S ∩ below g
  let B := S ∩ F ⁻¹' below g
  let z : Cylinder := (0, g 0)
  have hS : S ∈ 𝓝 z :=
    mem_of_superset ((continuous_snd.continuousAt (x := z)).preimage_mem_nhds
      (Icc_mem_nhds (hint 0).1 (hint 0).2)) fun _ h => ⟨trivial, h⟩
  have hz : z ∈ S := mem_of_mem_nhds hS
  have hK : IsCompact S := compact_slab a b
  have hA : IsClosed A := hK.isClosed.inter (closed_below hg)
  have hB : IsClosed B := hc.preimage_isClosed_of_isClosed hK.isClosed (closed_below hg)
  change volume B = volume A at heq
  constructor
  · by_contra! hn
    have hsub : A ⊆ B := fun p hp => ⟨hp.1, (hn p hp.1 hp.2).le⟩
    have hnull : volume (B \ A) = 0 := by
      rw [measure_sdiff hsub hA.measurableSet.nullMeasurableSet
        (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne), heq, tsub_self]
    have hmem : B ∈ 𝓝 z := by
      have hf := hc.continuousAt hS
      refine inter_mem hS ?_
      exact (hf.snd.eventually_lt (hg.continuousAt.comp hf.fst)
        (hn z hz le_rfl)).mono fun _ h => h.le
    exact (both_sides hg (x := 0) hmem).2.ne'
      (measure_mono_null (t := B \ A) (fun _ h => ⟨h.1, fun ha => h.2 ha.2⟩) hnull)
  · by_contra! hn
    have hsub : B ⊆ A := by
      intro p hp
      exact ⟨hp.1, le_of_not_gt fun h => (hn p hp.1 h.le).not_ge hp.2⟩
    have hnull : volume (A \ B) = 0 := by
      rw [measure_sdiff hsub hB.measurableSet.nullMeasurableSet
        (measure_ne_top_of_subset inter_subset_left hK.measure_lt_top.ne), heq, tsub_self]
    have hmem : S \ B ∈ 𝓝 z :=
      inter_mem hS (hB.isOpen_compl.mem_nhds fun h => (hn z hz le_rfl).not_ge h.2)
    exact (both_sides hg (x := 0) hmem).1.ne'
      (measure_mono_null (t := A \ B) (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩) hnull)

/-- The local geometric argument. The graph is covered by the two compact
images of the closed sides. Each meets the graph by area balance and a
vertical intermediate value argument. Connectedness gives a common point,
whose two preimages agree by injectivity. -/
theorem graph_intersection_of_balance
    (hg : Continuous g) (hint : ∀ x, g x ∈ Ioo a b)
    (hc : ContinuousOn F (slab a b)) (hi : InjOn F (slab a b))
    (hlo : ∀ x, (F (x,a)).2 ≤ g (F (x,a)).1)
    (hhi : ∀ x, g (F (x,b)).1 ≤ (F (x,b)).2)
    (hcover : ∀ x, (x,g x) ∈ F '' slab a b)
    (heq : volume (slab a b ∩ F ⁻¹' below g) = volume (slab a b ∩ below g)) :
    ∃ x, (F (x,g x)).2 = g (F (x,g x)).1 := by
  let S := slab a b
  let L := S ∩ below g
  let U := {p ∈ S | g p.1 ≤ p.2}
  let G := range fun x => (x,g x)
  have hg' : IsPreconnected G := isPreconnected_range (continuous_id.prodMk hg)
  have hk : IsCompact S := compact_slab a b
  have hl : IsClosed (F '' L) :=
    ((hk.inter_right (closed_below hg)).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have hu : IsClosed (F '' U) :=
    ((hk.inter_right (isClosed_le (hg.comp continuous_fst) continuous_snd)).image_of_continuousOn
      (hc.mono inter_subset_left)).isClosed
  have hcov : G ⊆ F '' L ∪ F '' U := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,hp,he⟩ := hcover x
    rcases le_total p.2 (g p.1) with h | h
    · exact Or.inl ⟨p,⟨hp,h⟩,he⟩
    · exact Or.inr ⟨p,⟨hp,h⟩,he⟩
  obtain ⟨⟨p,hp,hpl,hpf⟩, ⟨q,hq,hqu,hqf⟩⟩ := opposite_points hg hint hc heq
  have hL : (G ∩ F '' L).Nonempty := by
    have hm : MapsTo (Prod.mk p.1) (Icc a p.2) S :=
      fun _ ht => ⟨trivial, ht.1, ht.2.trans hp.2.2⟩
    have hv := hc.comp (continuous_const.prodMk continuous_id).continuousOn hm
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr hp.2.1)
      (right_mem_Icc.mpr hp.2.1) hv.snd (hg.comp_continuousOn hv.fst) (hlo p.1) hpf
    exact ⟨F (p.1,t), ⟨_, Prod.ext rfl he.symm⟩, (p.1,t), ⟨hm ht, ht.2.trans hpl⟩, rfl⟩
  have hU : (G ∩ F '' U).Nonempty := by
    have hm : MapsTo (Prod.mk q.1) (Icc q.2 b) S :=
      fun _ ht => ⟨trivial, hq.2.1.trans ht.1, ht.2⟩
    have hv := hc.comp (continuous_const.prodMk continuous_id).continuousOn hm
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr hq.2.2)
      (right_mem_Icc.mpr hq.2.2) hv.snd (hg.comp_continuousOn hv.fst) hqf (hhi q.1)
    exact ⟨F (q.1,t), ⟨_, Prod.ext rfl he.symm⟩, (q.1,t), ⟨hm ht, hqu.trans ht.1⟩, rfl⟩
  obtain ⟨_, ⟨x,rfl⟩, ⟨r,hr,er⟩, ⟨s,hs,es⟩⟩ :=
    isPreconnected_closed_iff.mp hg' _ _ hl hu hcov hL hU
  obtain rfl := hi hr.1 hs.1 (er.trans es.symm)
  have hrg : r.2 = g r.1 := le_antisymm hr.2 hs.2
  exact ⟨r.1, by rw [← hrg, Prod.mk.eta, er]⟩

/-- The open annulus in the cylinder on which graphs will be tested. -/
def window (u : ℝ) : Set Cylinder := {p | p.2 ∈ Ioo u (2*u)}

theorem open_window (u : ℝ) : IsOpen (window u) :=
  isOpen_Ioo.preimage continuous_snd

/-- Test pullback area on measurable subsets of the open window, counting
preimages in the closed strip. Containment is a separate hypothesis in `balance`. -/
def AreaOn (a b u : ℝ) (F : Cylinder → Cylinder) : Prop :=
  ∀ s ⊆ window u, MeasurableSet s → volume (slab a b ∩ F ⁻¹' s) = volume s

/-- A single scalar constraint fixing the vertical flux. -/
def Balanced (a b u : ℝ) (F : Cylinder → Cylinder) : Prop :=
  volume (slab a b ∩ F ⁻¹' {p | p.2 ≤ u}) = volume (slab a u)

theorem AreaOn.covers (h : AreaOn a b u F) (hc : ContinuousOn F (slab a b)) :
    window u ⊆ F '' slab a b := by
  let T := window u \ F '' slab a b
  have ho : IsOpen T := (open_window u).sdiff
    ((compact_slab a b).image_of_continuousOn hc).isClosed
  have he : slab a b ∩ F ⁻¹' T = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun p hp => hp.2.2 ⟨p,hp.1,rfl⟩
  have hn := h T sdiff_subset ho.measurableSet
  rw [he, measure_empty] at hn
  exact fun p hp => by_contra fun hnp => (ho.measure_pos volume ⟨p,hp,hnp⟩).ne hn

/-- Zero flux at one level implies equal subgraph areas at every test graph. -/
theorem AreaOn.balance (h : AreaOn a b u F) (hc : ContinuousOn F (slab a b))
    (hf : Balanced a b u F) (ha : a ≤ u) (hb : 2*u ≤ b)
    (hg : Continuous g) (hg' : ∀ x, g x ∈ Ioo u (2*u)) :
    volume (slab a b ∩ F ⁻¹' below g) = volume (slab a b ∩ below g) := by
  let D : Set Cylinder := {p | p.2 ≤ u}
  let T := below g \ D
  have hD : IsClosed D := isClosed_le continuous_snd continuous_const
  have hT : T ⊆ window u :=
    fun p hp => ⟨lt_of_not_ge hp.2, lt_of_le_of_lt hp.1 (hg' p.1).2⟩
  have hm := h T hT ((closed_below hg).measurableSet.diff hD.measurableSet)
  have he : below g = D ∪ T := by
    have hd : D ⊆ below g := fun p hp => le_trans hp (hg' p.1).1.le
    exact (union_sdiff_cancel hd).symm
  have hlow : slab a b ∩ D = slab a u := by
    have hub := ((hg' 0).1.trans (hg' 0).2).le.trans hb
    exact Set.ext fun p => ⟨fun hp => ⟨trivial,hp.1.2.1,hp.2⟩,
      fun hp => ⟨⟨trivial,hp.2.1,hp.2.2.trans hub⟩,hp.2.2⟩⟩
  have hsub : T ⊆ slab a b := fun p hp =>
    ⟨trivial, ha.trans (hT hp).1.le, (hT hp).2.le.trans hb⟩
  have hd : Disjoint (slab a b ∩ F ⁻¹' D) (slab a b ∩ F ⁻¹' T) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂.2.2 h₁.2
  have hd' : Disjoint (slab a u) T :=
    disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2.2
  change volume (slab a b ∩ F ⁻¹' D) = volume (slab a u) at hf
  rw [he, preimage_union, inter_union_distrib_left, inter_union_distrib_left, hlow,
    inter_eq_self_of_subset_right hsub, measure_union' hd
      (hc.preimage_isClosed_of_isClosed (compact_slab a b).isClosed hD).measurableSet,
    measure_union' hd' (compact_slab a u).isClosed.measurableSet, hf, hm]

/-- An area-preserving embedding of a finite strip with zero flux at one
horizontal circle has the intersection property for every continuous graph
in the window. No control is needed beyond the strip. -/
theorem graph_intersection_of_area (ha : a ≤ u) (hb : 2*u ≤ b)
    (hc : ContinuousOn F (slab a b)) (hi : InjOn F (slab a b))
    (hlo : ∀ x, (F (x,a)).2 ≤ u) (hhi : ∀ x, 2*u ≤ (F (x,b)).2)
    (hm : AreaOn a b u F) (hf : Balanced a b u F)
    (hg : Continuous g) (hg' : ∀ x, g x ∈ Ioo u (2*u)) :
    ∃ x, (F (x,g x)).2 = g (F (x,g x)).1 :=
  graph_intersection_of_balance hg
    (fun x => ⟨ha.trans_lt (hg' x).1, (hg' x).2.trans_le hb⟩) hc hi
    (fun x => (hlo x).trans (hg' _).1.le) (fun x => (hg' _).2.le.trans (hhi x))
    (fun x => hm.covers hc (hg' x)) (hm.balance hc hf ha hb hg hg')

/-- An area-preserving homeomorphism preserving the half-cylinder above
the specified lower boundary meets the graph as stated below. Compactness
supplies the other end of the strip. -/
theorem graph_intersection_of_homeomorph {H : Cylinder ≃ₜ Cylinder}
    (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hside : ∀ p, a ≤ (H p).2 ↔ a ≤ p.2)
    (hg : Continuous g) (hg' : ∀ x, g x ∈ Ioo u (2*u)) :
    ∃ x, (H (x,g x)).2 = g (H (x,g x)).1 := by
  have hu := ((hg' 0).1.trans (hg' 0).2).le
  have hk : IsCompact (H ⁻¹' slab a (2*u)) :=
    H.isCompact_preimage.mpr (compact_slab _ _)
  obtain ⟨c,hc⟩ := hk.bddAbove_image continuous_snd.continuousOn
  let b := max (2*u) c + 1
  have hb : 2*u ≤ b := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hcb : c < b := (le_max_right _ _).trans_lt (lt_add_one _)
  have hbound (p : Cylinder) (hp : H p ∈ slab a (2*u)) : p.2 < b :=
    lt_of_le_of_lt (hc ⟨p,hp,rfl⟩) hcb
  have harea (s : Set Cylinder) (hs : s ⊆ slab a (2*u)) (hm' : MeasurableSet s) :
      volume (slab a b ∩ H ⁻¹' s) = volume s := by
    have he : H ⁻¹' s ⊆ slab a b :=
      fun p hp => ⟨trivial, (hside p).mp (hs hp).2.1, (hbound p (hs hp)).le⟩
    rw [inter_eq_self_of_subset_right he, hm.measure_preimage hm'.nullMeasurableSet]
  have hlo (x : AddCircle τ) : (H (x,a)).2 ≤ u := by
    have ht : Tendsto (fun y => (H (x,y)).2) (𝓝[<] a) (𝓝 (H (x,a)).2) :=
      (H.continuous.comp (continuous_const.prodMk continuous_id)).snd.continuousWithinAt
    apply le_trans _ ha
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (lt_of_not_ge (mt (hside (x,y)).mp (not_le.mpr hy))).le
  have hhi (x : AddCircle τ) : 2*u ≤ (H (x,b)).2 := by
    by_contra! hn
    exact lt_irrefl b (hbound (x,b) ⟨trivial, (hside _).mpr (ha.trans (hu.trans hb)), hn.le⟩)
  refine graph_intersection_of_area ha hb H.continuous.continuousOn H.injective.injOn
    hlo hhi ?_ ?_ hg hg'
  · exact fun s hs => harea s fun _ hp =>
      ⟨trivial, ha.trans (hs hp).1.le, (hs hp).2.le⟩
  · have he : slab a b ∩ H ⁻¹' {p | p.2 ≤ u} = slab a b ∩ H ⁻¹' slab a u :=
      Set.ext fun p => ⟨fun hp => ⟨hp.1,trivial,(hside p).mpr hp.1.2.1,hp.2⟩,
        fun hp => ⟨hp.1,hp.2.2.2⟩⟩
    unfold Balanced
    rw [he]
    exact harea _ (fun _ hp => ⟨trivial,hp.2.1,hp.2.2.trans hu⟩)
      (compact_slab a u).isClosed.measurableSet

/-- Reduction of the angle modulo one turn. -/
def project (p : ℝ × ℝ) : Cylinder := (p.1, p.2)

/-- Agreement of a lift with the map is needed only on the open annulus. -/
def LiftsOn (u : ℝ) (P : SectionMap) (F : Cylinder → Cylinder) : Prop :=
  ∀ p ∈ annulus u, F (project p) = project (P p)

theorem LiftsOn.intersects {P : SectionMap} (hl : LiftsOn u P F)
    (hi : ∀ g : AddCircle τ → ℝ, Continuous g → (∀ x, g x ∈ Ioo u (2*u)) →
      ∃ x, (F (x,g x)).2 = g (F (x,g x)).1) : Intersects (annulus u) P := by
  intro ψ hc hp hψ
  have hg : Continuous hp.lift := by
    rw [← AddCircle.liftIco_eq_periodicLift hp 0]
    exact AddCircle.liftIco_continuous (hp 0).symm hc.continuousOn
  have hb (x : AddCircle τ) : hp.lift x ∈ Ioo u (2*u) := by
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact hψ t
  obtain ⟨x,hx⟩ := hi hp.lift hg hb
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  change (F (project (t,ψ t))).2 = hp.lift (F (project (t,ψ t))).1 at hx
  rw [hl _ (hψ t)] at hx
  exact ⟨t,hx⟩

end Cylinder

open Cylinder

variable {a b u : ℝ} {P : SectionMap} {F : Cylinder → Cylinder}
  {H : Cylinder ≃ₜ Cylinder}

theorem Intersects.smoothIntersects (h : Intersects (annulus u) P) : SmoothIntersects u P :=
  fun ψ hc hp hψ => h ψ hc.continuous hp hψ

/-- Finite-strip criterion. The scalar balance at J = u is independent of
the graph being tested. -/
theorem intersects_of_area (ha : a ≤ u) (hb : 2*u ≤ b)
    (hc : ContinuousOn F (slab a b)) (hi : InjOn F (slab a b))
    (hlo : ∀ x, (F (x,a)).2 ≤ u) (hhi : ∀ x, 2*u ≤ (F (x,b)).2)
    (hm : AreaOn a b u F) (hf : Balanced a b u F) (hl : LiftsOn u P F) :
    Intersects (annulus u) P :=
  hl.intersects fun _ => graph_intersection_of_area ha hb hc hi hlo hhi hm hf

/-- A global area-preserving homeomorphism preserving one lower half-space
has the intersection property for all continuous periodic graphs. -/
theorem intersects_of_homeomorph (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hside : ∀ p, a ≤ (H p).2 ↔ a ≤ p.2) (hl : LiftsOn u P H) :
    Intersects (annulus u) P :=
  hl.intersects fun _ => graph_intersection_of_homeomorph ha hm hside

theorem smoothIntersects_of_homeomorph (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hside : ∀ p, a ≤ (H p).2 ↔ a ≤ p.2) (hl : LiftsOn u P H) :
    SmoothIntersects u P :=
  (intersects_of_homeomorph ha hm hside hl).smoothIntersects

/-- A boundary circle and one point witnessing which side is up suffice.
Fixing the circle alone would allow a reflection in it. -/
theorem Cylinder.side_of_boundary (he : ∀ p, (H p).2 = a ↔ p.2 = a)
    (hz : ∃ p, a < p.2 ∧ a < (H p).2) :
    ∀ p, a ≤ (H p).2 ↔ a ≤ p.2 := by
  obtain ⟨z,hz,hz'⟩ := hz
  have one (K : Cylinder ≃ₜ Cylinder) (hK : ∀ p, (K p).2 = a ↔ p.2 = a)
      (q : Cylinder) (hq : a < q.2) (hq' : a < (K q).2)
      (p : Cylinder) (hp : a ≤ p.2) : a ≤ (K p).2 := by
    rcases hp.eq_or_lt with heq | hlt
    · exact ((hK p).mpr heq.symm).ge
    by_contra! hn
    have hs : IsPreconnected ((univ : Set (AddCircle τ)) ×ˢ Ioi a) :=
      isPreconnected_univ.prod isPreconnected_Ioi
    obtain ⟨r,hr,hr'⟩ := hs.intermediate_value₂
      (show p ∈ _ from ⟨trivial,hlt⟩) (show q ∈ _ from ⟨trivial,hq⟩)
      K.continuous.snd.continuousOn continuousOn_const hn.le hq'.le
    exact (show a < r.2 from hr.2).ne' ((hK r).mp hr')
  have hs (p : Cylinder) : (H.symm p).2 = a ↔ p.2 = a := by
    simpa only [H.apply_symm_apply] using (he (H.symm p)).symm
  intro p
  constructor
  · intro hp
    simpa only [H.symm_apply_apply] using
      one H.symm hs (H z) hz' (by simpa using hz) (H p) hp
  · exact one H he z hz hz' p

theorem smoothIntersects_of_fixed_boundary
    (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hb : ∀ x, H (x,a) = (x,a)) (hz : ∃ p, a < p.2 ∧ a < (H p).2)
    (hl : LiftsOn u P H) : SmoothIntersects u P := by
  refine smoothIntersects_of_homeomorph ha hm (side_of_boundary ?_ hz) hl
  intro p
  constructor
  · intro he
    have hp : H p = H ((H p).1,a) := by rw [hb]; exact Prod.ext rfl he
    exact congrArg Prod.snd (H.injective hp)
  · rintro he
    rw [show p = (p.1,a) from Prod.ext rfl he, hb]

/-- For a cutoff extension equal to the identity below the strip no
additional anchor is needed. -/
theorem smoothIntersects_of_cutoff
    (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hfix : ∀ p, p.2 < a → H p = p) (hl : LiftsOn u P H) :
    SmoothIntersects u P := by
  refine smoothIntersects_of_homeomorph ha hm ?_ hl
  intro p
  constructor
  · intro hp
    by_contra! hn
    rw [hfix p hn] at hp
    exact hn.not_ge hp
  · intro hp
    by_contra! hn
    rw [H.injective (hfix (H p) hn)] at hn
    exact hn.not_ge hp

/-- A cutoff for just one turn suffices for a block of m turns. Agreement
with the lift is required only along the actual intermediate orbits. -/
theorem smoothIntersects_of_cutoff_iterate (m : ℕ)
    (ha : a ≤ u) (hm : MeasurePreserving H volume volume)
    (hfix : ∀ p, p.2 < a → H p = p)
    (hl : ∀ p ∈ annulus u, ∀ j < m,
      H (project (P^[j] p)) = project (P (P^[j] p))) :
    SmoothIntersects u (P^[m]) := by
  have hex (n : ℕ) : ∃ K : Cylinder ≃ₜ Cylinder, ⇑K = H^[n] := by
    induction n with
    | zero => exact ⟨Homeomorph.refl _,rfl⟩
    | succ n ih =>
      obtain ⟨K,hK⟩ := ih
      exact ⟨K.trans H, by rw [Function.iterate_succ', ← hK]; rfl⟩
  obtain ⟨K,hK⟩ := hex m
  refine smoothIntersects_of_cutoff (H := K) ha ?_ ?_ ?_
  · rw [hK]
    exact hm.iterate m
  · intro p hp
    rw [hK]
    exact Function.iterate_fixed (hfix p hp) m
  · intro p hp
    rw [hK]
    suffices ∀ n ≤ m, H^[n] (project p) = project (P^[n] p) from this _ le_rfl
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (Nat.le_of_succ_le hn), hl p hp n hn]

/-! ## A local criterion from action integrals

For an embedding close to an integrable twist we can arrange that the two
horizontal edges have graphical images. Only these two circles are used in
the action identities. All the interior test graphs may fold under F. -/

namespace Cylinder

/-- Closed region between two graphs on the circle. -/
def region (k l : AddCircle τ → ℝ) : Set Cylinder :=
  {p | k p.1 ≤ p.2 ∧ p.2 ≤ l p.1}

variable {k l g : AddCircle τ → ℝ}

theorem volume_region (hk : Continuous k) (hl : Continuous l) (hkl : ∀ x, k x ≤ l x) :
    volume (region k l) = ENNReal.ofReal ((∫ x, l x) - ∫ x, k x) := by
  have hmeas : MeasurableSet (region k l) :=
    ((isClosed_le (hk.comp continuous_fst) continuous_snd).inter (closed_below hl)).measurableSet
  have hki : Integrable k :=
    integrableOn_univ.mp (hk.continuousOn.integrableOn_compact isCompact_univ)
  have hli : Integrable l :=
    integrableOn_univ.mp (hl.continuousOn.integrableOn_compact isCompact_univ)
  change (volume.prod volume) (region k l) = _
  rw [Measure.prod_apply hmeas, ← integral_sub hli hki,
    ofReal_integral_eq_lintegral_ofReal (f := fun x => l x - k x) (hli.sub hki)
      (Eventually.of_forall fun x => sub_nonneg.mpr (hkl x))]
  exact lintegral_congr fun x => Real.volume_Icc (a := k x) (b := l x)

theorem integral_const_action (a : ℝ) : (∫ _x : AddCircle τ, a) = τ * a := by
  rw [integral_const, measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal tau_pos.le,
    smul_eq_mul]

/-- The horizontal circle at J = a is mapped onto the graph k with its
action unchanged. The integral is with respect to Haar measure of mass τ. -/
structure Edge (F : Cylinder → Cylinder) (a : ℝ) (k : AddCircle τ → ℝ) : Prop where
  cont : Continuous k
  onGraph : ∀ x, (F (x,a)).2 = k (F (x,a)).1
  onto : ∀ x, ∃ y, F (y,a) = (x,k x)
  action : (∫ x, k x) = τ * a

/-- Vertical intermediate values prevent the image from leaving the region
between its two boundary graphs. -/
theorem mapsTo_region (hab : a ≤ b) (hc : ContinuousOn F (slab a b))
    (hi : InjOn F (slab a b)) (hk : Edge F a k) (hl : Edge F b l)
    (hkl : ∀ x, k x ≤ l x) : MapsTo F (slab a b) (region k l) := by
  intro p hp
  constructor
  · by_contra! hn
    have hm : MapsTo (Prod.mk p.1) (Icc p.2 b) (slab a b) :=
      fun _ ht => ⟨trivial,hp.2.1.trans ht.1,ht.2⟩
    have hv := hc.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hb : k (F (p.1,b)).1 ≤ (F (p.1,b)).2 := (hkl _).trans_eq (hl.onGraph _).symm
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr hp.2.2)
      (right_mem_Icc.mpr hp.2.2) hv.snd (hk.cont.comp_continuousOn hv.fst) hn.le hb
    obtain ⟨y,hy⟩ := hk.onto (F (p.1,t)).1
    have heq := hi (hm ht) (show (y,a) ∈ slab a b from ⟨trivial,le_rfl,hab⟩)
      (by rw [hy]; exact Prod.ext rfl he)
    have ht' : t = a := congrArg Prod.snd heq
    have hp' : p.2 = a := le_antisymm (ht.1.trans_eq ht') hp.2.1
    exact hn.ne (by rw [show p = (p.1,a) from Prod.ext rfl hp']; exact hk.onGraph _)
  · by_contra! hn
    have hm : MapsTo (Prod.mk p.1) (Icc a p.2) (slab a b) :=
      fun _ ht => ⟨trivial,ht.1,ht.2.trans hp.2.2⟩
    have hv := hc.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have ha : (F (p.1,a)).2 ≤ l (F (p.1,a)).1 := (hk.onGraph _).trans_le (hkl _)
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.mpr hp.2.1)
      (right_mem_Icc.mpr hp.2.1) hv.snd (hl.cont.comp_continuousOn hv.fst) ha hn.le
    obtain ⟨y,hy⟩ := hl.onto (F (p.1,t)).1
    have heq := hi (hm ht) (show (y,b) ∈ slab a b from ⟨trivial,hab,le_rfl⟩)
      (by rw [hy]; exact Prod.ext rfl he)
    have ht' : t = b := congrArg Prod.snd heq
    have hp' : p.2 = b := le_antisymm hp.2.2 (ht'.symm.trans_le ht.2)
    exact hn.ne' (by rw [show p = (p.1,b) from Prod.ext rfl hp']; exact hl.onGraph _)

/-- Genuine area preservation on compact subsets of the source strip. -/
def PreservesArea (a b : ℝ) (F : Cylinder → Cylinder) : Prop :=
  ∀ s ⊆ slab a b, IsCompact s → volume (F '' s) = volume s

theorem graph_intersection_of_edges (ha : a ≤ u) (hb : 2*u ≤ b)
    (hc : ContinuousOn F (slab a b)) (hi : InjOn F (slab a b))
    (hm : PreservesArea a b F) (hk : Edge F a k) (hl : Edge F b l)
    (hlo : ∀ x, k x ≤ u) (hhi : ∀ x, 2*u ≤ l x)
    (hg : Continuous g) (hg' : ∀ x, g x ∈ Ioo u (2*u)) :
    ∃ x, (F (x,g x)).2 = g (F (x,g x)).1 := by
  have hu := ((hg' 0).1.trans (hg' 0).2).le
  have hab := ha.trans (hu.trans hb)
  have hkl (x) := (hlo x).trans (hu.trans (hhi x))
  have hkg (x) := (hlo x).trans (hg' x).1.le
  have hgl (x) := (hg' x).2.le.trans (hhi x)
  let S := slab a b
  let T := F '' S
  have hS := compact_slab a b
  have hT : IsCompact T := hS.image_of_continuousOn hc
  have hsub : T ⊆ region k l := (mapsTo_region hab hc hi hk hl hkl).image_subset
  have hfull : volume (region k l \ T) = 0 := by
    have he : volume (region k l) = volume S := by
      have hs : S = region (fun _ => a) (fun _ => b) :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩
      rw [hs]
      rw [volume_region hk.cont hl.cont hkl,
        volume_region continuous_const continuous_const (fun _ => hab),
        hk.action, hl.action, integral_const_action, integral_const_action]
    rw [measure_sdiff hsub hT.measurableSet.nullMeasurableSet hT.measure_lt_top.ne,
      he, show volume T = volume S from hm S Subset.rfl hS, tsub_self]
  have hcov : window u ⊆ T := by
    have ho := (open_window u).sdiff hT.isClosed
    have ht : window u \ T ⊆ region k l \ T :=
      fun p hp => ⟨⟨(hlo _).trans hp.1.1.le, hp.1.2.le.trans (hhi _)⟩,hp.2⟩
    exact fun p hp => by_contra fun hn =>
      (ho.measure_ne_zero volume ⟨p,hp,hn⟩) (measure_mono_null ht hfull)
  refine graph_intersection_of_balance hg
    (fun x => ⟨ha.trans_lt (hg' x).1, (hg' x).2.trans_le hb⟩) hc hi
    (fun x => (hk.onGraph x).trans_le ((hlo _).trans (hg' _).1.le))
    (fun x => ((hg' _).2.le.trans (hhi _)).trans_eq (hl.onGraph x).symm)
    (fun x => hcov (hg' x)) ?_
  have hK := IsCompact.of_isClosed_subset hS
    (hc.preimage_isClosed_of_isClosed hS.isClosed (closed_below hg)) inter_subset_left
  rw [← hm _ inter_subset_left hK, image_inter_preimage]
  have hs : slab a b ∩ below g = region (fun _ => a) g :=
    Set.ext fun p => ⟨fun hp => ⟨hp.1.2.1,hp.2⟩, fun hp =>
      ⟨⟨trivial,hp.1,hp.2.trans ((hg' _).2.le.trans hb)⟩,hp.2⟩⟩
  have he : volume (T ∩ below g) = volume (region k g) := by
    refine measure_eq_measure_of_null_sdiff ?_ ?_
    · exact fun _ hp => ⟨(hsub hp.1).1,hp.2⟩
    refine measure_mono_null ?_ hfull
    exact fun p hp =>
      ⟨⟨hp.1.1,hp.1.2.trans (hgl _)⟩,fun ht => hp.2 ⟨ht,hp.1.2⟩⟩
  rw [hs, he, volume_region hk.cont hg hkg,
    volume_region continuous_const hg (fun x => ha.trans (hg' x).1.le),
    hk.action, integral_const_action]

private theorem surjective_of_deck {f : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ x, f (x+τ) = f x + τ) : Function.Surjective f := by
  have hp : Function.Periodic (fun x => f x - x) τ :=
    fun x => by dsimp only; rw [hd, add_sub_add_right_eq_sub]
  intro y
  obtain ⟨n,hn,_⟩ := existsUnique_add_zsmul_mem_Ico tau_pos y (f 0)
  have hd0 : f τ = f 0 + τ := by simpa only [zero_add] using hd 0
  obtain ⟨x,hx⟩ := intermediate_value_univ 0 τ hf
    (show y + n • τ ∈ Icc (f 0) (f τ) by rw [hd0]; exact Ico_subset_Icc_self hn)
  have he : f (x - n • τ) - (x - n • τ) = f x - x := hp.sub_zsmul_eq n
  exact ⟨x - n • τ, by rw [hx] at he; linarith⟩

/-- One test of exactness on the horizontal input J = c. C¹ regularity
and strict monotonicity refer only to its lifted output angle. -/
structure ExactEdge (P : SectionMap) (c : ℝ) : Prop where
  regular : ContDiff ℝ 1 (fun x => (P (x,c)).1)
  mono : StrictMono (fun x => (P (x,c)).1)
  action : (∫ x in (0:ℝ)..τ, (P (x,c)).2 * deriv (fun t => (P (t,c)).1) x) = τ * c

/-- A primitive of the action defect on the edge gives the desired
integral as soon as its endpoint values agree. -/
theorem ExactEdge.of_primitive {c : ℝ} {S : ℝ → ℝ}
    (hr : ContDiff ℝ 1 (fun x => (P (x,c)).1))
    (hpos : ∀ x, 0 < deriv (fun t => (P (t,c)).1) x)
    (hc : Continuous (fun x => (P (x,c)).2))
    (hs : S τ = S 0)
    (hder : ∀ x ∈ uIcc (0:ℝ) τ,
      HasDerivAt S ((P (x,c)).2 * deriv (fun t => (P (t,c)).1) x - c) x) :
    ExactEdge P c := by
  refine ⟨hr, strictMono_of_deriv_pos hpos, ?_⟩
  have hInt : IntervalIntegrable (fun x => (P (x,c)).2 * deriv (fun t => (P (t,c)).1) x)
      volume 0 τ :=
    (hc.mul hr.continuous_deriv_one).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (hInt.sub (intervalIntegrable_const (c := c)))
  rw [intervalIntegral.integral_sub hInt intervalIntegrable_const, hs, sub_self,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  exact sub_eq_zero.mp h

/-- Convert the equality of integrals of J dθ on a lifted edge to the
action identity on its image graph. -/
theorem ExactEdge.edge {c : ℝ} (h : ExactEdge P c)
    (hdeck : ∀ x, (P (x+τ,c)).1 = (P (x,c)).1 + τ)
    (hc : Continuous (fun x => F (x,c)))
    (hl : ∀ x, F (project (x,c)) = project (P (x,c))) :
    ∃ k, Edge F c k := by
  let f := fun x => (P (x,c)).1
  let e : ℝ ≃o ℝ := h.mono.orderIsoOfSurjective f (surjective_of_deck h.regular.continuous hdeck)
  have he (x : ℝ) : e x = f x := rfl
  let J := fun x : ℝ => (F (x,c)).2
  have hJ : Continuous J :=
    (hc.comp (AddCircle.continuous_mk' τ)).snd
  let v := J ∘ e.symm
  have hv : Continuous v := hJ.comp e.symm.continuous
  have hp : Function.Periodic v τ := by
    intro x
    have h' : e.symm (x + τ) = e.symm x + τ := by
      apply e.injective
      rw [e.apply_symm_apply, he, show f (e.symm x + τ) = f (e.symm x) + τ from hdeck _,
        ← he, e.apply_symm_apply]
    simp only [v, Function.comp_apply, h', J, AddCircle.coe_add_period]
  let k : AddCircle τ → ℝ := hp.lift
  have hk : Continuous k := by
    unfold k
    rw [← AddCircle.liftIco_eq_periodicLift hp 0]
    exact AddCircle.liftIco_continuous (hp 0).symm hv.continuousOn
  have hvf (x : ℝ) : v (f x) = (P (x,c)).2 := by
    change J (e.symm (e x)) = _
    rw [e.symm_apply_apply]
    exact congrArg Prod.snd (hl x)
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    change (F (project (t,c))).2 = k (F (project (t,c))).1
    rw [hl]
    exact (hvf t).symm
  · intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y,rfl⟩ := surjective_of_deck h.regular.continuous hdeck t
    refine ⟨(y : AddCircle τ), ?_⟩
    rw [show F (y,c) = project (P (y,c)) from hl y]
    exact Prod.ext rfl (hvf y).symm
  · have hder : ∀ x ∈ uIcc (0:ℝ) τ, HasDerivAt f (deriv f x) x :=
      fun x _ => (h.regular.differentiable one_ne_zero x).hasDerivAt
    have hd : f τ = f 0 + τ := by simpa only [zero_add] using hdeck 0
    calc
      (∫ x, k x) = ∫ t in f 0..f 0 + τ, v t :=
        (AddCircle.intervalIntegral_preimage τ (f 0) k).symm
      _ = ∫ t in f 0..f τ, v t := by rw [hd]
      _ = ∫ x in (0:ℝ)..τ, (v ∘ f) x * deriv f x :=
        (intervalIntegral.integral_comp_mul_deriv hder
          h.regular.continuous_deriv_one.continuousOn hv).symm
      _ = τ * c := by
        simp only [Function.comp_apply, hvf]
        exact h.action

end Cylinder

/-- Local exactness criterion. It suffices to preserve area in the closed
strip and the integrals of J dθ on its two edges, with increasing angular
parametrizations on the edges. There is no extension hypothesis. -/
theorem intersects_of_action (ha : a ≤ u) (hb : 2*u ≤ b)
    (hc : ContinuousOn F (slab a b)) (hi : InjOn F (slab a b))
    (hm : PreservesArea a b F)
    (hda : ∀ x, (P (x+τ,a)).1 = (P (x,a)).1 + τ)
    (hdb : ∀ x, (P (x+τ,b)).1 = (P (x,b)).1 + τ)
    (hl : ∀ x J, J ∈ Icc a b → F (project (x,J)) = project (P (x,J)))
    (hlo : ∀ x, (P (x,a)).2 ≤ u) (hhi : ∀ x, 2*u ≤ (P (x,b)).2)
    (hea : ExactEdge P a) (heb : ExactEdge P b) :
    Intersects (annulus u) P := by
  by_cases hu : u ≤ 2*u
  swap
  · intro ψ _ _ hψ
    exact (hu ((hψ 0).1.trans (hψ 0).2).le).elim
  have hab := ha.trans (hu.trans hb)
  have hline (c : ℝ) (h : c ∈ Icc a b) : Continuous (fun x => F (x,c)) :=
    hc.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => ⟨trivial,h⟩)
  have ha' := left_mem_Icc.mpr hab
  have hb' := right_mem_Icc.mpr hab
  obtain ⟨k,hk⟩ := hea.edge hda (hline a ha') (fun x => hl x _ ha')
  obtain ⟨l,hl'⟩ := heb.edge hdb (hline b hb') (fun x => hl x _ hb')
  have hka (x) : k x ≤ u := by
    obtain ⟨y,hy⟩ := hk.onto x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (congrArg Prod.snd (hy.symm.trans (hl t _ ha'))).trans_le (hlo t)
  have hlb (x) : 2*u ≤ l x := by
    obtain ⟨y,hy⟩ := hl'.onto x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (hhi t).trans_eq (congrArg Prod.snd ((hl t _ hb').symm.trans hy))
  have hlift : LiftsOn u P F := fun p hp =>
    hl _ _ ⟨ha.trans hp.1.le,hp.2.le.trans hb⟩
  exact hlift.intersects fun _ => graph_intersection_of_edges ha hb hc hi hm hk hl' hka hlb

/-! ## Passing from a real lift to the measured cylinder -/

namespace Cylinder

theorem openQuotient_project : IsOpenQuotientMap project :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

theorem continuous_project : Continuous project := openQuotient_project.continuous

/-- One fundamental strip, half-open to avoid duplicating the seam. -/
def fundamental (t : ℝ) : Set (ℝ × ℝ) := Ioc t (t + τ) ×ˢ univ

theorem measurable_fundamental (t : ℝ) : MeasurableSet (fundamental t) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem injOn_fundamental (t : ℝ) : InjOn project (fundamental t) := by
  intro p hp q hq h
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ioc hp.1 hq.1).mp (congrArg Prod.fst h))
    (congrArg (fun z : Cylinder => z.2) h)

theorem project_preserving (t : ℝ) :
    MeasurePreserving project (volume.restrict (fundamental t)) volume := by
  have h := (AddCircle.measurePreserving_mk τ t).prod (MeasurePreserving.id (volume : Measure ℝ))
  rw [Measure.restrict_prod_eq_prod_univ] at h
  exact h

theorem volume_project_fundamental {s : Set (ℝ × ℝ)} {t : ℝ}
    (hs : MeasurableSet s) (ht : s ⊆ fundamental t) :
    volume (project '' s) = volume s := by
  have hm := hs.image_of_continuousOn_injOn continuous_project.continuousOn
    ((injOn_fundamental t).mono ht)
  have he : project ⁻¹' (project '' s) ∩ fundamental t = s := by
    ext p
    constructor
    · rintro ⟨⟨q,hq,he⟩,hp⟩
      exact (injOn_fundamental t (ht hq) hp he) ▸ hq
    · exact fun hp => ⟨⟨p,hp,rfl⟩,ht hp⟩
  rw [← (project_preserving t).measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply' (measurable_fundamental t), he]

/-- Area does not depend on the choice of representatives. In particular,
the image of a fundamental strip under the lift may cross any number of seams. -/
theorem volume_project {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hi : InjOn project s) :
    volume (project '' s) = volume s := by
  let A : ℤ → Set (ℝ × ℝ) := fun n => s ∩ fundamental (n • τ)
  have hmem (p : ℝ × ℝ) : ∃! n : ℤ, p ∈ fundamental (n • τ) := by
    simpa only [fundamental, mem_prod, mem_univ, and_true, mem_Ioc, zero_add,
      sub_pos, sub_le_iff_le_add, add_comm τ] using
      existsUnique_sub_zsmul_mem_Ioc tau_pos p.1 0
  have hu : (⋃ n, A n) = s := by
    ext p
    exact ⟨fun h => (mem_iUnion.mp h).elim fun _ hp => hp.1, fun hp =>
      (hmem p).exists.elim fun n hn => mem_iUnion.mpr ⟨n,hp,hn⟩⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun p hp hq => hij ((hmem p).unique hp.2 hq.2)
  have hd' : Pairwise (Function.onFun Disjoint (fun n => project '' A n)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    obtain rfl := hi hq.1 hp.1 he
    exact disjoint_left.mp (hd hij) hp hq
  have hm (n) : MeasurableSet (A n) := hs.inter (measurable_fundamental _)
  have hm' (n) := (hm n).image_of_continuousOn_injOn continuous_project.continuousOn
    (hi.mono inter_subset_left)
  rw [← hu, image_iUnion, measure_iUnion hd' hm', measure_iUnion hd hm]
  exact tsum_congr fun n => volume_project_fundamental (t := n • τ) (hm n) inter_subset_right

/-- Degree-one deck equivariance on the real source strip. -/
def Deck (a b : ℝ) (P : SectionMap) : Prop :=
  ∀ x J, J ∈ Icc a b → P (x+τ,J) = ((P (x,J)).1 + τ, (P (x,J)).2)

/-- A choice of representative. Continuity of the descended map will be
proved using the quotient topology, independently of this choice. -/
def descend (P : SectionMap) (p : Cylinder) : Cylinder :=
  project (P ((AddCircle.equivIoc τ 0 p.1).1, p.2))

theorem Deck.project_eq (hd : Deck a b P) (x J : ℝ) (hJ : J ∈ Icc a b) :
    descend P (project (x,J)) = project (P (x,J)) := by
  have hp : Function.Periodic (fun t => project (P (t,J))) τ := by
    intro t
    simp only [hd t J hJ, project, AddCircle.coe_add_period]
  exact AddCircle.liftIoc_coe_apply_of_periodic hp 0 x

theorem Deck.continuousOn (hd : Deck a b P)
    (hc : ContinuousOn P {p | p.2 ∈ Icc a b}) : ContinuousOn (descend P) (slab a b) := by
  have h : ContinuousOn (descend P ∘ project) (project ⁻¹' slab a b) := by
    apply (continuous_project.comp_continuousOn (hc.mono (t := project ⁻¹' slab a b) fun _ hp => hp.2)).congr
    exact fun p hp => hd.project_eq _ _ hp.2
  rw [continuousOn_iff_continuous_domRestrict,
    ← (openQuotient_project.restrictPreimage _).continuous_comp_iff]
  exact continuousOn_iff_continuous_domRestrict.mp h

theorem Deck.injOn (hd : Deck a b P)
    (hi : InjOn P {p | p.2 ∈ Icc a b}) : InjOn (descend P) (slab a b) := by
  have hinj (x J y K : ℝ) (hj : J ∈ Icc a b) (hk : K ∈ Icc a b)
      (he : project (P (x,J)) = project (P (y,K))) :
      project (x,J) = project (y,K) := by
    have he' : ((P (x,J)).1 : AddCircle τ) = (P (y,K)).1 := congrArg Prod.fst he
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp he')
    have hp : Function.Periodic (fun t => (P (t,J)).1 - t) τ := by
      intro t
      simp only [hd t J hj, add_sub_add_right_eq_sub]
    have hq : Function.Periodic (fun t => (P (t,J)).2) τ :=
      fun t => by simp only [hd t J hj]
    have hm : P (x+n • τ,J) = P (y,K) := by
      apply Prod.ext
      · have hx := hp.zsmul n x
        rw [hn] at hx ⊢
        linarith
      · exact (hq.zsmul n x).trans (congrArg (fun z : Cylinder => z.2) he)
    have heq := hi (show (x+n • τ,J) ∈ _ from hj) (show (y,K) ∈ _ from hk) hm
    rw [← heq]
    refine Prod.ext ?_ rfl
    exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
      ⟨n, by change n • τ = -x + (x + n • τ); abel⟩)
  rintro ⟨p,J⟩ hp ⟨q,K⟩ hq he
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective q
  change descend P (project (x,J)) = descend P (project (y,K)) at he
  rw [hd.project_eq _ _ hp.2, hd.project_eq _ _ hq.2] at he
  exact hinj x J y K hp.2 hq.2 he

/-- Descent of area preservation from the plane. Select one representative
per input, then use injectivity on the cylinder to avoid overlap at output. -/
theorem Deck.preservesArea (hd : Deck a b P)
    (hc : ContinuousOn P {p | p.2 ∈ Icc a b}) (hi : InjOn P {p | p.2 ∈ Icc a b})
    (hm : ∀ s ⊆ {p | p.2 ∈ Icc a b}, MeasurableSet s → volume (P '' s) = volume s) :
    PreservesArea a b (descend P) := by
  intro s hs hks
  let T := fundamental 0 ∩ project ⁻¹' s
  have ht : MeasurableSet T := (measurable_fundamental 0).inter
    (hks.measurableSet.preimage continuous_project.measurable)
  have hsub : T ⊆ {p | p.2 ∈ Icc a b} := fun _ hp => (hs hp.2).2
  have ht' : project '' T = s := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq.2
    · intro hp
      let r := AddCircle.equivIoc τ 0 p.1
      have he : project (r.1,p.2) = p := Prod.ext AddCircle.coe_equivIoc rfl
      exact ⟨(r.1,p.2),⟨⟨r.2,trivial⟩,show project (r.1,p.2) ∈ s by rwa [he]⟩,he⟩
  have hmap : project '' (P '' T) = descend P '' s := by
    rw [← ht', image_image, image_image]
    exact image_congr fun p hp => (hd.project_eq _ _ (hsub hp)).symm
  have hinj : InjOn project (P '' T) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
    have hqp : project p = project q := by
      apply hd.injOn hi (hs hp.2) (hs hq.2)
      exact (hd.project_eq _ _ (hsub hp)).trans (he.trans (hd.project_eq _ _ (hsub hq)).symm)
    exact congrArg P (injOn_fundamental 0 hp.1 hq.1 hqp)
  calc
    volume (descend P '' s) = volume (project '' (P '' T)) := by rw [hmap]
    _ = volume (P '' T) :=
      volume_project (ht.image_of_continuousOn_injOn (hc.mono hsub) (hi.mono hsub)) hinj
    _ = volume T := hm T hsub ht
    _ = volume (project '' T) := (volume_project_fundamental (t := 0) ht inter_subset_left).symm
    _ = volume s := by rw [ht']

/-- The change of variables formula on the plane supplies genuine image area. -/
theorem area_of_det_one {U : Set (ℝ × ℝ)} (hi : InjOn P U)
    (hd : ∀ p ∈ U, (fderiv ℝ P p).det = 1)
    (s : Set (ℝ × ℝ)) (hs : s ⊆ U) (hm : MeasurableSet s) :
    volume (P '' s) = volume s := by
  have hdiff (p) (hp : p ∈ U) : DifferentiableAt ℝ P p := by
    by_contra hn
    have he := hd p hp
    rw [fderiv_zero_of_not_differentiableAt hn] at he
    change LinearMap.det (0 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 at he
    simp at he
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (f' := fderiv ℝ P) hm
    (fun p hp => (hdiff p (hs hp)).hasFDerivAt.hasFDerivWithinAt) (hi.mono hs)]
  refine (setLIntegral_congr_fun hm (g := fun _ => 1) ?_).trans (setLIntegral_one s)
  intro p hp
  simp [hd p (hs hp)]

end Cylinder

/-- A criterion entirely on the real strip. In particular, no cylinder map
or measure-preserving extension needs to be supplied by the caller. -/
theorem intersects_of_lift (ha : a ≤ u) (hb : 2*u ≤ b)
    (hc : ContinuousOn P {p | p.2 ∈ Icc a b}) (hi : InjOn P {p | p.2 ∈ Icc a b})
    (hd : Deck a b P)
    (hm : ∀ s ⊆ {p | p.2 ∈ Icc a b}, MeasurableSet s → volume (P '' s) = volume s)
    (hlo : ∀ x, (P (x,a)).2 ≤ u) (hhi : ∀ x, 2*u ≤ (P (x,b)).2)
    (hea : ExactEdge P a) (heb : ExactEdge P b) :
    Intersects (annulus u) P := by
  by_cases hab : a ≤ b
  · refine intersects_of_action ha hb (hd.continuousOn hc) (hd.injOn hi)
      (hd.preservesArea hc hi hm) ?_ ?_ hd.project_eq hlo hhi hea heb
    · intro x
      rw [hd x a (left_mem_Icc.mpr hab)]
    · intro x
      rw [hd x b (right_mem_Icc.mpr hab)]
  · intro ψ _ _ hψ
    exact (hab (ha.trans (((hψ 0).1.trans (hψ 0).2).le.trans hb))).elim

/-- Specialization to the widened band and displacement estimate of
`Elliptic.ReturnBounds`. The Hamiltonian inputs are a unit Jacobian and
exactness on the two horizontal edges of that band. -/
theorem intersects_of_returnBounds (hu : 0 < u) (hp : Elliptic.ReturnBounds u P)
    (hd : Deck (u/2) (5*u/2) P)
    (hj : ∀ p ∈ Elliptic.band u, (fderiv ℝ P p).det = 1)
    (hea : ExactEdge P (u/2)) (heb : ExactEdge P (5*u/2)) :
    Intersects (annulus u) P := by
  refine intersects_of_lift (a := u/2) (b := 5*u/2) (by linarith) (by linarith)
    hp.continuous hp.injective hd (area_of_det_one hp.injective hj) ?_ ?_ hea heb
  · intro x
    have h := (abs_le.mp (hp.moves (x,u/2) ⟨le_rfl,by dsimp; linarith⟩)).2
    dsimp only at h
    linarith
  · intro x
    have h := (abs_le.mp (hp.moves (x,5*u/2) ⟨by dsimp; linarith,le_rfl⟩)).1
    dsimp only at h
    linarith

theorem smoothIntersects_of_returnBounds (hu : 0 < u) (hp : Elliptic.ReturnBounds u P)
    (hd : Deck (u/2) (5*u/2) P)
    (hj : ∀ p ∈ Elliptic.band u, (fderiv ℝ P p).det = 1)
    (hea : ExactEdge P (u/2)) (heb : ExactEdge P (5*u/2)) :
    SmoothIntersects u P :=
  (intersects_of_returnBounds hu hp hd hj hea heb).smoothIntersects

end Elliptic.Moser
