module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Tube
public import Elliptic.Sampling

/-!
# Solved normalized energy on the full angle lift

We solve on one compact angle box and use the uniform uniqueness window to
identify the translated solutions. The cubic coefficients then agree by
cancellation for nonzero energy and continuity at zero. We glue on open
sets before restricting to a smaller closed tube, so all identities hold
as germs, even at the boundary of the tube.

* `exists_graph` uses reality on the real slice. `exists_graph_of_conj`
  takes conjugation equivariance on the full ambient tube.
* For `G : Graph a u ρ c R`, `G.toEnergyGraph` is a
  `Ray.EnergyGraph a c R (Kfull u)`. Its methods include `G.expansion`,
  `G.parameter_deriv` and `G.parameter_error`.
* `wideBand_thickening_mem` gives interior membership for the complex
  section neighborhood at any real second angle.
-/

@[expose] public section
noncomputable section
namespace Elliptic.GlobalGraph

open Set Filter Metric Topology Ray
open scoped ComplexConjugate

variable {a u ρ r : ℝ} {c : Bool} {R : State → ℂ} {p : Point}

/-- Angle translation in the independent variables (h, J, θ). -/
def offset (k : ℤ × ℤ) : Point := (0, 0, Tube.periods k)

/-- All real angle lifts of the compact parameter box. -/
def Kfull (u : ℝ) : Set Parameters :=
  {x | ∃ k, x - (0, Tube.periods k) ∈ Tube.K u}

/-- Conjugation of the energy, the two actions and the two angles. -/
def conjState (z : State) : State :=
  (conj z.1, (conj z.2.1.1, conj z.2.1.2), (conj z.2.2.1, conj z.2.2.2))

theorem offset_add (k l : ℤ × ℤ) : offset (k+l) = offset k + offset l := by
  ext <;> simp [offset, Tube.periods, add_mul]

theorem state_shift (p : Point) (y : ℂ) (k : ℤ × ℤ) :
    state (p + offset k) y = state p y + Tube.shift k := by
  simp [state, offset, Tube.shift]

theorem state_unshift (p : Point) (y : ℂ) (k : ℤ × ℤ) :
    state (p - offset k) y + Tube.shift k = state p y := by
  rw [← state_shift, sub_add_cancel]

theorem tube_shift (hp : p ∈ tube (Kfull u) r) (k : ℤ × ℤ) :
    p + offset k ∈ tube (Kfull u) r := by
  refine ⟨by simpa [offset] using hp.1, ?_⟩
  let f := fun x : Parameters => x + (offset k).2
  have hf : Isometry f := Isometry.of_dist_eq fun x y => dist_add_right x y _
  have hs : f '' Kfull u ⊆ Kfull u := by
    rintro _ ⟨x, ⟨l,hl⟩, rfl⟩
    refine ⟨l+k, ?_⟩
    change x + (offset k).2 - (offset (l+k)).2 ∈ Tube.K u
    rw [offset_add, Prod.snd_add, add_sub_add_right_eq_sub]
    exact hl
  change f p.2 ∈ cthickening r (Kfull u)
  apply cthickening_subset_of_subset r hs
  rw [mem_cthickening_iff, infEDist_image hf]
  exact hp.2

private theorem reduce_angle (t : ℝ) : ∃ m : ℤ, t - m * Tube.τ ∈ Icc 0 Tube.τ := by
  have hτ : 0 < Tube.τ := by unfold Tube.τ; positivity
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico hτ t 0
  rw [zero_add, zsmul_eq_mul] at hm
  exact ⟨m,hm.1,hm.2.le⟩

theorem mem_Kfull {J : ℝ} (hJ : J ∈ Icc (u/4) (4*u)) (θ φ : ℝ) :
    ((J : ℂ), (θ : ℂ), (φ : ℂ)) ∈ Kfull u := by
  obtain ⟨m,hm⟩ := reduce_angle θ
  obtain ⟨n,hn⟩ := reduce_angle φ
  exact ⟨(m,n), (J, θ - m * Tube.τ, φ - n * Tube.τ), ⟨hJ,hm,hn⟩,
    by simp [Tube.periods]⟩

/-- Uniform complex margin, including the ends of the action interval. -/
theorem closedBall_subset_tube {J : ℝ} (hJ : J ∈ Icc (u/4) (4*u)) (θ φ : ℝ) (r : ℝ) :
    closedBall ((0 : ℂ), (J : ℂ), (θ : ℂ), (φ : ℂ)) r ⊆ tube (Kfull u) r := by
  intro p hp
  rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  exact ⟨hp.1, mem_cthickening_of_dist_le _ _ _ _ (mem_Kfull hJ θ φ) hp.2⟩

/-- The same margin at every real time and every point of the wide section band. -/
theorem wideBand_mem (hu : 0 < u) {x : SectionPoint} (hx : x ∈ Sampling.wideBand u)
    (φ : ℝ) {h J θ ψ : ℂ} (hh : ‖h‖ ≤ r) (hJ : dist J (x.2 : ℂ) ≤ r)
    (hθ : dist θ (x.1 : ℂ) ≤ r) (hψ : dist ψ (φ : ℂ) ≤ r) :
    (h,J,θ,ψ) ∈ tube (Kfull u) r := by
  have hj : x.2 ∈ Icc (u/4) (4*u) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply closedBall_subset_tube hj x.1 φ r
  simp only [mem_closedBall, Prod.dist_eq, dist_zero_right, max_le_iff]
  exact ⟨hh,hJ,hθ,hψ⟩

/-- A complex section neighborhood, uniform in the real second angle. The
strict margin gives room to differentiate in every real direction. -/
theorem wideBand_thickening_mem (hu : 0 < u) {z : ℂ × ℂ}
    (hz : z ∈ thickening r (Moser.embed '' Sampling.wideBand u))
    {h : ℂ} (hh : ‖h‖ < r) (φ : ℝ) :
    (h,z.2,z.1,(φ:ℂ)) ∈ interior (tube (Kfull u) r) := by
  obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  have hj : x.2 ∈ Icc (u/4) (4*u) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply interior_mono (closedBall_subset_tube hj x.1 φ r)
  apply ball_subset_interior_closedBall
  rw [Prod.dist_eq,max_lt_iff] at hd
  simp only [mem_ball, Prod.dist_eq, dist_zero_right, dist_self, max_lt_iff]
  exact ⟨hh,hd.2,hd.1,(norm_nonneg _).trans_lt hh⟩

/-- A full-lift graph with the same estimates as the compact-box graph.
Periodicity holds as a germ so that it can also be differentiated. -/
structure Graph (a u ρ : ℝ) (c : Bool) (R : State → ℂ)
    extends EnergyGraph a c R (Kfull u) where
  B : ℝ
  B_nonneg : 0 ≤ B
  domain : ∀ p ∈ tube (Kfull u) r, state p (I₂ p) ∈ Tube.near a u ρ
  window_domain : ∀ p ∈ tube (Kfull u) r, ∀ y, ‖y - ((a:ℂ)*p.2.1 - p.1)‖ < δ →
    state p y ∈ Tube.near a u ρ
  positive : ∀ p ∈ tube (Kfull u) r, 0 < (I₂ p).re
  regular : ∀ p ∈ tube (Kfull u) r, 1/2 < (speed a c R (state p (I₂ p))).re
  speed_bound : ∀ p ∈ tube (Kfull u) r,
    ‖speed a c R (state p (I₂ p)) - 1‖ ≤ B * ‖p.1‖^2
  periodic_germ : ∀ p ∈ tube (Kfull u) r, ∀ k : ℤ × ℤ,
    ∀ᶠ q in 𝓝 p, I₂ (q + offset k) = I₂ q ∧ Q (q + offset k) = Q q
  real : ∀ h J θ φ : ℝ, ((h : ℂ), (J : ℂ), (θ : ℂ), (φ : ℂ)) ∈ tube (Kfull u) r →
    conj (I₂ (h,J,θ,φ)) = I₂ (h,J,θ,φ)

namespace Graph

variable (G : Graph a u ρ c R)

theorem periodic (hp : p ∈ tube (Kfull u) G.r) (k : ℤ × ℤ) :
    G.I₂ (p + offset k) = G.I₂ p :=
  (G.periodic_germ p hp k).self_of_nhds.1

theorem periodic_Q (hp : p ∈ tube (Kfull u) G.r) (k : ℤ × ℤ) :
    G.Q (p + offset k) = G.Q p :=
  (G.periodic_germ p hp k).self_of_nhds.2

theorem periodic_fderiv (hp : p ∈ tube (Kfull u) G.r) (k : ℤ × ℤ) :
    fderiv ℂ G.I₂ (p + offset k) = fderiv ℂ G.I₂ p := by
  rw [← fderiv_comp_add_right]
  exact Filter.EventuallyEq.fderiv_eq ((G.periodic_germ p hp k).mono fun _ h => h.1)

theorem periodic_fderiv_Q (hp : p ∈ tube (Kfull u) G.r) (k : ℤ × ℤ) :
    fderiv ℂ G.Q (p + offset k) = fderiv ℂ G.Q p := by
  rw [← fderiv_comp_add_right]
  exact Filter.EventuallyEq.fderiv_eq ((G.periodic_germ p hp k).mono fun _ h => h.2)

/-- Complex derivatives in real directions are real on the interior real slice. -/
theorem real_fderiv {h J θ φ : ℝ}
    (hp : ((h:ℂ),(J:ℂ),(θ:ℂ),(φ:ℂ)) ∈ interior (tube (Kfull u) G.r))
    (b s t w : ℝ) :
    conj (fderiv ℂ G.I₂ (h,J,θ,φ) (b,s,t,w)) = fderiv ℂ G.I₂ (h,J,θ,φ) (b,s,t,w) := by
  let p : Point := (h,J,θ,φ)
  let v : Point := (b,s,t,w)
  let γ := fun z : ℂ => p + z • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add p
  have h0 : γ 0 = p := by simp [γ]
  have hi : HasDerivAt (G.I₂ ∘ γ) (fderiv ℂ G.I₂ p v) 0 := by
    have hd := (G.analytic p (interior_subset hp)).differentiableAt.hasFDerivAt
    rw [← h0] at hd
    simpa only [h0] using hd.comp_hasDerivAt 0 hγ
  have ht : Tendsto (fun x : ℝ => γ x) (𝓝 0) (𝓝 p) := by
    rw [← h0]
    exact hγ.continuousAt.tendsto.comp (by simpa using Complex.continuous_ofReal.tendsto 0)
  apply Complex.conj_eq_iff_re.mpr
  refine (hi.comp_ofReal.unique (hi.real_of_complex.ofReal_comp.congr_of_eventuallyEq ?_)).symm
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hp)] with x hx
  have he : γ x = ((↑(h+x*b):ℂ),(↑(J+x*s):ℂ),(↑(θ+x*t):ℂ),(↑(φ+x*w):ℂ)) := by
    simp [γ,p,v]
  change G.I₂ (γ x) = ((G.I₂ (γ x)).re : ℂ)
  rw [he] at hx ⊢
  exact (Complex.conj_eq_iff_re.mp (G.real _ _ _ _ hx)).symm

end Graph

/-! ## A compact-box graph with room for all competitors -/

def center (a : ℝ) (p : Point) : ℂ := (a:ℂ)*p.2.1 - p.1

private theorem base_mem (hρ : 0 < ρ) {x : Parameters} (hx : x ∈ Tube.K u) :
    base a x ∈ Tube.near a u ρ :=
  self_subset_thickening hρ _
    ⟨base a x, ⟨x,hx,rfl⟩, 0, Tube.lattice.zero_mem, (add_zero _).symm⟩

/-- The smaller window ensures periodicity is used only where it is assumed,
including when testing another possible root for uniqueness. -/
structure Box (a u ρ : ℝ) (c : Bool) (R : State → ℂ) where
  G : EnergyGraph a c R (Tube.K u)
  s : ℝ
  δ : ℝ
  B : ℝ
  radius : 0 < s
  window : 0 < δ
  smaller : δ ≤ G.δ
  nonneg : 0 ≤ B
  inside : tube (Tube.K u) s ⊆ tube (Tube.K u) G.r
  within : ∀ p ∈ tube (Tube.K u) s, ‖G.I₂ p - center a p‖ < δ
  positive : ∀ p ∈ tube (Tube.K u) s, 0 < (G.I₂ p).re
  room : ∀ p ∈ tube (Tube.K u) s, ∀ y, ‖y - center a p‖ < δ → state p y ∈ Tube.near a u ρ
  regular : ∀ p ∈ tube (Tube.K u) s,
    let z := state p (G.I₂ p)
    z ∈ Tube.near a u ρ ∧ 1/2 < (speed a c R z).re ∧ ‖speed a c R z - 1‖ ≤ B * ‖p.1‖^2
  period : ∀ z ∈ Tube.near a u ρ, ∀ k, energy a c R (z + Tube.shift k) = energy a c R z

private theorem box_exists (ha : 0 < a) (hu : 0 < u) (hρ : 0 < ρ)
    (hZ : ∀ z ∈ Tube.near a u ρ, AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticOnNhd ℂ R (Tube.near a u ρ))
    (hper : ∀ z ∈ Tube.near a u ρ, ∀ k, energy a c R (z + Tube.shift k) = energy a c R z) :
    Nonempty (Box a u ρ c R) := by
  obtain ⟨G,B,hB,hG⟩ := regular_graph_in (a := a) (c := c) (R := R) (Tube.compact_K u)
    (fun _ hx => hZ _ (base_mem hρ hx))
    (fun _ hx => hR _ (base_mem hρ hx))
    (U := Tube.near a u ρ) (fun _ hx => isOpen_thickening.mem_nhds (base_mem hρ hx))
  let δ := min G.δ (ρ/2)
  have hδ : 0 < δ := lt_min G.window (half_pos hρ)
  let P := fun p : Point => p ∈ tube (Tube.K u) G.r ∧
    ‖G.I₂ p - center a p‖ < δ ∧ 0 < (G.I₂ p).re ∧
    state p (center a p) ∈ Tube.near a u (ρ/2)
  have good (x : Parameters) (hx : x ∈ Tube.K u) : ∀ᶠ p in 𝓝 ((0:ℂ),x), P p := by
    have ht := tube_nhds G.radius hx
    have hi := (G.analytic _ (mem_of_mem_nhds ht)).continuousAt
    have he : G.I₂ (0,x) = center a (0,x) := by
      rw [G.expansion (mem_of_mem_nhds ht)]
      simp [center]
    have hj : 0 < x.1.re := by
      obtain ⟨⟨J,θ,φ⟩,h,rfl⟩ := hx
      exact (by positivity : 0 < u/4).trans_le h.1.1
    have hpos : 0 < (G.I₂ (0,x)).re := by
      rw [he]
      simpa [center, Complex.mul_re] using mul_pos ha hj
    have hc : ContinuousAt (center a) ((0:ℂ),x) := by unfold center; fun_prop
    have hs : ContinuousAt (fun p => state p (center a p)) ((0:ℂ),x) := by
      unfold state
      fun_prop
    have hs₀ : state (0,x) (center a (0,x)) ∈ Tube.near a u (ρ/2) := by
      simpa [state,center,base] using base_mem (a := a) (half_pos hρ) hx
    exact (eventually_mem_set.mpr ht).and
      (((hi.sub hc).norm.eventually (gt_mem_nhds (by simpa [he] using hδ))).and
        ((hi.re.eventually (lt_mem_nhds hpos)).and
          (hs.eventually (isOpen_thickening.mem_nhds hs₀))))
  obtain ⟨s,hs,hw⟩ := exists_tube (Tube.compact_K u) good
  refine ⟨G,s,δ,B,hs,hδ,min_le_left _ _,hB,fun _ hp => (hw _ hp).1,
    fun _ hp => (hw _ hp).2.1,fun _ hp => (hw _ hp).2.2.1,?_,
    fun p hp => hG p (hw _ hp).1,hper⟩
  intro p hp y hy
  have hd : dist (state p y) (state p (center a p)) < ρ/2 := by
    have h := hy.trans_le (min_le_right _ _)
    simpa [state,Prod.dist_eq,dist_eq_norm] using h
  obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp (hw p hp).2.2.2
  exact mem_thickening_iff.mpr ⟨z,hz, (dist_triangle _ _ _).trans_lt (by linarith)⟩

/-! ## Agreement on overlapping charts -/

/-- Cancellation on the punctured energy line determines the value at zero. -/
private theorem cancel_cube {F H : Point → ℂ} (hf : ContinuousAt F p) (hg : ContinuousAt H p)
    (he : ∀ᶠ q in 𝓝 p, q.1^3 * F q = q.1^3 * H q) : F p = H p := by
  rcases p with ⟨h,x⟩
  by_cases h0 : h = 0
  · subst h
    have ht : Tendsto (fun t : ℂ => (t,x)) (𝓝[≠] 0) (𝓝 ((0:ℂ),x)) :=
      (show ContinuousAt (fun t : ℂ => (t,x)) 0 by fun_prop).continuousWithinAt
    refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht) ?_
    filter_upwards [ht.eventually he, self_mem_nhdsWithin] with t ht ht0
    exact mul_left_cancel₀ (pow_ne_zero 3 (show t ≠ 0 from ht0)) ht
  exact mul_left_cancel₀ (pow_ne_zero 3 h0) he.self_of_nhds

namespace Box

variable (D : Box a u ρ c R) {k l : ℤ × ℤ}

/-- Use open charts to obtain germ statements on every overlap. -/
private def Valid (p : Point) (k : ℤ × ℤ) : Prop :=
  p - offset k ∈ ball (0 : ℂ) D.s ×ˢ thickening D.s (Tube.K u)

private theorem local_mem (hk : D.Valid p k) : p - offset k ∈ tube (Tube.K u) D.s :=
  ⟨ball_subset_closedBall hk.1, thickening_subset_cthickening _ _ hk.2⟩

private theorem graph_mem (hk : D.Valid p k) : p - offset k ∈ tube (Tube.K u) D.G.r :=
  D.inside (D.local_mem hk)

private theorem persist (hk : D.Valid p k) : ∀ᶠ q in 𝓝 p, D.Valid q k :=
  (continuousAt_id.sub continuousAt_const).eventually
    ((isOpen_ball.prod isOpen_thickening).mem_nhds hk)

private theorem cover (hp : p ∈ tube (Kfull u) (D.s/2)) : ∃ k, D.Valid p k := by
  obtain ⟨x,⟨k,hk⟩,hx⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' D.radius (half_lt_self D.radius) _ hp.2)
  refine ⟨k, ?_, mem_thickening_iff.mpr ⟨x - (offset k).2,hk,?_⟩⟩
  · simpa [offset,mem_ball] using (mem_closedBall.mp hp.1).trans_lt (half_lt_self D.radius)
  · rw [Prod.snd_sub, dist_sub_right]
    exact hx

private theorem center_sub (p : Point) (k : ℤ × ℤ) :
    center a (p - offset k) = center a p := by simp [center,offset]

private theorem chart_within (hk : D.Valid p k) :
    ‖D.G.I₂ (p - offset k) - center a p‖ < D.δ := by
  rw [← center_sub p k]
  exact D.within _ (D.local_mem hk)

private theorem chart_solves (hk : D.Valid p k) :
    energy a c R (state p (D.G.I₂ (p - offset k))) = 0 := by
  have he := D.period _ (D.regular _ (D.local_mem hk)).1 k
  rw [state_unshift] at he
  exact he.trans (D.G.equation (D.graph_mem hk))

private theorem chart_unique (hk : D.Valid p k) {y : ℂ} (hy : ‖y - center a p‖ < D.δ)
    (he : energy a c R (state p y) = 0) : y = D.G.I₂ (p - offset k) := by
  rw [← center_sub p k] at hy
  refine D.G.unique _ (D.graph_mem hk) y (hy.trans_le D.smaller) ?_
  have ht := D.period _ (D.room _ (D.local_mem hk) y hy) k
  rw [state_unshift, he] at ht
  exact ht.symm

private theorem chart_eq (hk : D.Valid p k) (hl : D.Valid p l) :
    D.G.I₂ (p - offset k) = D.G.I₂ (p - offset l) :=
  D.chart_unique hl (D.chart_within hk) (D.chart_solves hk)

private theorem chart_expansion (hk : D.Valid p k) :
    D.G.I₂ (p - offset k) = center a p + p.1^2 * Z₀ a c p.2.1 +
      p.1^3 * D.G.Q (p - offset k) := by
  simpa only [center, offset, Prod.fst_sub, Prod.snd_sub, sub_zero] using
    D.G.expansion (D.graph_mem hk)

private theorem chart_eq_Q (hk : D.Valid p k) (hl : D.Valid p l) :
    D.G.Q (p - offset k) = D.G.Q (p - offset l) := by
  have cont {j} (hj : D.Valid p j) : ContinuousAt (fun q => D.G.Q (q - offset j)) p :=
    (D.G.remainder _ (D.graph_mem hj)).continuousAt.comp (f := fun q => q - offset j)
      (continuousAt_id.sub continuousAt_const)
  refine cancel_cube (cont hk) (cont hl) ?_
  filter_upwards [D.persist hk, D.persist hl] with q hq hq'
  have eq := D.chart_eq hq hq'
  rw [D.chart_expansion hq, D.chart_expansion hq'] at eq
  exact add_left_cancel eq

/-- A representative is chosen independently at each point. Compatibility
on overlaps will make both functions locally equal to any valid branch. -/
private def index (p : Point) : ℤ × ℤ := Classical.epsilon (D.Valid p)

private theorem index_valid (hk : D.Valid p k) : D.Valid p (D.index p) :=
  Classical.epsilon_spec ⟨k,hk⟩

private def solved (p : Point) : ℂ := D.G.I₂ (p - offset (D.index p))

private def coeff (p : Point) : ℂ := D.G.Q (p - offset (D.index p))

private theorem solved_eq (hk : D.Valid p k) : D.solved p = D.G.I₂ (p - offset k) :=
  D.chart_eq (D.index_valid hk) hk

private theorem coeff_eq (hk : D.Valid p k) : D.coeff p = D.G.Q (p - offset k) :=
  D.chart_eq_Q (D.index_valid hk) hk

private theorem solved_germ (hk : D.Valid p k) :
    D.solved =ᶠ[𝓝 p] fun q => D.G.I₂ (q - offset k) :=
  (D.persist hk).mono fun _ h => D.solved_eq h

private theorem coeff_germ (hk : D.Valid p k) :
    D.coeff =ᶠ[𝓝 p] fun q => D.G.Q (q - offset k) :=
  (D.persist hk).mono fun _ h => D.coeff_eq h

private theorem periodic (hp : p ∈ tube (Kfull u) (D.s/2)) (l : ℤ × ℤ) :
    ∀ᶠ q in 𝓝 p, D.solved (q + offset l) = D.solved q ∧ D.coeff (q + offset l) = D.coeff q := by
  obtain ⟨k,hk⟩ := D.cover hp
  filter_upwards [D.persist hk] with q hq
  have he : q + offset l - offset (k+l) = q - offset k := by
    rw [offset_add, add_sub_add_right_eq_sub]
  have hl : D.Valid (q + offset l) (k+l) := by
    unfold Valid
    rw [he]
    exact hq
  rw [D.solved_eq hl, D.coeff_eq hl, D.solved_eq hq, D.coeff_eq hq, he]
  exact ⟨rfl,rfl⟩

private theorem extended_room (hp : p ∈ tube (Kfull u) (D.s/2)) {y : ℂ}
    (hy : ‖y - center a p‖ < D.δ) : state p y ∈ Tube.near a u ρ := by
  obtain ⟨k,hk⟩ := D.cover hp
  rw [← center_sub p k] at hy
  rw [← state_unshift p y k]
  exact Charts.shift_mem (D.room _ (D.local_mem hk) y hy)
    (show Tube.shift k ∈ Tube.lattice from ⟨k,rfl⟩)

include D in
private theorem speed_shift {z : State} (hz : z ∈ Tube.near a u ρ) (k : ℤ × ℤ) :
    speed a c R (z + Tube.shift k) = speed a c R z := by
  have he : (fun w => energy a c R (w + Tube.shift k)) =ᶠ[𝓝 z] energy a c R := by
    filter_upwards [isOpen_thickening.mem_nhds hz] with w hw using D.period w hw k
  unfold speed
  rw [← fderiv_comp_add_right, he.fderiv_eq]

private theorem speed_control (hp : p ∈ tube (Kfull u) (D.s/2)) :
    1/2 < (speed a c R (state p (D.solved p))).re ∧
    ‖speed a c R (state p (D.solved p)) - 1‖ ≤ D.B * ‖p.1‖^2 := by
  obtain ⟨k,hk⟩ := D.cover hp
  have hr := D.regular _ (D.local_mem hk)
  have he := D.speed_shift hr.1 k
  rw [state_unshift] at he
  rw [D.solved_eq hk, he]
  simpa only [offset, Prod.fst_sub, sub_zero] using hr.2

/-- Restrict to half the chart radius, retaining the original bounds on Q
and its full complex derivative. -/
private def glue : EnergyGraph a c R (Kfull u) where
  I₂ := D.solved
  Q := D.coeff
  r := D.s/2
  δ := D.δ
  M := D.G.M
  radius := half_pos D.radius
  window := D.window
  nonneg := D.G.nonneg
  analytic := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    exact ((D.G.analytic _ (D.graph_mem hk)).comp (f := fun q => q - offset k)
      (analyticAt_id.sub analyticAt_const)).congr (D.solved_germ hk).symm
  remainder := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    exact ((D.G.remainder _ (D.graph_mem hk)).comp (f := fun q => q - offset k)
      (analyticAt_id.sub analyticAt_const)).congr (D.coeff_germ hk).symm
  rayAnalytic := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    simpa [offset] using D.G.rayAnalytic _ (D.graph_mem hk)
  within := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    rw [D.solved_eq hk]
    exact D.chart_within hk
  solves := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    filter_upwards [D.persist hk] with q hq
    rw [D.solved_eq hq]
    exact D.chart_solves hq
  series := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    filter_upwards [D.persist hk] with q hq
    rw [D.solved_eq hq, D.coeff_eq hq]
    exact D.chart_expansion hq
  unique := by
    intro p hp y hy he
    obtain ⟨k,hk⟩ := D.cover hp
    rw [D.solved_eq hk]
    exact D.chart_unique hk hy he
  size := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    rw [D.coeff_eq hk]
    exact D.G.size _ (D.graph_mem hk)
  derivative := by
    intro p hp
    obtain ⟨k,hk⟩ := D.cover hp
    rw [(D.coeff_germ hk).fderiv_eq, fderiv_comp_sub]
    exact D.G.derivative _ (D.graph_mem hk)

end Box

/-! ## Reality in the uniqueness disc -/

theorem energy_analyticAt {z : State} (hZ : AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticAt ℂ R z) : AnalyticAt ℂ (energy a c R) z := by
  have hi : AnalyticAt ℂ (fun w : State => w.2.1) z := analyticAt_fst.comp analyticAt_snd
  have hj : AnalyticAt ℂ (fun w : State => w.2.1.1) z := analyticAt_fst.comp hi
  have hy : AnalyticAt ℂ (fun w : State => w.2.1.2) z := analyticAt_snd.comp hi
  exact ((((analyticAt_const.mul hj).sub hy).sub analyticAt_fst).add
    ((analyticAt_fst.pow 2).mul (hZ.comp (f := fun w : State => w.2.1) hi))).add
    ((analyticAt_fst.pow 3).mul hR)

/-- On a disc with real center, reality along the real diameter makes the
conjugate of every zero a zero. -/
private theorem reflect_zero {f : ℂ → ℂ} {x : ℝ} {z : ℂ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (ball (x : ℂ) r))
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → conj (f t) = f t)
    (hz : z ∈ ball (x : ℂ) r) (he : f z = 0) : f (conj z) = 0 := by
  have hg : AnalyticOnNhd ℂ (conj ∘ f ∘ conj) (ball (x : ℂ) r) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro w hw
    have hw' : conj w ∈ ball (x : ℂ) r := by
      simpa only [mem_ball,Complex.dist_conj_comm,Complex.conj_ofReal] using hw
    exact (differentiableAt_conj_conj_iff.mpr (ha _ hw').differentiableAt).differentiableWithinAt
  have ht : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with y hy using by simpa using hy
  have hfreq : ∃ᶠ w in 𝓝[≠] (x:ℂ), (conj ∘ f ∘ conj) w = f w := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually ((eventually_mem_set.mpr (ball_mem_nhds (x:ℂ) hr)).filter_mono
      nhdsWithin_le_nhds)] with t ht'
    simpa using hreal t ht'
  have eq := hg.eqOn_of_preconnected_of_frequently_eq ha (convex_ball _ _).isPreconnected
    (mem_ball_self hr) hfreq hz
  simpa [he] using congrArg (conj : ℂ → ℂ) eq

private theorem Box.real (D : Box a u ρ c R)
    (hZ : ∀ z ∈ Tube.near a u ρ, AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticOnNhd ℂ R (Tube.near a u ρ))
    (hreal : ∀ h J y θ φ : ℝ, state (h,J,θ,φ) y ∈ Tube.near a u ρ →
      conj (energy a c R (state (h,J,θ,φ) y)) = energy a c R (state (h,J,θ,φ) y))
    (h J θ φ : ℝ) (hp : ((h:ℂ),(J:ℂ),(θ:ℂ),(φ:ℂ)) ∈ tube (Kfull u) (D.s/2)) :
    conj (D.solved (h,J,θ,φ)) = D.solved (h,J,θ,φ) := by
  let p : Point := (h,J,θ,φ)
  let f := fun y => energy a c R (state p y)
  let x : ℝ := a*J - h
  have hx : (x : ℂ) = center a p := by simp [x,center,p]
  have room (y : ℂ) (hy : y ∈ ball (x:ℂ) D.δ) : state p y ∈ Tube.near a u ρ := by
    rw [mem_ball,dist_eq_norm,hx] at hy
    exact D.extended_room hp hy
  have ha : AnalyticOnNhd ℂ f (ball (x:ℂ) D.δ) := by
    intro y hy
    have hs : AnalyticAt ℂ (state p) y :=
      analyticAt_const.prod ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)
    exact (energy_analyticAt (hZ _ (room y hy)) (hR _ (room y hy))).comp (f := state p) hs
  have hz : D.solved p ∈ ball (x:ℂ) D.δ := by
    rw [mem_ball,dist_eq_norm,hx]
    exact D.glue.within _ hp
  refine D.glue.unique p hp _ ?_ (reflect_zero D.window ha
    (fun t ht => hreal h J t θ φ (room _ ht)) hz (D.glue.equation hp))
  change ‖conj (D.solved p) - center a p‖ < D.δ
  rw [← hx, ← dist_eq_norm, Complex.dist_conj_comm, Complex.conj_ofReal]
  exact hz

/-- Solve the normalized energy on a single uniform tube of all angle lifts.
Only reality on real inputs is needed for the reflection argument. -/
theorem exists_graph (ha : 0 < a) (hu : 0 < u) (hρ : 0 < ρ)
    (hZ : ∀ z ∈ Tube.near a u ρ, AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticOnNhd ℂ R (Tube.near a u ρ))
    (hper : ∀ z ∈ Tube.near a u ρ, ∀ k, energy a c R (z + Tube.shift k) = energy a c R z)
    (hreal : ∀ h J y θ φ : ℝ, state (h,J,θ,φ) y ∈ Tube.near a u ρ →
      conj (energy a c R (state (h,J,θ,φ) y)) = energy a c R (state (h,J,θ,φ) y)) :
    Nonempty (Graph a u ρ c R) := by
  obtain ⟨D⟩ := box_exists ha hu hρ hZ hR hper
  refine ⟨{
    toEnergyGraph := D.glue
    B := D.B
    B_nonneg := D.nonneg
    domain := fun p hp => D.extended_room hp (D.glue.within p hp)
    window_domain := fun _ hp _ hy => D.extended_room hp hy
    positive := ?_
    regular := fun _ hp => (D.speed_control hp).1
    speed_bound := fun _ hp => (D.speed_control hp).2
    periodic_germ := fun _ hp => D.periodic hp
    real := D.real hZ hR hreal }⟩
  intro p hp
  obtain ⟨k,hk⟩ := D.cover hp
  change 0 < (D.solved p).re
  rw [D.solved_eq hk]
  exact D.positive _ (D.local_mem hk)

/-- Version with conjugation equivariance in all five complex coordinates. -/
theorem exists_graph_of_conj (ha : 0 < a) (hu : 0 < u) (hρ : 0 < ρ)
    (hZ : ∀ z ∈ Tube.near a u ρ, AnalyticAt ℂ (Z a c) z.2.1)
    (hR : AnalyticOnNhd ℂ R (Tube.near a u ρ))
    (hper : ∀ z ∈ Tube.near a u ρ, ∀ k, energy a c R (z + Tube.shift k) = energy a c R z)
    (hconj : ∀ z ∈ Tube.near a u ρ, energy a c R (conjState z) = conj (energy a c R z)) :
    Nonempty (Graph a u ρ c R) := by
  apply exists_graph ha hu hρ hZ hR hper
  intro h J y θ φ hz
  simpa [conjState,state] using (hconj _ hz).symm

end Elliptic.GlobalGraph
