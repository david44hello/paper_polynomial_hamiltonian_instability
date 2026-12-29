module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Sampling

@[expose] public section
noncomputable section
namespace Elliptic.Return

/-!
# One turn of the normalized cylinder equation

* `Family.construct` gives the complex expansion, real dynamics and injectivity
  from `NormalField` hypotheses on an open cylinder.
* `NormalField.trajectory_uniform` provides a common bidisc for the whole turn.
* `Family.samples` connects the constructed maps to the physical coordinate lift.

The Picard argument is in a real Banach space of holomorphic maps. Subtracting
the constant drift allows one fixed time interval for all small energies.
-/

open Set Filter Topology Metric
open scoped NNReal Real
open Moser (τ tau_pos SectionMap ComplexMap embed)
open Sampling (ReducedField Dynamics wideBand)

/-! ## Separate holomorphy on a bidisc

We will solve the differential equation in the Banach space of maps on a closed
bidisc which are holomorphic in its interior. For closedness it suffices to take
uniform limits on one-dimensional slices. We recover joint analyticity by writing
Cauchy's formula as a continuous linear functional of a product in C(circle, ℂ).
-/

abbrev Point := ℂ × ℂ

private def outside {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y]
    {s : Set X} (g : C(↥s, Y)) (x : X) : Y := by
  classical
  exact if h : x ∈ s then g ⟨x,h⟩ else 0

private theorem outside_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y]
    {s : Set X} (g : C(↥s, Y)) {x : X} (hx : x ∈ s) : outside g x = g ⟨x,hx⟩ := by
  simp [outside, hx]

private theorem outside_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y]
    {s : Set X} (g : C(↥s, Y)) : ContinuousOn (outside g) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert g.continuous using 1
  ext x
  exact outside_eq g x.property

private theorem analytic_family {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {c : ℂ} {r : ℝ} (hr : 0 < r) (f : ℂ → X → ℂ)
    (hc : ContinuousOn (Function.uncurry f) (closedBall c r ×ˢ univ))
    (hd : ∀ x, ∀ z ∈ ball c r, DifferentiableAt ℂ (fun w => f w x) z) :
    ∃ g : ℂ → C(X, ℂ), AnalyticAt ℂ g c ∧ ∀ᶠ z in 𝓝 c, ∀ x, g z x = f z x := by
  let g := fun z => ContinuousMap.mkD (f z) 0
  have hg : ContinuousOn g (closedBall c r) :=
    ContinuousMap.continuousOn_mkD_of_uncurry f 0 hc
  have he (z : ℂ) (hz : z ∈ closedBall c r) (x : X) : g z x = f z x :=
    ContinuousMap.mkD_apply_of_continuous (hc.comp_continuous
      (Continuous.prodMk_right z) (fun _ => ⟨hz,trivial⟩) : Continuous (f z))
  refine ⟨g, ?_, (Filter.eventually_mem_set.mpr (closedBall_mem_nhds c hr)).mono he⟩
  have hi := (hg.mono sphere_subset_closedBall).circleIntegrable hr.le
  have ha := (hasFPowerSeriesOn_cauchy_integral (R := ⟨r,hr.le⟩) hi hr).analyticAt
  apply ha.congr
  filter_upwards [ball_mem_nhds c hr] with w hw
  have hn : ContinuousOn (fun z : ℂ => (z-w)⁻¹) (sphere c r) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.mpr ?_
    rintro rfl
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  have hj : CircleIntegrable (fun z => (z-w)⁻¹ • g z) c r :=
    (hn.smul (hg.mono sphere_subset_closedBall)).circleIntegrable hr.le
  ext x : 1
  let L := ContinuousMap.evalCLM ℂ x (M := ℂ)
  change L ((2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c,r), (z-w)⁻¹ • g z) = L (g w)
  rw [map_smul, circleIntegral, ← L.intervalIntegral_comp_comm hj.out]
  simp only [map_smul]
  have d (z : ℂ) (hz : z ∈ ball c r) : DifferentiableAt ℂ (fun u => L (g u)) z := by
    apply (hd x z hz).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds_of_mem hz] with u hu
    exact he u hu x
  exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hw (L.continuous.comp_continuousOn hg) (fun z hz => d z hz.1)

private theorem circle_functional {c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    ∃ L : C(↥(sphere c r), ℂ) →L[ℂ] ℂ,
      ∀ f, L f = ∮ z in C(c,r), outside f z := by
  let l : C(↥(sphere c r), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∮ z in C(c,r), outside f z
      map_add' := by
        intro f g
        rw [← circleIntegral.integral_add ((outside_cont f).circleIntegrable hr)
          ((outside_cont g).circleIntegrable hr)]
        exact circleIntegral.integral_congr hr fun z hz => by simp [outside_eq _ hz]
      map_smul' := by
        intro a g
        simp only [RingHom.id_apply, ← circleIntegral.integral_smul]
        exact circleIntegral.integral_congr hr fun z hz => by simp [outside_eq _ hz] }
  refine ⟨l.mkContinuous (2*π*r) ?_, fun _ => rfl⟩
  intro f
  apply circleIntegral.norm_integral_le_of_norm_le_const hr
  intro z hz
  rw [outside_eq _ hz]
  exact f.norm_coe_le_norm _

/-- Cauchy's formula with the first coordinate in the kernel and the second
in the boundary values. Only continuity and holomorphic slices are needed. -/
theorem analyticAt_of_slices {f : Point → ℂ} {U : Set Point} {p : Point}
    (hu : U ∈ 𝓝 p) (hc : ContinuousOn f U)
    (dx : ∀ z ∈ U, DifferentiableAt ℂ (fun w => f (w,z.2)) z.1)
    (dy : ∀ z ∈ U, DifferentiableAt ℂ (fun w => f (z.1,w)) z.2) :
    AnalyticAt ℂ f p := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp hu
  have inside {x y : ℂ} (hx : x ∈ closedBall p.1 r) (hy : y ∈ closedBall p.2 r) :
      (x,y) ∈ U := sub (by rw [mem_closedBall, Prod.dist_eq]; exact max_le hx hy)
  have hn (x : ℂ) (hx : x ∈ closedBall p.1 (r/2)) (w : ↥(sphere p.1 r)) : w.val - x ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := mem_sphere.mp w.property
    rw [h] at he
    linarith [mem_closedBall.mp hx]
  obtain ⟨k,hk,ek⟩ := analytic_family (c := p.1) (half_pos hr)
    (fun x (w : ↥(sphere p.1 r)) => (w.val - x)⁻¹)
    (by
      apply ContinuousOn.inv₀
      · change ContinuousOn (fun z : ℂ × ↥(sphere p.1 r) => z.2.val - z.1) _
        fun_prop
      · exact fun z hz => hn _ hz.1 z.2)
    (fun w x hx => (differentiableAt_const _ |>.sub differentiableAt_id).inv
      (hn x (ball_subset_closedBall hx) w))
  obtain ⟨g,hg,eg⟩ := analytic_family (c := p.2) hr (fun y (w : ↥(sphere p.1 r)) => f (w.val,y))
    (hc.comp (f := fun z : ℂ × ↥(sphere p.1 r) => (z.2.val,z.1)) (by fun_prop)
      (fun z hz => inside (sphere_subset_closedBall z.2.property) hz.1))
    (fun w y hy => dy (w.val,y)
      (inside (sphere_subset_closedBall w.property) (ball_subset_closedBall hy)))
  obtain ⟨L,hl⟩ := circle_functional (c := p.1) hr.le
  have ha : AnalyticAt ℂ (fun z : Point => (2 * π * Complex.I : ℂ)⁻¹ •
      L (k z.1 * g z.2)) p :=
    ((L.analyticAt _).comp ((hk.comp analyticAt_fst).mul (hg.comp analyticAt_snd))).const_smul
      (c := (2 * π * Complex.I : ℂ)⁻¹)
  apply ha.congr
  filter_upwards [continuous_fst.continuousAt.eventually ek,
    continuous_snd.continuousAt.eventually eg, ball_mem_nhds p hr] with z ex ey hz
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hz
  have hy := (mem_closedBall.mpr hz.2.le)
  have e : L (k z.1 * g z.2) = ∮ w in C(p.1,r), (w-z.1)⁻¹ • f (w,z.2) := by
    rw [hl]
    apply circleIntegral.integral_congr hr.le
    intro w hw
    rw [outside_eq _ hw,mul_apply,ex,ey]
    rfl
  rw [e]
  exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f := fun w => f (w,z.2)) countable_empty (mem_ball.mpr hz.1)
    (hc.comp (f := fun w => (w,z.2)) (by fun_prop) fun _ hw => inside hw hy)
    (fun w hw => dx (w,z.2) (inside (ball_subset_closedBall hw.1) hy))

private theorem analytic_limit {U : Set Point} (hu : IsOpen U)
    {f : ℕ → ComplexMap} {g : ComplexMap}
    (hc : ContinuousOn g U) (ha : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (h : TendstoUniformlyOn f g atTop U) : AnalyticOnNhd ℂ g U := by
  have slice {a : ℂ} (l : ℂ → Point) (hl : Differentiable ℂ l) (hmem : l a ∈ U) :
      DifferentiableAt ℂ (g ∘ l) a := by
    have op := hu.preimage hl.continuous
    have hs : ∀ n, DifferentiableOn ℂ (f n ∘ l) (l ⁻¹' U) := fun n w hw =>
      ((ha n _ hw).differentiableAt.comp w (hl w)).differentiableWithinAt
    exact ((h.comp l).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hs) op).differentiableAt (op.mem_nhds hmem)
  have dx (z : Point) (hz : z ∈ U) : DifferentiableAt ℂ (fun w => g (w,z.2)) z.1 :=
    slice (fun w => (w,z.2)) (by fun_prop) hz
  have dy (z : Point) (hz : z ∈ U) : DifferentiableAt ℂ (fun w => g (z.1,w)) z.2 :=
    slice (fun w => (z.1,w)) (by fun_prop) hz
  intro z hz
  exact (analyticAt_of_slices (hu.mem_nhds hz) hc.fst
    (fun w hw => (dx w hw).fst) (fun w hw => (dy w hw).fst)).prod
    (analyticAt_of_slices (hu.mem_nhds hz) hc.snd
      (fun w hw => (dx w hw).snd) (fun w hw => (dy w hw).snd))

/-! ## Picard in the space of holomorphic maps -/

private def hol (p : Point) (r : ℝ) : Submodule ℝ C(↥(closedBall p r), Point) where
  carrier := {g | AnalyticOnNhd ℂ (outside g) (ball p r)}
  zero_mem' := by
    intro z hz
    apply (analyticAt_const (v := (0 : Point))).congr
    filter_upwards [closedBall_mem_nhds_of_mem hz] with x hx
    rw [outside_eq _ hx]
    rfl
  add_mem' := by
    intro f g hf hg z hz
    apply ((hf z hz).add (hg z hz)).congr
    filter_upwards [closedBall_mem_nhds_of_mem hz] with x hx
    simp only [Pi.add_apply, outside_eq _ hx, add_apply]
  smul_mem' := by
    intro a f hf z hz
    apply ((hf z hz).const_smul (c := (a:ℂ))).congr
    filter_upwards [closedBall_mem_nhds_of_mem hz] with x hx
    simp only [Pi.smul_apply, outside_eq _ hx, smul_apply,Complex.coe_smul]

private instance holComplete (p : Point) (r : ℝ) : CompleteSpace (hol p r) := by
  apply completeSpace_coe_iff_isComplete.mpr
  apply IsClosed.isComplete
  apply IsSeqClosed.isClosed
  intro f g hf h
  apply analytic_limit isOpen_ball ((outside_cont g).mono ball_subset_closedBall)
    (f := fun n => outside (f n)) hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  intro x hx
  rw [outside_eq _ (ball_subset_closedBall hx),outside_eq _ (ball_subset_closedBall hx),dist_comm]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt hn

private def start (p : Point) (r : ℝ) : hol p r :=
  ⟨⟨Subtype.val,continuous_subtypeVal⟩, by
    intro z hz
    apply analyticAt_id.congr
    filter_upwards [closedBall_mem_nhds_of_mem hz] with x hx
    rw [outside_eq _ hx]
    rfl⟩

open ODE in
private theorem picard_stays {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {a b : ℝ} {t₀ : Icc a b}
    {x : E} {r M K : ℝ≥0} (h : IsPicardLindelof F t₀ x r 0 M K) :
    ∃ y : ℝ → E, y t₀ = x ∧ MapsTo y (Icc a b) (closedBall x r) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt y (F t (y t)) (Icc a b) t := by
  have hx : x ∈ closedBall x ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨y,hy⟩ := FunSpace.exists_isFixedPt_next h hx
  refine ⟨y.compProj, by rw [FunSpace.compProj_val, ← hy, FunSpace.next_apply₀],
    fun _ _ => y.compProj_mem_closedBall h.mul_max_le, fun t ht => ?_⟩
  apply (hasDerivWithinAt_picard_Icc t₀.property h.continuousOn_uncurry
    y.continuous_compProj.continuousOn (fun _ _ => y.compProj_mem_closedBall h.mul_max_le)
    x ht).congr_of_mem _ ht
  intro s hs
  nth_rw 1 [← hy]
  rw [FunSpace.compProj_of_mem hs, FunSpace.next_apply]

abbrev Field := ℝ → ComplexMap

/-- A solution of the time-dependent complex equation with real time, confined
to a specified region. -/
structure Solution (F : Field) (D : Set Point) (T : ℝ) (y : ℝ → Point) : Prop where
  stays : MapsTo y (Icc 0 T) D
  ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F t (y t)) (Icc 0 T) t

section Picard

variable {F : Field} {D : Set Point} {p : Point} {T : ℝ} {r M K : ℝ≥0}

private theorem hol_mem (hD : closedBall p (2 * (r:ℝ)) ⊆ D)
    {f : hol p r} (hf : f ∈ closedBall (start p r) (r:ℝ))
    (x : ↥(closedBall p (r:ℝ))) : f.val x ∈ D := by
  apply hD
  rw [mem_closedBall,two_mul]
  refine (dist_triangle _ x.val _).trans (add_le_add ?_ (mem_closedBall.mp x.property))
  exact (ContinuousMap.dist_apply_le_dist (f := f.val) (g := (start p r).val) x).trans
    (mem_closedBall.mp hf)

private theorem lift_field (ha : ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (F t) D)
    (hD : closedBall p (2 * (r:ℝ)) ⊆ D) :
    ∃ G : ℝ → hol p r → hol p r, ∀ t ∈ Icc 0 T,
      ∀ f ∈ closedBall (start p r) (r:ℝ), ∀ x, (G t f).val x = F t (f.val x) := by
  have aux (t : ℝ) (f : hol p r) : ∃ g : hol p r,
      t ∈ Icc 0 T → f ∈ closedBall (start p r) (r:ℝ) →
      ∀ x, g.val x = F t (f.val x) := by
    by_cases h : t ∈ Icc 0 T ∧ f ∈ closedBall (start p r) (r:ℝ)
    · let g : C(↥(closedBall p (r:ℝ)), Point) :=
        ⟨F t ∘ f.val,(ha t h.1).continuousOn.comp_continuous f.val.continuous (hol_mem hD h.2)⟩
      refine ⟨⟨g,?_⟩,fun _ _ _ => rfl⟩
      intro z hz
      have hz' : outside f.val z ∈ D := by
        rw [outside_eq _ (ball_subset_closedBall hz)]
        exact hol_mem hD h.2 _
      have af : AnalyticAt ℂ (outside f.val) z := f.property z hz
      apply ((ha t h.1 _ hz').comp af).congr
      filter_upwards [closedBall_mem_nhds_of_mem hz] with w hw
      rw [Function.comp_apply, outside_eq _ hw, outside_eq _ hw]
      rfl
    · exact ⟨0,fun ht hf => (h ⟨ht,hf⟩).elim⟩
  choose G hG using aux
  exact ⟨G,fun t ht f hf => hG t f ht hf⟩

/-- Uniform Picard theorem on a complex bidisc. A solution is obtained on the
entire time interval for all initial data in the smaller closed bidisc. Each
time slice is holomorphic on the interior. -/
theorem analytic_picard (hT : 0 ≤ T)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ D))
    (ha : ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (F t) D)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ (M:ℝ))
    (hD : closedBall p (2 * (r:ℝ)) ⊆ D) (hsmall : (M:ℝ) * T ≤ (r:ℝ)) :
    ∃ Y : ℝ → ComplexMap, (∀ t, AnalyticOnNhd ℂ (Y t) (ball p r)) ∧
      ∀ z ∈ closedBall p (r:ℝ), Y 0 z = z ∧ Solution F D T (fun t => Y t z) := by
  obtain ⟨G,hG⟩ := lift_field ha hD
  let t₀ : Icc 0 T := ⟨0,left_mem_Icc.mpr hT⟩
  have H : IsPicardLindelof G t₀ (start p r) r 0 M K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro f hf g hg
      change dist (G t f).val (G t g).val ≤ (K:ℝ) * dist f.val g.val
      apply (ContinuousMap.dist_le (by positivity)).mpr
      intro x
      rw [hG t ht f hf, hG t ht g hg]
      exact ((hl t ht).dist_le_mul _ (hol_mem hD hf x) _ (hol_mem hD hg x)).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist x) K.coe_nonneg)
    · intro f hf
      have cg : ContinuousOn (fun t => (G t f).val) (Icc 0 T) := by
        apply ContinuousMap.continuousOn_of_continuousOn_uncurry
        apply (hc.comp (s := Icc 0 T ×ˢ univ)
          (f := fun z : ℝ × ↥(closedBall p (r:ℝ)) => (z.1, f.val z.2))
          (continuous_fst.prodMk (f.val.continuous.comp continuous_snd)).continuousOn
          (fun z hz => ⟨hz.1, hol_mem hD hf _⟩)).congr
        intro z hz
        exact hG z.1 hz.1 f hf z.2
      rw [continuousOn_iff_continuous_domRestrict] at cg ⊢
      exact cg.subtype_mk (fun t => (G t.val f).property)
    · intro t ht f hf
      change ‖(G t f).val‖ ≤ (M:ℝ)
      apply ((G t f).val.norm_le M.coe_nonneg).mpr
      intro x
      rw [hG t ht f hf]
      exact hm _ ht _ (hol_mem hD hf x)
    · simpa [t₀,max_eq_left hT] using hsmall
  obtain ⟨y,hy,stay,dy⟩ := picard_stays H
  refine ⟨fun t => outside (y t).val,fun t => (y t).property,?_⟩
  intro z hz
  have eq (t : ℝ) := outside_eq (y t).val hz
  change y 0 = _ at hy
  dsimp only
  refine ⟨by rw [eq,hy]; rfl, ?_, ?_⟩
  · intro t ht
    simp only [eq]
    exact hol_mem hD (stay ht) _
  · intro t ht
    let L := (ContinuousMap.evalCLM ℝ (M := Point) (⟨z,hz⟩ : ↥(closedBall p (r:ℝ)))).comp
      (hol p r).subtypeL
    have de := L.hasFDerivAt.comp_hasDerivWithinAt t (dy t ht)
    change HasDerivWithinAt (fun t => (y t).val ⟨z,hz⟩)
      ((G t (y t)).val ⟨z,hz⟩) (Icc 0 T) t at de
    rw [hG t ht _ (stay ht)] at de
    simp only [eq]
    exact de

end Picard

section Uniqueness

variable {F : Field} {D : Set Point} {p : Point} {T : ℝ} {r M K : ℝ≥0}
  {x y : ℝ → Point}

theorem Solution.continuous (hx : Solution F D T x) : ContinuousOn x (Icc 0 T) :=
  fun t ht => (hx.ode t ht).continuousWithinAt

theorem Solution.unique (hx : Solution F D T x) (hy : Solution F D T y)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D) (he : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => D) (v := F)
    (fun t ht => hl t (Ico_subset_Icc_self ht)) hx.continuous _
    (fun _ ht => hx.stays (Ico_subset_Icc_self ht)) hy.continuous _
    (fun _ ht => hy.stays (Ico_subset_Icc_self ht)) he
  · intro t ht
    exact (hx.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    exact (hy.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)

theorem Solution.backwards (hx : Solution F D T x) (hy : Solution F D T y)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D) (he : x T = y T) :
    EqOn x y (Icc 0 T) := by
  apply ODE_solution_unique_of_mem_Icc_left (s := fun _ => D) (v := F)
    (fun t ht => hl t (Ioc_subset_Icc_self ht)) hx.continuous _
    (fun _ ht => hx.stays (Ioc_subset_Icc_self ht)) hy.continuous _
    (fun _ ht => hy.stays (Ioc_subset_Icc_self ht)) he
  · intro t ht
    exact (hx.ode t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)
  · intro t ht
    exact (hy.ode t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ht)

/-- Glue local Picard solutions by uniqueness. Values off the existence
domain will never be used. -/
def flow (F : Field) (D : Set Point) (T : ℝ) (z : Point) : ℝ → Point :=
  Classical.epsilon fun y => y 0 = z ∧ Solution F D T y

theorem flow_of_solution (hx : Solution F D T x)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D) (he : x 0 = p) :
    EqOn (flow F D T p) x (Icc 0 T) := by
  have H : flow F D T p 0 = p ∧ Solution F D T (flow F D T p) :=
    Classical.epsilon_spec (show ∃ y, y 0 = p ∧ Solution F D T y from ⟨x,he,hx⟩)
  exact H.2.unique hx hl (H.1.trans he.symm)

/-- The chosen solution is analytic on the same ball for every time.
The interval and ball are independent of each other once M T ≤ r. -/
theorem flow_on_ball (hT : 0 ≤ T)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ D))
    (ha : ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (F t) D)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ (M:ℝ))
    (hD : closedBall p (2 * (r:ℝ)) ⊆ D) (hsmall : (M:ℝ) * T ≤ (r:ℝ)) :
    (∀ z ∈ closedBall p (r:ℝ), flow F D T z 0 = z ∧ Solution F D T (flow F D T z)) ∧
    (∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (fun w => flow F D T w t) (ball p r)) ∧
    ContinuousOn (Function.uncurry (flow F D T)) (ball p r ×ˢ Icc 0 T) := by
  obtain ⟨Y,hY,hs⟩ := analytic_picard hT hc ha hl hm hD hsmall
  have sol (z : Point) (hz : z ∈ closedBall p (r:ℝ)) :
      flow F D T z 0 = z ∧ Solution F D T (flow F D T z) :=
    Classical.epsilon_spec (show ∃ y, y 0 = z ∧ Solution F D T y from ⟨fun t => Y t z,hs z hz⟩)
  have an (t : ℝ) (ht : t ∈ Icc 0 T) :
      AnalyticOnNhd ℂ (fun w => flow F D T w t) (ball p r) :=
    (hY t).congr isOpen_ball fun z hz =>
      (flow_of_solution (hs z (ball_subset_closedBall hz)).2 hl
        (hs z (ball_subset_closedBall hz)).1 ht).symm
  refine ⟨sol,an,continuousOn_prod_of_continuousOn_lipschitzOnWith' _ M ?_
    (fun t ht => (an t ht).continuousOn)⟩
  intro z hz
  have sy := (sol z (ball_subset_closedBall hz)).2
  exact (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun s => F s (flow F D T z s)) sy.ode (fun t ht => hm t ht _ (sy.stays ht))

theorem flow_analytic (hT : 0 ≤ T) (hr : 0 < r)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ D))
    (ha : ∀ t ∈ Icc 0 T, AnalyticOnNhd ℂ (F t) D)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ (M:ℝ))
    (hD : closedBall p (2 * (r:ℝ)) ⊆ D) (hsmall : (M:ℝ) * T ≤ (r:ℝ)) :
    flow F D T p 0 = p ∧ Solution F D T (flow F D T p) ∧
      ∀ t ∈ Icc 0 T, AnalyticAt ℂ (fun z => flow F D T z t) p := by
  obtain ⟨sol,an,_⟩ := flow_on_ball hT hc ha hl hm hD hsmall
  obtain ⟨h₀,hy⟩ := sol p (mem_closedBall_self r.coe_nonneg)
  exact ⟨h₀,hy,fun t ht => an t ht p (mem_ball_self hr)⟩

end Uniqueness

/-! ## Estimates with a fixed loss of domain -/

/-- Points with a closed ball of radius ρ in the field domain. -/
def core (U : Set Point) (ρ : ℝ) := {p | closedBall p ρ ⊆ U}

section Estimates

variable {U : Set Point} {ρ M : ℝ}

theorem core_subset (hr : 0 ≤ ρ) : core U ρ ⊆ U :=
  fun _ h => h (mem_closedBall_self hr)

theorem core_margin {p : Point} (hp : closedBall p (3*ρ) ⊆ U) :
    closedBall p (2*ρ) ⊆ core U ρ := by
  intro z hz
  exact (closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hz] :
    ρ + dist z p ≤ 3*ρ)).trans hp

/-- The Schwarz bound near the diagonal and the uniform bound away from it.
The domain need not be convex or connected. -/
theorem schwarz_lipschitz (hr : 0 < ρ) {f : ComplexMap} (ha : AnalyticOnNhd ℂ f U)
    (hm : ∀ z ∈ U, ‖f z‖ ≤ M) (hM : 0 ≤ M) :
    LipschitzOnWith ⟨2*M/ρ,by positivity⟩ f (core U ρ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have b (z : Point) (hz : z ∈ U) : dist (f z) (f y) ≤ 2*M := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hm _ hz) (hm _ (core_subset hr.le hy)))
  change dist (f x) (f y) ≤ 2*M/ρ * dist x y
  rcases lt_or_ge (dist x y) ρ with h|h
  · have sub : ball y ρ ⊆ U := ball_subset_closedBall.trans hy
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (fun z hz => (ha _ (sub hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => mem_closedBall.mpr (b z (sub hz))) (mem_ball.mpr h)
  · exact (b x (core_subset hr.le hx)).trans
      (by simpa [div_mul_cancel₀ _ hr.ne'] using
        mul_le_mul_of_nonneg_left h (show 0 ≤ 2*M/ρ by positivity))

variable {F : Field} {D : Set Point} {T : ℝ} {y : ℝ → Point}

/-- Compare any solution to motion at a constant velocity. -/
theorem Solution.linear_error (hy : Solution F D T y) (v : Point)
    (hm : ∀ t ∈ Icc 0 T, ‖F t (y t) - v‖ ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - y 0 - t • v‖ ≤ M * t := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun q => y q - q • v) (F s (y s) - v) (Icc 0 T) s := by
    have e := (hy.ode s hs).fun_sub ((hasDerivWithinAt_id s _).smul_const v)
    rw [one_smul] at e
    exact e
  have he := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun s => F s (y s) - v) hd hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa only [zero_smul, sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1,
    sub_right_comm (y t) (t • v)] using he

theorem Solution.displacement (hy : Solution F D T y)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) : dist (y t) (y 0) ≤ M*t := by
  simpa only [dist_eq_norm,smul_zero,sub_zero] using
    hy.linear_error (M := M) 0 (fun s hs => by rw [sub_zero]; exact hm s hs _ (hy.stays hs)) ht

/-- Freezing the field at the initial point contributes at most K M T².
For a field of size O(h²), the Schwarz bound makes this contribution O(h⁴). -/
theorem Solution.freeze {K : ℝ≥0} (hy : Solution F D T y) (hT : 0 ≤ T)
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ M) (hM : 0 ≤ M)
    (v : Point) {δ : ℝ} (he : ∀ t ∈ Icc 0 T, ‖F t (y 0) - v‖ ≤ δ) :
    ‖y T - y 0 - T • v‖ ≤ ((K:ℝ)*(M*T)+δ)*T := by
  apply hy.linear_error _ _ (right_mem_Icc.mpr hT)
  intro t ht
  have hd := (hl t ht).dist_le_mul _ (hy.stays ht) _ (hy.stays (left_mem_Icc.mpr hT))
  rw [dist_eq_norm] at hd
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F t (y 0)) _).trans
    (add_le_add (hd.trans (mul_le_mul_of_nonneg_left
      ((hy.displacement hm ht).trans (mul_le_mul_of_nonneg_left ht.2 hM)) K.coe_nonneg)) (he t ht))

end Estimates

/-! ## The real form -/

def incl : SectionPoint →L[ℝ] Point := Complex.ofRealCLM.prodMap Complex.ofRealCLM

def realPart : Point →L[ℝ] SectionPoint := Complex.reCLM.prodMap Complex.reCLM

theorem incl_apply (p : SectionPoint) : incl p = embed p := rfl

@[simp] theorem realPart_embed (p : SectionPoint) : realPart (embed p) = p := rfl

theorem embed_injective : Function.Injective embed :=
  Function.LeftInverse.injective (g := realPart) (fun _ => rfl)

theorem embed_norm (p : SectionPoint) : ‖embed p‖ = ‖p‖ := by
  simp only [Prod.norm_def,embed,Complex.norm_real]

theorem embed_dist (p q : SectionPoint) : dist (embed p) (embed q) = dist p q := by
  change dist (incl p) (incl q) = _
  rw [dist_eq_norm, ← map_sub, incl_apply, embed_norm,dist_eq_norm]

section RealForm

variable {F : Field} {G : ReducedField} {D : Set Point} {T : ℝ} {r M K : ℝ≥0}

/-- Compatibility of the real and complex time-dependent vector fields. -/
def RealForm (F : Field) (G : ReducedField) (T : ℝ) (D : Set Point) :=
  ∀ t ∈ Icc 0 T, ∀ p, embed p ∈ D → F t (embed p) = embed (G t p)

theorem RealForm.lift (h : RealForm F G T D)
    {y : ℝ → SectionPoint} (hy : Sampling.Solves G y (Icc 0 T))
    (hs : MapsTo (embed ∘ y) (Icc 0 T) D) : Solution F D T (embed ∘ y) := by
  refine ⟨hs,fun t ht => ?_⟩
  rw [Function.comp_apply,h t ht _ (hs ht)]
  exact incl.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)

/-- Real initial conditions stay real by a second Picard construction in the
real subspace and uniqueness in the complex space. No reflection symmetry on
the complex domain is required. -/
theorem RealForm.real_flow (h : RealForm F G T D) (hT : 0 ≤ T)
    (hc : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ D))
    (hl : ∀ t ∈ Icc 0 T, LipschitzOnWith K (F t) D)
    (hm : ∀ t ∈ Icc 0 T, ∀ z ∈ D, ‖F t z‖ ≤ (M:ℝ))
    {p : SectionPoint} (hD : closedBall (embed p) (r:ℝ) ⊆ D) (hsmall : (M:ℝ)*T ≤ (r:ℝ)) :
    ∃ y : ℝ → SectionPoint, y 0 = p ∧ Sampling.Solves G y (Icc 0 T) ∧
      EqOn (flow F D T (embed p)) (embed ∘ y) (Icc 0 T) := by
  have mem (q : SectionPoint) (hq : q ∈ closedBall p (r:ℝ)) : embed q ∈ D := by
    apply hD
    rwa [mem_closedBall,embed_dist]
  let t₀ : Icc 0 T := ⟨0,left_mem_Icc.mpr hT⟩
  have H : IsPicardLindelof G t₀ p r 0 M K := by
    constructor
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [← embed_dist, ← h t ht _ (mem x hx), ← h t ht _ (mem y hy),← embed_dist x y]
      exact (hl t ht).dist_le_mul _ (mem _ hx) _ (mem _ hy)
    · intro q hq
      have he : ContinuousOn (fun t => F t (embed q)) (Icc 0 T) :=
        hc.comp (f := fun t => (t,embed q)) (by fun_prop) (fun _ ht => ⟨ht,mem _ hq⟩)
      apply (realPart.continuous.comp_continuousOn he).congr
      intro t ht
      change G t q = realPart (F t (embed q))
      rw [h t ht q (mem q hq),realPart_embed]
    · intro t ht q hq
      rw [← embed_norm, ← h t ht q (mem q hq)]
      exact hm t ht _ (mem q hq)
    · simpa [t₀,max_eq_left hT] using hsmall
  obtain ⟨y,hy,hs,hd⟩ := picard_stays H
  refine ⟨y,hy,hd,flow_of_solution (h.lift hd (fun _ ht => mem _ (hs ht))) hl ?_⟩
  exact congrArg embed hy

end RealForm

/-! ## The normalized cylinder equation

Use the real angle translation to remove the constant drift for a *whole*
period. The full bound is imposed on U. Only Ω is used for initial data.
The middle domain is core U ρ. -/

def horizontal (a : ℝ) : Point := ((a:ℂ),0)

def twistVelocity (h : ℝ) (Z : ℂ → ℂ) (z : Point) : Point :=
  ((h:ℂ)^2 * Z z.2,0)

def moving (α : ℝ) (F : Field) : Field :=
  fun t z => F t (z + t • horizontal α) - horizontal α

def movingReal (α : ℝ) (G : ReducedField) : ReducedField :=
  fun t p => G t (p + t • (α, (0:ℝ))) - (α,0)

/-- Geometry of the two fixed cylinder neighborhoods. -/
structure Window (u ρ : ℝ) (Ω U : Set Point) : Prop where
  positive : 0 < u
  radius : 0 < ρ
  translate : ∀ z ∈ U, ∀ a : ℝ, z + horizontal a ∈ U
  margin : ∀ z ∈ Ω, closedBall z (3*ρ) ⊆ U
  real : MapsTo embed (wideBand u) Ω

/-- Only hypotheses about the vector field on the larger cylinder. Here Z
stands for the derivative of the averaged action Hamiltonian on the ray. -/
structure NormalField (α h B C : ℝ) (U : Set Point) (Z : ℂ → ℂ)
    (F : Field) (G : ReducedField) : Prop where
  bound : 0 ≤ B
  error : 0 ≤ C
  continuous : ContinuousOn (Function.uncurry F) (Icc 0 τ ×ˢ U)
  analytic : ∀ t ∈ Icc 0 τ, AnalyticOnNhd ℂ (F t) U
  real : ∀ t p, embed p ∈ U → F t (embed p) = embed (G t p)
  time : ∀ z ∈ U, Function.Periodic (fun t => F t z) τ
  deck : ∀ t ∈ Icc 0 τ, ∀ z ∈ U, F t (z + horizontal τ) = F t z
  size : ∀ z ∈ U, ‖Z z.2‖ ≤ B
  remainder : ∀ t, ∀ z ∈ U, ‖F t z - horizontal α - twistVelocity h Z z‖ ≤ C*|h|^3

/-- Bound for the velocity in the moving frame. -/
def speed (B C h : ℝ) := (B+C)*|h|^2

/-- Coefficient of the one-turn error. -/
def turnError (ρ B C : ℝ) := (2*(B+C)/ρ*((B+C)*τ) + C)*τ

def Small (ρ B C h : ℝ) := |h| ≤ 1 ∧ speed B C h * τ ≤ ρ

theorem eventually_small {ρ : ℝ} (hr : 0 < ρ) (B C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, Small ρ B C h := by
  have ht : Continuous (fun h : ℝ => speed B C h * τ) := by unfold speed; fun_prop
  have hs : ∀ᶠ h : ℝ in 𝓝 0, speed B C h * τ < ρ :=
    ht.continuousAt.eventually (gt_mem_nhds (by simpa [speed] using hr))
  have hu : ∀ᶠ h : ℝ in 𝓝 0, |h| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  exact ((hs.and hu).filter_mono nhdsWithin_le_nhds).mono fun _ h => ⟨h.2.le,h.1.le⟩

theorem smul_horizontal (t a : ℝ) : t • horizontal a = horizontal (t*a) := by
  simp [horizontal, Complex.real_smul]

variable {u ρ α h B C : ℝ} {Ω U : Set Point} {Z : ℂ → ℂ} {F : Field} {G : ReducedField}

theorem Window.core_translate (W : Window u ρ Ω U) {z : Point}
    (hz : z ∈ core U ρ) (a : ℝ) : z + horizontal a ∈ core U ρ := by
  intro w hw
  have e : w - horizontal a ∈ closedBall z ρ := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,← sub_add_eq_sub_sub]
    exact mem_closedBall_iff_norm.mp hw
  simpa using W.translate _ (hz e) a

theorem Window.closed (W : Window u ρ Ω U) {z : Point} (hz : z ∈ Ω) :
    closedBall z (2*ρ) ⊆ core U ρ := core_margin (W.margin z hz)

theorem Window.sub (W : Window u ρ Ω U) : Ω ⊆ core U ρ :=
  fun _ hz => W.closed hz (mem_closedBall_self (by linarith [W.radius]))

theorem Window.band (W : Window u ρ Ω U) : MapsTo embed (band u) (core U ρ) := by
  intro p hp
  apply W.sub
  apply W.real
  exact ⟨by linarith [hp.1,W.positive],by linarith [hp.2,W.positive]⟩

namespace NormalField

theorem speed_nonneg (H : NormalField α h B C U Z F G) : 0 ≤ speed B C h :=
  mul_nonneg (add_nonneg H.bound H.error) (sq_nonneg _)

theorem turnError_nonneg (H : NormalField α h B C U Z F G) (hr : 0 < ρ) :
    0 ≤ turnError ρ B C := by
  have := H.bound
  have := H.error
  have := tau_pos
  unfold turnError
  positivity

theorem moving_continuous (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U) :
    ContinuousOn (Function.uncurry (moving α F)) (Icc 0 τ ×ˢ core U ρ) := by
  have hm : MapsTo (fun x : ℝ × Point => (x.1,x.2 + x.1 • horizontal α))
      (Icc 0 τ ×ˢ core U ρ) (Icc 0 τ ×ˢ U) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    dsimp only
    rw [smul_horizontal]
    exact W.translate _ (core_subset W.radius.le hx.2) _
  exact (H.continuous.comp (by fun_prop) hm).sub continuousOn_const

theorem moving_analytic (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (t : ℝ) (ht : t ∈ Icc 0 τ) : AnalyticOnNhd ℂ (moving α F t) U := by
  intro z hz
  have hz' : z + t • horizontal α ∈ U := by
    rw [smul_horizontal]
    exact W.translate _ hz _
  exact ((H.analytic t ht _ hz').comp (f := fun w => w + t • horizontal α)
    (analyticAt_id.fun_add analyticAt_const)).fun_sub
    analyticAt_const

theorem moving_remainder (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (t : ℝ) (z : Point) (hz : z ∈ U) :
    ‖moving α F t z - twistVelocity h Z z‖ ≤ C*|h|^3 := by
  unfold moving
  rw [smul_horizontal]
  simpa only [twistVelocity, Prod.snd_add, horizontal,add_zero] using
    H.remainder t _ (W.translate z hz (t*α))

theorem moving_bound (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) (t : ℝ) (z : Point) (hz : z ∈ U) :
    ‖moving α F t z‖ ≤ speed B C h := by
  have htw : ‖twistVelocity h Z z‖ ≤ |h|^2*B := by
    simp only [twistVelocity,Prod.norm_def,norm_zero,norm_mul,
      norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact max_le (mul_le_mul_of_nonneg_left (H.size z hz) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) H.bound)
  calc
    _ ≤ ‖moving α F t z - twistVelocity h Z z‖ + ‖twistVelocity h Z z‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ C*|h|^3 + |h|^2*B := add_le_add (H.moving_remainder W _ z hz) htw
    _ ≤ C*|h|^2 + |h|^2*B := by
      rw [pow_succ]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (sq_nonneg _) hs.1) H.error) _
    _ = speed B C h := by unfold speed; ring

theorem moving_lip (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) (t : ℝ) (ht : t ∈ Icc 0 τ) :
    LipschitzOnWith ⟨2*speed B C h/ρ,div_nonneg
      (mul_nonneg (by norm_num) H.speed_nonneg) W.radius.le⟩ (moving α F t) (core U ρ) :=
  schwarz_lipschitz W.radius (H.moving_analytic W t ht)
    (H.moving_bound W hs t) H.speed_nonneg

theorem moving_real (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U) :
    RealForm (moving α F) (movingReal α G) τ (core U ρ) := by
  intro t _ p hp
  have hv : incl (α,0) = horizontal α := by simp [incl_apply,embed,horizontal]
  have eq : embed (p + t • (α,(0:ℝ))) = embed p + t • horizontal α := by
    rw [← incl_apply,map_add,map_smul,hv,incl_apply]
  unfold moving movingReal
  rw [← eq,H.real,← incl_apply (_ - _),map_sub,hv,incl_apply]
  rw [eq,smul_horizontal]
  exact W.translate _ (core_subset W.radius.le hp) _

end NormalField

/-- Lift of a solution to the original frame. -/
def trajectory (α ρ : ℝ) (U : Set Point) (F : Field) (z : Point) (t : ℝ) : Point :=
  flow (moving α F) (core U ρ) τ z t + t • horizontal α

def turn (α ρ : ℝ) (U : Set Point) (F : Field) : ComplexMap :=
  fun z => trajectory α ρ U F z τ

def sectionMap (α ρ : ℝ) (U : Set Point) (F : Field) : SectionMap :=
  fun p => realPart (turn α ρ U F (embed p))

namespace NormalField

theorem moving_flow (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {z : Point} (hz : z ∈ Ω) :
    flow (moving α F) (core U ρ) τ z 0 = z ∧
    Solution (moving α F) (core U ρ) τ (flow (moving α F) (core U ρ) τ z) ∧
    ∀ t ∈ Icc 0 τ, AnalyticAt ℂ (fun w => flow (moving α F) (core U ρ) τ w t) z :=
  flow_analytic (M := ⟨speed B C h,H.speed_nonneg⟩) (r := ⟨ρ,W.radius.le⟩)
    tau_pos.le W.radius (H.moving_continuous W)
    (fun t ht => (H.moving_analytic W t ht).mono (core_subset W.radius.le))
    (H.moving_lip W hs) (fun t _ z hz => H.moving_bound W hs t z (core_subset W.radius.le hz))
    (W.closed hz) hs.2

/-- One common neighborhood of initial data for all times of the turn,
with the uniform displacement estimate in the moving frame. -/
theorem trajectory_uniform (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {z : Point} (hz : z ∈ Ω) :
    (∀ t ∈ Icc 0 τ, AnalyticOnNhd ℂ (fun w => trajectory α ρ U F w t) (ball z ρ)) ∧
    ContinuousOn (Function.uncurry (trajectory α ρ U F)) (ball z ρ ×ˢ Icc 0 τ) ∧
    ∀ w ∈ closedBall z ρ, ∀ t ∈ Icc 0 τ,
      dist (trajectory α ρ U F w t) (w + t • horizontal α) ≤ speed B C h * t := by
  obtain ⟨sol,an,hc⟩ := flow_on_ball (M := ⟨speed B C h,H.speed_nonneg⟩) (r := ⟨ρ,W.radius.le⟩)
    tau_pos.le (H.moving_continuous W)
    (fun t ht => (H.moving_analytic W t ht).mono (core_subset W.radius.le))
    (H.moving_lip W hs) (fun t _ w hw => H.moving_bound W hs t w (core_subset W.radius.le hw))
    (W.closed hz) hs.2
  refine ⟨fun t ht w hw => (an t ht w hw).fun_add analyticAt_const, ?_, ?_⟩
  · exact hc.add (show ContinuousOn (fun x : Point × ℝ => x.2 • horizontal α)
      (ball z ρ ×ˢ Icc 0 τ) by fun_prop)
  · intro w hw t ht
    obtain ⟨h₀,hy⟩ := sol w hw
    have e := hy.displacement (fun s _ p hp =>
      H.moving_bound W hs s p (core_subset W.radius.le hp)) ht
    rw [h₀] at e
    unfold trajectory
    rw [dist_add_right]
    exact e

theorem solves (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {z : Point} (hz : z ∈ Ω) :
    trajectory α ρ U F z 0 = z ∧ Solution F (core U ρ) τ (trajectory α ρ U F z) := by
  obtain ⟨h₀,hy,_⟩ := H.moving_flow W hs hz
  refine ⟨by simp [trajectory,h₀], ?_, ?_⟩
  · intro t ht
    unfold trajectory
    rw [smul_horizontal]
    exact W.core_translate (hy.stays ht) _
  · intro t ht
    have hd := (hy.ode t ht).fun_add ((hasDerivWithinAt_id t _).smul_const (horizontal α))
    rw [one_smul,moving,sub_add_cancel] at hd
    exact hd

theorem trajectory_analytic (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    AnalyticOnNhd ℂ (fun z => trajectory α ρ U F z t) Ω :=
  fun _ hz => ((H.moving_flow W hs hz).2.2 t ht).fun_add analyticAt_const

theorem turn_analytic (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) : AnalyticOnNhd ℂ (turn α ρ U F) Ω :=
  H.trajectory_analytic W hs (right_mem_Icc.mpr tau_pos.le)

private theorem error_le (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) :
    (2*speed B C h/ρ*(speed B C h*τ) + C*|h|^3)*τ ≤ turnError ρ B C * |h|^3 := by
  have hn := H.bound
  have hc := H.error
  have hr := W.radius
  have ht := tau_pos
  have hh : |h|^4 ≤ |h|^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hs.1
  calc
    _ = (2*(B+C)/ρ*((B+C)*τ) * |h|^4 + C*|h|^3)*τ := by unfold speed; ring
    _ ≤ (2*(B+C)/ρ*((B+C)*τ) * |h|^3 + C*|h|^3)*τ := by gcongr
    _ = turnError ρ B C * |h|^3 := by unfold turnError; ring

/-- Uniform complex one-turn estimate in the form used by Moser.Expansion. -/
theorem step (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) (z : Point) (hz : z ∈ Ω) :
    ‖(turn α ρ U F z).2 - z.2‖ ≤ turnError ρ B C * |h|^3 ∧
    ‖(turn α ρ U F z).1 - z.1 - ((τ*α:ℝ):ℂ) - ((|h|:ℝ):ℂ)^2 * ((τ:ℂ)*Z z.2)‖ ≤
      turnError ρ B C * |h|^3 := by
  obtain ⟨h₀,hy,_⟩ := H.moving_flow W hs hz
  have he := hy.freeze tau_pos.le (H.moving_lip W hs)
    (fun t _ w hw => H.moving_bound W hs t w (core_subset W.radius.le hw)) H.speed_nonneg
    (twistVelocity h Z z) (δ := C*|h|^3)
    (fun t _ => by rw [h₀]; exact H.moving_remainder W t z (core_subset W.radius.le (W.sub hz)))
  rw [h₀] at he
  have e := he.trans (H.error_le W hs)
  let y := flow (moving α F) (core U ρ) τ z τ
  change ‖y - z - τ • twistVelocity h Z z‖ ≤ _ at e
  have h₁ := (norm_fst_le _).trans e
  have h₂ := (norm_snd_le _).trans e
  change ‖(y + τ • horizontal α).2 - z.2‖ ≤ _ ∧
    ‖(y + τ • horizontal α).1 - z.1 - _ - _‖ ≤ _
  constructor
  · simpa [horizontal,twistVelocity] using h₂
  · simp only [twistVelocity, Prod.fst_sub,Prod.smul_fst,Complex.real_smul] at h₁
    simp only [horizontal,Prod.fst_add, Prod.smul_fst,Complex.real_smul,← Complex.ofReal_pow,
      sq_abs,Complex.ofReal_mul]
    convert h₁ using 2
    push_cast
    ring

theorem real_trajectory (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {p : SectionPoint} (hp : embed p ∈ Ω) :
    ∀ t ∈ Icc 0 τ, embed (realPart (trajectory α ρ U F (embed p) t)) =
      trajectory α ρ U F (embed p) t := by
  obtain ⟨y,_,_,eq⟩ := (H.moving_real W).real_flow (r := ⟨ρ,W.radius.le⟩)
    (M := ⟨speed B C h,H.speed_nonneg⟩) tau_pos.le (H.moving_continuous W) (H.moving_lip W hs)
    (fun t _ z hz => H.moving_bound W hs t z (core_subset W.radius.le hz)) (p := p)
    ((closedBall_subset_closedBall (by linarith [W.radius] : ρ ≤ 2*ρ)).trans (W.closed hp)) hs.2
  intro t ht
  have e : trajectory α ρ U F (embed p) t = embed (y t + t • (α,(0:ℝ))) := by
    have hv : incl (α,0) = horizontal α := by simp [incl_apply,embed,horizontal]
    unfold trajectory
    rw [eq ht,Function.comp_apply,← incl_apply (_ + _),map_add,map_smul,hv,incl_apply]
  rw [e,realPart_embed]

theorem extends_real (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) (p : SectionPoint) (hp : embed p ∈ Ω) :
    turn α ρ U F (embed p) = embed (sectionMap α ρ U F p) :=
  (H.real_trajectory W hs hp τ (right_mem_Icc.mpr tau_pos.le)).symm

theorem injective (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) : InjOn (turn α ρ U F) Ω := by
  intro z hz w hw e
  obtain ⟨hz₀,sz,_⟩ := H.moving_flow W hs hz
  obtain ⟨hw₀,sw,_⟩ := H.moving_flow W hs hw
  unfold turn trajectory at e
  exact hz₀.symm.trans ((sz.backwards sw (H.moving_lip W hs)
    (add_right_cancel e) (left_mem_Icc.mpr tau_pos.le)).trans hw₀)

theorem section_injective (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) : InjOn (sectionMap α ρ U F) (wideBand u) := by
  intro p hp q hq he
  apply embed_injective
  apply H.injective W hs (W.real hp) (W.real hq)
  rw [H.extends_real W hs p (W.real hp), H.extends_real W hs q (W.real hq), he]

theorem turn_deck (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {z : Point} (hz : z ∈ Ω) :
    turn α ρ U F (z + horizontal τ) = turn α ρ U F z + horizontal τ := by
  obtain ⟨h₀,hy,_⟩ := H.moving_flow W hs hz
  let y := flow (moving α F) (core U ρ) τ z
  have sd : Solution (moving α F) (core U ρ) τ (fun t => y t + horizontal τ) := by
    refine ⟨fun t ht => W.core_translate (hy.stays ht) τ,fun t ht => ?_⟩
    have e : moving α F t (y t + horizontal τ) = moving α F t (y t) := by
      unfold moving
      rw [add_right_comm, H.deck t ht]
      rw [smul_horizontal]
      exact W.translate _ (core_subset W.radius.le (hy.stays ht)) _
    rw [e]
    exact (hy.ode t ht).add_const _
  have eq := flow_of_solution sd (H.moving_lip W hs) (p := z + horizontal τ)
    (congrArg (· + horizontal τ) h₀) (right_mem_Icc.mpr tau_pos.le)
  unfold turn trajectory
  rw [eq,add_right_comm]

theorem section_deck (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) (p : SectionPoint) (hp : embed p ∈ Ω) :
    sectionMap α ρ U F (p.1 + τ,p.2) =
      ((sectionMap α ρ U F p).1 + τ,(sectionMap α ρ U F p).2) := by
  have he : embed (p.1 + τ,p.2) = embed p + horizontal τ := by
    simp [embed,horizontal]
  have hv : realPart (horizontal τ) = (τ,0) := rfl
  unfold sectionMap
  rw [he,H.turn_deck W hs hp,map_add,hv]
  exact Prod.ext rfl (add_zero _)

/-- A prescribed solution of the original equation agrees with this lift
throughout its turn, even if it leaves the smaller initial-data domain. -/
theorem trajectory_eq (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    {y : ℝ → Point} (hy : Solution F (core U ρ) τ y) (hs : Small ρ B C h) :
    EqOn (trajectory α ρ U F (y 0)) y (Icc 0 τ) := by
  let x := fun t => y t - t • horizontal α
  have sol : Solution (moving α F) (core U ρ) τ x := by
    constructor
    · intro t ht
      unfold x
      rw [sub_eq_add_neg, ← neg_smul,smul_horizontal]
      exact W.core_translate (hy.stays ht) _
    · intro t ht
      have e : moving α F t (x t) = F t (y t) - horizontal α := by
        unfold moving x
        rw [sub_add_cancel]
      rw [e]
      have hd := (hy.ode t ht).fun_sub ((hasDerivWithinAt_id t _).smul_const (horizontal α))
      rw [one_smul] at hd
      exact hd
  have eq := flow_of_solution sol (H.moving_lip W hs) (p := y 0) (by simp [x])
  intro t ht
  unfold trajectory
  rw [eq ht]
  exact sub_add_cancel _ _

theorem real_solves (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) {p : SectionPoint} (hp : embed p ∈ Ω) :
    Sampling.Solves G (fun t => realPart (trajectory α ρ U F (embed p) t)) (Icc 0 τ) := by
  obtain ⟨_,sol⟩ := H.solves W hs hp
  intro t ht
  have hd := realPart.hasFDerivAt.comp_hasDerivWithinAt t (sol.ode t ht)
  have e := H.real_trajectory W hs hp t ht
  have hm := core_subset W.radius.le (sol.stays ht)
  have he := H.real t _ (show embed (realPart (trajectory α ρ U F (embed p) t)) ∈ U by
    rw [e]; exact hm)
  rw [e] at he
  rw [he,realPart_embed] at hd
  exact hd

theorem dynamics (H : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Small ρ B C h) : Dynamics u (C*|h|^3) G (sectionMap α ρ U F) := by
  constructor
  · intro t p hp
    have hm := core_subset W.radius.le (W.band hp)
    have he := H.remainder t _ hm
    rw [H.real t p hm] at he
    simpa only [Prod.snd_sub,horizontal,twistVelocity, sub_zero,embed,
      Complex.norm_real,Real.norm_eq_abs] using (norm_snd_le _).trans he
  · intro p hp t
    have hm := core_subset W.radius.le (W.band hp)
    apply embed_injective
    rw [← H.real _ p hm,← H.real _ p hm]
    exact H.time _ hm t
  · intro y hy stay
    have rf : RealForm F G τ (core U ρ) :=
      fun t _ p hp => H.real t p (core_subset W.radius.le hp)
    have sol := rf.lift hy (W.band.comp stay)
    have eq := H.trajectory_eq W sol hs (right_mem_Icc.mpr tau_pos.le)
    exact congrArg realPart eq

end NormalField

/-! ## Families and the expansion on a fixed domain -/

/-- The real and complex sections associated with a family of fields. -/
def sections (α ρ : ℝ) (U : Set Point) (f : ℝ → Field) : ℝ → SectionMap :=
  fun h => sectionMap α ρ U (f h)

def turnsC (α ρ : ℝ) (U : Set Point) (f : ℝ → Field) : ℝ → ComplexMap :=
  fun h => turn α ρ U (f h)

variable {f : ℝ → Field} {g : ℝ → ReducedField}

/-- Uniform hypotheses on the normalized differential equation, for either
sign of the energy. No hypotheses about a flow or return map. -/
def Family (α B C : ℝ) (U : Set Point) (Z : ℂ → ℂ)
    (f : ℝ → Field) (g : ℝ → ReducedField) : Prop :=
  ∀ᶠ h in 𝓝[≠] 0, NormalField α h B C U Z (f h) (g h)

namespace Family

theorem bounds (H : Family α B C U Z f g) :
    0 ≤ B ∧ 0 ≤ C ∧ ∀ z ∈ U, ‖Z z.2‖ ≤ B := by
  obtain ⟨_,h⟩ := H.exists
  exact ⟨h.bound,h.error,h.size⟩

theorem dynamics (H : Family α B C U Z f g) (W : Window u ρ Ω U) :
    ∀ᶠ h in 𝓝[≠] 0, Dynamics u (C * |h|^3) (g h) (sections α ρ U f h) := by
  filter_upwards [H, eventually_small W.radius B C] with h hh hs
  exact hh.dynamics W hs

theorem injection (H : Family α B C U Z f g) (W : Window u ρ Ω U) :
    ∀ᶠ h in 𝓝[≠] 0, InjOn (sections α ρ U f h) (wideBand u) := by
  filter_upwards [H, eventually_small W.radius B C] with h hh hs
  exact hh.section_injective W hs

/-- Assemble the expansion with a prescribed twist neighborhood. The version
below constructs such a neighborhood directly from the field hypotheses. -/
theorem expansion_of_bounds (H : Family α B C U Z f g) (W : Window u ρ Ω U)
    {d r K L : ℝ} {V : Set ℂ} (hd : 0 < d) (hr : 0 < r) (hk : 0 ≤ K)
    (size : ∀ v ∈ V, ‖(τ:ℂ)*Z v‖ ≤ L)
    (imag : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r → |((τ:ℂ)*Z y).im| ≤ d/8)
    (lip : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r →
      ‖(τ:ℂ)*Z y - (τ:ℂ)*Z v‖ ≤ K * ‖y-v‖)
    (wide : ∀ v ∈ V, ∀ x y : ℂ, |x.im| < d → ‖y-v‖ < r → (x,y) ∈ Ω) :
    Moser.Expansion α d r (turnError ρ B C) K L V Ω Z (sections α ρ U f) (turnsC α ρ U f) := by
  obtain ⟨_,h⟩ := H.exists
  refine ⟨hd,hr,h.turnError_nonneg W.radius,hk,size,imag,lip,wide,?_,?_⟩
  · filter_upwards [H, eventually_small W.radius B C] with h hh hs
    exact ⟨hh.turn_analytic W hs, hh.extends_real W hs, hh.section_deck W hs⟩
  · filter_upwards [H, eventually_small W.radius B C] with h hh hs
    exact hh.step W hs

/-- The derivative of the averaged Hamiltonian can also be recovered from
the field family alone, as a uniform limit of difference quotients. -/
def quotient (α : ℝ) (f : ℝ → Field) (h : ℝ) (v : ℂ) :=
  ((f h 0 (0,v)).1 - α) / (h:ℂ)^2

def actions (U : Set Point) := {v : ℂ | ((0:ℂ),v) ∈ U}

theorem quotient_limit (H : Family α B C U Z f g) :
    TendstoUniformlyOn (quotient α f) Z (𝓝[≠] 0) (actions U) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : Continuous (fun h : ℝ => C*|h|) := by fun_prop
  have small : ∀ᶠ h : ℝ in 𝓝 0, C*|h| < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [H, self_mem_nhdsWithin, small.filter_mono nhdsWithin_le_nhds] with h hh hn hs
  intro v hv
  have he := (norm_fst_le _).trans (hh.remainder 0 (0,v) hv)
  change ‖(f h 0 (0,v)).1 - (α:ℂ) - (h:ℂ)^2 * Z v‖ ≤ C * |h|^3 at he
  have hne : h ≠ 0 := hn
  have hpow : (h:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hne)
  rw [dist_comm,dist_eq_norm,quotient,div_sub' hpow,norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs]
  apply lt_of_le_of_lt _ hs
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr hne) 2)]
  convert he using 1
  ring

theorem analytic (H : Family α B C U Z f g) (ho : IsOpen U) :
    AnalyticOnNhd ℂ Z (actions U) := by
  have op : IsOpen (actions U) := ho.preimage
    (show Continuous (fun v : ℂ => ((0:ℂ),v)) by fun_prop)
  apply DifferentiableOn.analyticOnNhd _ op
  apply H.quotient_limit.tendstoLocallyUniformlyOn.differentiableOn _ op
  filter_upwards [H] with h hh
  intro v hv
  have hd : DifferentiableAt ℂ (fun y => f h 0 (0,y)) v :=
    (hh.analytic 0 (left_mem_Icc.mpr tau_pos.le) (0,v) hv).differentiableAt.comp
      (f := fun w => (0,w)) v (by fun_prop)
  exact ((hd.fst.sub_const _).div_const _).differentiableWithinAt

theorem real (H : Family α B C U Z f g) {v : ℝ} (hv : (v:ℂ) ∈ actions U) :
    (Z v).im = 0 := by
  have ht : Tendsto (fun h => (quotient α f h v).im) (𝓝[≠] 0) (𝓝 (Z v).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (H.quotient_limit.tendsto_at hv)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [H] with h hh
  have he : f h 0 (0,v) = embed (g h 0 (0,v)) := by
    simpa [embed] using hh.real 0 (0,v) (by simpa [embed,actions] using hv)
  simp [quotient,he,embed,← Complex.ofReal_pow,← Complex.ofReal_sub,← Complex.ofReal_div]

end Family

/-! ## Choice of the neighborhoods

Compactness is only needed on the real action interval at angle zero. -/

/-- A fixed uniform tubular neighborhood of the real band. -/
structure Cylinder (u ρ : ℝ) (U : Set Point) : Prop where
  positive : 0 < u
  radius : 0 < ρ
  isOpen : IsOpen U
  translate : ∀ z ∈ U, ∀ a : ℝ, z + horizontal a ∈ U
  thick : ∀ p ∈ wideBand u, closedBall (embed p) (4*ρ) ⊆ U

theorem cylinder_exists (hu : 0 < u) (ho : IsOpen U)
    (ht : ∀ z ∈ U, ∀ a : ℝ, z + horizontal a ∈ U)
    (hw : MapsTo embed (wideBand u) U) : ∃ ρ, Cylinder u ρ U := by
  let l := fun a : ℝ => embed (0,a)
  have hc : Continuous l := by unfold l embed; fun_prop
  have hm : l '' Icc (u/3) (3*u) ⊆ U := by
    rintro _ ⟨a,ha,rfl⟩
    exact hw (show (0,a) ∈ wideBand u from ha)
  obtain ⟨δ,hδ,hb⟩ := (isCompact_Icc.image hc).exists_cthickening_subset_open ho hm
  refine ⟨δ/4,hu,by positivity,ho,ht,?_⟩
  intro p hp z hz
  have e : l p.2 + horizontal p.1 = embed p := by simp [l,horizontal,embed]
  have hd : z - horizontal p.1 ∈ closedBall (l p.2) δ := by
    rw [mem_closedBall,dist_eq_norm,sub_right_comm,← sub_add_eq_sub_sub,e]
    rw [show 4*(δ/4)=δ by ring] at hz
    exact mem_closedBall_iff_norm.mp hz
  have aim : l p.2 ∈ l '' Icc (u/3) (3*u) := mem_image_of_mem l hp
  simpa using ht _ (hb (closedBall_subset_cthickening aim δ hd)) p.1

namespace Cylinder

theorem window (D : Cylinder u ρ U) : Window u ρ (core U (3*ρ)) U := by
  refine ⟨D.positive,D.radius,D.translate,fun _ h => h,?_⟩
  intro p hp
  exact (closedBall_subset_closedBall (by linarith [D.radius] : 3*ρ ≤ 4*ρ)).trans (D.thick p hp)

theorem strip (D : Cylinder u ρ U) {J : ℝ} (hJ : J ∈ Ioo u (2*u)) {x y : ℂ}
    (hx : |x.im| ≤ ρ) (hy : ‖y - (J:ℂ)‖ ≤ ρ) : (x,y) ∈ core U (3*ρ) := by
  have hp : (x.re,J) ∈ wideBand u :=
    ⟨by linarith [hJ.1,D.positive],by linarith [hJ.2,D.positive]⟩
  have hd : dist (x,y) (embed (x.re,J)) ≤ ρ := by
    rw [Prod.dist_eq]
    refine max_le ?_ (by simpa only [embed,dist_eq_norm] using hy)
    change dist x (x.re:ℂ) ≤ ρ
    rw [dist_eq_norm, ← Complex.abs_im_eq_norm.mpr (show (x - (x.re:ℂ)).re = 0 by simp)]
    simpa using hx
  exact (closedBall_subset_closedBall' (by linarith :
    3*ρ + dist (x,y) (embed (x.re,J)) ≤ 4*ρ)).trans (D.thick _ hp)

theorem action_ball (D : Cylinder u ρ U) {J : ℝ} (hJ : J ∈ Ioo u (2*u)) {v : ℂ}
    (hv : ‖v-(J:ℂ)‖ ≤ ρ) : closedBall v ρ ⊆ Family.actions U := by
  have h : ((0:ℂ),v) ∈ core U (3*ρ) := D.strip hJ (by simpa using D.radius.le) hv
  intro y hy
  apply h
  rw [mem_closedBall, Prod.dist_eq]
  exact max_le (by simpa using (show 0 ≤ 3*ρ by linarith [D.radius]))
    ((mem_closedBall.mp hy).trans (by linarith [D.radius]))

end Cylinder

/-- Neighborhood of the action interval, excluding its real endpoints as
centers. Its interior contains the entire open interval. -/
def actionTube (u r : ℝ) :=
  {v : ℂ | ∃ J ∈ Ioo u (2*u), ‖v - (J:ℂ)‖ < r}

theorem actionTube_nhds {r v : ℝ} (hr : 0 < r) (hv : v ∈ Ioo u (2*u)) :
    actionTube u r ∈ 𝓝 (v:ℂ) :=
  Filter.mem_of_superset (ball_mem_nhds _ hr) fun _ hz =>
    ⟨v,hv,mem_ball_iff_norm.mp hz⟩

def twistLip (ρ B : ℝ) := 2*(τ*B)/ρ
def actionRadius (ρ B : ℝ) := ρ / (16*(twistLip ρ B + 1))

namespace Family

theorem lip_nonneg (H : Family α B C U Z f g) (hr : 0 < ρ) : 0 ≤ twistLip ρ B :=
  div_nonneg (mul_nonneg (by norm_num) (mul_nonneg tau_pos.le H.bounds.1)) hr.le

theorem action_radius (H : Family α B C U Z f g) (hr : 0 < ρ) :
    0 < actionRadius ρ B ∧ 2*actionRadius ρ B < ρ ∧
    twistLip ρ B * (2*actionRadius ρ B) ≤ ρ/8 := by
  have hk := H.lip_nonneg hr
  have hp : 0 < 16*(twistLip ρ B + 1) := by positivity
  have he : actionRadius ρ B * (16*(twistLip ρ B + 1)) = ρ := div_mul_cancel₀ _ hp.ne'
  have ha : 0 < actionRadius ρ B := div_pos hr hp
  exact ⟨ha,by linarith [mul_nonneg ha.le hk],by linarith⟩

theorem size (H : Family α B C U Z f g) {v : ℂ} (hv : v ∈ actions U) :
    ‖(τ:ℂ)*Z v‖ ≤ τ*B := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tau_pos]
  exact mul_le_mul_of_nonneg_left (H.bounds.2.2 (0,v) hv) tau_pos.le

theorem twist_lip (H : Family α B C U Z f g) (D : Cylinder u ρ U)
    {J : ℝ} (hJ : J ∈ Ioo u (2*u)) {v : ℂ} (hv : ‖v-(J:ℂ)‖ ≤ ρ)
    {y : ℂ} (hy : ‖y-v‖ < ρ) :
    ‖(τ:ℂ)*Z y - (τ:ℂ)*Z v‖ ≤ twistLip ρ B * ‖y-v‖ := by
  let L := fun z : ℂ => (τ:ℂ)*Z z
  have sub : ball v ρ ⊆ actions U := ball_subset_closedBall.trans (D.action_ball hJ hv)
  have hd : DifferentiableOn ℂ L (ball v ρ) := fun z hz =>
    ((H.analytic D.isOpen _ (sub hz)).differentiableAt.const_mul _).differentiableWithinAt
  have hm : MapsTo L (ball v ρ) (closedBall (L v) (2*(τ*B))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (H.size (sub hz))
      (H.size (sub (mem_ball_self D.radius))))
  simpa only [dist_eq_norm,L,twistLip] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (mem_ball_iff_norm.mpr hy)

/-- The family supplies a uniform size bound on the twist and a velocity
remainder estimate. These yield the one-turn expansion, including twist
control on the smaller domains used for iteration. -/
theorem expansion (H : Family α B C U Z f g) (D : Cylinder u ρ U) :
    Moser.Expansion α ρ (actionRadius ρ B) (turnError ρ B C) (twistLip ρ B) (τ*B)
      (actionTube u (actionRadius ρ B)) (core U (3*ρ)) Z
      (sections α ρ U f) (turnsC α ρ U f) := by
  obtain ⟨hr,hr₂,hk⟩ := H.action_radius D.radius
  have hr₁ : actionRadius ρ B < ρ := by linarith
  apply H.expansion_of_bounds D.window D.radius hr (H.lip_nonneg D.radius)
  · rintro v ⟨J,hJ,hv⟩
    exact H.size (D.action_ball hJ (hv.trans hr₁).le (mem_closedBall_self D.radius.le))
  · rintro v ⟨J,hJ,hv⟩ y hy
    have hdist : ‖y - (J:ℂ)‖ < 2 * actionRadius ρ B := by
      rw [two_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans_lt (add_lt_add hy hv)
    have hj : ‖(J:ℂ) - (J:ℂ)‖ ≤ ρ := by simpa using D.radius.le
    have ht := H.twist_lip D hJ hj (hdist.trans hr₂)
    have hi := H.real (show (J:ℂ) ∈ actions U from
      D.action_ball hJ hj (mem_closedBall_self D.radius.le))
    have he := (Complex.abs_im_le_norm _).trans (ht.trans
      ((mul_le_mul_of_nonneg_left hdist.le (H.lip_nonneg D.radius)).trans hk))
    simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_im,hi,
      mul_zero,zero_mul,add_zero,sub_zero] using he
  · rintro v ⟨J,hJ,hv⟩ y hy
    exact H.twist_lip D hJ (hv.trans hr₁).le (hy.trans hr₁)
  · rintro v ⟨J,hJ,hv⟩ x y hx hy
    apply D.strip hJ hx.le
    rw [two_mul] at hr₂
    exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
      ((add_lt_add hy hv).trans hr₂).le

/-- Main one-turn construction. The sole geometric inputs are an open
cylinder domain, translation invariance along the real angle and coverage
of the enlarged real band. The same pair of maps works for expansion,
sampling and injectivity. -/
theorem construct (H : Family α B C U Z f g) (hu : 0 < u) (ho : IsOpen U)
    (ht : ∀ z ∈ U, ∀ a : ℝ, z + horizontal a ∈ U)
    (hw : MapsTo embed (wideBand u) U) :
    ∃ ρ, Cylinder u ρ U ∧
      Moser.Expansion α ρ (actionRadius ρ B) (turnError ρ B C) (twistLip ρ B) (τ*B)
        (actionTube u (actionRadius ρ B)) (core U (3*ρ)) Z
        (sections α ρ U f) (turnsC α ρ U f) ∧
      (∀ᶠ h in 𝓝[≠] 0, Dynamics u (C*|h|^3) (g h) (sections α ρ U f h)) ∧
      (∀ᶠ h in 𝓝[≠] 0, InjOn (sections α ρ U f h) (wideBand u)) := by
  obtain ⟨ρ,D⟩ := cylinder_exists hu ho ht hw
  exact ⟨ρ,D,H.expansion D,H.dynamics D.window,H.injection D.window⟩

theorem step (H : Family α B C U Z f g) (D : Cylinder u ρ U) :
    ∀ᶠ h in 𝓝[≠] 0, Sampling.Step u (turnError ρ B C * |h|^3) (sections α ρ U f h) :=
  Sampling.eventually_step_of_expansion (H.expansion D) D.window.real (H.injection D.window)

/-- The only extra input to sample physical arcs is the coordinate lift
from normalization. All assertions about the section are proved above. -/
theorem samples (H : Family α B C U Z f g) (D : Cylinder u ρ U) {c : Bool} {L : ℝ}
    (hn : ∀ᶠ h in 𝓝[≠] 0, ∃ J, Sampling.Normalization α c u h (L*|h|) J (g h)) :
    ∀ᶠ h in 𝓝[≠] 0, ReturnBounds u ((sections α ρ U f h)^[Moser.turns h]) ∧
      SamplesOn α (two α c) u h ((sections α ρ U f h)^[Moser.turns h]) := by
  apply Sampling.real (C := L) D.positive H.bounds.2.1 (H.expansion D).error (H.step D)
  filter_upwards [hn,H.dynamics D.window] with h norm dyn
  obtain ⟨J,hJ⟩ := norm
  exact ⟨J,g h,hJ,dyn⟩

end Family

end Elliptic.Return
