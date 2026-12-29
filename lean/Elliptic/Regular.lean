module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Return
public import Elliptic.Exact

@[expose] public section
noncomputable section
namespace Elliptic.Regular

open Set Filter Topology Metric
open Moser (τ tau_pos embed)
open Sampling (wideBand ReducedField)
open Return
open Exact (SpaceTime hamiltonian)

/-! # Joint regularity of the one-turn Hamiltonian flow

The spatial Cauchy estimate on a *fixed* ball controls the time difference
quotient of the spatial derivative. This gives the mixed derivative under
mere continuity in time of a holomorphic velocity. Only the second pure
time derivative needs the C² real Hamiltonian.
-/

section Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Set Point} {J : Set ℝ} {x : Point} {t : ℝ}

private def dx (f : Point → ℝ → E) (z : Point) (s : ℝ) :=
  fderiv ℂ (fun y => f y s) z

omit [CompleteSpace E] in
private theorem schwarz {f : Point → E} {r M : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (ball x r)) (hb : ∀ z ∈ ball x r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ 2*M/r := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball ha.differentiableOn ?_ hr
  intro z hz
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z hz) (hb x (mem_ball_self hr)))

omit [CompleteSpace E] [NormedSpace ℂ E] in
private theorem close_on_ball {f : Point → ℝ → E} {r ε : ℝ}
    (hc : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry f) p)
    (hsub : closedBall x r ⊆ D) (ht : t ∈ J) (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ z ∈ closedBall x r, ‖f z s - f z t‖ ≤ ε := by
  apply (isCompact_closedBall x r).eventually_forall_of_forall_eventually
  intro z hz
  have h := hc (z,t) ⟨hsub hz,ht⟩
  have c : ContinuousAt (fun p : ℝ × Point => ‖f p.2 p.1 - f p.2 t‖) (t,z) :=
    ((h.comp (f := fun p : ℝ × Point => (p.2,p.1)) (x := (t,z)) (by fun_prop)).sub
      (h.comp (f := fun p : ℝ × Point => (p.2,t)) (x := (t,z)) (by fun_prop))).norm
  exact (c.eventually (gt_mem_nhds (by simpa using he))).mono fun _ h => le_of_lt h

/-- Uniform variation in time on a closed ball gives uniform variation of
the spatial derivative on the concentric half-ball. -/
private theorem dx_cont {f : Point → ℝ → E} (ho : IsOpen D) (hj : IsOpen J)
    (hc : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry f) p)
    (ha : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => f y s) D)
    (p : Point × ℝ) (hp : p ∈ D ×ˢ J) : ContinuousAt (Function.uncurry (dx f)) p := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp.1)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  have c : ContinuousAt (fun z => dx f z p.2) p.1 := (ha _ hp.2).fderiv _ hp.1 |>.continuousAt
  have h := close_on_ball hc hsub hp.2 (show 0 < ε*r/16 by positivity)
  filter_upwards [continuousAt_snd.eventually h,continuousAt_snd.eventually
    (hj.eventually_mem hp.2), continuousAt_fst.eventually (ball_mem_nhds p.1 (half_pos hr)),
    continuousAt_fst.eventually (c.eventually (ball_mem_nhds _ (half_pos he)))] with q hb hq hz hd
  have sub : ball q.1 (r/2) ⊆ closedBall p.1 r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall' (by linarith [mem_ball.mp hz]))
  have sub' := sub.trans hsub
  have d := schwarz (x := q.1) (f := fun z => f z q.2 - f z p.2) (half_pos hr)
    (fun z h => (ha _ hq _ (sub' h)).fun_sub (ha _ hp.2 _ (sub' h)))
    (fun z h => hb z (sub h))
  have hmem := sub' (mem_ball_self (half_pos hr))
  have e := ((ha _ hq _ hmem).differentiableAt.hasFDerivAt.fun_sub
    (ha _ hp.2 _ hmem).differentiableAt.hasFDerivAt).fderiv
  rw [e] at d
  change dist (dx f q.1 q.2) (dx f p.1 p.2) < ε
  refine (dist_triangle _ (dx f q.1 p.2) _).trans_lt ?_
  rw [dist_eq_norm]
  have b : 2 * (ε*r/16) / (r/2) = ε/4 := by field_simp; ring
  rw [b] at d
  change ‖dx f q.1 q.2 - dx f q.1 p.2‖ ≤ ε/4 at d
  change dist (dx f q.1 p.2) (dx f p.1 p.2) < ε/2 at hd
  linarith

/-- Apply the same estimate to the first-order remainder in time. This
commutes the two derivatives without assuming joint differentiability. -/
private theorem dx_time {f v : Point → ℝ → Point} (ho : IsOpen D) (hj : IsOpen J)
    (hc : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry v) p)
    (ha : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => f y s) D)
    (hv : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => v y s) D)
    (hd : ∀ y ∈ D, ∀ s ∈ J, HasDerivAt (f y) (v y s) s)
    (hx : x ∈ D) (ht : t ∈ J) : HasDerivAt (dx f x) (dx v x t) t := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  have h := close_on_ball hc hsub ht (show 0 < ε*r/2 by positivity)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (h.and (hj.eventually_mem ht))
  filter_upwards [ball_mem_nhds t hδ] with s hs
  have hs' := (hb hs).2
  let R (z : Point) := f z s - f z t - (s-t) • v z t
  have b (z : Point) (hz : z ∈ ball x r) : ‖R z‖ ≤ ε*r/2 * ‖s-t‖ := by
    have hz' := ball_subset_closedBall hz
    have d (a : ℝ) (ha : a ∈ ball t δ) :
        HasDerivWithinAt (fun u => f z u - (u-t) • v z t)
          (v z a - v z t) (ball t δ) a := by
      simpa only [one_smul] using ((hd z (hsub hz') a (hb ha).2).fun_sub
        (((hasDerivAt_id' a).sub_const t).smul_const (v z t))).hasDerivWithinAt
    have e := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le d
      (fun a ha => (hb ha).1 z hz') (mem_ball_self hδ) hs
    simpa only [R,sub_self,zero_smul,sub_zero,sub_right_comm] using e
  have a : AnalyticOnNhd ℂ R (ball x r) := by
    intro z hz
    have h := hsub (ball_subset_closedBall hz)
    have m := (hv t ht z h).const_smul (c := ((s-t:ℝ):ℂ))
    simp only [Pi.smul_def,Complex.coe_smul] at m
    exact ((ha s hs' z h).fun_sub (ha t ht z h)).fun_sub m
  have e := schwarz hr a b
  have d : HasFDerivAt R (dx f x s - dx f x t - (s-t) • dx v x t) x :=
    ((ha s hs' x hx).differentiableAt.hasFDerivAt.fun_sub
      (ha t ht x hx).differentiableAt.hasFDerivAt).fun_sub
        ((hv t ht x hx).differentiableAt.hasFDerivAt.const_smul (s-t))
  rw [d.fderiv] at e
  exact e.trans_eq (by field_simp)

end Spatial

section Joint

open ContinuousLinearMap
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X × ℝ} {n : ℕ}

private theorem joint {f : X × ℝ → E} {A : X × ℝ → X →L[ℝ] E} {v : X × ℝ → E}
    (hA : ContDiffAt ℝ n A p) (hv : ContDiffAt ℝ n v p)
    (h : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x => f (x,q.2)) (A q) q.1 ∧
      HasDerivAt (fun s => f (q.1,s)) (v q) q.2) : ContDiffAt ℝ (n+1) f p := by
  let B : X × ℝ → ℝ →L[ℝ] E := fun q => toSpanSingleton ℝ (v q)
  have hB : ContDiffAt ℝ n B p := (toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.contDiff
    |>.contDiffAt.comp p hv
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun q => (A q).coprod (B q), ?_, ?_⟩
  · have he : ∀ᶠ q in 𝓝 p, HasFDerivAt f ((A q).coprod (B q)) q := by
      filter_upwards [eventually_eventually_nhds.mpr h, hA.eventually (by simp),
        hB.eventually (by simp)] with q hq ha hb
      exact (hasStrictFDerivAt_uncurry_coprod (f := fun x s => f (x,s))
        (f₁ := fun x s => A (x,s)) (f₂ := fun x s => B (x,s))
        (hq.mono fun _ hy => hy.1) (hq.mono fun _ hy => hy.2.hasFDerivAt)
        ha.continuousAt hb.continuousAt).hasFDerivAt
    exact ⟨_,he,fun _ hq => hq⟩
  · simp only [← comp_fst_add_comp_snd]
    exact (hA.clm_comp contDiffAt_const).add (hB.clm_comp contDiffAt_const)

end Joint

section Holomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {D : Set Point} {J : Set ℝ}

private theorem joint_one {f v : Point → ℝ → E} (ho : IsOpen D) (hj : IsOpen J)
    (hc : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry f) p)
    (ha : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => f y s) D)
    (cv : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry v) p)
    (hd : ∀ y ∈ D, ∀ s ∈ J, HasDerivAt (f y) (v y s) s)
    (p : Point × ℝ) (hp : p ∈ D ×ˢ J) :
    ContDiffAt ℝ 1 (Function.uncurry f) p := by
  have hs := (ho.prod hj).mem_nhds hp
  let L := ContinuousLinearMap.restrictScalarsIsometry ℂ Point E ℝ ℝ
  apply joint (n := 0) (A := L ∘ Function.uncurry (dx f)) (v := Function.uncurry v)
  · exact contDiffAt_zero.mpr ⟨_,hs,fun q hq =>
      (L.continuous.continuousAt.comp (dx_cont ho hj hc ha q hq)).continuousWithinAt⟩
  · exact contDiffAt_zero.mpr ⟨_,hs,fun q hq => (cv q hq).continuousWithinAt⟩
  · exact eventually_of_mem hs fun q hq =>
      ⟨((ha _ hq.2 _ hq.1).differentiableAt.hasFDerivAt.restrictScalars ℝ),hd _ hq.1 _ hq.2⟩

end Holomorphic

/-- Complex data on an open interval. -/
private structure ArcData (D : Set Point) (J : Set ℝ) (f v : Point → ℝ → Point) : Prop where
  op : IsOpen D
  time : IsOpen J
  cont : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry f) p
  analytic : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => f y s) D
  velocity : ∀ p ∈ D ×ˢ J, ContinuousAt (Function.uncurry v) p
  va : ∀ s ∈ J, AnalyticOnNhd ℂ (fun y => v y s) D
  ode : ∀ y ∈ D, ∀ s ∈ J, HasDerivAt (f y) (v y s) s

private def realSlice (f : Point → ℝ → Point) (p : SpaceTime) :=
  Return.realPart (f (embed p.1) p.2)

private def liftPoint (p : SpaceTime) := (incl p.1,p.2)

private theorem lift_smooth (p : SpaceTime) : ContDiffAt ℝ 1 liftPoint p :=
  (incl.contDiff.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd

namespace ArcData

variable {D : Set Point} {J : Set ℝ} {f v : Point → ℝ → Point} {p : SpaceTime}

private theorem one (a : ArcData D J f v) (hp : liftPoint p ∈ D ×ˢ J) :
    ContDiffAt ℝ 1 (realSlice f) p :=
  Return.realPart.contDiff.contDiffAt.comp p
    ((joint_one a.op a.time a.cont a.analytic a.velocity a.ode _ hp).comp p (lift_smooth p))

private theorem two (a : ArcData D J f v) (hp : liftPoint p ∈ D ×ˢ J)
    (hv : ContDiffAt ℝ 1 (realSlice v) p) : ContDiffAt ℝ 2 (realSlice f) p := by
  have d := joint_one (f := dx f) (v := dx v) a.op a.time
    (dx_cont a.op a.time a.cont a.analytic) (fun t ht => (a.analytic t ht).fderiv)
    (dx_cont a.op a.time a.velocity a.va)
    (fun _ hx _ ht => dx_time a.op a.time a.velocity a.analytic a.va a.ode hx ht) _ hp
  let L := ContinuousLinearMap.restrictScalarsIsometry ℂ Point Point ℝ ℝ
  let A : SpaceTime → SectionPoint →L[ℝ] SectionPoint :=
    fun q => Return.realPart.comp ((L (dx f (embed q.1) q.2)).comp incl)
  apply joint (n := 1) (A := A) (v := realSlice v) _ hv
  · filter_upwards [(lift_smooth p).continuousAt.eventually
      ((a.op.prod a.time).eventually_mem hp)] with q hq
    have h := (a.analytic q.2 hq.2 (incl q.1) hq.1).differentiableAt.hasFDerivAt
    exact ⟨Return.realPart.hasFDerivAt.comp q.1
      ((h.restrictScalars ℝ).comp q.1 incl.hasFDerivAt),
      Return.realPart.hasFDerivAt.comp_hasDerivAt q.2 (a.ode _ hq.1 _ hq.2)⟩
  · have hd := L.toContinuousLinearMap.contDiff.contDiffAt.comp p (d.comp p (lift_smooth p))
    exact contDiffAt_const.clm_comp (hd.clm_comp contDiffAt_const)

end ArcData

/-! ## Reflection at the two ends of the turn

Write c for the nearest time in the turn and m for 2c - t. Extend f by
f(m) + 2(t-c)v(c), where v is its velocity. The new velocity is
2v(c) - v(m). This matches both derivatives at the two joins, while
retaining holomorphy in the starting point for every fixed time.
-/

private def clip (t : ℝ) := min (max t 0) τ
private def mirror (t : ℝ) := 2 * clip t - t
private def longer := Ioo (-τ) (2*τ)

private theorem clip_mem (t : ℝ) : clip t ∈ Icc 0 τ :=
  ⟨le_min (le_max_right ..) tau_pos.le,min_le_right ..⟩

private theorem clip_left {t : ℝ} (h : t ≤ 0) : clip t = 0 :=
  by simp [clip,max_eq_right h,min_eq_left tau_pos.le]

private theorem clip_right {t : ℝ} (h : τ ≤ t) : clip t = τ :=
  min_eq_right (h.trans (le_max_left ..))

private theorem clip_eq {t : ℝ} (h : t ∈ Icc 0 τ) : clip t = t :=
  by simp [clip,max_eq_left h.1,min_eq_left h.2]

private theorem mirror_eq {t : ℝ} (h : t ∈ Icc 0 τ) : mirror t = t := by
  rw [mirror,clip_eq h]; ring

private theorem longer_mem {t : ℝ} (h : t ∈ Icc 0 τ) : t ∈ longer :=
  ⟨by linarith [h.1,tau_pos],by linarith [h.2,tau_pos]⟩

private theorem mirror_mem {t : ℝ} (h : t ∈ longer) : mirror t ∈ Icc 0 τ := by
  rcases le_total t 0 with l|l
  · rw [mirror,clip_left l]
    constructor <;> linarith [h.1]
  rcases le_total τ t with r|r
  · rw [mirror,clip_right r]
    constructor <;> linarith [h.2]
  rw [mirror_eq ⟨l,r⟩]; exact ⟨l,r⟩

private theorem clip_cont : Continuous clip := by unfold clip; fun_prop
private theorem mirror_cont : Continuous mirror :=
  (continuous_const.mul clip_cont).sub continuous_id'

private def extend (f v : Point → ℝ → Point) (z : Point) (t : ℝ) :=
  f z (mirror t) + (2*(t-clip t)) • v z (clip t)

private def speedExt (v : Point → ℝ → Point) (z : Point) (t : ℝ) :=
  v z (clip t) + v z (clip t) - v z (mirror t)

private theorem extend_eq (f v : Point → ℝ → Point) (z : Point) {t : ℝ} (h : t ∈ Icc 0 τ) :
    extend f v z t = f z t := by simp [extend,clip_eq h,mirror_eq h]

private theorem speedExt_eq (v : Point → ℝ → Point) (z : Point) {t : ℝ} (h : t ∈ Icc 0 τ) :
    speedExt v z t = v z t := by simp [speedExt,clip_eq h,mirror_eq h]

private theorem extend_deriv {f v : Point → ℝ → Point} {z : Point}
    (h : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (f z) (v z t) (Icc 0 τ) t)
    {t : ℝ} (ht : t ∈ longer) :
    HasDerivAt (extend f v z) (speedExt v z t) t := by
  have outside (s : Set ℝ) (a : ℝ) (hc : IsClosed s)
      (he : ∀ r ∈ s, clip r = a) (hm : MapsTo (fun r => 2*a-r) s (Icc 0 τ)) :
      HasDerivWithinAt (extend f v z) (speedExt v z t) s t := by
    by_cases hs : t ∈ s
    · have de : HasDerivWithinAt (fun r => 2*a-r) (-1) s t :=
        ((hasDerivAt_id' t).const_sub (2*a)).hasDerivWithinAt
      have d := (h _ (hm hs)).scomp t de hm
      have d' := (((hasDerivAt_id' t).sub_const a).const_mul 2).smul_const (v z a)
      apply ((d.fun_add d'.hasDerivWithinAt).congr_of_mem _ hs).congr_deriv
      · simp only [speedExt,mirror,he t hs,neg_smul,one_smul,mul_one,two_smul]
        abel
      · intro r hr
        simp only [extend,mirror,he r hr,Function.comp_apply]
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hc.closure_eq])
  have middle : HasDerivWithinAt (extend f v z) (speedExt v z t) (Icc 0 τ) t := by
    by_cases hm : t ∈ Icc 0 τ
    · rw [speedExt_eq v z hm]
      exact (h t hm).congr_of_mem (fun _ => extend_eq _ _ _) hm
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  have l := outside (Icc (-τ) 0) 0 isClosed_Icc (fun _ hr => clip_left hr.2)
    (by intro r hr; constructor <;> linarith [hr.1,hr.2])
  have r := outside (Icc τ (2*τ)) τ isClosed_Icc (fun _ hr => clip_right hr.1)
    (by intro r hr; constructor <;> linarith [hr.1,hr.2])
  apply ((l.union middle).union r).hasDerivAt
  rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr tau_pos.le) tau_pos.le,
    Icc_union_Icc_eq_Icc (by linarith [tau_pos]) (by linarith [tau_pos])]
  exact Icc_mem_nhds ht.1 ht.2

private theorem extend_data {D : Set Point} {f v : Point → ℝ → Point}
    (ho : IsOpen D)
    (hc : ContinuousOn (Function.uncurry f) (D ×ˢ Icc 0 τ))
    (ha : ∀ t ∈ Icc 0 τ, AnalyticOnNhd ℂ (fun z => f z t) D)
    (cv : ContinuousOn (Function.uncurry v) (D ×ˢ Icc 0 τ))
    (av : ∀ t ∈ Icc 0 τ, AnalyticOnNhd ℂ (fun z => v z t) D)
    (hd : ∀ z ∈ D, ∀ t ∈ Icc 0 τ, HasDerivWithinAt (f z) (v z t) (Icc 0 τ) t) :
    ArcData D longer (extend f v) (speedExt v) := by
  have hj : IsOpen longer := isOpen_Ioo
  have cb : ContinuousOn (fun p : Point × ℝ => v p.1 (clip p.2)) (D ×ˢ longer) :=
    cv.comp (s := D ×ˢ longer) (f := fun p : Point × ℝ => (p.1,clip p.2))
      (continuous_fst.prodMk (clip_cont.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,clip_mem _⟩)
  have cm {g : Point → ℝ → Point}
      (c : ContinuousOn (Function.uncurry g) (D ×ˢ Icc 0 τ)) :
      ContinuousOn (fun p : Point × ℝ => g p.1 (mirror p.2)) (D ×ˢ longer) :=
    c.comp (s := D ×ˢ longer) (f := fun p : Point × ℝ => (p.1,mirror p.2))
      (continuous_fst.prodMk (mirror_cont.comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1,mirror_mem hp.2⟩)
  refine ⟨ho,hj,?_,?_,?_,?_,fun z hz _ ht => extend_deriv (hd z hz) ht⟩
  · intro p hp
    have b : Continuous (fun p : Point × ℝ => 2*(p.2 - clip p.2)) :=
      continuous_const.mul (continuous_snd.sub (clip_cont.comp continuous_snd))
    exact ((cm hc).add (b.continuousOn.smul cb)).continuousAt ((ho.prod hj).mem_nhds hp)
  · intro t ht z hz
    have b := (av _ (clip_mem t) z hz).const_smul (c := ((2*(t-clip t):ℝ):ℂ))
    simp only [Pi.smul_def,Complex.coe_smul] at b
    exact (ha _ (mirror_mem ht) z hz).fun_add b
  · intro p hp
    exact ((cb.add cb).sub (cm cv)).continuousAt ((ho.prod hj).mem_nhds hp)
  · intro t ht z hz
    have b := av _ (clip_mem t) z hz
    exact (b.fun_add b).fun_sub (av _ (mirror_mem ht) z hz)

section Odd

open ContinuousLinearMap

private def fixedTime : SpaceTime →L[ℝ] SpaceTime :=
  (fst ℝ SectionPoint ℝ).prod 0
private def reversed : SpaceTime →L[ℝ] SpaceTime :=
  (fst ℝ SectionPoint ℝ).prod (-(snd ℝ SectionPoint ℝ))

private def oddExt (g : SpaceTime → SectionPoint) (q : SpaceTime) :=
  g (q.1,clip q.2) + g (q.1,clip q.2) - g (q.1,mirror q.2)

/-- On the central strip the same formula for the differential works,
because twice the spatial projection minus time reversal is the identity. -/
private def oddDiff (g : SpaceTime → SectionPoint) (q : SpaceTime) :=
  (fderiv ℝ g (q.1,clip q.2)).comp fixedTime + (fderiv ℝ g (q.1,clip q.2)).comp fixedTime -
  (fderiv ℝ g (q.1,mirror q.2)).comp reversed

private theorem odd_deriv {g : SpaceTime → SectionPoint} {q : SpaceTime}
    (hc : DifferentiableAt ℝ g (q.1,clip q.2))
    (hm : DifferentiableAt ℝ g (q.1,mirror q.2)) :
    HasFDerivAt (oddExt g) (oddDiff g q) q := by
  have out (s : Set ℝ) (a : ℝ) (hs : IsClosed s) (he : ∀ t ∈ s, clip t = a) :
      HasFDerivWithinAt (oddExt g) (oddDiff g q) (Prod.snd ⁻¹' s) q := by
    by_cases hq : q.2 ∈ s
    · have df : HasFDerivAt (fun p : SpaceTime => (p.1,a)) fixedTime q :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
      have dr : HasFDerivAt (fun p : SpaceTime => (p.1,2*a-p.2)) reversed q :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub _)
      unfold oddDiff
      rw [mirror,he _ hq] at hm ⊢
      rw [he _ hq] at hc
      have b := hc.hasFDerivAt.comp q df
      apply ((b.fun_add b).fun_sub (hm.hasFDerivAt.comp q dr)).hasFDerivWithinAt.congr' _ hq
      intro p hp
      simp only [oddExt,mirror,he p.2 hp,Function.comp_apply]
    · exact HasFDerivWithinAt.of_notMem_closure
        (by rw [(hs.preimage continuous_snd).closure_eq]; exact hq)
  have mid : HasFDerivWithinAt (oddExt g) (oddDiff g q) (Prod.snd ⁻¹' Icc 0 τ) q := by
    by_cases hq : q.2 ∈ Icc 0 τ
    · have e : oddDiff g q = fderiv ℝ g q := by
        unfold oddDiff
        rw [mirror_eq hq,clip_eq hq]
        apply ContinuousLinearMap.ext
        intro y
        simp only [add_apply,sub_apply,comp_apply,← map_add,← map_sub]
        congr 1
        rw [map_add]
        change (y.1,(0:ℝ)) + (y.1,0) - (y.1,-y.2) = y
        ext <;> simp
      rw [e]
      rw [clip_eq hq] at hc
      apply hc.hasFDerivAt.hasFDerivWithinAt.congr' _ hq
      intro p hp
      have ht : p.2 ∈ Icc 0 τ := hp
      simp [oddExt,clip_eq ht,mirror_eq ht]
    · exact HasFDerivWithinAt.of_notMem_closure
        (by rw [(isClosed_Icc.preimage continuous_snd).closure_eq]; exact hq)
  have l := out (Iic 0) 0 isClosed_Iic (fun _ h => clip_left h)
  have r := out (Ici τ) τ isClosed_Ici (fun _ h => clip_right h)
  apply (l.union (mid.union r)).hasFDerivAt
  rw [← preimage_union, ← preimage_union,Icc_union_Ici_eq_Ici tau_pos.le,
    Iic_union_Ici,preimage_univ]
  exact univ_mem

private theorem odd_regular {g : SpaceTime → SectionPoint} {p : SpaceTime}
    (hp : p.2 ∈ Icc 0 τ) (hg : ContDiffAt ℝ 1 g p) : ContDiffAt ℝ 1 (oddExt g) p := by
  have c : Continuous (fun q : SpaceTime => (q.1,clip q.2)) :=
    continuous_fst.prodMk (clip_cont.comp continuous_snd)
  have m : Continuous (fun q : SpaceTime => (q.1,mirror q.2)) :=
    continuous_fst.prodMk (mirror_cont.comp continuous_snd)
  have e : ∀ᶠ q : SpaceTime in 𝓝 p, ContDiffAt ℝ 1 g (q.1,clip q.2) ∧
      ContDiffAt ℝ 1 g (q.1,mirror q.2) :=
    (c.continuousAt.eventually (ContDiffAt.eventually
      (by simpa only [clip_eq hp] using hg) (by simp))).and
      (m.continuousAt.eventually (ContDiffAt.eventually
        (by simpa only [mirror_eq hp] using hg) (by simp)))
  refine contDiffAt_one_iff.mpr ⟨oddDiff g,_,e,?_,?_⟩
  · intro q hq
    have a := (hq.1.continuousAt_fderiv one_ne_zero).comp (x := q) c.continuousAt
    have b := (hq.2.continuousAt_fderiv one_ne_zero).comp (x := q) m.continuousAt
    exact (((a.clm_comp continuousAt_const).add (a.clm_comp continuousAt_const)).sub
      (b.clm_comp continuousAt_const)).continuousWithinAt
  · intro q hq
    exact odd_deriv (hq.1.differentiableAt one_ne_zero) (hq.2.differentiableAt one_ne_zero)

end Odd

/-! ## Local data from the moving-frame Picard construction -/

variable {u ρ α h B C : ℝ} {Ω U : Set Point} {Z : ℂ → ℂ}
  {F : Return.Field} {G : ReducedField} {H : SpaceTime → ℝ}
  {z : Point} {p : SectionPoint} {t : ℝ}

private def velocity (F : Return.Field) (f : Point → ℝ → Point) (z : Point) (t : ℝ) :=
  F t (f z t)

/-- Real trajectory, extended across the endpoints so that the ambient
derivatives of the map in both arguments can be used in the action. -/
def turnFlow (α ρ : ℝ) (U : Set Point) (F : Return.Field) (w : SpaceTime) : SectionPoint :=
  let c := min (max w.2 0) τ
  let y := trajectory α ρ U F (embed w.1)
  Return.realPart (y (2*c-w.2) + (2*(w.2-c)) • F c (y c))

theorem turnFlow_eq (α ρ : ℝ) (U : Set Point) (F : Return.Field) (p : SectionPoint)
    (ht : t ∈ Icc 0 τ) :
    turnFlow α ρ U F (p,t) = Return.realPart (trajectory α ρ U F (embed p) t) :=
  congrArg Return.realPart
    (extend_eq (trajectory α ρ U F) (velocity F (trajectory α ρ U F)) (embed p) ht)

/-- On the full ball of starts from the Picard theorem we also need the
ODE and the range bound, since the window need not be open. -/
private theorem near_solution (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h) (hz : z ∈ Ω) {w : Point} (hw : w ∈ ball z ρ) :
    Solution F (core U ρ) τ (trajectory α ρ U F w) := by
  obtain ⟨sol,_,_⟩ := flow_on_ball (M := ⟨speed B C h,N.speed_nonneg⟩)
    (r := ⟨ρ,W.radius.le⟩) tau_pos.le (N.moving_continuous W)
    (fun t ht => (N.moving_analytic W t ht).mono (core_subset W.radius.le))
    (N.moving_lip W hs) (fun t _ y hy => N.moving_bound W hs t y (core_subset W.radius.le hy))
    (W.closed hz) hs.2
  have hy := (sol w (ball_subset_closedBall hw)).2
  constructor
  · intro t ht
    unfold trajectory
    rw [smul_horizontal]
    exact W.core_translate (hy.stays ht) _
  · intro t ht
    have hd := (hy.ode t ht).fun_add ((hasDerivWithinAt_id t _).smul_const (horizontal α))
    rw [one_smul,moving,sub_add_cancel] at hd
    exact hd

private theorem near_real (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h) (hz : z ∈ Ω) (hp : embed p ∈ ball z ρ) (ht : t ∈ Icc 0 τ) :
    embed (Return.realPart (trajectory α ρ U F (embed p) t)) =
      trajectory α ρ U F (embed p) t := by
  have sub : closedBall (embed p) ρ ⊆ core U ρ :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.mp hp] :
      ρ + dist (embed p) z ≤ 2*ρ)).trans (W.closed hz)
  obtain ⟨y,_,_,eq⟩ := (N.moving_real W).real_flow (r := ⟨ρ,W.radius.le⟩)
    (M := ⟨speed B C h,N.speed_nonneg⟩) tau_pos.le (N.moving_continuous W) (N.moving_lip W hs)
    (fun s _ w hw => N.moving_bound W hs s w (core_subset W.radius.le hw)) sub hs.2
  have e : trajectory α ρ U F (embed p) t = embed (y t + t • (α,(0:ℝ))) := by
    have hv : incl (α,0) = horizontal α := by simp [incl_apply,embed,horizontal]
    unfold trajectory
    rw [eq ht,Function.comp_apply,← incl_apply (_ + _),map_add,map_smul,hv,incl_apply]
  rw [e,realPart_embed]

private theorem turn_data (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h) (hz : z ∈ Ω) :
    let f := trajectory α ρ U F
    ArcData (ball z ρ) longer (extend f (velocity F f)) (speedExt (velocity F f)) := by
  obtain ⟨ha,hc,_⟩ := N.trajectory_uniform W hs hz
  have mem (w : Point) (hw : w ∈ ball z ρ) (s : ℝ) (hs' : s ∈ Icc 0 τ) :
      trajectory α ρ U F w s ∈ U :=
    core_subset W.radius.le ((near_solution N W hs hz hw).stays hs')
  apply extend_data isOpen_ball hc ha
  · exact N.continuous.comp (continuousOn_snd.prodMk hc) (fun q hq =>
      ⟨hq.2,mem _ hq.1 _ hq.2⟩)
  · intro s hs' w hw
    exact (N.analytic s hs' _ (mem w hw s hs')).comp
      (f := fun y => trajectory α ρ U F y s) (ha s hs' w hw)
  · intro w hw
    exact (near_solution N W hs hz hw).ode

/-- The spatial margin holds even when the starting point belongs to an
edge of the wide band. -/
theorem turnFlow_mem (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h) (hp : embed p ∈ Ω) (ht : t ∈ Icc 0 τ) :
    embed (turnFlow α ρ U F (p,t)) ∈ core U ρ := by
  rw [turnFlow_eq _ _ _ _ _ ht,N.real_trajectory W hs hp t ht]
  exact (N.solves W hs hp).2.stays ht

private theorem ham_one {q : SpaceTime} (hh : ContDiffAt ℝ 2 H q) :
    ContDiffAt ℝ 1 (hamiltonian H) q := by
  have hd := hh.fderiv_right (m := 1) (by norm_num)
  exact (hd.clm_apply contDiffAt_const).prodMk (hd.clm_apply contDiffAt_const).neg

private theorem velocity_eq (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h)
    (hf : RealForm F (fun s y => hamiltonian H (y,s)) τ U)
    (hz : z ∈ Ω) (hp : embed p ∈ ball z ρ) (ht : t ∈ Icc 0 τ) :
    Return.realPart (velocity F (trajectory α ρ U F) (embed p) t) =
      hamiltonian H (turnFlow α ρ U F (p,t),t) := by
  have hr := near_real N W hs hz hp ht
  have hm := core_subset W.radius.le ((near_solution N W hs hz hp).stays ht)
  have e := hf t ht (Return.realPart (trajectory α ρ U F (embed p) t)) (by rwa [hr])
  rw [hr] at e
  rw [turnFlow_eq _ _ _ _ _ ht,velocity,e,realPart_embed]

/-- Ambient joint C² regularity, including at both endpoints. The real
Hamiltonian only needs to be C² at the point in question. -/
theorem turnFlow_regular (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h)
    (hf : RealForm F (fun s y => hamiltonian H (y,s)) τ U)
    (hp : embed p ∈ Ω) (ht : t ∈ Icc 0 τ)
    (hh : ContDiffAt ℝ 2 H (turnFlow α ρ U F (p,t),t)) :
    ContDiffAt ℝ 2 (turnFlow α ρ U F) (p,t) := by
  have a := turn_data N W hs hp
  have hq : liftPoint (p,t) ∈ ball (embed p) ρ ×ˢ longer :=
    ⟨mem_ball_self W.radius,longer_mem ht⟩
  have h1 : ContDiffAt ℝ 1 (turnFlow α ρ U F) (p,t) := a.one hq
  let g : SpaceTime → SectionPoint := fun q => hamiltonian H (turnFlow α ρ U F q,q.2)
  have hg : ContDiffAt ℝ 1 g (p,t) :=
    (ham_one hh).comp (f := fun q : SpaceTime => (turnFlow α ρ U F q,q.2))
      (p,t) (h1.prodMk contDiffAt_snd)
  apply a.two hq
  apply (odd_regular (p := (p,t)) ht hg).congr_of_eventuallyEq
  filter_upwards [(lift_smooth (p,t)).continuousAt.eventually
    ((isOpen_ball.prod (show IsOpen longer from isOpen_Ioo)).eventually_mem hq)] with q hq'
  have eq := fun {s : ℝ} (hs' : s ∈ Icc 0 τ) =>
    velocity_eq N W hs hf hp (p := q.1) hq'.1 hs'
  simp only [realSlice,speedExt,map_sub,map_add,oddExt,g,eq (clip_mem q.2),
    eq (mirror_mem (t := q.2) hq'.2)]

/-- The actual section map in Return satisfies all of Exact.Flow.
Only the values of the field on the real locus over one turn are used. -/
theorem flow (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h)
    (hf : RealForm F (fun s y => hamiltonian H (y,s)) τ U)
    (hh : ∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → ContDiffAt ℝ 2 H (y,s)) :
    Exact.Flow u H (turnFlow α ρ U F) (sectionMap α ρ U F) := by
  have smooth (p : SectionPoint) (hp : p ∈ wideBand u) (t : ℝ) (ht : t ∈ Icc 0 τ) :=
    hh t ht _ (core_subset W.radius.le (turnFlow_mem N W hs (W.real hp) ht))
  refine ⟨fun p hp t ht => turnFlow_regular N W hs hf (W.real hp) ht (smooth p hp t ht),
    smooth,?_,?_,?_⟩
  · intro p hp
    rw [turnFlow_eq _ _ _ _ _ (left_mem_Icc.mpr tau_pos.le),
      (N.solves W hs (W.real hp)).1,realPart_embed]
  · intro p _
    exact turnFlow_eq _ _ _ _ _ (right_mem_Icc.mpr tau_pos.le)
  · intro p hp t ht
    have a := turn_data N W hs (W.real hp)
    have hmem : embed p ∈ ball (embed p) ρ := mem_ball_self W.radius
    have d := Return.realPart.hasFDerivAt.comp_hasDerivAt t
      (a.ode _ hmem _ (longer_mem ht))
    rw [speedExt_eq _ _ ht,velocity_eq N W hs hf (W.real hp) hmem ht] at d
    exact d.hasDerivWithinAt

/-- Periodicity of the Hamiltonian only in the angular coordinate suffices.
The positive core radius gives a whole neighborhood for the identity. -/
theorem periodicAlong (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h)
    (hper : ∀ q : SpaceTime, embed q.1 ∈ U → H (q + (Exact.shift,0)) = H q) :
    Exact.PeriodicAlong u H (turnFlow α ρ U F) := by
  intro p hp t ht
  have h := turnFlow_mem N W hs (W.real hp) ht
  have c : Continuous (fun w : SpaceTime => incl w.1) := incl.continuous.comp continuous_fst
  filter_upwards [c.continuousAt.eventually (eventually_mem_set.mpr
    (closedBall_mem_nhds (incl (turnFlow α ρ U F (p,t))) W.radius))] with q hq
  exact hper q (h hq)

/-- One-turn bridge for a single energy on any window, in particular the
window of a Return.Cylinder. -/
theorem hamiltonianReturn (N : NormalField α h B C U Z F G) (W : Window u ρ Ω U)
    (hs : Return.Small ρ B C h)
    (hf : RealForm F (fun s y => hamiltonian H (y,s)) τ U)
    (hh : ∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → ContDiffAt ℝ 2 H (y,s))
    (hper : ∀ q : SpaceTime, embed q.1 ∈ U → H (q + (Exact.shift,0)) = H q) :
    Exact.HamiltonianReturn u (sectionMap α ρ U F) :=
  ⟨H,turnFlow α ρ U F,flow N W hs hf hh,periodicAlong N W hs hper⟩

/-- For a time-periodic Hamiltonian the angular identity can also be
checked just on the closed turn. -/
theorem hamiltonianReturn_of_periodic (N : NormalField α h B C U Z F G)
    (D : Return.Cylinder u ρ U) (hs : Return.Small ρ B C h)
    (hf : RealForm F (fun s y => hamiltonian H (y,s)) τ U)
    (hh : ∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → ContDiffAt ℝ 2 H (y,s))
    (angle : ∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → H (y + Exact.shift,s) = H (y,s))
    (time : ∀ y, embed y ∈ U → Function.Periodic (fun s => H (y,s)) τ) :
    Exact.HamiltonianReturn u (sectionMap α ρ U F) := by
  apply hamiltonianReturn N D.window hs hf hh
  rintro ⟨y,s⟩ hy
  have hy' : embed (y + Exact.shift) ∈ U := by
    have e : incl Exact.shift = horizontal τ := by simp [incl_apply,Exact.shift,embed,horizontal]
    rw [← incl_apply,map_add,e,incl_apply]
    exact D.translate _ hy _
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico tau_pos s 0
  rw [zero_add] at hk
  have l := ((time _ hy').zsmul k).sub_eq s
  have r := ((time _ hy).zsmul k).sub_eq s
  change H (y + Exact.shift,s+0) = H (y,s)
  rw [add_zero]
  exact l.symm.trans ((angle _ (Ico_subset_Icc_self hk) y hy).trans r)

/-- Family version, with no choice of a common time extension required. -/
theorem eventually_hamiltonianReturn {f : ℝ → Return.Field} {g : ℝ → ReducedField}
    (N : Return.Family α B C U Z f g) (W : Window u ρ Ω U)
    (ham : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∃ H : SpaceTime → ℝ,
      RealForm (f h) (fun s y => hamiltonian H (y,s)) τ U ∧
      (∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → ContDiffAt ℝ 2 H (y,s)) ∧
      (∀ q : SpaceTime, embed q.1 ∈ U → H (q + (Exact.shift,0)) = H q)) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), Exact.HamiltonianReturn u (sections α ρ U f h) := by
  filter_upwards [N,eventually_small W.radius B C,ham] with h hn hs ha
  obtain ⟨H,hf,hh,hp⟩ := ha
  exact hamiltonianReturn hn W hs hf hh hp

/-- Apply the one-turn exactness argument to the holomorphic family of
section maps. The cylinder gives the two complex edge margins. -/
theorem eventually_smoothIntersects {f : ℝ → Return.Field} {g : ℝ → ReducedField}
    (N : Return.Family α B C U Z f g) (D : Return.Cylinder u ρ U)
    (ham : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∃ H : SpaceTime → ℝ,
      RealForm (f h) (fun s y => hamiltonian H (y,s)) τ U ∧
      (∀ s ∈ Icc 0 τ, ∀ y, embed y ∈ U → ContDiffAt ℝ 2 H (y,s)) ∧
      (∀ q : SpaceTime, embed q.1 ∈ U → H (q + (Exact.shift,0)) = H q)) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), Moser.SmoothIntersects u ((sections α ρ U f h)^[Moser.turns h]) :=
  Exact.eventually_smoothIntersects_of_expansion D.positive (N.expansion D) D.radius
    (Exact.wide_of_thick D.thick) (eventually_hamiltonianReturn N D.window ham)

end Elliptic.Regular
