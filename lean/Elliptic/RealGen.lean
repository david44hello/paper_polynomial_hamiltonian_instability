module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Generating

/-!
# Real restriction and symmetries of the type-2 generating function

* `I_periods` and `φ_periods` give the two deck laws for complex inputs.
* `I_conj` and `φ_conj` reflect all variables, including the energy.
* `realS` is the real restriction in (J, θ) order. Its partial gradients
  become I and φ after the inclusion `ofRealV`.
* `phaseS` takes mixed pairs (θᵢ, Jᵢ) in `PhasePoint 2`. Use `phaseS_contDiffAt`,
  `phaseS_old` and `phaseS_new` with the canonical maps.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Generating
open Elliptic.Fourier Set Filter Metric
open scoped Topology ComplexConjugate

/-! ## Deck transformations on the complex cover -/

variable {a D R : ℝ} {c : Bool} {J θ : V} {h : ℂ}

/-- The increment of the lifted angle for an integral winding vector. -/
def period (k : Mode) : V :=
  ((2 * Real.pi : ℝ) * (k.1 : ℂ), (2 * Real.pi : ℝ) * (k.2 : ℂ))

@[simp] theorem mem_domain_periods (D R : ℝ) (J θ : V) (k : Mode) :
    (J, θ + period k) ∈ domain D R ↔ (J, θ) ∈ domain D R := by
  simp [domain, strip, period]

theorem X_periods (a : ℝ) (J θ : V) (k : Mode) :
    X a (J, θ + period k) = X a (J, θ) :=
  series_periods _ _ _ _ _

theorem Y_periods (a : ℝ) (c : Bool) (J θ : V) (k : Mode) :
    Y a c (J, θ + period k) = Y a c (J, θ) :=
  series_periods _ _ _ _ _

/-- Translation commutes with the totalized Fréchet derivative, even away
from the strip of normal convergence. -/
theorem d_periods {F : Point → ℂ} {k : Mode}
    (hf : ∀ x t, F (x, t + period k) = F (x,t)) (J θ : V) (v : Point) :
    d F v (J, θ + period k) = d F v (J, θ) := by
  have he : (fun p : Point => F (p + (0, period k))) = F := by
    funext ⟨x,t⟩
    simpa only [Prod.mk_add_mk, add_zero] using hf x t
  have hd := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := (J,θ)) (0, period k)
  rw [he, Prod.mk_add_mk, add_zero] at hd
  exact DFunLike.congr_fun hd.symm v

theorem gradθ_periods {F : Point → ℂ} {k : Mode}
    (hf : ∀ x t, F (x, t + period k) = F (x,t)) (J θ : V) :
    gradθ F (J, θ + period k) = gradθ F (J, θ) :=
  Prod.ext (d_periods hf J θ _) (d_periods hf J θ _)

theorem gradJ_periods {F : Point → ℂ} {k : Mode}
    (hf : ∀ x t, F (x, t + period k) = F (x,t)) (J θ : V) :
    gradJ F (J, θ + period k) = gradJ F (J, θ) :=
  Prod.ext (d_periods hf J θ _) (d_periods hf J θ _)

theorem Q_periods (a : ℝ) (c : Bool) (J θ : V) (k : Mode) :
    Q a c (J, θ + period k) = Q a c (J, θ) := by
  have hx := fun x t => X_periods a x t k
  rw [Q, Q, gradθ_periods hx, gradJ_periods hx, Y_periods]

theorem S_periods (a : ℝ) (c : Bool) (h : ℂ) (J θ : V) (k : Mode) :
    S a c h (J, θ + period k) = S a c h (J, θ) + pair J (period k) := by
  simp only [S, X_periods, Q_periods, pair, Prod.fst_add, Prod.snd_add]
  ring

private theorem S_translate (a : ℝ) (c : Bool) (h : ℂ) (k : Mode) :
    (fun p : Point => S a c h (p + (0,period k))) =
      fun p => S a c h p + pair p.1 (period k) := by
  funext ⟨x,t⟩
  simp only [Prod.mk_add_mk, add_zero, S_periods]

private theorem pair_shift_analytic (k : Mode) (p : Point) :
    AnalyticAt ℂ (fun q : Point => pair q.1 (period k)) p :=
  pair_analytic analyticAt_fst analyticAt_const

theorem S_differentiableAt_periods (a : ℝ) (c : Bool) (h : ℂ) (J θ : V) (k : Mode) :
    DifferentiableAt ℂ (S a c h) (J, θ + period k) ↔
      DifferentiableAt ℂ (S a c h) (J, θ) := by
  have he := differentiableAt_comp_add_right (𝕜 := ℂ) (f := S a c h) (x := (J,θ))
    (0, period k)
  rw [S_translate, Prod.mk_add_mk, add_zero] at he
  rw [← he]
  have hl := (pair_shift_analytic k (J,θ)).differentiableAt
  change DifferentiableAt ℂ (S a c h + fun q : Point => pair q.1 (period k)) (J,θ) ↔ _
  exact ⟨fun hs => by simpa only [add_sub_cancel_right] using hs.sub hl, fun hs => hs.add hl⟩

theorem d_S_periods (hs : DifferentiableAt ℂ (S a c h) (J,θ)) (k : Mode) (v : Point) :
    d (S a c h) v (J,θ + period k) = d (S a c h) v (J,θ) + pair v.1 (period k) := by
  have he := fderiv_comp_add_right (𝕜 := ℂ) (f := S a c h) (x := (J,θ)) (0, period k)
  rw [S_translate, Prod.mk_add_mk, add_zero,
      fderiv_fun_add hs (pair_shift_analytic k (J,θ)).differentiableAt] at he
  unfold d
  rw [← he]
  change fderiv ℂ (S a c h) (J,θ) v +
      fderiv ℂ (fun q : Point => pair q.1 (period k)) (J,θ) v = _
  apply congrArg (fderiv ℂ (S a c h) (J,θ) v + ·)
  have hid := hasFDerivAt_id (𝕜 := ℂ) (J,θ)
  have hl := (hid.fst.fst.mul_const (period k).1).add (hid.fst.snd.mul_const (period k).2)
  unfold pair
  rw [show fderiv ℂ (fun q : Point => q.1.1 * (period k).1 + q.1.2 * (period k).2)
      (J,θ) = _ from hl.fderiv]
  simp [mul_comm]

theorem I_periods (a : ℝ) (c : Bool) (h : ℂ) (J θ : V) (k : Mode) :
    I a c h (J, θ + period k) = I a c h (J,θ) := by
  by_cases hs : DifferentiableAt ℂ (S a c h) (J,θ)
  · simp [I, gradθ, d_S_periods hs, pair]
  · have hs' := mt (S_differentiableAt_periods a c h J θ k).mp hs
    simp [I, gradθ, d, fderiv_zero_of_not_differentiableAt hs,
      fderiv_zero_of_not_differentiableAt hs']

theorem φ_periods_of_differentiableAt (hs : DifferentiableAt ℂ (S a c h) (J,θ)) (k : Mode) :
    φ a c h (J, θ + period k) = φ a c h (J,θ) + period k := by
  apply Prod.ext <;> simp [φ, gradJ, d_S_periods hs, pair, e₁, e₂]

theorem φ_periods (H : Divisions a D R c) (hp : (J,θ) ∈ domain D R) (h : ℂ) (k : Mode) :
    φ a c h (J, θ + period k) = φ a c h (J,θ) + period k :=
  φ_periods_of_differentiableAt (S_analytic H hp h).differentiableAt k

/-! ## The real slice in action-angle order -/

abbrev RealV := ℝ × ℝ
abbrev RealPoint := RealV × RealV

def ofRealV : RealV →L[ℝ] V := Complex.ofRealCLM.prodMap Complex.ofRealCLM
def reV : V →L[ℝ] RealV := Complex.reCLM.prodMap Complex.reCLM
def ofRealPoint : RealPoint →L[ℝ] Point := ofRealV.prodMap ofRealV

theorem ofRealV_apply (x : RealV) : ofRealV x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl
theorem reV_apply (x : V) : reV x = (x.1.re, x.2.re) := rfl
theorem ofRealPoint_apply (p : RealPoint) :
    ofRealPoint p = (ofRealV p.1, ofRealV p.2) := rfl

@[simp] theorem reV_ofRealV (x : RealV) : reV (ofRealV x) = x := rfl

@[simp] theorem ofRealV_e₁ : ofRealV (1,0) = e₁ := by simp [ofRealV_apply, e₁]
@[simp] theorem ofRealV_e₂ : ofRealV (0,1) = e₂ := by simp [ofRealV_apply, e₂]

theorem real_mem_domain (H : Divisions a D R c) {p : RealPoint} (hp : ‖p.1‖ < R) :
    ofRealPoint p ∈ domain D R := by
  refine ⟨?_, ?_⟩
  · simpa [ofRealPoint_apply, ofRealV_apply, Prod.norm_def] using hp
  · have hpos : 0 < 2*D+9 := by linarith [H.Dpos]
    simp [strip, ofRealPoint_apply, ofRealV_apply, hpos]

/-- The real part of the pullback by the real inclusion. -/
def restrictReal (F : Point → ℂ) (p : RealPoint) : ℝ := (F (ofRealPoint p)).re

variable {F : Point → ℂ} {p : RealPoint}

theorem restrictReal_analytic (hf : AnalyticAt ℂ F (ofRealPoint p)) :
    AnalyticAt ℝ (restrictReal F) p :=
  (Complex.reCLM.analyticAt _).comp (hf.restrictScalars.comp (ofRealPoint.analyticAt p))

/-- Equality in ℂ, including the vanishing of the imaginary part of
the differential in every real direction. -/
theorem fderiv_restrictReal (hf : DifferentiableAt ℂ F (ofRealPoint p))
    (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) (v : RealPoint) :
    ↑(fderiv ℝ (restrictReal F) p v) = d F (ofRealPoint v) (ofRealPoint p) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp p ofRealPoint.hasFDerivAt
  have hreal : DifferentiableAt ℝ (restrictReal F) p :=
    (Complex.reCLM.hasFDerivAt.comp p hd).differentiableAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp p hreal.hasFDerivAt
  have he : Complex.ofRealCLM ∘ restrictReal F = F ∘ ofRealPoint :=
    funext fun q => Complex.conj_eq_iff_re.mp (hr q)
  rw [he] at hc
  exact DFunLike.congr_fun (hc.unique hd) v

theorem d_real (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q))
    (p v : RealPoint) :
    conj (d F (ofRealPoint v) (ofRealPoint p)) = d F (ofRealPoint v) (ofRealPoint p) := by
  by_cases hf : DifferentiableAt ℂ F (ofRealPoint p)
  · rw [← fderiv_restrictReal hf hr, Complex.conj_ofReal]
  · simp [d, fderiv_zero_of_not_differentiableAt hf]

theorem gradθ_real (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) (p : RealPoint) :
    ofRealV (reV (gradθ F (ofRealPoint p))) = gradθ F (ofRealPoint p) := by
  rw [ofRealV_apply, reV_apply]
  apply Prod.ext
  · apply Complex.conj_eq_iff_re.mp
    simpa only [ofRealPoint_apply, map_zero, ofRealV_e₁, gradθ] using d_real hr p (0,(1,0))
  · apply Complex.conj_eq_iff_re.mp
    simpa only [ofRealPoint_apply, map_zero, ofRealV_e₂, gradθ] using d_real hr p (0,(0,1))

theorem gradJ_real (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) (p : RealPoint) :
    ofRealV (reV (gradJ F (ofRealPoint p))) = gradJ F (ofRealPoint p) := by
  rw [ofRealV_apply, reV_apply]
  apply Prod.ext
  · apply Complex.conj_eq_iff_re.mp
    simpa only [ofRealPoint_apply, map_zero, ofRealV_e₁, gradJ] using d_real hr p ((1,0),0)
  · apply Complex.conj_eq_iff_re.mp
    simpa only [ofRealPoint_apply, map_zero, ofRealV_e₂, gradJ] using d_real hr p ((0,1),0)

theorem X_real (a : ℝ) (p : RealPoint) :
    conj (X a (ofRealPoint p)) = X a (ofRealPoint p) :=
  first_real a p.1.1 p.1.2 p.2.1 p.2.2

theorem Y_real (a : ℝ) (c : Bool) (p : RealPoint) :
    conj (Y a c (ofRealPoint p)) = Y a c (ofRealPoint p) :=
  second_real a p.1.1 p.1.2 p.2.1 p.2.2 c

theorem pair_real (x y : RealV) :
    conj (pair (ofRealV x) (ofRealV y)) = pair (ofRealV x) (ofRealV y) := by
  simp [pair, ofRealV_apply]

theorem Q_real (a : ℝ) (c : Bool) (p : RealPoint) :
    conj (Q a c (ofRealPoint p)) = Q a c (ofRealPoint p) := by
  have he := pair_real (reV (gradθ (X a) (ofRealPoint p))) (reV (gradJ (X a) (ofRealPoint p)))
  rw [gradθ_real (X_real a), gradJ_real (X_real a)] at he
  have htwo : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  simp [Q, he, Y_real, htwo]

theorem S_real (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) :
    conj (S a c h (ofRealPoint p)) = S a c h (ofRealPoint p) := by
  have he : conj (pair (ofRealPoint p).1 (ofRealPoint p).2) =
      pair (ofRealPoint p).1 (ofRealPoint p).2 := pair_real _ _
  simp [S, he, X_real, Q_real]

theorem I_real (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) :
    ofRealV (reV (I a c h (ofRealPoint p))) = I a c h (ofRealPoint p) :=
  gradθ_real (S_real a c h) p

theorem φ_real (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) :
    ofRealV (reV (φ a c h (ofRealPoint p))) = φ a c h (ofRealPoint p) :=
  gradJ_real (S_real a c h) p

/-! ## Real partial derivatives -/

def realGradθ (f : RealPoint → ℝ) (p : RealPoint) : RealV :=
  let L := fderiv ℝ (fun t => f (p.1,t)) p.2
  (L (1,0), L (0,1))

def realGradJ (f : RealPoint → ℝ) (p : RealPoint) : RealV :=
  let L := fderiv ℝ (fun x => f (x,p.2)) p.1
  (L (1,0), L (0,1))

theorem restrictReal_partial_θ (hf : AnalyticAt ℂ F (ofRealPoint p))
    (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) (v : RealV) :
    ↑(fderiv ℝ (fun t => restrictReal F (p.1,t)) p.2 v) =
      d F (0,ofRealV v) (ofRealPoint p) := by
  have hd := (restrictReal_analytic hf).differentiableAt.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  have he : fderiv ℝ (fun t => restrictReal F (p.1,t)) p.2 v =
      fderiv ℝ (restrictReal F) p (0,v) := DFunLike.congr_fun hd.fderiv v
  rw [he, fderiv_restrictReal hf.differentiableAt hr]
  simp only [ofRealPoint_apply, map_zero]

theorem restrictReal_partial_J (hf : AnalyticAt ℂ F (ofRealPoint p))
    (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) (v : RealV) :
    ↑(fderiv ℝ (fun x => restrictReal F (x,p.2)) p.1 v) =
      d F (ofRealV v,0) (ofRealPoint p) := by
  have hd := (restrictReal_analytic hf).differentiableAt.hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)
  have he : fderiv ℝ (fun x => restrictReal F (x,p.2)) p.1 v =
      fderiv ℝ (restrictReal F) p (v,0) := DFunLike.congr_fun hd.fderiv v
  rw [he, fderiv_restrictReal hf.differentiableAt hr]
  simp only [ofRealPoint_apply, map_zero]

theorem ofRealV_realGradθ (hf : AnalyticAt ℂ F (ofRealPoint p))
    (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) :
    ofRealV (realGradθ (restrictReal F) p) = gradθ F (ofRealPoint p) := by
  rw [ofRealV_apply]
  simp only [realGradθ, restrictReal_partial_θ hf hr, ofRealV_e₁, ofRealV_e₂, gradθ]

theorem ofRealV_realGradJ (hf : AnalyticAt ℂ F (ofRealPoint p))
    (hr : ∀ q, conj (F (ofRealPoint q)) = F (ofRealPoint q)) :
    ofRealV (realGradJ (restrictReal F) p) = gradJ F (ofRealPoint p) := by
  rw [ofRealV_apply]
  simp only [realGradJ, restrictReal_partial_J hf hr, ofRealV_e₁, ofRealV_e₂, gradJ]

def realS (a : ℝ) (c : Bool) (h : ℝ) := restrictReal (S a c h)
def realI (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) := reV (I a c h (ofRealPoint p))
def realφ (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) := reV (φ a c h (ofRealPoint p))

theorem ofReal_realS (a : ℝ) (c : Bool) (h : ℝ) (p : RealPoint) :
    ↑(realS a c h p) = S a c h (ofRealPoint p) :=
  Complex.conj_eq_iff_re.mp (S_real a c h p)

theorem realS_analytic (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    AnalyticAt ℝ (realS a c h) p :=
  restrictReal_analytic (S_analytic H (real_mem_domain H hp) _)

theorem realGradθ_realS (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    ofRealV (realGradθ (realS a c h) p) = I a c h (ofRealPoint p) :=
  ofRealV_realGradθ (S_analytic H (real_mem_domain H hp) _) (S_real a c h)

theorem realGradJ_realS (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    ofRealV (realGradJ (realS a c h) p) = φ a c h (ofRealPoint p) :=
  ofRealV_realGradJ (S_analytic H (real_mem_domain H hp) _) (S_real a c h)

def realPair (u v : RealV) := u.1 * v.1 + u.2 * v.2

theorem ofReal_realPair (u v : RealV) :
    ↑(realPair u v) = pair (ofRealV u) (ofRealV v) := by
  simp [realPair, pair, ofRealV_apply]

/-- In action-angle order the two blocks of the differential are φ and I. -/
theorem fderiv_realS (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) (v : RealPoint) :
    fderiv ℝ (realS a c h) p v =
      realPair v.1 (realφ a c h p) + realPair v.2 (realI a c h p) := by
  apply Complex.ofReal_injective
  have hs := S_analytic H (real_mem_domain H hp) (h : ℂ)
  rw [realS, fderiv_restrictReal hs.differentiableAt (S_real a c h), Complex.ofReal_add,
    ofReal_realPair, ofReal_realPair, realφ, realI, φ_real, I_real, φ, I, pair_gradJ, pair_gradθ]
  unfold d
  rw [← map_add]
  simp only [ofRealPoint_apply, Prod.mk_add_mk, add_zero, zero_add]

/-! ## Deck transformations of the restrictions -/

def realPeriod (k : Mode) : RealV :=
  (2 * Real.pi * (k.1 : ℝ), 2 * Real.pi * (k.2 : ℝ))

@[simp] theorem ofRealV_realPeriod (k : Mode) : ofRealV (realPeriod k) = period k := by
  simp [ofRealV_apply, realPeriod, period]

theorem realS_periods (a : ℝ) (c : Bool) (h : ℝ) (x t : RealV) (k : Mode) :
    realS a c h (x, t + realPeriod k) = realS a c h (x,t) + realPair x (realPeriod k) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, ofReal_realS, ofReal_realPair, ofRealPoint_apply, map_add,
    ofRealV_realPeriod, S_periods]

theorem realI_periods (a : ℝ) (c : Bool) (h : ℝ) (x t : RealV) (k : Mode) :
    realI a c h (x, t + realPeriod k) = realI a c h (x,t) := by
  simp only [realI, ofRealPoint_apply, map_add, ofRealV_realPeriod, I_periods]

theorem realφ_periods (H : Divisions a D R c) {x : RealV} (hx : ‖x‖ < R) (h : ℝ)
    (t : RealV) (k : Mode) :
    realφ a c h (x, t + realPeriod k) = realφ a c h (x,t) + realPeriod k := by
  have hxt : (ofRealV x, ofRealV t) ∈ domain D R := real_mem_domain H (p := (x,t)) hx
  simp only [realφ, ofRealPoint_apply, map_add, ofRealV_realPeriod, φ_periods H hxt]
  rw [← ofRealV_realPeriod, reV_ofRealV]

/-! ## Dependence on the real energy parameter -/

def ofRealParam : RealPoint × ℝ →L[ℝ] Param := ofRealPoint.prodMap Complex.ofRealCLM

theorem realS_joint (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    AnalyticAt ℝ (fun z : RealPoint × ℝ => realS a c z.2 z.1) (p,h) := by
  have hf : AnalyticAt ℝ (fun z : Param => S a c z.2 z.1) (ofRealParam (p,h)) :=
    (S_joint H (real_mem_domain H hp) h).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (hf.comp (ofRealParam.analyticAt (p,h)))

theorem realI_joint (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    AnalyticAt ℝ (fun z : RealPoint × ℝ => realI a c z.2 z.1) (p,h) := by
  have hf : AnalyticAt ℝ (fun z : Param => I a c z.2 z.1) (ofRealParam (p,h)) :=
    (I_joint H (real_mem_domain H hp) h).restrictScalars
  exact (reV.analyticAt _).comp (hf.comp (ofRealParam.analyticAt (p,h)))

theorem realφ_joint (H : Divisions a D R c) (hp : ‖p.1‖ < R) (h : ℝ) :
    AnalyticAt ℝ (fun z : RealPoint × ℝ => realφ a c z.2 z.1) (p,h) := by
  have hf : AnalyticAt ℝ (fun z : Param => φ a c z.2 z.1) (ofRealParam (p,h)) :=
    (φ_joint H (real_mem_domain H hp) h).restrictScalars
  exact (reV.analyticAt _).comp (hf.comp (ofRealParam.analyticAt (p,h)))

/-! ## Mixed coordinates for the type-2 maps

The input of the canonical maps is indexed by the two degrees of freedom,
with angle first and action second in each pair. The last two identities
use the definitions of `Canonical.old` and `Canonical.new` unfolded, so
this module has no dependency on the canonical transport theorems.
-/

/-- Convert the two mixed pairs (θᵢ, Jᵢ) to the two blocks (J, θ). -/
def mixedPoint : PhasePoint 2 →L[ℝ] RealPoint :=
  let ev : Fin 2 → PhasePoint 2 →L[ℝ] RealV := fun i => ContinuousLinearMap.proj i
  let x := ContinuousLinearMap.snd ℝ ℝ ℝ
  let t := ContinuousLinearMap.fst ℝ ℝ ℝ
  ((x.comp (ev 0)).prod (x.comp (ev 1))).prod ((t.comp (ev 0)).prod (t.comp (ev 1)))

theorem mixedPoint_apply (z : PhasePoint 2) :
    mixedPoint z = (((z 0).2, (z 1).2), ((z 0).1, (z 1).1)) := rfl

def coord (x : RealV) : Fin 2 → ℝ := ![x.1, x.2]

def toPhase (p : RealPoint) : PhasePoint 2 := fun i => (coord p.2 i, coord p.1 i)

@[simp] theorem mixedPoint_toPhase (p : RealPoint) : mixedPoint (toPhase p) = p := rfl

@[simp] theorem toPhase_mixedPoint (z : PhasePoint 2) : toPhase (mixedPoint z) = z := by
  funext i
  fin_cases i <;> rfl

def phaseS (a : ℝ) (c : Bool) (h : ℝ) : PhasePoint 2 → ℝ := realS a c h ∘ mixedPoint

variable {z : PhasePoint 2}

theorem phaseS_analytic (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R) (h : ℝ) :
    AnalyticAt ℝ (phaseS a c h) z :=
  (realS_analytic H hz h).comp (mixedPoint.analyticAt z)

theorem phaseS_contDiffAt (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R) (h : ℝ) :
    ContDiffAt ℝ 2 (phaseS a c h) z :=
  (phaseS_analytic H hz h).contDiffAt

theorem fderiv_phaseS (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R)
    (h : ℝ) (v : PhasePoint 2) :
    fderiv ℝ (phaseS a c h) z v =
      realPair (mixedPoint v).1 (realφ a c h (mixedPoint z)) +
      realPair (mixedPoint v).2 (realI a c h (mixedPoint z)) := by
  have hd := (realS_analytic H hz h).differentiableAt.hasFDerivAt.comp z mixedPoint.hasFDerivAt
  exact (DFunLike.congr_fun hd.fderiv v).trans (fderiv_realS H hz h (mixedPoint v))

theorem fderiv_phaseS_θ (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R)
    (h : ℝ) (i : Fin 2) :
    fderiv ℝ (phaseS a c h) z (Pi.single i (1,0)) = coord (realI a c h (mixedPoint z)) i := by
  rw [fderiv_phaseS H hz]
  fin_cases i <;> simp [mixedPoint_apply, coord, realPair]

theorem fderiv_phaseS_J (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R)
    (h : ℝ) (i : Fin 2) :
    fderiv ℝ (phaseS a c h) z (Pi.single i (0,1)) = coord (realφ a c h (mixedPoint z)) i := by
  rw [fderiv_phaseS H hz]
  fin_cases i <;> simp [mixedPoint_apply, coord, realPair]

theorem phaseS_old (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R) (h : ℝ) :
    (fun i => ((z i).1, fderiv ℝ (phaseS a c h) z (Pi.single i (1,0)))) =
      toPhase (realI a c h (mixedPoint z), (mixedPoint z).2) := by
  funext i
  rw [fderiv_phaseS_θ H hz]
  fin_cases i <;> rfl

theorem phaseS_new (H : Divisions a D R c) (hz : ‖(mixedPoint z).1‖ < R) (h : ℝ) :
    (fun i => (fderiv ℝ (phaseS a c h) z (Pi.single i (0,1)), (z i).2)) =
      toPhase ((mixedPoint z).1, realφ a c h (mixedPoint z)) := by
  funext i
  rw [fderiv_phaseS_J H hz]
  fin_cases i <;> rfl

/-! ## Conjugation on the complex Fourier domain

Reflect a single complex line through the real part of the input. It
contains real points at real parameters, the input at i, and its
conjugate at -i. This treats both components and the energy together.
-/

theorem star_V (x : V) : star x = (conj x.1, conj x.2) := rfl

theorem star_Point (q : Point) : star q = (star q.1, star q.2) := rfl

@[simp] theorem star_ofRealV (x : RealV) : star (ofRealV x) = ofRealV x := by
  simp [star_V, ofRealV_apply]

@[simp] theorem star_mem_domain (q : Point) (D R : ℝ) :
    star q ∈ domain D R ↔ q ∈ domain D R := by
  simp [star_Point, star_V, domain, strip, Prod.norm_def]

private def axis (x z : ℂ) : ℂ := x.re + z * x.im

private def axisV (x : V) (z : ℂ) : V := (axis x.1 z, axis x.2 z)

private def axisParam (u : Param) (z : ℂ) : Param :=
  ((axisV u.1.1 z, axisV u.1.2 z), axis u.2 z)

private theorem axisParam_analytic (u : Param) (z : ℂ) : AnalyticAt ℂ (axisParam u) z := by
  have hv (x : V) : AnalyticAt ℂ (axisV x) z :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const))
  exact ((hv _).prod (hv _)).prod (analyticAt_const.add (analyticAt_id.mul analyticAt_const))

private theorem axisParam_I (u : Param) : axisParam u Complex.I = u := by
  simp only [axisParam, axisV, axis, mul_comm Complex.I, Complex.re_add_im]

private theorem axisParam_conj (u : Param) (z : ℂ) :
    axisParam u (conj z) = star (axisParam u z) := by
  change _ = (star (axisParam u z).1, conj (axisParam u z).2)
  simp [star_Point, star_V, axisParam, axisV, axis]

private theorem axisParam_real (u : Param) (t : ℝ) :
    ∃ (p : RealPoint) (h : ℝ), axisParam u t = (ofRealPoint p, ↑h) := by
  let r := fun x : ℂ => x.re + t * x.im
  let v := fun x : V => (r x.1, r x.2)
  exact ⟨(v u.1.1, v u.1.2), r u.2,
    by simp [r, v, axisParam, axisV, axis, ofRealPoint_apply, ofRealV_apply]⟩

private theorem axisParam_mem {u : Param} (hu : u.1 ∈ domain D R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (axisParam u (t * Complex.I)).1 ∈ domain D R := by
  have hn (x : ℂ) : ‖axis x (t * Complex.I)‖ ≤ ‖x‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp [Complex.normSq_apply, axis]
    nlinarith [mul_nonneg (show 0 ≤ 1 - t^2 by nlinarith [ht.1, ht.2]) (sq_nonneg x.im)]
  have hi (x : ℂ) : |(axis x (t * Complex.I)).im| ≤ |x.im| := by
    simp [axis, abs_mul, abs_of_nonneg ht.1, mul_le_of_le_one_left (abs_nonneg _) ht.2]
  refine ⟨?_, (hi _).trans_lt hu.2.1, (hi _).trans_lt hu.2.2⟩
  have hb := hu.1
  simp only [mem_ball, dist_zero_right, Prod.norm_def] at hb ⊢
  exact lt_of_le_of_lt (max_le_max (hn _) (hn _)) hb

section Reflection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [StarAddMonoid E] [StarModule ℂ E] [ContinuousStar E]

private theorem analytic_star_conj {f : ℂ → E} {z : ℂ} (hf : AnalyticAt ℂ f (conj z)) :
    AnalyticAt ℂ (star ∘ f ∘ conj) z := by
  apply DifferentiableOn.analyticAt (s := {w | AnalyticAt ℂ f (conj w)})
  · intro w hw
    exact (differentiableAt_star_conj_iff.mpr hw.differentiableAt).differentiableWithinAt
  · exact Complex.continuous_conj.continuousAt hf.eventually_analyticAt

/-- Schwarz reflection for a joint analytic observable on the action
ball times the strip, with an unrestricted complex energy parameter. -/
theorem conj_of_real_on_domain {G : Param → E}
    (ha : ∀ u : Param, u.1 ∈ domain D R → AnalyticAt ℂ G u)
    (hr : ∀ (p : RealPoint) (h : ℝ), ofRealPoint p ∈ domain D R →
      star (G (ofRealPoint p, ↑h)) = G (ofRealPoint p, ↑h))
    {u : Param} (hu : u.1 ∈ domain D R) :
    G (star u) = star (G u) := by
  let f := G ∘ axisParam u
  let s := (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc 0 1
  have hc : IsPreconnected s := isPreconnected_Icc.image _ (by fun_prop)
  have h0 : (0:ℂ) ∈ s := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hi : Complex.I ∈ s := ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  have hmem (z : ℂ) (hz : z ∈ s) : (axisParam u z).1 ∈ domain D R := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact axisParam_mem hu ht
  have hf : AnalyticOnNhd ℂ f s := fun z hz =>
    (ha _ (hmem z hz)).comp (axisParam_analytic u z)
  have hg : AnalyticOnNhd ℂ (star ∘ f ∘ conj) s := by
    intro z hz
    apply analytic_star_conj
    have hm : (axisParam u (conj z)).1 ∈ domain D R := by
      rw [axisParam_conj]
      exact (star_mem_domain _ _ _).mpr (hmem z hz)
    exact (ha _ hm).comp (axisParam_analytic u _)
  have hlim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [eventually_mem_nhdsWithin] with x h using by simpa using h
  have hnear : ∀ᶠ z in 𝓝[≠] (0:ℂ), (axisParam u z).1 ∈ domain D R :=
    ((axisParam_analytic u 0).continuousAt.fst.eventually
      ((domain_open D R).eventually_mem (hmem 0 h0))).filter_mono nhdsWithin_le_nhds
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), (star ∘ f ∘ conj) z = f z := by
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [hlim.eventually hnear] with t ht
    obtain ⟨p,b,hb⟩ := axisParam_real u t
    rw [hb] at ht
    simp only [Function.comp_apply, f, Complex.conj_ofReal, hb, hr p b ht]
  have h := hg.eqOn_of_preconnected_of_frequently_eq hf hc h0 hfreq hi
  simpa only [Function.comp_apply, f, axisParam_conj, axisParam_I, star_star] using congrArg star h

end Reflection

theorem X_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) :
    X a (star q) = conj (X a q) :=
  conj_of_real_on_domain (u := (q,0)) (G := fun z => X a z.1)
    (fun _ hu => (X_analytic H hu).comp analyticAt_fst) (fun p _ _ => X_real a p) hq

theorem Y_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) :
    Y a c (star q) = conj (Y a c q) :=
  conj_of_real_on_domain (u := (q,0)) (G := fun z => Y a c z.1)
    (fun _ hu => (Y_analytic H hu).comp analyticAt_fst) (fun p _ _ => Y_real a c p) hq

theorem Q_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) :
    Q a c (star q) = conj (Q a c q) :=
  conj_of_real_on_domain (u := (q,0)) (G := fun z => Q a c z.1)
    (fun _ hu => (Q_analytic H hu).comp analyticAt_fst) (fun p _ _ => Q_real a c p) hq

theorem S_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) (h : ℂ) :
    S a c (conj h) (star q) = conj (S a c h q) :=
  conj_of_real_on_domain (u := (q,h)) (G := fun z => S a c z.2 z.1)
    (fun u hu => S_joint H hu u.2) (fun p b _ => S_real a c b p) hq

theorem I_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) (h : ℂ) :
    I a c (conj h) (star q) = star (I a c h q) := by
  apply conj_of_real_on_domain (u := (q,h)) (G := fun z => I a c z.2 z.1)
    (fun u hu => I_joint H hu u.2) _ hq
  intro p b _
  change star (I a c b (ofRealPoint p)) = I a c b (ofRealPoint p)
  rw [← I_real, star_ofRealV]

theorem φ_conj (H : Divisions a D R c) {q : Point} (hq : q ∈ domain D R) (h : ℂ) :
    φ a c (conj h) (star q) = star (φ a c h q) := by
  apply conj_of_real_on_domain (u := (q,h)) (G := fun z => φ a c z.2 z.1)
    (fun u hu => φ_joint H hu u.2) _ hq
  intro p b _
  change star (φ a c b (ofRealPoint p)) = φ a c b (ofRealPoint p)
  rw [← φ_real, star_ofRealV]

end Elliptic.Generating
