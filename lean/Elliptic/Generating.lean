module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Fourier

/-!
# Hamilton-Jacobi normalization for §4

A point is a pair of new actions and old angles. A parameter is a point
paired with the complex energy. The common Fourier domain is `domain D R`.
The graph of the generating function `S` has coordinates `I` and `φ`,
characterized by `I_partial` and `φ_partial`.

* `series_W_complex` continues the Fourier reciprocal to complex arguments.
* `quadratic` combines symmetry of the Hessian with both homological equations.
* `normal_form` gives one analytic remainder on `admissible a D R c`.
  By `admissible_open` and `admissible_zero` this is a neighborhood of
  the whole zero-energy slice. See also `normal_form_local`.
* `normal_form_uniform` supplies a uniform bound on a complex neighborhood
  of any compact subset of the common domain.
* `normal_form_cubic` evaluates the remainder at zero energy.

All identities precede inversion of the angle coordinate.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Generating
open Elliptic.Fourier Set Filter Metric
open scoped Topology

abbrev Point := V × V
abbrev Param := Point × ℂ

variable {a D R : ℝ} {c : Bool} {J θ : V} {p : Point}

def factorB (x t : ℂ) : ℂ :=
  1 + 2 * x ^ 2 + 2 * x * Complex.sin (2 * t) + 2 * x ^ 2 * Complex.cos (2 * t)

def B (x t : V) : ℂ := factorB x.1 t.1 * factorB x.2 t.2

theorem B_real (x y t u : ℝ) : B (x,y) (t,u) = ↑(Twist.B x t * Twist.B y u) := by
  simp [B, factorB, Twist.B]

theorem B_analytic (p : Point) : AnalyticAt ℂ (fun q : Point => B q.1 q.2) p := by
  have fac {x t : Point → ℂ} (hx : AnalyticAt ℂ x p) (ht : AnalyticAt ℂ t p) :
      AnalyticAt ℂ (fun q => factorB (x q) (t q)) p :=
    ((analyticAt_const.add (analyticAt_const.mul (hx.pow 2))).add
      ((analyticAt_const.mul hx).mul
        (Complex.analyticAt_sin.comp (analyticAt_const.mul ht)))).add
      ((analyticAt_const.mul (hx.pow 2)).mul
        (Complex.analyticAt_cos.comp (analyticAt_const.mul ht)))
  exact (fac (analyticAt_fst.comp analyticAt_fst) (analyticAt_fst.comp analyticAt_snd)).mul
    (fac (analyticAt_snd.comp analyticAt_fst) (analyticAt_snd.comp analyticAt_snd))

/- Continue the reciprocal identity simultaneously in the four variables
along the complex line through the real part in the imaginary direction. -/
private def extend (x z : ℂ) : ℂ := x.re + z * x.im

private def line (x : V) (z : ℂ) : V := (extend x.1 z, extend x.2 z)

private theorem line_analytic (x : V) (z : ℂ) : AnalyticAt ℂ (line x) z :=
  (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).prod
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const))

@[simp] private theorem line_I (x : V) : line x Complex.I = x := by
  simp only [line, extend, mul_comm Complex.I, Complex.re_add_im]

private theorem extend_norm (x : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖extend x (t * Complex.I)‖ ≤ ‖x‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply, extend]
  nlinarith [mul_nonneg (show 0 ≤ 1 - t^2 by nlinarith [ht.1,ht.2]) (sq_nonneg x.im)]

private theorem line_ball (hx : J ∈ ball (0:V) R) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line J (t * Complex.I) ∈ ball (0:V) R := by
  simp only [mem_ball, dist_zero_right, Prod.norm_def] at hx ⊢
  exact lt_of_le_of_lt (max_le_max (extend_norm J.1 ht) (extend_norm J.2 ht)) hx

private theorem line_strip {s : ℝ} (hx : θ ∈ strip s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    line θ (t * Complex.I) ∈ strip s := by
  have aux (x : ℂ) : |(extend x (t * Complex.I)).im| ≤ |x.im| := by
    simp [extend, abs_mul, abs_of_nonneg ht.1, mul_le_of_le_one_left (abs_nonneg _) ht.2]
  exact ⟨(aux _).trans_lt hx.1, (aux _).trans_lt hx.2⟩

theorem reciprocal (H : Divisions a D R c)
    (hx : J ∈ ball (0:V) R) (ht : θ ∈ strip (4*D+12)) :
    B J θ * series W J θ = 1 := by
  let f := fun z : ℂ => B (line J z) (line θ z) * series W (line J z) (line θ z)
  let s := (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc 0 1
  have hconn : IsPreconnected s :=
    isPreconnected_Icc.image _ (by fun_prop)
  have ha : AnalyticOnNhd ℂ f s := by
    rintro _ ⟨t,h, rfl⟩
    let z := (t : ℂ) * Complex.I
    have hz := H.source_analytic (line J z, line θ z) ⟨line_ball hx h, line_strip ht h⟩
    have hl := (line_analytic J z).prod (line_analytic θ z)
    exact ((B_analytic (line J z, line θ z)).mul hz).comp (f := fun x => (line J x, line θ x)) hl
  have hreal (t : ℝ) : f t = 1 := by
    have aux (x : V) :
        line x t = (↑(x.1.re + t * x.1.im), ↑(x.2.re + t * x.2.im)) := by
      simp [line,extend]
    unfold f
    rw [aux, aux, B_real, series_W_real, one_div, mul_inv_cancel₀]
    exact_mod_cast (mul_pos (Twist.B_pos _ _) (Twist.B_pos _ _)).ne'
  have hlim : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [eventually_mem_nhdsWithin] with x h using by simpa using h
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), f z = 1 := by
    exact hlim.frequently (Eventually.of_forall hreal).frequently
  have h0 : (0:ℂ) ∈ s := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hi : Complex.I ∈ s := ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  simpa [f] using ha.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hconn h0 hfreq hi

theorem series_W_complex (H : Divisions a D R c)
    (hx : J ∈ ball (0:V) R) (ht : θ ∈ strip (4*D+12)) :
    series W J θ = 1 / B J θ := by
  have h := reciprocal H hx ht
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one h)).mpr ((mul_comm _ _).trans h)

/-- Joint directional derivative in the action-angle variables. -/
def d (F : Point → ℂ) (v : Point) (q : Point) : ℂ := fderiv ℂ F q v

variable {F G : Point → ℂ}

theorem d_analytic (h : AnalyticAt ℂ F p) (v : Point) : AnalyticAt ℂ (d F v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv

theorem d_action (h : AnalyticAt ℂ F p) (v : V) :
    d F (v,0) p = fderiv ℂ (fun x => F (x,p.2)) p.1 v := by
  have hh := h.differentiableAt.hasFDerivAt.comp p.1
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) p.1 p.2)
  exact (congrArg (fun L : V →L[ℂ] ℂ => L v) hh.fderiv).symm

theorem d_angle (h : AnalyticAt ℂ F p) (v : V) :
    d F (0,v) p = fderiv ℂ (fun t => F (p.1,t)) p.2 v := by
  have hh := h.differentiableAt.hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  exact (congrArg (fun L : V →L[ℂ] ℂ => L v) hh.fderiv).symm

theorem d_comm (h : AnalyticAt ℂ F p) (v w : Point) :
    d (d F v) w p = d (d F w) v p := by
  have he (u y : Point) : d (d F u) y p = fderiv ℂ (fderiv ℂ F) p y u := by
    have hh := (ContinuousLinearMap.apply ℂ ℂ u).hasFDerivAt.comp p
      h.fderiv.differentiableAt.hasFDerivAt
    exact congrArg (fun L : Point →L[ℂ] ℂ => L y) hh.fderiv
  rw [he, he]
  exact h.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _

theorem d_mul (hf : AnalyticAt ℂ F p) (hg : AnalyticAt ℂ G p) (v : Point) :
    d (fun q => F q * G q) v p = F p * d G v p + G p * d F v p := by
  unfold d
  rw [fderiv_fun_mul hf.differentiableAt hg.differentiableAt]
  rfl

theorem d_add (hf : AnalyticAt ℂ F p) (hg : AnalyticAt ℂ G p) (v : Point) :
    d (fun q => F q + G q) v p = d F v p + d G v p := by
  unfold d
  rw [fderiv_fun_add hf.differentiableAt hg.differentiableAt]
  rfl

theorem d_sub (hf : AnalyticAt ℂ F p) (hg : AnalyticAt ℂ G p) (v : Point) :
    d (fun q => F q - G q) v p = d F v p - d G v p := by
  unfold d
  rw [fderiv_fun_sub hf.differentiableAt hg.differentiableAt]
  rfl

theorem d_scale (hf : AnalyticAt ℂ F p) (b : ℂ) (v : Point) :
    d (fun q => b * F q) v p = b * d F v p := by
  unfold d
  rw [fderiv_const_mul hf.differentiableAt]
  rfl

theorem d_const (b : ℂ) (v p : Point) : d (fun _ => b) v p = 0 := by simp [d]

/-- Common domain after the two Fourier divisions. -/
def domain (D R : ℝ) : Set Point := ball 0 R ×ˢ strip (2*D+9)

theorem domain_open (D R : ℝ) : IsOpen (domain D R) :=
  isOpen_ball.prod (isOpen_strip _)

def w (p : Point) := series W p.1 p.2
def X (a : ℝ) (p : Point) := series (χ a) p.1 p.2
def Y (a : ℝ) (c : Bool) (p : Point) := series (ψ a c) p.1 p.2

theorem strip_source (H : Divisions a D R c) (hp : p ∈ domain D R) :
    p.2 ∈ strip (4*D+12) :=
  ⟨by linarith [hp.2.1,H.Dpos], by linarith [hp.2.2,H.Dpos]⟩

theorem strip_first (H : Divisions a D R c) (hp : p ∈ domain D R) :
    p.2 ∈ strip (3*D+11) :=
  ⟨by linarith [hp.2.1,H.Dpos], by linarith [hp.2.2,H.Dpos]⟩

theorem w_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) : AnalyticAt ℂ w p :=
  H.source_analytic p ⟨hp.1,strip_source H hp⟩

theorem X_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) : AnalyticAt ℂ (X a) p :=
  H.first_analytic p ⟨hp.1,strip_first H hp⟩

theorem Y_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) : AnalyticAt ℂ (Y a c) p :=
  H.second_analytic p hp

theorem first (H : Divisions a D R c) (hp : p ∈ domain D R) :
    d (X a) (0,omega a) p = 1 - w p := by
  rw [d_angle (X_analytic H hp)]
  have h := H.first_equation hp.1 (strip_first H hp)
  unfold lie at h
  change fderiv ℂ (series (χ a) p.1) p.2 _ = 1 - series W p.1 p.2
  linear_combination -h

theorem first_d (H : Divisions a D R c) (hp : p ∈ domain D R) (v : Point) :
    d (d (X a) v) (0,omega a) p = -d w v p := by
  have he : d (X a) (0,omega a) =ᶠ[𝓝 p] fun q => 1 - w q := by
    filter_upwards [(domain_open D R).mem_nhds hp] with q hq using first H hq
  rw [d_comm (X_analytic H hp)]
  calc
    _ = d (fun q => 1 - w q) v p :=
      congrArg (fun L : Point →L[ℂ] ℂ => L v) (he.fderiv_eq (𝕜 := ℂ))
    _ = _ := by rw [d_sub analyticAt_const (w_analytic H hp), d_const, zero_sub]

/-- No conjugation in the complexified pairing. -/
def pair (x y : V) : ℂ := x.1 * y.1 + x.2 * y.2

def gradθ (F : Point → ℂ) (p : Point) : V := (d F (0,e₁) p, d F (0,e₂) p)
def gradJ (F : Point → ℂ) (p : Point) : V := (d F (e₁,0) p, d F (e₂,0) p)

theorem gradθ_analytic (hf : AnalyticAt ℂ F p) : AnalyticAt ℂ (gradθ F) p :=
  (d_analytic hf (0,e₁)).prod (d_analytic hf (0,e₂))

theorem gradJ_analytic (hf : AnalyticAt ℂ F p) : AnalyticAt ℂ (gradJ F) p :=
  (d_analytic hf (e₁,0)).prod (d_analytic hf (e₂,0))

theorem pair_gradθ (F : Point → ℂ) (v : V) (p : Point) :
    pair v (gradθ F p) = d F (0,v) p := by
  have he : ((0,v) : Point) = v.1 • ((0,e₁) : Point) + v.2 • ((0,e₂) : Point) := by
    ext <;> simp [e₁,e₂]
  unfold pair gradθ d
  rw [he, map_add, map_smul, map_smul]
  rfl

theorem pair_gradJ (F : Point → ℂ) (v : V) (p : Point) :
    pair v (gradJ F p) = d F (v,0) p := by
  have he : ((v,0) : Point) = v.1 • ((e₁,0) : Point) + v.2 • ((e₂,0) : Point) := by
    ext <;> simp [e₁,e₂]
  unfold pair gradJ d
  rw [he, map_add, map_smul, map_smul]
  rfl

/-- The degree two correction in the type-II generating function. -/
def Q (a : ℝ) (c : Bool) (p : Point) :=
  (1/2 : ℂ) * pair (gradθ (X a) p) (gradJ (X a) p) - Y a c p

def S (a : ℝ) (c : Bool) (h : ℂ) (p : Point) :=
  pair p.1 p.2 - h * X a p + h^2 * Q a c p

def I (a : ℝ) (c : Bool) (h : ℂ) := gradθ (S a c h)
def φ (a : ℝ) (c : Bool) (h : ℂ) := gradJ (S a c h)

theorem pair_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → V} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => pair (f y) (g y)) x :=
  ((analyticAt_fst.comp hf).mul (analyticAt_fst.comp hg)).add
    ((analyticAt_snd.comp hf).mul (analyticAt_snd.comp hg))

theorem Q_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) :
    AnalyticAt ℂ (Q a c) p :=
  (analyticAt_const.mul (pair_analytic (gradθ_analytic (X_analytic H hp))
    (gradJ_analytic (X_analytic H hp)))).sub (Y_analytic H hp)

theorem S_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    AnalyticAt ℂ (S a c h) p :=
  ((pair_analytic analyticAt_fst analyticAt_snd).sub
    (analyticAt_const.mul (X_analytic H hp))).add (analyticAt_const.mul (Q_analytic H hp))

theorem I_partial (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) (v : V) :
    pair v (I a c h p) = fderiv ℂ (fun t => S a c h (p.1,t)) p.2 v :=
  (pair_gradθ _ _ _).trans (d_angle (S_analytic H hp h) v)

theorem φ_partial (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) (v : V) :
    pair v (φ a c h p) = fderiv ℂ (fun x => S a c h (x,p.2)) p.1 v :=
  (pair_gradJ _ _ _).trans (d_action (S_analytic H hp h) v)

theorem d_pair (p v : Point) :
    d (fun q => pair q.1 q.2) v p = pair p.1 v.2 + pair p.2 v.1 := by
  have h := hasFDerivAt_id (𝕜 := ℂ) p
  have hh := (h.fst.fst.mul h.snd.fst).add (h.fst.snd.mul h.snd.snd)
  unfold d pair
  rw [show fderiv ℂ (fun q : Point => q.1.1 * q.2.1 + q.1.2 * q.2.2) p = _ from hh.fderiv]
  simp
  ring

theorem d_S (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) (v : Point) :
    d (S a c h) v p = pair p.1 v.2 + pair p.2 v.1 - h * d (X a) v p +
      h^2 * d (Q a c) v p := by
  have hf : AnalyticAt ℂ (fun q : Point => pair q.1 q.2) p :=
    pair_analytic analyticAt_fst analyticAt_snd
  have hx := X_analytic H hp
  have hq := Q_analytic H hp
  unfold S
  rw [d_add, d_sub hf, d_scale hx, d_scale hq, d_pair]
  · exact analyticAt_const.mul hx
  · exact hf.sub (analyticAt_const.mul hx)
  · exact analyticAt_const.mul hq

theorem I_eq (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    I a c h p = p.1 - h • gradθ (X a) p + h^2 • gradθ (Q a c) p := by
  apply Prod.ext <;> simp [I, gradθ, d_S H hp, pair, e₁, e₂]

theorem φ_eq (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    φ a c h p = p.2 - h • gradJ (X a) p + h^2 • gradJ (Q a c) p := by
  apply Prod.ext <;> simp [φ, gradJ, d_S H hp, pair, e₁, e₂]

theorem d_cross (H : Divisions a D R c) (hp : p ∈ domain D R) :
    d (fun q => pair (gradθ (X a) q) (gradJ (X a) q)) (0,omega a) p =
    -(pair (gradθ (X a) p) (gradJ w p) + pair (gradJ (X a) p) (gradθ w p)) := by
  have hf := X_analytic H hp
  unfold pair gradθ gradJ
  dsimp only
  rw [d_add, d_mul (d_analytic hf _) (d_analytic hf _),
    d_mul (d_analytic hf _) (d_analytic hf _)]
  · simp only [first_d H hp]
    ring
  · exact (d_analytic hf _).mul (d_analytic hf _)
  · exact (d_analytic hf _).mul (d_analytic hf _)

theorem bracket_pair (H : Divisions a D R c) (hp : p ∈ domain D R) :
    poisson (series W) (series (χ a)) p.1 p.2 =
      pair (gradJ (X a) p) (gradθ w p) - pair (gradθ (X a) p) (gradJ w p) := by
  have hx := X_analytic H hp
  have hw := w_analytic H hp
  simp only [pair, gradθ, gradJ, d_angle hx, d_action hx, d_angle hw, d_action hw,
    X, w, poisson, contribution]
  ring

/-- Cancellation at second order, before the energy root is substituted. -/
theorem quadratic (H : Divisions a D R c) (hp : p ∈ domain D R) :
    d (Q a c) (0,omega a) p + d w (gradθ (X a) p,0) p + C a c p.1 * w p ^ 3 =
      H₂ a c 0 p.1 := by
  have hx := X_analytic H hp
  have hy := Y_analytic H hp
  have ht := pair_analytic (gradθ_analytic hx) (gradJ_analytic hx)
  have he := H.second_equation hp.1 hp.2
  rw [bracket_pair H hp] at he
  have hlie : lie a (series (ψ a c) p.1) p.2 = -d (Y a c) (0,omega a) p := by
    rw [d_angle hy]
    rfl
  rw [hlie] at he
  unfold Q
  have ht' : AnalyticAt ℂ (fun q => 1 / 2 * pair (gradθ (X a) q) (gradJ (X a) q)) p :=
    analyticAt_const.mul ht
  rw [d_sub ht' hy, d_scale ht, d_cross H hp,
    ← pair_gradJ w]
  change C a c p.1 * w p ^ 3 - _ / 2 + _ = _ at he
  linear_combination he

theorem linear (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    pair (omega a) (I a c h p) = pair (omega a) p.1 - h * (1 - w p) +
      h^2 * d (Q a c) (0,omega a) p := by
  rw [I, pair_gradθ, d_S H hp, first H hp]
  simp [pair, mul_comm]

theorem S_joint (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    AnalyticAt ℂ (fun z : Param => S a c z.2 z.1) (p,h) := by
  have hf : AnalyticAt ℂ (fun q : Point => pair q.1 q.2) p :=
    pair_analytic analyticAt_fst analyticAt_snd
  have hl : AnalyticAt ℂ (fun z : Param => z.1) (p,h) := analyticAt_fst
  have hr : AnalyticAt ℂ (fun z : Param => z.2) (p,h) := analyticAt_snd
  exact ((hf.comp hl).sub (hr.mul ((X_analytic H hp).comp hl))).add
    ((hr.pow 2).mul ((Q_analytic H hp).comp hl))

theorem I_joint (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    AnalyticAt ℂ (fun z : Param => I a c z.2 z.1) (p,h) := by
  have hl : AnalyticAt ℂ (fun z : Param => z.1) (p,h) := analyticAt_fst
  have hr : AnalyticAt ℂ (fun z : Param => z.2) (p,h) := analyticAt_snd
  refine ((analyticAt_fst.comp hl).sub
    (hr.smul ((gradθ_analytic (X_analytic H hp)).comp hl)) |>.add
    ((hr.pow 2).smul ((gradθ_analytic (Q_analytic H hp)).comp hl))).congr ?_
  filter_upwards [continuous_fst.continuousAt ((domain_open D R).mem_nhds hp)]
    with z hz using (I_eq H hz z.2).symm

theorem φ_joint (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    AnalyticAt ℂ (fun z : Param => φ a c z.2 z.1) (p,h) := by
  have hl : AnalyticAt ℂ (fun z : Param => z.1) (p,h) := analyticAt_fst
  have hr : AnalyticAt ℂ (fun z : Param => z.2) (p,h) := analyticAt_snd
  refine ((analyticAt_snd.comp hl).sub
    (hr.smul ((gradJ_analytic (X_analytic H hp)).comp hl)) |>.add
    ((hr.pow 2).smul ((gradJ_analytic (Q_analytic H hp)).comp hl))).congr ?_
  filter_upwards [continuous_fst.continuousAt ((domain_open D R).mem_nhds hp)]
    with z hz using (φ_eq H hz z.2).symm

/-- Evaluate an old observable on the action part of the canonical graph. -/
def shift (a : ℝ) (c : Bool) (z : Param) : Point := (I a c z.2 z.1,z.1.2)

theorem shift_zero (H : Divisions a D R c) (hp : p ∈ domain D R) :
    shift a c (p,0) = p := by simp [shift, I_eq H hp]

theorem shift_analytic (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    AnalyticAt ℂ (shift a c) (p,h) :=
  (I_joint H hp h).prod (analyticAt_snd.comp analyticAt_fst)

/-- The negative of the derivative in energy of the shifted observable at zero. -/
def slope (a : ℝ) (F : Point → ℂ) (p : Point) := d F (gradθ (X a) p, 0) p

theorem slope_analytic (H : Divisions a D R c) (hp : p ∈ domain D R)
    (hf : AnalyticAt ℂ F p) : AnalyticAt ℂ (slope a F) p := by
  unfold slope
  simp only [← pair_gradJ]
  exact pair_analytic (gradθ_analytic (X_analytic H hp)) (gradJ_analytic hf)

private theorem lift_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Point → E} (hf : AnalyticAt ℂ f p) (h : ℂ) :
    AnalyticAt ℂ (fun z : Param => f z.1) (p,h) :=
  AnalyticAt.comp (x := (p,h)) (g := f) (f := Prod.fst) hf analyticAt_fst

/- B and C are polynomials in the actions. For such observables an exact
second-order factorization follows by the product rule, without dividing
by the parameter or invoking a Taylor theorem with parameters. -/
private structure Expands (H : Divisions a D R c) (F : Point → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F (domain D R)
  expansion : ∃ r : Param → ℂ, (∀ q ∈ domain D R, ∀ h : ℂ, AnalyticAt ℂ r (q,h)) ∧
    ∀ q ∈ domain D R, ∀ h : ℂ, F (shift a c (q,h)) =
      F q - h * slope a F q + h^2 * r (q,h)

namespace Expands

variable {H : Divisions a D R c}

private theorem add (hf : Expands H F) (hg : Expands H G) :
    Expands H (fun q => F q + G q) := by
  obtain ⟨r,ar,er⟩ := hf.expansion
  obtain ⟨s,as',es⟩ := hg.expansion
  refine ⟨fun q hq => (hf.analytic q hq).add (hg.analytic q hq),
    fun z => r z + s z, fun q hq h => (ar q hq h).add (as' q hq h), ?_⟩
  intro q hq h
  simp only [er q hq, es q hq, slope, d_add (hf.analytic q hq) (hg.analytic q hq)]
  ring

private theorem mul (hf : Expands H F) (hg : Expands H G) :
    Expands H (fun q => F q * G q) := by
  obtain ⟨r,ar,er⟩ := hf.expansion
  obtain ⟨s,as',es⟩ := hg.expansion
  refine ⟨fun q hq => (hf.analytic q hq).mul (hg.analytic q hq),
    fun z => F z.1 * s z + G z.1 * r z +
      (slope a F z.1 - z.2 * r z) * (slope a G z.1 - z.2 * s z), ?_, ?_⟩
  · intro q hq h
    have hr : AnalyticAt ℂ (fun z : Param => z.2) (q,h) := analyticAt_snd
    have af := hf.analytic q hq
    have ag := hg.analytic q hq
    exact (((lift_analytic af h).mul (as' q hq h)).add ((lift_analytic ag h).mul (ar q hq h))).add
      (((lift_analytic (slope_analytic H hq af) h).sub (hr.mul (ar q hq h))).mul
      ((lift_analytic (slope_analytic H hq ag) h).sub (hr.mul (as' q hq h))))
  · intro q hq h
    simp only [er q hq, es q hq, slope, d_mul (hf.analytic q hq) (hg.analytic q hq)]
    ring

private theorem angleOnly (g : V → ℂ) (hg : ∀ t, AnalyticAt ℂ g t) :
    Expands H (fun q => g q.2) := by
  have ha (q : Point) : AnalyticAt ℂ (fun u : Point => g u.2) q :=
    (hg _).comp analyticAt_snd
  refine ⟨fun q _ => ha q, fun _ => 0, fun _ _ _ => analyticAt_const, ?_⟩
  intro q hq h
  simp [slope, d_action (ha q), shift]

private theorem const (b : ℂ) : Expands H (fun _ => b) :=
  angleOnly (fun _ => b) fun _ => analyticAt_const

private theorem pow (hf : Expands H F) (n : ℕ) :
    Expands H (fun q => F q ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (H := H) 1)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

private theorem fst (H : Divisions a D R c) : Expands H (fun q => q.1.1) := by
  have ha (q : Point) : AnalyticAt ℂ (fun u : Point => u.1.1) q :=
    analyticAt_fst.comp analyticAt_fst
  refine ⟨fun q _ => ha q, fun z => (gradθ (Q a c) z.1).1, ?_, ?_⟩
  · intro q hq h
    exact analyticAt_fst.comp (lift_analytic (gradθ_analytic (Q_analytic H hq)) h)
  · intro q hq h
    simp [shift, I_eq H hq, slope, d_action (ha q), fderiv_fst]

private theorem snd (H : Divisions a D R c) : Expands H (fun q => q.1.2) := by
  have ha (q : Point) : AnalyticAt ℂ (fun u : Point => u.1.2) q :=
    analyticAt_snd.comp analyticAt_fst
  refine ⟨fun q _ => ha q, fun z => (gradθ (Q a c) z.1).2, ?_, ?_⟩
  · intro q hq h
    exact analyticAt_snd.comp (lift_analytic (gradθ_analytic (Q_analytic H hq)) h)
  · intro q hq h
    simp [shift, I_eq H hq, slope, d_action (ha q), fderiv_snd]

private theorem factor (hf : Expands H F) (g : V → ℂ) (hg : ∀ t, AnalyticAt ℂ g t) :
    Expands H (fun q => factorB (F q) (g q.2)) :=
  (((const 1).add ((const 2).mul (hf.pow 2))).add
    (((const 2).mul hf).mul (angleOnly (fun t => Complex.sin (2*g t))
      fun t => Complex.analyticAt_sin.comp (analyticAt_const.mul (hg t))))).add
    (((const 2).mul (hf.pow 2)).mul (angleOnly (fun t => Complex.cos (2*g t))
      fun t => Complex.analyticAt_cos.comp (analyticAt_const.mul (hg t))))

private theorem forB (H : Divisions a D R c) : Expands H (fun q => B q.1 q.2) :=
  ((fst H).factor Prod.fst (fun _ => analyticAt_fst)).mul
    ((snd H).factor Prod.snd (fun _ => analyticAt_snd))

private theorem forC (H : Divisions a D R c) : Expands H (fun q => C a c q.1) := by
  cases c
  · exact const 0
  · exact (((const 1).add ((const a).mul (fst H))).add (snd H)).pow 7

end Expands

/- Normalize the discriminant by B² before taking the square root.
This selects the branch through zero for every complex nonzero B. -/
def disc (b k h : ℂ) := 1 + 4 * k * h / b^2

def denom (b k h : ℂ) := b * (1 + Complex.sqrt (disc b k h))

def rootScale (b k h : ℂ) := 2 / denom b k h

def smallRoot (b k h : ℂ) := h * rootScale b k h

def K (a : ℝ) (c : Bool) (x t : V) (h : ℂ) :=
  pair (omega a) x - smallRoot (B x t) (C a c x) h

@[simp] theorem disc_zero (b k : ℂ) : disc b k 0 = 1 := by simp [disc]

@[simp] theorem denom_zero (b k : ℂ) : denom b k 0 = b * 2 := by
  simp [denom, one_add_one_eq_two]

@[simp] theorem smallRoot_zero (b k : ℂ) : smallRoot b k 0 = 0 := by simp [smallRoot]

private theorem sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private theorem rootScale_aux {b k h s : ℂ} (hb : b ≠ 0) (hd : 1+s ≠ 0)
    (hs : s^2 = 1 + 4*k*h/b^2) :
    b * (2 / (b * (1+s))) + h * k * (2 / (b * (1+s))) ^ 2 = 1 := by
  field_simp at hs ⊢
  linear_combination -hs

theorem rootScale_eq {b k h : ℂ} (hb : b ≠ 0) (hd : denom b k h ≠ 0) :
    b * rootScale b k h + h * k * rootScale b k h ^ 2 = 1 :=
  rootScale_aux hb (right_ne_zero_of_mul hd) (sqrt_sq (disc b k h))

theorem smallRoot_eq {b k h : ℂ} (hb : b ≠ 0) (hd : denom b k h ≠ 0) :
    b * smallRoot b k h + k * smallRoot b k h ^ 2 = h := by
  unfold smallRoot
  linear_combination h * rootScale_eq hb hd

theorem disc_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {b k h : E → ℂ} (ab : AnalyticAt ℂ b x) (ak : AnalyticAt ℂ k x)
    (ah : AnalyticAt ℂ h x) (hb : b x ≠ 0) :
    AnalyticAt ℂ (fun y => disc (b y) (k y) (h y)) x :=
  analyticAt_const.add (((analyticAt_const.mul ak).mul ah).div
    (ab.pow 2) (pow_ne_zero _ hb))

theorem denom_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {b k h : E → ℂ} (ab : AnalyticAt ℂ b x) (ak : AnalyticAt ℂ k x)
    (ah : AnalyticAt ℂ h x) (hb : b x ≠ 0)
    (hd : disc (b x) (k x) (h x) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun y => denom (b y) (k y) (h y)) x := by
  have hs : AnalyticAt ℂ Complex.sqrt (disc (b x) (k x) (h x)) :=
    Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hd)
  exact ab.mul (analyticAt_const.add (hs.comp (f := fun y => disc (b y) (k y) (h y))
    (disc_analytic ab ak ah hb)))

def shiftedB (a : ℝ) (c : Bool) (z : Param) := B (shift a c z).1 (shift a c z).2
def shiftedC (a : ℝ) (c : Bool) (z : Param) := C a c (shift a c z).1
def shiftedScale (a : ℝ) (c : Bool) (z : Param) :=
  rootScale (shiftedB a c z) (shiftedC a c z) z.2

/-- A single open set for all centers, keeping the shifted actions inside the box. -/
def admissible (a D R : ℝ) (c : Bool) : Set Param := {z |
  z.1 ∈ domain D R ∧ shift a c z ∈ domain D R ∧
  disc (shiftedB a c z) (shiftedC a c z) z.2 ∈ Complex.slitPlane ∧
  denom (shiftedB a c z) (shiftedC a c z) z.2 ≠ 0}

variable {z : Param}

theorem B_ne (H : Divisions a D R c) (hp : p ∈ domain D R) : B p.1 p.2 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (reciprocal H hp.1 (strip_source H hp))

theorem admissible_zero (H : Divisions a D R c) (hp : p ∈ domain D R) :
    (p,(0:ℂ)) ∈ admissible a D R c := by
  refine ⟨hp, by rw [shift_zero H hp]; exact hp, ?_, ?_⟩
  · rw [disc_zero]
    exact Complex.one_mem_slitPlane
  · rw [denom_zero, shiftedB, shift_zero H hp]
    exact mul_ne_zero (B_ne H hp) two_ne_zero

theorem shiftedB_analytic (H : Divisions a D R c) (hz : z.1 ∈ domain D R) :
    AnalyticAt ℂ (shiftedB a c) z :=
  (B_analytic (shift a c z)).comp (shift_analytic H hz z.2)

theorem shiftedC_analytic (H : Divisions a D R c) (hz : z.1 ∈ domain D R) :
    AnalyticAt ℂ (shiftedC a c) z :=
  AnalyticAt.comp (g := C a c) (f := fun x => (shift a c x).1)
    (C_analytic a c _) (analyticAt_fst.comp (shift_analytic H hz z.2))

theorem admissible_open (H : Divisions a D R c) : IsOpen (admissible a D R c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have ah : AnalyticAt ℂ (fun x : Param => x.2) z := analyticAt_snd
  have ab := shiftedB_analytic H (z := z) hz.1
  have ak := shiftedC_analytic H (z := z) hz.1
  have hb : shiftedB a c z ≠ 0 := B_ne H hz.2.1
  have hd := disc_analytic ab ak ah hb
  have hn := denom_analytic ab ak ah hb hz.2.2.1
  have h1 := continuous_fst.continuousAt (x := z) ((domain_open D R).mem_nhds hz.1)
  have h2 := (shift_analytic H hz.1 z.2).continuousAt ((domain_open D R).mem_nhds hz.2.1)
  have h3 := hd.continuousAt (Complex.isOpen_slitPlane.mem_nhds hz.2.2.1)
  have h4 := hn.continuousAt.eventually_ne hz.2.2.2
  filter_upwards [h1,h2,h3,h4] with x h k l m using ⟨h,k,l,m⟩

theorem shiftedScale_analytic (H : Divisions a D R c) (hz : z ∈ admissible a D R c) :
    AnalyticAt ℂ (shiftedScale a c) z :=
  analyticAt_const.div (denom_analytic (shiftedB_analytic H (z := z) hz.1)
    (shiftedC_analytic H (z := z) hz.1) analyticAt_snd (B_ne H hz.2.1) hz.2.2.1) hz.2.2.2

theorem shiftedScale_eq (H : Divisions a D R c) (hz : z ∈ admissible a D R c) :
    shiftedB a c z * shiftedScale a c z + z.2 * shiftedC a c z * shiftedScale a c z ^ 2 = 1 :=
  rootScale_eq (B_ne H hz.2.1) hz.2.2.2

theorem slope_reciprocal (H : Divisions a D R c) (hp : p ∈ domain D R) :
    slope a w p = -slope a (fun q => B q.1 q.2) p * w p ^ 2 := by
  have he : (fun q : Point => B q.1 q.2 * w q) =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [(domain_open D R).mem_nhds hp] with q hq using
      reciprocal H hq.1 (strip_source H hq)
  have hd : d (fun q => B q.1 q.2 * w q) (gradθ (X a) p,0) p =
      d (fun _ => 1) (gradθ (X a) p,0) p :=
    congrArg (fun L : Point →L[ℂ] ℂ => L (gradθ (X a) p,0)) (he.fderiv_eq (𝕜 := ℂ))
  rw [d_mul (B_analytic p) (w_analytic H hp), d_const] at hd
  have h : B p.1 p.2 * w p = 1 := reciprocal H hp.1 (strip_source H hp)
  unfold slope
  linear_combination w p * hd - d w (gradθ (X a) p,0) p * h

/- Algebra of the exact remainder. b' and k' are evaluated at the shifted
actions. The quotient l = (q - w) / h is represented without division. -/
private theorem root_expansion {b k b' k' w q s r t h l ρ : ℂ}
    (inv : b*w = 1) (eq : b'*q + h*k'*q^2 = 1)
    (hb : b' = b - h*s + h^2*r) (hk : k' = k + h*t)
    (hl : l = w*((s-h*r)*q - k'*q^2))
    (hρ : ρ = w*(r*q + t*q^2 + k*l*(q+w) - s*l)) :
    q = w + h*(s*w^2 - k*w^3) - h^2*ρ := by
  have hq : q = w + h*l := by
    rw [hl]
    rw [hb] at eq
    linear_combination w * eq - q * inv
  have h₂ : l = s*w^2 - k*w^3 - h*ρ := by
    rw [hρ]
    rw [hk] at hl
    linear_combination hl + w * (s - k*(q+w)) * hq
  linear_combination hq + h * h₂

/-- Expansion of the regularized energy root on the graph, with one
jointly analytic remainder over the entire admissible open set. -/
theorem shiftedScale_expansion (H : Divisions a D R c) :
    ∃ ρ : Param → ℂ, AnalyticOnNhd ℂ ρ (admissible a D R c) ∧
      ∀ z ∈ admissible a D R c, shiftedScale a c z =
        w z.1 - z.2 * (slope a w z.1 + C a c z.1.1 * w z.1 ^ 3) - z.2^2 * ρ z := by
  obtain ⟨r,ar,er⟩ := (Expands.forB H).expansion
  obtain ⟨u,au,eu⟩ := (Expands.forC H).expansion
  let b : Point → ℂ := fun x => B x.1 x.2
  let k : Point → ℂ := fun x => C a c x.1
  let s := slope a b
  let t : Param → ℂ := fun x => x.2 * u x - slope a k x.1
  let q := shiftedScale a c
  let l : Param → ℂ := fun x => w x.1 * ((s x.1 - x.2 * r x) * q x - shiftedC a c x * q x ^ 2)
  let ρ : Param → ℂ := fun x =>
    w x.1 * (r x * q x + t x * q x ^ 2 + k x.1 * l x * (q x + w x.1) - s x.1 * l x)
  refine ⟨ρ, ?_, ?_⟩
  · intro x hx
    have ah : AnalyticAt ℂ (fun y : Param => y.2) x := analyticAt_snd
    have aw := lift_analytic (w_analytic H hx.1) x.2
    have aq := shiftedScale_analytic H hx
    have ab := B_analytic x.1
    have ak := (Expands.forC H).analytic x.1 hx.1
    have as' := lift_analytic (slope_analytic H hx.1 ab) x.2
    have at' : AnalyticAt ℂ t x :=
      (ah.mul (au x.1 hx.1 x.2)).sub (lift_analytic (slope_analytic H hx.1 ak) x.2)
    have al : AnalyticAt ℂ l x := aw.mul
      (((as'.sub (ah.mul (ar x.1 hx.1 x.2))).mul aq).sub
        ((shiftedC_analytic H (z := x) hx.1).mul (aq.pow 2)))
    exact aw.mul (((((ar x.1 hx.1 x.2).mul aq).add (at'.mul (aq.pow 2))).add
      (((lift_analytic ak x.2).mul al).mul (aq.add aw))).sub (as'.mul al))
  · intro x hx
    have hk : shiftedC a c x = k x.1 + x.2 * t x := by
      change k (shift a c (x.1,x.2)) = _
      have h : k (shift a c (x.1,x.2)) =
          k x.1 - x.2 * slope a k x.1 + x.2^2 * u (x.1,x.2) := eu x.1 hx.1 x.2
      rw [h]
      unfold t
      ring
    have hi : b x.1 * w x.1 = 1 := reciprocal H hx.1.1 (strip_source H hx.1)
    have hb : shiftedB a c x = b x.1 - x.2 * s x.1 + x.2^2 * r x := er x.1 hx.1 x.2
    have h := root_expansion (ρ := ρ x) (l := l x) hi (shiftedScale_eq H hx) hb hk rfl rfl
    rw [slope_reciprocal H hx.1, h]
    change w x.1 + x.2 * (s x.1 * w x.1^2 - k x.1 * w x.1^3) - x.2^2 * ρ x =
      w x.1 - x.2 * (-s x.1 * w x.1^2 + k x.1 * w x.1^3) - x.2^2 * ρ x
    ring

private theorem assemble (H : Divisions a D R c) {ρ : Param → ℂ}
    (he : ∀ z ∈ admissible a D R c, shiftedScale a c z =
      w z.1 - z.2 * (slope a w z.1 + C a c z.1.1 * w z.1 ^ 3) - z.2^2 * ρ z) :
    ∀ z ∈ admissible a D R c, K a c (I a c z.2 z.1) z.1.2 z.2 =
      pair (omega a) z.1.1 - z.2 + z.2^2 * H₂ a c 0 z.1.1 + z.2^3 * ρ z := by
  intro x hx
  change pair (omega a) (I a c x.2 x.1) - x.2 * shiftedScale a c x = _
  rw [linear H hx.1, he x hx]
  unfold slope
  linear_combination x.2^2 * quadratic H hx.1

/-- Hamilton-Jacobi normalization in the energy parameter. The actions
are the actual angle derivatives of S, with the old angles held fixed. -/
theorem normal_form (H : Divisions a D R c) :
    ∃ ρ : Param → ℂ, AnalyticOnNhd ℂ ρ (admissible a D R c) ∧
      ∀ z ∈ admissible a D R c,
        K a c (I a c z.2 z.1) z.1.2 z.2 =
          pair (omega a) z.1.1 - z.2 + z.2^2 * H₂ a c 0 z.1.1 + z.2^3 * ρ z := by
  obtain ⟨ρ,hρ,he⟩ := shiftedScale_expansion H
  exact ⟨ρ,hρ,assemble H he⟩

theorem normal_form_local (H : Divisions a D R c) (hp : p ∈ domain D R) :
    ∃ ρ : Param → ℂ, AnalyticAt ℂ ρ (p,0) ∧
      ∀ᶠ z in 𝓝 ((p,0) : Param),
        K a c (I a c z.2 z.1) z.1.2 z.2 =
          pair (omega a) z.1.1 - z.2 + z.2^2 * H₂ a c 0 z.1.1 + z.2^3 * ρ z := by
  obtain ⟨ρ,hρ,he⟩ := normal_form H
  have hz := admissible_zero H hp
  exact ⟨ρ,hρ _ hz, eventually_of_mem ((admissible_open H).mem_nhds hz) he⟩

private theorem bounded_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [LocallyCompactSpace E] {s : Set E} {A : Set (E × ℂ)} {ρ : E × ℂ → ℂ}
    (hs : IsCompact s) (ho : IsOpen A) (h0 : s ×ˢ {(0:ℂ)} ⊆ A) (hρ : ContinuousOn ρ A) :
    ∃ (U : Set E) (ε M : ℝ), IsOpen U ∧ s ⊆ U ∧ 0 < ε ∧ 0 < M ∧
      U ×ˢ ball (0:ℂ) ε ⊆ A ∧ ∀ z ∈ U ×ˢ ball (0:ℂ) ε, ‖ρ z‖ ≤ M := by
  obtain ⟨L,hL,hsL,hLa⟩ := exists_compact_between (hs.prod isCompact_singleton)
    ho h0
  obtain ⟨U,V,hU,hV,hsU,hV0,hUV⟩ := generalized_tube_lemma hs isCompact_singleton
    isOpen_interior hsL
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV0 (mem_singleton (0:ℂ))))
  have hUL : U ×ˢ ball (0:ℂ) ε ⊆ L :=
    (Set.prod_mono (Subset.refl U) hεV).trans (hUV.trans interior_subset)
  have hUa := hUL.trans hLa
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn (hρ.mono hLa)
  exact ⟨U,ε,max 1 M,hU,hsU,hε,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hUa,fun z hz => (hM z (hUL hz)).trans (le_max_right _ M)⟩

private theorem cubic_le {k b h r : ℂ} {M : ℝ} (he : k = b + h^3*r)
    (hb : ‖r‖ ≤ M) : ‖k-b‖ ≤ ‖h‖^3 * M := by
  rw [he, add_sub_cancel_left, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- On any compact subset of the common action-angle domain one can take
a fixed complex neighborhood, a fixed energy radius and a uniform bound. -/
theorem normal_form_uniform (H : Divisions a D R c)
    {s : Set Point} (hs : IsCompact s) (hs' : s ⊆ domain D R) :
    ∃ (U : Set Point) (ε M : ℝ) (ρ : Param → ℂ),
      IsOpen U ∧ s ⊆ U ∧ 0 < ε ∧ 0 < M ∧
      U ×ˢ ball (0:ℂ) ε ⊆ admissible a D R c ∧
      AnalyticOnNhd ℂ ρ (U ×ˢ ball 0 ε) ∧
      ∀ p ∈ U, ∀ h : ℂ, ‖h‖ < ε →
        K a c (I a c h p) p.2 h =
          pair (omega a) p.1 - h + h^2 * H₂ a c 0 p.1 + h^3 * ρ (p,h) ∧
        ‖ρ (p,h)‖ ≤ M ∧
        ‖K a c (I a c h p) p.2 h - (pair (omega a) p.1 - h + h^2 * H₂ a c 0 p.1)‖ ≤
          ‖h‖^3 * M := by
  obtain ⟨ρ,hρ,he⟩ := normal_form H
  have h0 : s ×ˢ {(0:ℂ)} ⊆ admissible a D R c := by
    rintro ⟨p,h⟩ ⟨hp,hz⟩
    change h = 0 at hz
    subst h
    exact admissible_zero H (hs' hp)
  obtain ⟨U,ε,M,hU,hsU,hε,hM,hUa,hb'⟩ :=
    bounded_tube hs (admissible_open H) h0 hρ.continuousOn
  refine ⟨U,ε,M,ρ,hU,hsU,hε,hM,hUa,hρ.mono hUa,?_⟩
  intro p hp h hh
  have hz : (p,h) ∈ U ×ˢ ball (0:ℂ) ε := ⟨hp,by simpa using hh⟩
  have hb := hb' _ hz
  have heq := he (p,h) (hUa hz)
  exact ⟨heq,hb,cubic_le heq hb⟩

/-- The graph and the normalized Hamiltonian are jointly analytic,
including at zero energy. -/
theorem K_graph_analytic (H : Divisions a D R c) :
    AnalyticOnNhd ℂ (fun z : Param => K a c (I a c z.2 z.1) z.1.2 z.2)
      (admissible a D R c) := by
  intro z hz
  have ah : AnalyticAt ℂ (fun x : Param => x.2) z := analyticAt_snd
  exact (pair_analytic analyticAt_const (I_joint H hz.1 z.2)).sub
    (ah.mul (shiftedScale_analytic H hz))

/- Identify the value of the analytic remainder at zero by differentiating
the regular branch equation twice along the action graph. -/
def u (a : ℝ) (p : Point) : Point := (gradθ (X a) p,0)
def v (a : ℝ) (c : Bool) (p : Point) : Point := (gradθ (Q a c) p,0)

theorem shift_eq (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    shift a c (p,h) = p - h • u a p + h^2 • v a c p := by
  apply Prod.ext <;> simp [shift, u, v, I_eq H hp]

theorem shift_deriv (H : Divisions a D R c) (hp : p ∈ domain D R) (h : ℂ) :
    HasDerivAt (fun t : ℂ => shift a c (p,t)) (-u a p + (2*h) • v a c p) h := by
  simp only [shift_eq H hp]
  have hd := hasDerivAt_id' h
  simpa using ((hasDerivAt_const h p).fun_sub (hd.smul_const (u a p))).fun_add
    ((hd.pow 2).smul_const (v a c p))

theorem shift_deriv_zero (H : Divisions a D R c) (hp : p ∈ domain D R) :
    HasDerivAt (fun t : ℂ => shift a c (p,t)) (-u a p) 0 := by
  simpa using shift_deriv H hp 0

theorem along_deriv (H : Divisions a D R c) (hp : p ∈ domain D R)
    (hf : AnalyticAt ℂ F p) :
    HasDerivAt (fun t : ℂ => F (shift a c (p,t))) (-slope a F p) 0 := by
  have h := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (shift_deriv_zero H hp) (shift_zero H hp).symm
  rw [map_neg] at h
  exact h

theorem along_second (H : Divisions a D R c) (hp : p ∈ domain D R)
    (hf : AnalyticAt ℂ F p) :
    deriv (deriv (fun t : ℂ => F (shift a c (p,t)))) 0 =
      fderiv ℂ (fderiv ℂ F) p (u a p) (u a p) + 2 * d F (v a c p) p := by
  have h1 := shift_deriv_zero H hp
  have hd := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    h1 (shift_zero H hp).symm
  have h2 : HasDerivAt (fun h : ℂ => -u a p + (2*h) • v a c p) ((2:ℂ) • v a c p) 0 := by
    simpa using (hasDerivAt_const (0:ℂ) (-u a p)).fun_add
      (((hasDerivAt_id' (0:ℂ)).const_mul 2).smul_const (v a c p))
  have he : deriv (fun t => F (shift a c (p,t))) =ᶠ[𝓝 (0:ℂ)]
      fun t => fderiv ℂ F (shift a c (p,t)) (-u a p + (2*t) • v a c p) := by
    have ha : AnalyticAt ℂ F (shift a c (p,0)) := by rwa [shift_zero H hp]
    filter_upwards [h1.continuousAt.eventually ha.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (shift_deriv H hp t)).deriv
  rw [he.deriv_eq]
  simpa [Function.comp_def, shift_zero H hp, d] using (hd.clm_apply h2).deriv

private theorem second_mul_param {f g : ℂ → ℂ} {b : ℂ} (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[𝓝 (0:ℂ)] fun t => b + t*g t) :
    deriv (deriv f) 0 = 2 * deriv g 0 := by
  have hd : deriv f =ᶠ[𝓝 (0:ℂ)] fun t => g t + t * deriv g t := by
    filter_upwards [he.deriv, hg.eventually_analyticAt] with t ht ha
    rw [ht]
    simpa using ((hasDerivAt_const t b).fun_add ((hasDerivAt_id' t).fun_mul
      ha.differentiableAt.hasDerivAt)).deriv
  rw [hd.deriv_eq]
  simpa [two_mul] using (hg.differentiableAt.hasDerivAt.fun_add
    ((hasDerivAt_id' (0:ℂ)).fun_mul hg.deriv.differentiableAt.hasDerivAt)).deriv

private theorem second_of_scale {f k q r : ℂ → ℂ} {A : ℂ}
    (af : AnalyticAt ℂ f 0) (ak : AnalyticAt ℂ k 0)
    (aq : AnalyticAt ℂ q 0) (ar : AnalyticAt ℂ r 0)
    (he : f =ᶠ[𝓝 (0:ℂ)] fun t => q t + t * k t * f t * q t ^ 2)
    (hq : q =ᶠ[𝓝 (0:ℂ)] fun t => f 0 - t * A - t^2 * r t) :
    deriv (deriv f) 0 = 2 * (deriv k 0 * f 0 ^ 3 + k 0 * deriv f 0 * f 0 ^ 2 -
      2 * k 0 * f 0 ^ 2 * A - r 0) := by
  have hq0 : q 0 = f 0 := by simpa using hq.eq_of_nhds
  have hq1 : HasDerivAt q (-A) 0 := by
    have hd := hasDerivAt_id' (0:ℂ)
    have hd' := ((hasDerivAt_const (0:ℂ) (f 0)).fun_sub (hd.mul_const A)).fun_sub
      ((hd.pow 2).fun_mul ar.differentiableAt.hasDerivAt)
    apply HasDerivAt.congr_of_eventuallyEq _ hq
    simpa using hd'
  let g := fun t => k t * f t * q t ^ 2 - A - t * r t
  have ag : AnalyticAt ℂ g 0 :=
    (((ak.mul af).mul (aq.pow 2)).sub analyticAt_const).sub (analyticAt_id.mul ar)
  have hfg : f =ᶠ[𝓝 (0:ℂ)] fun t => f 0 + t*g t := by
    filter_upwards [he,hq] with t ht ht'
    unfold g
    linear_combination ht + ht'
  rw [second_mul_param ag hfg]
  have hgd := ((((ak.differentiableAt.hasDerivAt.mul af.differentiableAt.hasDerivAt).mul
    (hq1.pow 2)).sub_const A).sub ((hasDerivAt_id' (0:ℂ)).mul ar.differentiableAt.hasDerivAt))
  have hde : deriv g 0 = _ := hgd.deriv
  rw [hde]
  norm_num [hq0]
  ring

theorem w_shift_eq (H : Divisions a D R c) (hz : z ∈ admissible a D R c) :
    w (shift a c z) = shiftedScale a c z +
      z.2 * shiftedC a c z * w (shift a c z) * shiftedScale a c z ^ 2 := by
  have hi : shiftedB a c z * w (shift a c z) = 1 :=
    reciprocal H hz.2.1.1 (strip_source H hz.2.1)
  linear_combination shiftedScale a c z * hi - w (shift a c z) * shiftedScale_eq H hz

/-- Cubic coefficient for this generating function, before angle inversion.
The two action directions are u = (χθ,0) and v = (Qθ,0). -/
def cubic (a : ℝ) (c : Bool) (p : Point) :=
  -d w (v a c p) p - fderiv ℂ (fderiv ℂ w) p (u a p) (u a p) / 2 -
  slope a (fun x => C a c x.1) p * w p ^ 3 -
  3 * C a c p.1 * w p ^ 2 * slope a w p -
  2 * C a c p.1 ^ 2 * w p ^ 5

theorem cubic_eq (H : Divisions a D R c) (hp : p ∈ domain D R)
    {ρ : Param → ℂ} (hρ : AnalyticAt ℂ ρ (p,0))
    (he : ∀ᶠ z in 𝓝 ((p,0) : Param), shiftedScale a c z =
      w z.1 - z.2 * (slope a w z.1 + C a c z.1.1 * w z.1 ^ 3) - z.2^2 * ρ z) :
    ρ (p,0) = cubic a c p := by
  let f := fun t : ℂ => w (shift a c (p,t))
  let k := fun t : ℂ => shiftedC a c (p,t)
  let q := fun t : ℂ => shiftedScale a c (p,t)
  let r := fun t : ℂ => ρ (p,t)
  let A := slope a w p + C a c p.1 * w p ^ 3
  have h0 := admissible_zero H hp
  have af : AnalyticAt ℂ f 0 := by
    have hw : AnalyticAt ℂ w (shift a c (p,0)) := by
      rw [shift_zero H hp]
      exact w_analytic H hp
    exact (hw.comp (shift_analytic H hp 0)).curry_right
  have ak : AnalyticAt ℂ k 0 := (shiftedC_analytic H (z := (p,0)) hp).curry_right
  have aq : AnalyticAt ℂ q 0 := (shiftedScale_analytic H h0).curry_right
  have ar : AnalyticAt ℂ r 0 := hρ.curry_right
  have f0 : f 0 = w p := by simp [f,shift_zero H hp]
  have k0 : k 0 = C a c p.1 := by simp [k,shiftedC,shift_zero H hp]
  have ht : Tendsto (fun t : ℂ => (p,t)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hf : f =ᶠ[𝓝 (0:ℂ)] fun t => q t + t * k t * f t * q t ^ 2 := by
    filter_upwards [ht.eventually ((admissible_open H).eventually_mem h0)] with t h
    exact w_shift_eq H h
  have hq : q =ᶠ[𝓝 (0:ℂ)] fun t => f 0 - t * A - t^2 * r t := by
    rw [f0]
    exact ht.eventually he
  have h := second_of_scale af ak aq ar hf hq
  have hdf : deriv f 0 = -slope a w p := (along_deriv H hp (w_analytic H hp)).deriv
  have hdk : deriv k 0 = -slope a (fun x => C a c x.1) p :=
    (along_deriv H hp ((Expands.forC H).analytic p hp)).deriv
  rw [hdf, hdk, f0, k0] at h
  have hh : deriv (deriv f) 0 =
      fderiv ℂ (fderiv ℂ w) p (u a p) (u a p) + 2 * d w (v a c p) p :=
    along_second H hp (w_analytic H hp)
  rw [hh] at h
  unfold cubic
  unfold A r at h
  linear_combination h / 2

/-- The common analytic remainder with its exact cubic coefficient. -/
theorem normal_form_cubic (H : Divisions a D R c) :
    ∃ ρ : Param → ℂ, AnalyticOnNhd ℂ ρ (admissible a D R c) ∧
      (∀ z ∈ admissible a D R c, K a c (I a c z.2 z.1) z.1.2 z.2 =
        pair (omega a) z.1.1 - z.2 + z.2^2 * H₂ a c 0 z.1.1 + z.2^3 * ρ z) ∧
      ∀ p ∈ domain D R, ρ (p,0) = cubic a c p := by
  obtain ⟨ρ,hρ,he⟩ := shiftedScale_expansion H
  refine ⟨ρ,hρ,assemble H he,?_⟩
  intro p hp
  have hz := admissible_zero H hp
  exact cubic_eq H hp (hρ _ hz) (eventually_of_mem ((admissible_open H).mem_nhds hz) he)

end Elliptic.Generating
