module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Definitions

@[expose] public section
noncomputable section
namespace Elliptic.Moser

open Set Filter Topology

/-- Interface for the no-crossing argument. The preimage is in the lift, with
exact equality of angles. In the application P is the full block of turns. -/
def HasGraph (u : ℝ) (P : SectionMap) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, u < g x ∧ g x < 2*u) ∧
    ∀ x, ∃ y, P (y, g y) = (x, g x)

/-- Forward invariance in lifted coordinates. -/
def Forward (P : SectionMap) (g : ℝ → ℝ) : Prop :=
  ∀ x, (P (x, g x)).2 = g (P (x, g x)).1

def InvariantGraph (u : ℝ) (P : SectionMap) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ Function.Periodic g τ ∧
    (∀ x, u < g x ∧ g x < 2*u) ∧ Forward P g ∧
    ∀ x, ∃ y, P (y, g y) = (x, g x)

theorem InvariantGraph.hasGraph {u : ℝ} {P : SectionMap} (h : InvariantGraph u P) :
    HasGraph u P := by
  obtain ⟨g, hc, _, hb, _, hs⟩ := h
  exact ⟨g, hc, hb, hs⟩

/-! ## Compactness of the fractional phases -/

def turns (h : ℝ) : ℕ := ⌈(h^2)⁻¹⌉₊
def phase (α h : ℝ) : ℝ := (turns h : ℝ) * α

theorem fractional_subseq (p : ℕ → ℝ) :
    ∃ ζ ∈ Icc (0 : ℝ) 1, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => Int.fract (p (σ n))) atTop (𝓝 ζ) :=
  isCompact_Icc.tendsto_subseq (x := fun n => Int.fract (p n))
    (fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

/-- Each limiting phase can have its own domain, Diophantine constants and
smallness threshold. No dependence of these data on ζ needs to be continuous. -/
theorem eventually_of_fractional_limits (p : ℝ → ℝ) (Q : ℝ → Prop)
    (hQ : ∀ ζ ∈ Icc (0 : ℝ) 1, ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝[≠] 0) →
      Tendsto (fun n => Int.fract (p (s n))) atTop (𝓝 ζ) → ∀ᶠ n in atTop, Q (s n)) :
    ∀ᶠ h in 𝓝[≠] 0, Q h := by
  by_contra h
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  obtain ⟨ζ, hζ, σ, hσ, hf⟩ := fractional_subseq (p ∘ s)
  obtain ⟨n, hn⟩ := (hQ ζ hζ (s ∘ σ) (hs.comp hσ.tendsto_atTop) hf).exists
  exact hbad (σ n) hn

/-! ## A Diophantine point inside any interval -/

theorem tau_pos : 0 < τ := by unfold τ; positivity

private theorem sqrt_bound (m n : ℤ) (hn : 0 < n) :
    1 ≤ |(n : ℝ) * Real.sqrt 2 - m| * (5 * n) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hne : 2*n^2 - m^2 ≠ 0 := by
    intro he
    have hz : (2 : ℝ)*n^2 - m^2 = 0 := by exact_mod_cast he
    have heq : ((n : ℝ)*Real.sqrt 2 - m)*((n : ℝ)*Real.sqrt 2 + m) = 0 := by
      rw [mul_comm _ (_ + _), ← sq_sub_sq, mul_pow, hsq]
      linarith
    rcases mul_eq_zero.mp heq with h|h
    · exact irrational_sqrt_two.ne_rational m n ((eq_div_iff hn0.ne').mpr (by linarith))
    · apply irrational_sqrt_two.ne_rational (-m) n
      rw [Int.cast_neg, eq_div_iff hn0.ne']
      linarith
  by_cases h : 1 ≤ |(n : ℝ)*Real.sqrt 2 - m|
  · exact one_le_mul_of_one_le_of_one_le h (by linarith)
  have hsmall := abs_lt.mp (lt_of_not_ge h)
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith
  have hlarge : |(n : ℝ)*Real.sqrt 2 + m| ≤ 5*n := by
    apply abs_le.mpr
    constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  calc
    1 ≤ |(2 : ℝ)*n^2 - m^2| := by exact_mod_cast Int.one_le_abs hne
    _ = |(n : ℝ)*Real.sqrt 2 - m| * |(n : ℝ)*Real.sqrt 2 + m| := by
      rw [← abs_mul, mul_comm _ (_ + _), ← sq_sub_sq, mul_pow, hsq, mul_comm ((n : ℝ)^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (abs_nonneg _)

/-- Translate √2 by a rational. Clearing denominators gives the required
bound even with exponent 2 in (3.7). -/
theorem interior_diophantine {a b γ : ℝ} (hab : a < b) (hγ : 0 < γ) :
    ∃ y ∈ Ioo a b, ∃ c > 0, Diophantine γ c 2 y := by
  have ht := tau_pos
  have hh : γ*a/τ - Real.sqrt 2 < γ*b/τ - Real.sqrt 2 := by gcongr
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hh
  let ω : ℝ := Real.sqrt 2 + q
  let y := ω*τ/γ
  have hy : γ*y/τ = ω := by unfold y; field_simp
  have hyb : y ∈ Ioo a b := by
    have ha : γ*a/τ < ω := by unfold ω; linarith
    have hb : ω < γ*b/τ := by unfold ω; linarith
    rw [← hy] at ha hb
    exact ⟨lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right ht).mp ha) hγ.le,
      lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right ht).mp hb) hγ.le⟩
  let d : ℤ := q.den
  have hd : 0 < d := by unfold d; exact_mod_cast q.den_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : (q : ℝ) = q.num / (d : ℝ) := by simp [Rat.cast_def, d]
  refine ⟨y, hyb, 1 / (5*(d : ℝ)^2*γ), by positivity, ?_⟩
  intro k l hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show (1 : ℤ) ≤ l by omega)
  have hl0 : (0 : ℝ) < l := by linarith
  have h := sqrt_bound (d*k - l*q.num) (d*l) (mul_pos hd hl)
  push_cast at h
  have hid : (d : ℝ)*l*Real.sqrt 2 - (d*k - l*q.num) = d * (l*ω - k) := by
    unfold ω
    rw [hq]
    field_simp
    ring
  rw [hid, abs_mul, abs_of_pos hd'] at h
  rw [hy, Real.rpow_two]
  calc
    _ = 1 / (5*(d : ℝ)^2*l^2) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < 5*(d : ℝ)^2*l^2)]
      convert one_le_mul_of_one_le_of_one_le h hl1 using 1
      ring

/-! ## Convergence of the lifted block maps on a fixed complex domain -/

/-- Z denotes the complex extension of Z₀′, without a factor of 2π. -/
def model (Z : ℂ → ℂ) (t : ℝ) : ComplexMap := fun z =>
  (z.1 + (τ : ℂ) * ((t : ℂ) + Z z.2), z.2)

/-- Remove the integer turns in the target only. -/
def reduceLift (k : ℤ) (E : ComplexMap) : ComplexMap := fun z =>
  ((E z).1 - ((k : ℝ) * τ : ℝ), (E z).2)

private theorem model_dist (Z : ℂ → ℂ) (s t : ℝ) (z : ℂ × ℂ) :
    dist (model Z s z) (model Z t z) = τ * dist s t := by
  unfold model
  rw [dist_prod_same_right, dist_eq_norm_sub, add_sub_add_left_eq_sub,
    ← mul_sub, add_sub_add_right_eq_sub, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tau_pos,
    dist_eq_norm_sub]

theorem reduced_converges {D : Set (ℂ × ℂ)} {Z : ℂ → ℂ} {t : ℕ → ℝ}
    {E : ℕ → ComplexMap} {ζ : ℝ} (ht : Tendsto (fun n => Int.fract (t n)) atTop (𝓝 ζ))
    (herr : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ D, dist (model Z (t n) z) (E n z) < ε) :
    TendstoUniformlyOn (fun n => reduceLift ⌊t n⌋ (E n)) (model Z ζ) atTop D := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht' : Tendsto (fun n => τ * dist ζ (Int.fract (t n))) atTop (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      (tendsto_const_nhds (x := τ)).mul ((tendsto_const_nhds (x := ζ)).dist ht)
  filter_upwards [ht'.eventually (gt_mem_nhds (half_pos hε)), herr _ (half_pos hε)]
    with n hn he
  intro z hz
  apply lt_of_le_of_lt (dist_triangle _ (model Z (Int.fract (t n)) z) _)
  rw [model_dist]
  have hd : dist (model Z (Int.fract (t n)) z) (reduceLift ⌊t n⌋ (E n) z) =
      dist (model Z (t n) z) (E n z) := by
    have heq : (model Z (Int.fract (t n)) z).1 =
        (model Z (t n) z).1 - ((⌊t n⌋ : ℝ) * τ : ℝ) := by
      simp only [model, Int.fract, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    rw [Prod.dist_eq, Prod.dist_eq (x := model Z (t n) z), heq]
    simp only [reduceLift, dist_sub_right, model]
  rw [hd]
  exact (add_lt_add hn (he z hz)).trans_eq (add_halves ε)

/-! ## A single analytic branch in the interior of the annulus

Only a germ of the twist at one real interior point is used. We construct
a complex inverse there, and use the real inverse theorem to see that it
maps a real interval back to the real axis. -/

open Metric

def RealAt (f : ℂ → ℂ) (x : ℝ) : Prop := ((f x).re : ℂ) = f x

private theorem real_near {f : ℂ → ℂ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, RealAt f y) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ), RealAt f z.re := by
  have ht : Tendsto Complex.re (𝓝 (x : ℂ)) (𝓝 x) := Complex.continuous_re.continuousAt
  exact ht.eventually hf

/-- The complex closed disk of radius R is for the output actions of the
block. The input actions lie in the concentric disk of half that radius. -/
structure Branch (u v : ℝ) (V : Set ℂ) (Z : ℂ → ℂ) where
  B : ℂ → ℂ
  R : ℝ
  L : ℝ
  Rpos : 0 < R
  Lpos : 0 < L
  domain : closedBall (v : ℂ) R ⊆ V
  interior : ∀ z ∈ closedBall (v : ℂ) R, z.re ∈ Ioo u (2*u)
  holo : AnalyticOnNhd ℂ Z (closedBall (v : ℂ) R)
  real : ∀ x : ℝ, (x : ℂ) ∈ closedBall (v : ℂ) R → RealAt Z x
  left : ∀ z ∈ closedBall (v : ℂ) R, B (Z z) = z
  holoB : AnalyticOnNhd ℂ B (ball (Z v) L)
  realB : ∀ x : ℝ, (x : ℂ) ∈ ball (Z v) L → RealAt B x
  right : ∀ w ∈ ball (Z v) L, Z (B w) = w
  small : MapsTo B (ball (Z v) L) (ball (v : ℂ) (R/2))

theorem branch_exists {u v : ℝ} {V : Set ℂ} {Z : ℂ → ℂ}
    (hv : v ∈ Ioo u (2*u)) (hV : V ∈ 𝓝 (v : ℂ)) (ha : AnalyticAt ℂ Z (v : ℂ))
    (hd : (deriv Z v).re ≠ 0) (hr : ∀ᶠ x in 𝓝 v, RealAt Z x) :
    Nonempty (Branch u v V Z) := by
  have hd' : deriv Z v ≠ 0 := fun e => hd (by rw [e]; rfl)
  let B := ha.hasStrictDerivAt.localInverse _ _ _ hd'
  have hl : ∀ᶠ z in 𝓝 (v : ℂ), B (Z z) = z :=
    ha.hasStrictDerivAt.eventually_left_inverse hd'
  have hb : AnalyticAt ℂ B (Z v) := ha.analyticAt_localInverse hd'
  have hbr : ∀ᶠ y in 𝓝 (Z v).re, RealAt B y := by
    rw [← ha.hasStrictDerivAt.real_of_complex.map_nhds_eq hd, eventually_map]
    filter_upwards [hr, Complex.continuous_ofReal.continuousAt.eventually hl] with x hx he
    unfold RealAt at *
    rw [hx, he, Complex.ofReal_re]
  have hZ : ((Z v).re : ℂ) = Z v := hr.self_of_nhds
  have hbr' := real_near hbr
  rw [hZ] at hbr'
  have hv' : ∀ᶠ z : ℂ in 𝓝 (v : ℂ), z.re ∈ Ioo u (2*u) :=
    Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hv.1 hv.2)
  obtain ⟨R, hR, hK⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((eventually_mem_set.mpr hV).and
      (hv'.and (ha.eventually_analyticAt.and ((real_near hr).and hl))))
  have ht : Tendsto B (𝓝 (Z v)) (𝓝 (v : ℂ)) := by
    simpa only [hl.self_of_nhds] using hb.continuousAt.tendsto
  have hright : ∀ᶠ w in 𝓝 (Z v), Z (B w) = w :=
    ha.hasStrictDerivAt.eventually_right_inverse hd'
  obtain ⟨L, hL, hB⟩ := nhds_basis_ball.eventually_iff.mp
    (hb.eventually_analyticAt.and (hbr'.and (hright.and
      (ht.eventually (eventually_mem_set.mpr (ball_mem_nhds _ (half_pos hR)))))))
  exact ⟨⟨B, R, L, hR, hL, fun _ hz => (hK hz).1, fun _ hz => (hK hz).2.1,
    fun _ hz => (hK hz).2.2.1, fun _ hx => (hK hx).2.2.2.1,
    fun _ hz => (hK hz).2.2.2.2, fun _ hw => (hB hw).1,
    fun _ hx => (hB hx).2.1, fun _ hw => (hB hw).2.2.1,
    fun _ hw => (hB hw).2.2.2⟩⟩

/-- The strip is unbounded in the real angle, so integer rotations cost no margin. -/
def strip (d : ℝ) : Set ℂ := Complex.im ⁻¹' Ioo (-d) d

theorem ofReal_mem_strip {d : ℝ} (hd : 0 < d) (x : ℝ) : (x : ℂ) ∈ strip d :=
  ⟨neg_lt_zero.mpr hd, hd⟩

theorem strip_connected {d : ℝ} (hd : 0 < d) : IsConnected (strip d) :=
  ((convex_Ioo (-d) d).linear_preimage Complex.imLm).isConnected ⟨0, neg_lt_zero.mpr hd, hd⟩

namespace Branch
variable {u v d : ℝ} {V : Set ℂ} {Z : ℂ → ℂ} (b : Branch u v V Z) (ζ : ℝ)

def γ : ℝ := τ * b.L
def center : ℝ := (ζ + (Z v).re) / b.L
def Y := ball (b.center ζ : ℂ) 1
def D (d : ℝ) := strip d ×ˢ b.Y ζ
def K := closedBall (v : ℂ) b.R

/-- The paper's reparametrization y = 2π(ζ + Z₀′(J))/γ. -/
def coord (J : ℂ) : ℂ := ((ζ : ℂ) + Z J) / b.L
def raw (y : ℂ) : ℂ := (b.L : ℂ) * y - ζ
def action (y : ℂ) : ℂ := b.B (b.raw ζ y)
def back (y : ℝ) : ℝ := (b.action ζ y).re
def input (z : ℂ × ℂ) : ℂ × ℂ := (z.1, b.action ζ z.2)

theorem gamma_pos : 0 < b.γ := mul_pos tau_pos b.Lpos

theorem D_open : IsOpen (b.D ζ d) :=
  (isOpen_Ioo.preimage Complex.continuous_im).prod isOpen_ball

theorem D_connected (hd : 0 < d) : IsConnected (b.D ζ d) :=
  (strip_connected hd).prod (isConnected_ball zero_lt_one)

theorem D_contains (hd : 0 < d) (x y : ℝ)
    (hy : y ∈ Icc (b.center ζ - 1/2) (b.center ζ + 1/2)) : embed (x, y) ∈ b.D ζ d := by
  refine ⟨ofReal_mem_strip hd x, ?_⟩
  change dist (y : ℂ) (b.center ζ : ℂ) < 1
  rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem L_ne : (b.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.Lpos.ne'

theorem raw_center : b.raw ζ (b.center ζ) = Z v := by
  have he : ((Z v).re : ℂ) = Z v := b.real v (mem_closedBall_self b.Rpos.le)
  unfold raw center
  rw [Complex.ofReal_div, Complex.ofReal_add, he, mul_div_cancel₀ _ b.L_ne, add_sub_cancel_left]

theorem raw_mem {y : ℂ} (hy : y ∈ b.Y ζ) : b.raw ζ y ∈ ball (Z v) b.L := by
  rw [mem_ball, ← b.raw_center ζ]
  unfold raw
  rw [dist_sub_right, dist_eq_norm_sub, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b.Lpos, ← dist_eq_norm_sub]
  exact mul_lt_of_lt_one_right b.Lpos hy

theorem action_small {y : ℂ} (hy : y ∈ b.Y ζ) :
    dist (b.action ζ y) (v : ℂ) < b.R/2 := b.small (b.raw_mem ζ hy)

theorem action_mem {y : ℂ} (hy : y ∈ b.Y ζ) : b.action ζ y ∈ b.K :=
  (b.action_small ζ hy).le.trans (half_le_self b.Rpos.le)

theorem input_mem {z : ℂ × ℂ} (hz : z ∈ b.D ζ d) : b.input ζ z ∈ strip d ×ˢ V :=
  ⟨hz.1, b.domain (b.action_mem ζ hz.2)⟩

theorem action_real {y : ℝ} (hy : (y : ℂ) ∈ b.Y ζ) :
    (b.back ζ y : ℂ) = b.action ζ y := by
  have he : b.raw ζ y = ((b.L*y-ζ : ℝ) : ℂ) := by simp [raw]
  have hm := b.raw_mem ζ hy
  unfold back action
  rw [he] at hm ⊢
  exact b.realB _ hm

theorem bounds {y : ℝ} (hy : (y : ℂ) ∈ b.Y ζ) : b.back ζ y ∈ Ioo u (2*u) :=
  b.interior _ (b.action_mem ζ hy)

theorem coord_action {y : ℂ} (hy : y ∈ b.Y ζ) : b.coord ζ (b.action ζ y) = y := by
  unfold coord action
  rw [b.right _ (b.raw_mem ζ hy)]
  unfold raw
  rw [add_sub_cancel, mul_div_cancel_left₀ _ b.L_ne]

theorem coord_inj : InjOn (b.coord ζ) b.K := by
  intro x hx y hy he
  unfold coord at he
  have hZ := add_left_cancel ((div_left_inj₀ b.L_ne).mp he)
  exact (b.left x hx).symm.trans ((congrArg b.B hZ).trans (b.left y hy))

theorem shift {y : ℂ} (hy : y ∈ b.Y ζ) :
    (τ : ℂ) * ((ζ : ℂ) + Z (b.action ζ y)) = (b.γ : ℂ) * y := by
  unfold γ action
  rw [b.right _ (b.raw_mem ζ hy), Complex.ofReal_mul τ b.L]
  unfold raw
  ring

theorem action_analytic {y : ℂ} (hy : y ∈ b.Y ζ) : AnalyticAt ℂ (b.action ζ) y := by
  have ha : AnalyticAt ℂ (b.raw ζ) y :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact (b.holoB _ (b.raw_mem ζ hy)).comp ha

theorem coord_analytic {J : ℂ} (hJ : J ∈ b.K) : AnalyticAt ℂ (b.coord ζ) J :=
  (analyticAt_const.add (b.holo _ hJ)).div analyticAt_const b.L_ne

theorem back_cont {ψ : ℝ → ℝ} (hc : Continuous ψ) (hy : ∀ x, (ψ x : ℂ) ∈ b.Y ζ) :
    Continuous (b.back ζ ∘ ψ) := by
  apply continuous_iff_continuousAt.mpr
  intro x

  have h : ContinuousAt (fun t => b.action ζ (ψ t)) x :=
    (b.action_analytic ζ (hy x)).continuousAt.comp (f := fun t => (ψ t : ℂ))
      ((Complex.continuous_ofReal.comp hc).continuousAt)
  exact Complex.continuous_re.continuousAt.comp h

/-- The perturbation of (3.6) computed from an integer-reduced complex lift. -/
def error (E : ComplexMap) : ComplexMap := fun z =>
  ((E (b.input ζ z)).1 - (z.1 + (b.γ : ℂ) * z.2),
   b.coord ζ (E (b.input ζ z)).2 - z.2)

def Inside (d : ℝ) (E : ComplexMap) : Prop :=
  ∀ z ∈ b.D ζ d, (E (b.input ζ z)).2 ∈ b.K

theorem error_analytic {E : ComplexMap} (hE : AnalyticOnNhd ℂ E (strip d ×ˢ V))
    (hi : b.Inside ζ d E) : AnalyticOnNhd ℂ (b.error ζ E) (b.D ζ d) := by
  intro z hz
  have hin : AnalyticAt ℂ (b.input ζ) z :=
    analyticAt_fst.prod ((b.action_analytic ζ hz.2).comp analyticAt_snd)
  have ho : AnalyticAt ℂ (E ∘ b.input ζ) z := (hE _ (b.input_mem ζ hz)).comp hin
  have ht : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 + (b.γ : ℂ)*p.2) z :=
    analyticAt_fst.add (analyticAt_const.mul analyticAt_snd)
  have h1 : AnalyticAt ℂ (fun p => (E (b.input ζ p)).1) z := analyticAt_fst.comp ho
  have h2 : AnalyticAt ℂ (fun p => (E (b.input ζ p)).2) z := analyticAt_snd.comp ho
  have hy := (b.coord_analytic ζ (hi z hz)).comp (f := fun p => (E (b.input ζ p)).2) h2
  exact (h1.sub ht).prod (hy.sub analyticAt_snd)

/-- Compactness of the closed output disk supplies one modulus of continuity
for the nonlinear radial change on the whole complex domain. -/
theorem error_converges {E : ℕ → ComplexMap}
    (he : TendstoUniformlyOn E (model Z ζ) atTop (strip d ×ˢ V)) :
    (∀ᶠ n in atTop, b.Inside ζ d (E n)) ∧
    TendstoUniformlyOn (fun n => b.error ζ (E n)) (fun _ => 0) atTop (b.D ζ d) := by
  have hdist (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ b.D ζ d,
      dist (z.1 + (b.γ : ℂ)*z.2) (E n (b.input ζ z)).1 < ε ∧
      dist (b.action ζ z.2) (E n (b.input ζ z)).2 < ε := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hn
    intro z hz
    have h := hn _ (b.input_mem ζ hz)
    rw [Prod.dist_eq, max_lt_iff] at h
    simpa only [model, input, b.shift ζ hz.2] using h
  have hi : ∀ᶠ n in atTop, b.Inside ζ d (E n) := by
    filter_upwards [hdist _ (half_pos b.Rpos)] with n hn
    intro z hz
    apply mem_closedBall.mpr
    apply (dist_triangle _ (b.action ζ z.2) _).trans
    rw [dist_comm _ (b.action ζ z.2)]
    exact (add_lt_add (hn z hz).2 (b.action_small ζ hz.2)).le.trans (add_halves b.R).le
  refine ⟨hi, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  have hu : UniformContinuousOn (b.coord ζ) b.K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (fun z hz => (b.coord_analytic ζ hz).continuousAt.continuousWithinAt)
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [hi, hdist ε hε, hdist δ hδ] with n hni hn hd
  intro z hz
  have hr := hm _ (b.action_mem ζ hz.2) _ (hni z hz) (hd z hz).2
  rw [b.coord_action ζ hz.2] at hr
  rw [dist_comm, dist_zero_right, Prod.norm_def, max_lt_iff]
  simp only [error]
  exact ⟨by rw [← dist_eq_norm_sub, dist_comm]; exact (hn z hz).1,
    by rw [← dist_eq_norm_sub, dist_comm]; exact hr⟩

end Branch

theorem supSmall_of_tendsto {D : Set (ℂ × ℂ)} {F : ℕ → ComplexMap}
    (h : TendstoUniformlyOn F (fun _ => 0) atTop D) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, SupSmall D (F n) t := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (t/3) (by positivity)] with n hn
  refine ⟨t/3, t/3, by positivity, by positivity, by linarith, ?_⟩
  intro z hz
  have hm := hn z hz
  rw [dist_comm, dist_zero_right, Prod.norm_def] at hm
  exact max_le_iff.mp hm.le

/-! ## Integer turns and real lifts -/

def annulus (u : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo u (2*u)}

/-- Data about the block before using the twist theorem. In particular,
intersection is a separate hypothesis about the original real map. -/
structure Block (u d : ℝ) (V : Set ℂ) (P : SectionMap) (E : ComplexMap) : Prop where
  holo : AnalyticOnNhd ℂ E (strip d ×ˢ V)
  real : ∀ x J : ℝ, (J : ℂ) ∈ V → E (embed (x, J)) = embed (P (x, J))
  deck : ∀ x J : ℝ, J ∈ Ioo u (2*u) → P (x + τ, J) = ((P (x, J)).1 + τ, (P (x, J)).2)
  meets : Intersects (annulus u) P

def unturn (k : ℤ) (P : SectionMap) : SectionMap := fun p =>
  ((P p).1 - k*τ, (P p).2)

theorem Block.reduce {u d : ℝ} {V : Set ℂ} {P : SectionMap} {E : ComplexMap}
    (he : Block u d V P E) (k : ℤ) :
    Block u d V (unturn k P) (reduceLift k E) := by
  constructor
  · intro z hz
    have h := he.holo z hz
    have h1 : AnalyticAt ℂ (fun p => (E p).1) z := analyticAt_fst.comp h
    have h2 : AnalyticAt ℂ (fun p => (E p).2) z := analyticAt_snd.comp h
    exact (h1.sub analyticAt_const).prod h2
  · intro x J hJ
    unfold reduceLift
    rw [he.real x J hJ]
    simp only [embed, unturn, Complex.ofReal_sub]
  · intro x J hJ
    unfold unturn
    rw [he.deck x J hJ]
    simp only
    congr 1
    ring
  · intro ψ hc hp hm
    obtain ⟨x, hx⟩ := he.meets ψ hc hp hm
    exact ⟨x, hx.trans (hp.sub_int_mul_eq k).symm⟩

/-- Undo the integer rotation on the lift. In the preimage direction one
must apply surjectivity at x - k·2π before restoring the integer turns. -/
theorem restore {u : ℝ} {P : SectionMap} {k : ℤ} (h : InvariantGraph u (unturn k P)) :
    InvariantGraph u P := by
  obtain ⟨g, hc, hp, hb, hf, hs⟩ := h
  refine ⟨g, hc, hp, hb, fun x => ?_, fun x => ?_⟩
  · exact (hf x).trans (hp.sub_int_mul_eq k)
  · obtain ⟨y, hy⟩ := hs (x - k*τ)
    simp only [unturn, Prod.mk.injEq, hp.sub_int_mul_eq k, sub_left_inj] at hy
    exact ⟨y, Prod.ext hy.1 hy.2⟩

namespace Branch
variable {u v d : ℝ} {V : Set ℂ} {Z : ℂ → ℂ} (b : Branch u v V Z) (ζ : ℝ)
  {P : SectionMap} {E : ComplexMap}

theorem coord_real {J : ℝ} (hJ : (J : ℂ) ∈ b.K) :
    ((b.coord ζ J).re : ℂ) = b.coord ζ J := by
  have h : b.coord ζ J = ((ζ + (Z J).re) / b.L : ℝ) := by
    unfold coord
    rw [Complex.ofReal_div, Complex.ofReal_add, show ((Z J).re : ℂ) = Z J from b.real _ hJ]
  rw [h, Complex.ofReal_re]

theorem input_real (he : Block u d V P E) {x y : ℝ} (hy : (y : ℂ) ∈ b.Y ζ) :
    E (b.input ζ (embed (x,y))) = embed (P (x, b.back ζ y)) := by
  have hm := b.domain (b.action_mem ζ hy)
  rw [← b.action_real ζ hy] at hm
  rw [← he.real _ _ hm]
  simp only [input, embed, b.action_real ζ hy]

theorem output_mem (he : Block u d V P E) (hi : b.Inside ζ d E)
    {x y : ℝ} (hz : embed (x,y) ∈ b.D ζ d) :
    ((P (x, b.back ζ y)).2 : ℂ) ∈ b.K := by
  have h := hi _ hz
  rw [b.input_real ζ he hz.2] at h
  exact h

theorem error_real (he : Block u d V P E) (hi : b.Inside ζ d E)
    {x y : ℝ} (hz : embed (x,y) ∈ b.D ζ d) :
    b.error ζ E (embed (x,y)) =
      embed ((P (x, b.back ζ y)).1 - (x + b.γ*y),
        (b.coord ζ (P (x, b.back ζ y)).2).re - y) := by
  unfold error
  rw [b.input_real ζ he hz.2]
  simp only [embed, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    b.coord_real ζ (b.output_mem ζ he hi hz)]

theorem perturbation (he : Block u d V P E) (hi : b.Inside ζ d E) :
    Perturbation (b.D ζ d) (b.error ζ E) := by
  refine ⟨b.error_analytic ζ he.holo hi, ?_, ?_⟩
  · rintro ⟨x,y⟩ hz
    rw [b.error_real ζ he hi hz]
    exact ⟨rfl,rfl⟩
  · intro x y hz hz'
    rw [b.error_real ζ he hi hz', b.error_real ζ he hi hz,
      he.deck x _ (b.bounds ζ hz.2)]
    simp only
    congr 2
    ring

theorem twist_eq (he : Block u d V P E) (hi : b.Inside ζ d E)
    {x y : ℝ} (hz : embed (x,y) ∈ b.D ζ d) :
    twist b.γ (b.error ζ E) (x,y) =
      ((P (x, b.back ζ y)).1, (b.coord ζ (P (x, b.back ζ y)).2).re) := by
  unfold twist
  rw [b.error_real ζ he hi hz]
  simp only [embed, Complex.ofReal_re, add_sub_cancel]

/-- On real inputs, a transition between two chart points is equivalent to
a transition of the original map. Injectivity is needed on the *output*
disk here, since the image need not belong to the input disk. -/
theorem transition (he : Block u d V P E) (hi : b.Inside ζ d E)
    {x y x' y' : ℝ} (hz : embed (x,y) ∈ b.D ζ d) (hy' : (y' : ℂ) ∈ b.Y ζ) :
    twist b.γ (b.error ζ E) (x, y) = (x', y') ↔
      P (x, b.back ζ y) = (x', b.back ζ y') := by
  rw [b.twist_eq ζ he hi hz, Prod.mk.injEq, Prod.ext_iff]
  apply and_congr_right
  intro _
  have hb : b.coord ζ (b.back ζ y') = y' := by
    rw [b.action_real ζ hy', b.coord_action ζ hy']
  constructor
  · intro h
    apply Complex.ofReal_injective
    apply b.coord_inj ζ (b.output_mem ζ he hi hz)
    · rw [b.action_real ζ hy']
      exact b.action_mem ζ hy'
    · rw [hb, ← b.coord_real ζ (b.output_mem ζ he hi hz), h]
  · intro h
    rw [h, hb, Complex.ofReal_re]

/-- Intersection of graphs is unchanged by this radial change, for either
sign of the real derivative. -/
theorem intersects (he : Block u d V P E) (hi : b.Inside ζ d E) :
    Intersects (embed ⁻¹' b.D ζ d) (twist b.γ (b.error ζ E)) := by
  intro ψ hc hp hm
  have hy (x : ℝ) : (ψ x : ℂ) ∈ b.Y ζ := (show embed (x, ψ x) ∈ b.D ζ d from hm x).2
  obtain ⟨x, hx⟩ := he.meets _ (b.back_cont ζ hc hy) (hp.comp (b.back ζ))
    (fun x => b.bounds ζ (hy x))
  let x' := (P (x, b.back ζ (ψ x))).1
  have h : twist b.γ (b.error ζ E) (x, ψ x) = (x', ψ x') :=
    (b.transition ζ he hi (hm x) (hy x')).mpr (Prod.ext rfl hx)
  exact ⟨x, by rw [h]⟩

/-- Pull a Moser graph back to J and obtain surjectivity in the lift. -/
theorem pullback (he : Block u d V P E) (hi : b.Inside ζ d E)
    {ψ : ℝ → ℝ} {ω : ℝ} (hc : Continuous ψ) (hp : Function.Periodic ψ τ)
    (hm : ∀ x, embed (x, ψ x) ∈ b.D ζ d)
    (hrot : Rotation (twist b.γ (b.error ζ E)) ψ ω) :
    InvariantGraph u P := by
  obtain ⟨T, _, hT, _⟩ := hrot
  have hy (x : ℝ) : (ψ x : ℂ) ∈ b.Y ζ := (hm x).2
  let g := b.back ζ ∘ ψ
  have h (x : ℝ) : P (x, g x) = (T x, g (T x)) :=
    (b.transition ζ he hi (hm x) (hy (T x))).mp (hT x)
  refine ⟨g, b.back_cont ζ hc hy, hp.comp _, fun x => b.bounds ζ (hy x), ?_, ?_⟩
  · intro x
    rw [h]
  · intro x
    exact ⟨T.symm x, by rw [h, T.apply_symm_apply]⟩

include b in
/-- Apply the external theorem once, at a fixed limiting phase. -/
theorem graph_of_convergence (moser : External) (hd : 0 < d)
    {P : ℕ → SectionMap} {E : ℕ → ComplexMap}
    (hblock : ∀ᶠ n in atTop, Block u d V (P n) (E n))
    (he : TendstoUniformlyOn E (model Z ζ) atTop (strip d ×ˢ V)) :
    ∀ᶠ n in atTop, InvariantGraph u (P n) := by
  let lo := b.center ζ - 1/2
  let hi := b.center ζ + 1/2
  have hlen : hi - lo = 1 := by unfold hi lo; ring
  obtain ⟨y, hy, c, hc, hdi⟩ := interior_diophantine
    (show lo < hi by linarith) b.gamma_pos
  let ε := min (y - lo) (hi - y)
  have hε : 0 < ε := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  have hhoriz : ∀ (z : ℂ × ℂ) (s : ℝ), (z.1 + s, z.2) ∈ b.D ζ d ↔ z ∈ b.D ζ d := by
    rintro ⟨x,J⟩ s
    simp [D,strip]
  obtain ⟨δ, hδ, hmos⟩ := moser lo hi (b.D ζ d) hlen (b.D_open ζ)
    (b.D_connected ζ hd) (b.D_contains ζ hd) hhoriz c 2 ε b.γ hc le_rfl hε b.gamma_pos
  obtain ⟨hinside, herror⟩ := b.error_converges ζ he
  filter_upwards [hblock, hinside, supSmall_of_tendsto herror (mul_pos hδ b.gamma_pos)]
    with n hn hIn hs
  obtain ⟨ψ, hψ, hp, hclose, hrot⟩ := hmos (b.error ζ (E n))
    (b.perturbation ζ hn hIn) (b.intersects ζ hn hIn) hs y hy le_rfl hdi
  have hm (x : ℝ) : embed (x, ψ x) ∈ b.D ζ d := by
    apply b.D_contains ζ hd
    change ψ x ∈ Icc lo hi
    have hm₁ := abs_lt.mp ((hclose x).trans_le (min_le_left _ _))
    have hm₂ := abs_lt.mp ((hclose x).trans_le (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  exact b.pullback ζ hn hIn hψ hp hm hrot

end Branch

/-! ## All sufficiently small nonzero energies -/

/-- The compactness argument needs only a uniform o(1) error. The map P h
here is the section map for a whole block, in the original lifted coordinates. -/
theorem eventually_invariantGraph (moser : External) {u v d : ℝ}
    {V : Set ℂ} {Z : ℂ → ℂ} {p : ℝ → ℝ}
    {P : ℝ → SectionMap} {E : ℝ → ComplexMap}
    (hv : v ∈ Ioo u (2*u)) (hd : 0 < d) (hV : V ∈ 𝓝 (v : ℂ))
    (ha : AnalyticAt ℂ Z (v : ℂ)) (htwist : (deriv Z v).re ≠ 0)
    (hr : ∀ᶠ x in 𝓝 v, RealAt Z x)
    (hb : ∀ᶠ h in 𝓝[≠] 0, Block u d V (P h) (E h))
    (herr : ∀ ε > 0, ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ strip d ×ˢ V,
      dist (model Z (p h) z) (E h z) < ε) :
    ∀ᶠ h in 𝓝[≠] 0, InvariantGraph u (P h) := by
  obtain ⟨b⟩ := branch_exists hv hV ha htwist hr
  apply eventually_of_fractional_limits p
  intro ζ _ s hs hf
  let k := fun n => ⌊p (s n)⌋
  have hb' : ∀ᶠ n in atTop, Block u d V (unturn (k n) (P (s n))) (reduceLift (k n) (E (s n))) :=
    (hs.eventually hb).mono fun n hn => hn.reduce (k n)
  have he : TendstoUniformlyOn (fun n => reduceLift (k n) (E (s n))) (model Z ζ) atTop
      (strip d ×ˢ V) :=
    reduced_converges (t := p ∘ s) (E := E ∘ s) hf (fun ε hε => hs.eventually (herr ε hε))
  exact (b.graph_of_convergence ζ moser hd hb' he).mono fun _ hn => restore hn

/-- The iterate estimate of §4, with a constant independent of h, x, J.
P and E are allowed to be supplied directly as real and complex block maps. -/
def IterateEstimate (α d : ℝ) (V : Set ℂ) (Z : ℂ → ℂ) (E : ℝ → ComplexMap) : Prop :=
  ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ strip d ×ˢ V,
    dist (E h z) (model Z (phase α h) z) ≤ C * |h|

/-- Convert separate uniform estimates for the angle and action, allowing
different constants, to the product metric used in the compactness proof. -/
theorem IterateEstimate.of_components {α d Cθ CJ : ℝ} {V : Set ℂ} {Z : ℂ → ℂ}
    {E : ℝ → ComplexMap}
    (h : ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ strip d ×ˢ V,
      ‖(E h z).1 - (z.1 + (τ : ℂ) * (turns h : ℂ) * α + (τ : ℂ) * Z z.2)‖ ≤ Cθ * |h| ∧
      ‖(E h z).2 - z.2‖ ≤ CJ * |h|) :
    IterateEstimate α d V Z E := by
  refine ⟨max Cθ CJ, ?_⟩
  filter_upwards [h] with h hh
  intro z hz
  obtain ⟨hx, hJ⟩ := hh z hz
  have hm : (model Z (phase α h) z).1 =
      z.1 + (τ : ℂ) * (turns h : ℂ) * α + (τ : ℂ) * Z z.2 := by
    unfold model phase
    rw [Complex.ofReal_mul (turns h : ℝ) α, Complex.ofReal_natCast, mul_add,
      ← mul_assoc, ← add_assoc]
  rw [Prod.dist_eq, max_le_iff, hm, dist_eq_norm_sub, dist_eq_norm_sub]
  exact ⟨hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg h)),
    hJ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))⟩

theorem IterateEstimate.vanishes {α d : ℝ} {V : Set ℂ} {Z : ℂ → ℂ}
    {E : ℝ → ComplexMap}
    (he : IterateEstimate α d V Z E) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ strip d ×ˢ V,
      dist (model Z (phase α h) z) (E h z) < ε := by
  obtain ⟨C, hC⟩ := he
  intro ε hε
  have ht : Tendsto (fun h : ℝ => C * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hi : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [abs_zero, mul_zero] using (tendsto_const_nhds (x := C)).mul hi.abs
  filter_upwards [hC, ht.eventually (gt_mem_nhds hε)] with h hh he
  intro z hz
  rw [dist_comm]
  exact (hh z hz).trans_lt he

/-- Entry point for the barrier proof, for a family of real section blocks. -/
theorem eventually_hasGraph (moser : External) {α u v d : ℝ}
    {V : Set ℂ} {Z : ℂ → ℂ} {P : ℝ → SectionMap} {E : ℝ → ComplexMap}
    (hv : v ∈ Ioo u (2*u)) (hd : 0 < d) (hV : V ∈ 𝓝 (v : ℂ))
    (ha : AnalyticAt ℂ Z (v : ℂ)) (htwist : (deriv Z v).re ≠ 0)
    (hr : ∀ᶠ x in 𝓝 v, RealAt Z x)
    (hb : ∀ᶠ h in 𝓝[≠] 0, Block u d V (P h) (E h))
    (he : IterateEstimate α d V Z E) :
    ∀ᶠ h in 𝓝[≠] 0, HasGraph u (P h) :=
  (eventually_invariantGraph moser hv hd hV ha htwist hr hb he.vanishes).mono
    fun _ hn => hn.hasGraph

/-- Explicit radius form. Here S h is the one-turn map and the graph is
for (S h)^[⌈h⁻²⌉], as required by the block sampling argument. -/
theorem exists_graph_of_iterates (moser : External) {α u v d : ℝ}
    {V : Set ℂ} {Z : ℂ → ℂ} {S : ℝ → SectionMap} {E : ℝ → ComplexMap}
    (hv : v ∈ Ioo u (2*u)) (hd : 0 < d) (hV : V ∈ 𝓝 (v : ℂ))
    (ha : AnalyticAt ℂ Z (v : ℂ)) (htwist : (deriv Z v).re ≠ 0)
    (hr : ∀ᶠ x in 𝓝 v, RealAt Z x)
    (hb : ∀ᶠ h in 𝓝[≠] 0, Block u d V ((S h)^[turns h]) (E h))
    (he : IterateEstimate α d V Z E) :
    ∃ η > 0, ∀ h : ℝ, 0 < |h| → |h| < η → HasGraph u ((S h)^[turns h]) := by
  have h := eventually_hasGraph (P := fun h => (S h)^[turns h]) moser hv hd hV ha htwist hr hb he
  obtain ⟨η, hη, hm⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨η, hη, fun h h0 hs => hm (by simpa [Real.dist_eq] using hs) (abs_pos.mp h0)⟩

/-! ## Reduction of the original intersection hypothesis to smooth tests -/

open scoped ContDiff Convolution
open MeasureTheory

/-- The remaining geometric input can be tested on smooth real graphs only. -/
def SmoothIntersects (u : ℝ) (P : SectionMap) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Function.Periodic ψ τ →
    (∀ x, ψ x ∈ Ioo u (2*u)) → ∃ x, (P (x, ψ x)).2 = ψ (P (x, ψ x)).1

/-- Periodic mollification, including convergence at moving arguments.
This form lets the proof follow both ends of a sequence of intersections. -/
theorem smooth_approx {ψ : ℝ → ℝ} (hc : Continuous ψ) (hp : Function.Periodic ψ τ) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, Function.Periodic (g n) τ) ∧
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∀ (x : ℕ → ℝ) (a : ℝ),
        Tendsto x atTop (𝓝 a) → Tendsto (fun n => g (σ n) (x n)) atTop (𝓝 (ψ a)) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let φ : ℕ → ContDiffBump (0 : ℝ) :=
    fun n => ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  let g : ℕ → ℝ → ℝ :=
    fun n => ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro n
    exact (φ n).hasCompactSupport_normed.contDiff_convolution_left _
      (φ n).contDiff_normed hc.locallyIntegrable
  · intro n x
    simp only [g, convolution_def, add_sub_right_comm x τ, hp _]
  · intro σ hσ x a hx
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact ContDiffBump.convolution_tendsto_right (φ := φ ∘ σ) (μ := volume)
      (g := fun _ => ψ) (ht.comp hσ) (Eventually.of_forall fun _ => hc.aestronglyMeasurable)
      ((hc.tendsto a).comp tendsto_snd) hx

/-- From a smooth test, get either an excursion outside the annulus or an
intersection, with the angle chosen in one compact fundamental interval. -/
private theorem compact_test {P : SectionMap} {u : ℝ} (hs : SmoothIntersects u P)
    (hd : ∀ x J : ℝ, J ∈ Ioo u (2*u) → P (x + τ, J) = ((P (x, J)).1 + τ, (P (x, J)).2))
    {g : ℝ → ℝ} (hc : ContDiff ℝ ∞ g) (hp : Function.Periodic g τ) :
    ∃ x ∈ Icc (0 : ℝ) τ, g x ∈ Ioo u (2*u) → (P (x, g x)).2 = g (P (x, g x)).1 := by
  by_cases hb : ∀ x, g x ∈ Ioo u (2*u)
  · let f := fun x => (P (x, g x)).2 - g (P (x, g x)).1
    have hf : Function.Periodic f τ := by
      intro x
      simp only [f, hp x, hd x _ (hb x), hp _]
    obtain ⟨x, hx⟩ := hs g hc hp hb
    obtain ⟨y, hy, hxy⟩ := hf.exists_mem_Ico₀ tau_pos x
    exact ⟨y, Ico_subset_Icc_self hy, fun _ => sub_eq_zero.mp
      (show f y = 0 from hxy.symm.trans (sub_eq_zero.mpr hx))⟩
  · obtain ⟨x, hx⟩ := not_forall.mp hb
    obtain ⟨y, hy, hxy⟩ := hp.exists_mem_Ico₀ tau_pos x
    exact ⟨y, Ico_subset_Icc_self hy, fun h => (hx (hxy.symm ▸ h)).elim⟩

theorem SmoothIntersects.intersects {P : SectionMap} {u : ℝ} (hs : SmoothIntersects u P)
    (hd : ∀ x J : ℝ, J ∈ Ioo u (2*u) → P (x + τ, J) = ((P (x, J)).1 + τ, (P (x, J)).2))
    (hP : ContinuousOn P (annulus u)) : Intersects (annulus u) P := by
  intro ψ hc hp hm
  obtain ⟨g, hg, hper, hlim⟩ := smooth_approx hc hp
  choose x hx htest using fun n => compact_test hs hd (hg n) (hper n)
  obtain ⟨a, _, σ, hσ, ha⟩ := isCompact_Icc.tendsto_subseq hx
  have hJ := hlim σ hσ.tendsto_atTop (x ∘ σ) a ha
  have hmem : ∀ᶠ n in atTop, g (σ n) (x (σ n)) ∈ Ioo u (2*u) :=
    hJ.eventually (isOpen_Ioo.mem_nhds (hm a))
  have hf : Tendsto (fun n => P (x (σ n), g (σ n) (x (σ n)))) atTop (𝓝 (P (a, ψ a))) :=
    (hP (a, ψ a) (hm a)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ha.prodMk_nhds hJ, hmem⟩)
  have hout := hlim σ hσ.tendsto_atTop _ _ hf.fst_nhds
  exact ⟨a, tendsto_nhds_unique_of_eventuallyEq hf.snd_nhds hout
    (hmem.mono fun n hn => htest (σ n) hn)⟩

/-- With an extension across the real annulus, continuity of P follows from
holomorphy, and smooth test graphs suffice for the original map. -/
theorem Block.of_smooth {P : SectionMap} {E : ComplexMap} {u d : ℝ} {V : Set ℂ}
    (hd : 0 < d) (hv : ∀ J ∈ Ioo u (2*u), (J : ℂ) ∈ V)
    (ha : AnalyticOnNhd ℂ E (strip d ×ˢ V))
    (hr : ∀ x J : ℝ, (J : ℂ) ∈ V → E (embed (x, J)) = embed (P (x, J)))
    (hp : ∀ x J : ℝ, J ∈ Ioo u (2*u) → P (x + τ, J) = ((P (x, J)).1 + τ, (P (x, J)).2))
    (hs : SmoothIntersects u P) : Block u d V P E := by
  refine ⟨ha, hr, hp, hs.intersects hp ?_⟩
  have hc : Continuous embed := by unfold embed; fun_prop
  have ht : ContinuousOn (E ∘ embed) (annulus u) :=
    ha.continuousOn.comp hc.continuousOn (fun p h => ⟨ofReal_mem_strip hd p.1, hv _ h⟩)
  have hg : ContinuousOn (fun p => ((E (embed p)).1.re, (E (embed p)).2.re)) (annulus u) :=
    (Complex.continuous_re.comp_continuousOn ht.fst).prodMk
      (Complex.continuous_re.comp_continuousOn ht.snd)
  apply hg.congr
  rintro ⟨x,J⟩ hJ
  change P (x,J) = ((E (embed (x,J))).1.re, (E (embed (x,J))).2.re)
  rw [hr x J (hv J hJ)]
  rfl

/-! ## Passing holomorphy, reality and angle equivariance through a block -/

/-- The domain Ω is the larger complex domain of the one-turn map. Only
intermediate inputs, indices strictly below m, have to stay in Ω. -/
structure OneTurn (d : ℝ) (V : Set ℂ) (Ω : Set (ℂ × ℂ))
    (m : ℕ) (S : SectionMap) (A : ComplexMap) : Prop where
  holo : AnalyticOnNhd ℂ A Ω
  real : ∀ p, embed p ∈ Ω → A (embed p) = embed (S p)
  deck : ∀ p, embed p ∈ Ω → S (p.1 + τ, p.2) = ((S p).1 + τ, (S p).2)
  stays : ∀ z ∈ strip d ×ˢ V, ∀ i < m, A^[i] z ∈ Ω

namespace OneTurn
variable {d u : ℝ} {V : Set ℂ} {Ω : Set (ℂ × ℂ)} {m : ℕ}
  {S : SectionMap} {A : ComplexMap} (h : OneTurn d V Ω m S A)
include h

theorem analytic : AnalyticOnNhd ℂ (A^[m]) (strip d ×ˢ V) := by
  intro z hz
  suffices ∀ n ≤ m, AnalyticAt ℂ (A^[n]) z from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => analyticAt_id
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ']
    exact (h.holo _ (h.stays z hz n hn)).comp (ih (Nat.le_of_succ_le hn))

theorem lift (hd : 0 < d) (x J : ℝ) (hJ : (J : ℂ) ∈ V) :
    A^[m] (embed (x,J)) = embed (S^[m] (x,J)) ∧
    S^[m] (x+τ,J) = ((S^[m] (x,J)).1 + τ, (S^[m] (x,J)).2) := by
  have hz : embed (x,J) ∈ strip d ×ˢ V := ⟨ofReal_mem_strip hd x, hJ⟩
  suffices ∀ n ≤ m, A^[n] (embed (x,J)) = embed (S^[n] (x,J)) ∧
      S^[n] (x+τ,J) = ((S^[n] (x,J)).1 + τ, (S^[n] (x,J)).2) from this _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨rfl,rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨hr, hp⟩ := ih (Nat.le_of_succ_le hn)
    have hm := h.stays _ hz n hn
    rw [hr] at hm
    simp only [Function.iterate_succ_apply', hr, hp]
    exact ⟨h.real _ hm, h.deck _ hm⟩

theorem block (hd : 0 < d) (hv : ∀ J ∈ Ioo u (2*u), (J : ℂ) ∈ V)
    (hs : SmoothIntersects u (S^[m])) : Block u d V (S^[m]) (A^[m]) :=
  Block.of_smooth hd hv h.analytic (fun x J hj => (h.lift hd x J hj).1)
    (fun x J hj => (h.lift hd x J (hv _ hj)).2) hs

end OneTurn

/-- A version using one-turn inputs directly. T is the real Z₀′, with
nonzero derivative T′ at just one point v. Its extension Z and those of the
section maps need only be given on the respective neighborhoods. -/
theorem exists_graph_of_one_turn (moser : External) {α u v d T' : ℝ}
    {V : Set ℂ} {Ω : Set (ℂ × ℂ)} {T : ℝ → ℝ} {Z : ℂ → ℂ}
    {S : ℝ → SectionMap} {A : ℝ → ComplexMap}
    (hv : v ∈ Ioo u (2*u)) (hd : 0 < d) (hV : V ∈ 𝓝 (v : ℂ))
    (hA : ∀ J ∈ Ioo u (2*u), (J : ℂ) ∈ V)
    (ha : AnalyticAt ℂ Z (v : ℂ)) (hr : ∀ᶠ x : ℝ in 𝓝 v, Z x = (T x : ℂ))
    (hT : HasDerivAt T T' v) (hne : T' ≠ 0)
    (hs : ∀ᶠ h in 𝓝[≠] 0, OneTurn d V Ω (turns h) (S h) (A h))
    (hi : ∀ᶠ h in 𝓝[≠] 0, SmoothIntersects u ((S h)^[turns h]))
    (he : IterateEstimate α d V Z (fun h => (A h)^[turns h])) :
    ∃ η > 0, ∀ h : ℝ, 0 < |h| → |h| < η → HasGraph u ((S h)^[turns h]) := by
  have hZ : HasDerivAt T (deriv Z v).re v := by
    apply ha.hasStrictDerivAt.real_of_complex.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [hr] with x hx
    rw [hx, Complex.ofReal_re]
  apply exists_graph_of_iterates moser hv hd hV ha _ _ _ he
  · rw [hZ.unique hT]
    exact hne
  · filter_upwards [hr] with x hx
    unfold RealAt
    rw [hx, Complex.ofReal_re]
  · filter_upwards [hs, hi] with h hh hm
    exact hh.block hd hA hm

end Elliptic.Moser
