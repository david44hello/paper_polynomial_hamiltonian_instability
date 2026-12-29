module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Transfer

/-!
# Lifting physical arcs to action-angle coordinates (§4)

Lift each nonvanishing position-minus-i-momentum through the complex exponential.
The continuous lift is locally the inverse of the canonical polar map, so the
chain rule gives its Hamiltonian equation even at the two endpoints.
-/

@[expose] public section
noncomputable section
namespace Elliptic.InversePolar

open Set Filter
open scoped Topology

variable {n : ℕ} {s t T : ℝ}

private theorem continuous_log_Icc (hst : s ≤ t) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc s t)) (hne : ∀ r ∈ Icc s t, g r ≠ 0) :
    ∃ f : ℝ → ℂ, Continuous f ∧ ∀ r ∈ Icc s t, Complex.exp (f r) = g r := by
  let G : C(ℝ, ℂ) := ⟨IccExtend hst ((Icc s t).domRestrict g),
    hg.domRestrict.Icc_extend'⟩
  have hG (r : ℝ) : G r ≠ 0 := hne _ (projIcc s t hst r).property
  obtain ⟨f, ⟨_, hf⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    G (Complex.exp_log (hG s)) (fun r => hG r)
  refine ⟨f, f.continuous, fun r hr => (congrFun hf r).trans ?_⟩
  exact IccExtend_of_mem hst ((Icc s t).domRestrict g) hr

/-- The imaginary part of any logarithm is an angle with the sign convention
of the physical Hamiltonian. -/
private theorem coord_log (p : ℝ × ℝ) (w : ℂ) (hw : Complex.exp w = Polar.z p) :
    Polar.coord (act p) w.im = p := by
  apply Polar.z_injective
  rw [Polar.z_coord, ← Polar.norm_z_sq, Real.sqrt_sq (norm_nonneg _), ← hw,
    Complex.norm_exp, Complex.ofReal_exp, Poisson.phase, ← Complex.exp_add, Complex.re_add_im]

/-- A continuous physical path in the positive-action region admits a
continuous lift with real angles, regardless of the number of turns. -/
theorem continuous_lift {x : ℝ → PhasePoint n} (hst : s ≤ t)
    (hx : ContinuousOn x (Icc s t)) (hp : ∀ r ∈ Icc s t, ∀ i, 0 < act (x r i)) :
    ∃ y : ℝ → PhasePoint n, ContinuousOn y (Icc s t) ∧
      ∀ r ∈ Icc s t, polar (y r) = x r ∧ ∀ i, (y r i).2 = act (x r i) := by
  have logs (i : Fin n) : ∃ f : ℝ → ℂ, Continuous f ∧
      ∀ r ∈ Icc s t, Complex.exp (f r) = Polar.z (x r i) := by
    apply continuous_log_Icc hst
    · have hz : Continuous Polar.z := by unfold Polar.z; fun_prop
      exact hz.comp_continuousOn (continuousOn_pi.mp hx i)
    · intro r hr he
      have h := Polar.norm_z_sq (x r i)
      rw [he, norm_zero] at h
      linarith [hp r hr i]
  choose f hf he using logs
  refine ⟨fun r i => ((f i r).im, act (x r i)), continuousOn_pi.mpr ?_, ?_⟩
  · intro i
    exact (Complex.continuous_im.comp (hf i)).continuousOn.prodMk
      ((differentiable_action i).continuous.comp_continuousOn hx)
  · intro r hr
    exact ⟨funext fun i => coord_log _ _ (he i r hr), fun i => rfl⟩

/-- The determinant-one blocks give a linear equivalence for the local
inverse function theorem. -/
theorem polar_strictEquiv {u : PhasePoint n} (hu : ∀ i, 0 < (u i).2) :
    ∃ e : PhasePoint n ≃L[ℝ] PhasePoint n, HasStrictFDerivAt polar (e : PhasePoint n →L[ℝ] PhasePoint n) u := by
  let D := fderiv ℝ polar u
  have hk : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change fderiv ℝ polar u v = 0 at hv
    funext i
    obtain ⟨a, b, c, d, hdet, h⟩ := polar_block hu i
    have he := congrFun hv i
    rw [h, Pi.zero_apply] at he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    apply Prod.ext
    · change (v i).1 = 0
      linear_combination d * h₁ - b * h₂ - (v i).1 * hdet
    · change (v i).2 = 0
      linear_combination a * h₂ - c * h₁ - (v i).2 * hdet
  have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  refine ⟨ContinuousLinearEquiv.ofBijective D hk (LinearMap.range_eq_top.mpr hs), ?_⟩
  have h := contDiffAt_polar hu
  exact h.hasStrictFDerivAt (h.differentiableAt (by simp)).hasFDerivAt one_ne_zero

variable {H : PhasePoint n → ℝ} {x y : ℝ → PhasePoint n}

/-- Any continuous positive-action lift of a physical solution satisfies
the lifted equation. This is local in time, including at boundary points. -/
theorem hasDerivWithinAt_lift {S : Set ℝ} {r : ℝ} (hr : r ∈ S)
    (hx : HasDerivWithinAt x (field H (x r)) S r)
    (hy : ContinuousWithinAt y S r) (hp : ∀ i, 0 < (y r i).2)
    (he : EqOn (polar ∘ y) x S) :
    HasDerivWithinAt y (field (H ∘ polar) (y r)) S r := by
  obtain ⟨e, hd⟩ := polar_strictEquiv hp
  have heq : polar (y r) = x r := he hr
  have hi := hd.to_localInverse.hasFDerivAt
  rw [heq] at hi
  have hv : e.symm (field H (x r)) = field (H ∘ polar) (y r) := by
    apply e.injective
    rw [e.apply_symm_apply, ← heq]
    have h := polar_field hp H
    rw [hd.hasFDerivAt.fderiv] at h
    exact h.symm
  have hder := hi.comp_hasDerivWithinAt r hx
  rw [← hv]
  refine hder.congr_of_eventuallyEq_of_mem ?_ hr
  filter_upwards [hy.eventually hd.eventually_left_inverse, self_mem_nhdsWithin]
    with q hq hS
  change y q = hd.localInverse polar e (y r) (x q)
  rw [← he hS]
  exact hq.symm

/-- Converse to the polar transfer on any closed positive-action subinterval.
The identity `polar_field` allows arbitrary Hamiltonians here, in particular
all differentiable ones. The interval may be a singleton. -/
theorem lift (arc : Arc H x T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hp : ∀ r ∈ Icc s t, ∀ i, 0 < act (x r i)) :
    ∃ y : ℝ → PhasePoint n, ∀ r ∈ Icc s t,
      polar (y r) = x r ∧ (∀ i, (y r i).2 = act (x r i)) ∧
      HasDerivWithinAt y (field (H ∘ polar) (y r)) (Icc s t) r := by
  have sub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hx (r : ℝ) (hr : r ∈ Icc s t) : HasDerivWithinAt x (field H (x r)) (Icc s t) r :=
    (arc r (sub hr)).mono sub
  obtain ⟨y, hy, he⟩ := continuous_lift hst (fun r hr => (hx r hr).continuousWithinAt) hp
  refine ⟨y, fun r hr => ⟨(he r hr).1, (he r hr).2, ?_⟩⟩
  exact hasDerivWithinAt_lift hr (hx r hr) (hy r hr)
    (fun i => by rw [(he r hr).2 i]; exact hp r hr i) (fun {q} hq => (he q hq).1)

/-- Use a formula for the action-angle Hamiltonian which agrees with the
pullback only on the open positive-action region. -/
theorem lift_of_eqOn {K : PhasePoint n → ℝ}
    (hK : ∀ u : PhasePoint n, (∀ i, 0 < (u i).2) → K u = H (polar u))
    (arc : Arc H x T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hp : ∀ r ∈ Icc s t, ∀ i, 0 < act (x r i)) :
    ∃ y : ℝ → PhasePoint n, ∀ r ∈ Icc s t,
      polar (y r) = x r ∧ (∀ i, (y r i).2 = act (x r i)) ∧
      HasDerivWithinAt y (field K (y r)) (Icc s t) r := by
  obtain ⟨y, hy⟩ := lift arc hs hst ht hp
  refine ⟨y, fun r hr => ?_⟩
  obtain ⟨he, ha, hd⟩ := hy r hr
  have hpos (i : Fin n) : 0 < (y r i).2 := by rw [ha i]; exact hp r hr i
  have h : K =ᶠ[𝓝 (y r)] H ∘ polar := (eventually_actions_pos hpos).mono hK
  refine ⟨he, ha, ?_⟩
  unfold field
  rw [h.fderiv_eq (𝕜 := ℝ)]
  exact hd

/-! ## The two-degree Hamiltonian in §4 -/

def angleL (a : ℝ) (u : PhasePoint 2) : ℝ := a * (u 0).2 - (u 1).2

def angleB (u : PhasePoint 2) : ℝ :=
  Poisson.B (u 0).2 (u 0).1 * Poisson.B (u 1).2 (u 1).1

def angleC (a : ℝ) (c : Bool) (u : PhasePoint 2) : ℝ :=
  weight c (a * (u 0).2) (u 1).2

/-- The expression `L B + C L²` of §4 with the two choices of `C`. -/
def angleH (a : ℝ) (c : Bool) (u : PhasePoint 2) : ℝ :=
  angleL a u * angleB u + angleC a c u * angleL a u ^ 2

theorem two_comp_polar (a : ℝ) (c : Bool) {u : PhasePoint 2} (hu : ∀ i, 0 ≤ (u i).2) :
    (two a c ∘ polar) u = angleH a c u :=
  two_polar a c hu

/-- The physical arc on energy `h`, lifted to the printed Hamiltonian on
the same level, with the original time parametrization. -/
theorem lift_two {a h : ℝ} {c : Bool} {x : ℝ → PhasePoint 2}
    (arc : Arc (two a c) x T) (energy : two a c (x 0) = h)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hp : ∀ r ∈ Icc s t, ∀ i, 0 < act (x r i)) :
    ∃ y : ℝ → PhasePoint 2, ∀ r ∈ Icc s t,
      polar (y r) = x r ∧ (∀ i, (y r i).2 = act (x r i)) ∧
      angleH a c (y r) = h ∧
      HasDerivWithinAt y (field (angleH a c) (y r)) (Icc s t) r := by
  have he (u : PhasePoint 2) (hu : ∀ i, 0 < (u i).2) : angleH a c u = two a c (polar u) :=
    (two_comp_polar a c (fun i => (hu i).le)).symm
  obtain ⟨y, hy⟩ := lift_of_eqOn he arc hs hst ht hp
  refine ⟨y, fun r hr => ?_⟩
  obtain ⟨hx, ha, hd⟩ := hy r hr
  refine ⟨hx, ha, ?_, hd⟩
  have hpos (i : Fin 2) : 0 < (y r i).2 := by rw [ha i]; exact hp r hr i
  rw [he _ hpos, hx, ← energy]
  exact arc_energy (fun p => (two_analytic a c p (mem_univ p)).differentiableAt)
    arc r (Icc_subset_Icc hs ht hr)

/-- The inequalities defining `Sampling.tube a u h` ensure positivity when
the tube width is smaller than the second action on its lower edge.
The bounds are stated directly to keep the lift independent of sampling. -/
theorem actions_pos_of_tube {a u h : ℝ} {p : PhasePoint 2}
    (ha : 0 < a) (hu : 0 < u) (hh : 2 * |h| < a * (3*u/4))
    (hp : act (p 0) ∈ Icc (3*u/4) (9*u/4) ∧ |act (p 1) - a * act (p 0)| ≤ 2*|h|) :
    ∀ i, 0 < act (p i) := by
  intro i
  fin_cases i
  · exact lt_of_lt_of_le (by positivity) hp.1.1
  · have hlt := hh.trans_le (mul_le_mul_of_nonneg_left hp.1.1 ha.le)
    change 0 < act (p 1)
    linarith [(abs_le.mp hp.2).1]

end Elliptic.InversePolar
