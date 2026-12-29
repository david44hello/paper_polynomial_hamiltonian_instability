module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Energy
public import Elliptic.Polar

/-!
# Transfer of Hamiltonian arcs (§2)

Action-angle points use the pair `(θ, I)` in each slot. All derivatives of
trajectories are within closed intervals, including both endpoints.
-/

@[expose] public section
noncomputable section
namespace Elliptic

open Set Filter
open scoped Real Topology

variable {n : ℕ}

/-- The canonical map from angle-action pairs to position-momentum pairs. -/
def polar (y : PhasePoint n) : PhasePoint n := fun i =>
  (√(2 * (y i).2) * Real.cos (y i).1, -√(2 * (y i).2) * Real.sin (y i).1)

theorem polar_apply (y : PhasePoint n) (i : Fin n) :
    polar y i = Polar.coord (y i).2 (y i).1 := rfl

theorem act_polar {y : PhasePoint n} (i : Fin n) (hi : 0 ≤ (y i).2) :
    act (polar y i) = (y i).2 :=
  Polar.act_coord hi _

theorem first_action_polar [NeZero n] {y : PhasePoint n} (h : 0 ≤ (y 0).2) :
    act (polar y 0) = (y 0).2 :=
  act_polar 0 h

theorem radiusSq_polar {y : PhasePoint n} (h : ∀ i, 0 ≤ (y i).2) :
    radiusSq (polar y) = ∑ i, 2 * (y i).2 :=
  Finset.sum_congr rfl fun i _ => congrArg (2 * ·) (act_polar i (h i))

theorem factor_polar {y : PhasePoint n} (i : Fin n) (hi : 0 ≤ (y i).2) :
    factor (polar y i) = Poisson.B (y i).2 (y i).1 :=
  Polar.factor_coord hi _

theorem two_polar (a : ℝ) (c : Bool) {y : PhasePoint 2} (h : ∀ i, 0 ≤ (y i).2) :
    two a c (polar y) =
      let u := a * (y 0).2
      let v := (y 1).2
      (u - v) * (Poisson.B (y 0).2 (y 0).1 * Poisson.B (y 1).2 (y 1).1) +
        weight c u v * (u - v)^2 := by
  simp only [two, act_polar _ (h _), factor_polar _ (h _)]

theorem three_polar (a b w : ℝ) (c : Bool) {y : PhasePoint 3} (h : ∀ i, 0 ≤ (y i).2) :
    three a b w c (polar y) =
      let u := a * (y 0).2
      let v := b * (y 1).2
      let L := (1 + |w| * (y 2).2) * u - v
      w * (y 2).2 + L * (Poisson.B (y 0).2 (y 0).1 * Poisson.B (y 1).2 (y 1).1) +
        (if c then weight true u v else 1) * L^2 := by
  simp only [three, act_polar _ (h _), factor_polar _ (h _)]

/-! ### The canonical derivative -/

theorem contDiffAt_polar {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2) :
    ContDiffAt ℝ 1 polar y := by
  apply contDiffAt_pi.mpr
  intro i
  have hi := hy i
  unfold polar
  fun_prop (disch := positivity)

/-- Each diagonal block has determinant one. -/
theorem polar_block {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2) (i : Fin n) :
    ∃ a b c d : ℝ, a * d - b * c = 1 ∧ ∀ v : PhasePoint n,
      fderiv ℝ polar y v i =
        (a * (v i).1 + b * (v i).2, c * (v i).1 + d * (v i).2) := by
  let r := √(2 * (y i).2)
  let θ := (y i).1
  have hi := hy i
  have hr : r ≠ 0 := by unfold r; positivity
  refine ⟨-r * Real.sin θ, Real.cos θ / r, -r * Real.cos θ, -Real.sin θ / r, ?_, ?_⟩
  · field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro v
    have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i y
    have hd := (hp.snd.const_mul 2).sqrt (by change 2 * (y i).2 ≠ 0; positivity)
    have hpair := (hd.fun_mul hp.fst.cos).prodMk (hd.neg.fun_mul hp.fst.sin)
    have hj := hasFDerivAt_pi'.mp ((contDiffAt_polar hy).differentiableAt
      (by simp)).hasFDerivAt i
    have hv := DFunLike.congr_fun (hj.unique hpair) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hv
    rw [hv]
    ext <;> simp [r, θ] <;> ring

/-- Invertibility is needed even if the Hamiltonian is not assumed differentiable:
the two default values of `fderiv` must agree in that case. -/
private theorem polar_strictEquiv {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2) :
    ∃ e : PhasePoint n ≃L[ℝ] PhasePoint n, HasStrictFDerivAt polar (e : PhasePoint n →L[ℝ] PhasePoint n) y := by
  let D := fderiv ℝ polar y
  have hk : LinearMap.ker D.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change D v = 0 at hv
    funext i
    obtain ⟨a,b,c,d,hdet,h⟩ := polar_block hy i
    have he := h v
    rw [show fderiv ℝ polar y = D from rfl, hv, Pi.zero_apply] at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he.symm
    apply Prod.ext
    · change (v i).1 = 0
      linear_combination d * h₁ - b * h₂ - (v i).1 * hdet
    · change (v i).2 = 0
      linear_combination a * h₂ - c * h₁ - (v i).2 * hdet
  have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  refine ⟨ContinuousLinearEquiv.ofBijective D hk (LinearMap.range_eq_top.mpr hs), ?_⟩
  have h := contDiffAt_polar hy
  exact h.hasStrictFDerivAt (h.differentiableAt (by simp)).hasFDerivAt one_ne_zero

theorem differentiableAt_comp_polar_iff {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2)
    (H : PhasePoint n → ℝ) :
    DifferentiableAt ℝ (H ∘ polar) y ↔ DifferentiableAt ℝ H (polar y) := by
  refine ⟨?_, fun h => h.comp y ((contDiffAt_polar hy).differentiableAt (by simp))⟩
  intro h
  obtain ⟨e, he⟩ := polar_strictEquiv hy
  rw [← he.localInverse_apply_image] at h
  apply (h.comp (polar y) he.to_localInverse.hasFDerivAt.differentiableAt).congr_of_eventuallyEq
  exact he.eventually_right_inverse.mono fun x hx => congrArg H hx.symm

theorem fderiv_comp_polar {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2) (H : PhasePoint n → ℝ) :
    fderiv ℝ (H ∘ polar) y = (fderiv ℝ H (polar y)).comp (fderiv ℝ polar y) := by
  by_cases h : DifferentiableAt ℝ H (polar y)
  · exact fderiv_comp y h ((contDiffAt_polar hy).differentiableAt (by simp))
  · rw [fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt (mt (differentiableAt_comp_polar_iff hy H).mp h)]
    rfl

/-- The derivative of the canonical polar map transports the Hamiltonian field. -/
theorem polar_field {y : PhasePoint n} (hy : ∀ i, 0 < (y i).2) (H : PhasePoint n → ℝ) :
    fderiv ℝ polar y (field (H ∘ polar) y) = field H (polar y) := by
  funext i
  obtain ⟨a,b,c,d,hdet,h⟩ := polar_block hy i
  let q : PhasePoint n := Pi.single i (1,0)
  let p : PhasePoint n := Pi.single i (0,1)
  have hq : fderiv ℝ polar y q = a • q + c • p := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [h, q, p]
    · obtain ⟨_, _, _, _, _, hj'⟩ := polar_block hy j
      simp [hj', q, p, Pi.single_eq_of_ne hj]
  have hp : fderiv ℝ polar y p = b • q + d • p := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [h, q, p]
    · obtain ⟨_, _, _, _, _, hj'⟩ := polar_block hy j
      simp [hj', q, p, Pi.single_eq_of_ne hj]
  let A := fderiv ℝ H (polar y)
  rw [h]
  change (a * fderiv ℝ (H ∘ polar) y p + b * -fderiv ℝ (H ∘ polar) y q,
          c * fderiv ℝ (H ∘ polar) y p + d * -fderiv ℝ (H ∘ polar) y q) = (A p, -A q)
  simp only [fderiv_comp_polar hy, ContinuousLinearMap.comp_apply, hp, hq, map_add, map_smul,
    smul_eq_mul, A]
  apply Prod.ext
  · dsimp
    linear_combination fderiv ℝ H (polar y) p * hdet
  · dsimp
    linear_combination -fderiv ℝ H (polar y) q * hdet

variable {H : PhasePoint n → ℝ} {y : ℝ → PhasePoint n} {T : ℝ}

/-- Pass to Cartesian coordinates on the original closed time interval.
Positivity is required only along the given arc. -/
theorem Arc.polar (arc : Arc (H ∘ polar) y T)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, 0 < (y t i).2) :
    Arc H (Elliptic.polar ∘ y) T := by
  intro t ht
  have hd := ((contDiffAt_polar (hy t ht)).differentiableAt (by simp)).hasFDerivAt
  have ha := hd.comp_hasDerivWithinAt t (arc t ht)
  rw [polar_field (hy t ht)] at ha
  exact ha

/-- Conservation of Cartesian energy on the transferred arc. -/
theorem polar_energy (hH : Differentiable ℝ H) (arc : Arc (H ∘ polar) y T)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, 0 < (y t i).2) (t : ℝ) (ht : t ∈ Icc 0 T) :
    H (polar (y t)) = H (polar (y 0)) :=
  arc_energy hH (arc.polar hy) t ht

theorem eventually_actions_pos {u : PhasePoint n} (hu : ∀ i, 0 < (u i).2) :
    ∀ᶠ v : PhasePoint n in 𝓝 u, ∀ i, 0 < (v i).2 := by
  apply eventually_all.mpr
  intro i
  have hc := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i u).snd.continuousAt
  exact hc.eventually (lt_mem_nhds (hu i))

/-- An explicit Hamiltonian may agree with the composite only where all
actions are positive. -/
theorem Arc.polar_of_eqOn {K : PhasePoint n → ℝ} (arc : Arc K y T)
    (hy : ∀ t ∈ Icc 0 T, ∀ i, 0 < (y t i).2)
    (he : ∀ u : PhasePoint n, (∀ i, 0 < (u i).2) → K u = H (Elliptic.polar u)) :
    Arc H (Elliptic.polar ∘ y) T := by
  refine Arc.polar ?_ hy
  intro t ht
  have h : K =ᶠ[𝓝 (y t)] H ∘ Elliptic.polar :=
    (eventually_actions_pos (hy t ht)).mono he
  have hf : field K (y t) = field (H ∘ Elliptic.polar) (y t) := by
    unfold field
    rw [h.fderiv_eq (𝕜 := ℝ)]
  rw [← hf]
  exact arc t ht

/-! ### Positive changes of time on the entire closed interval -/

/-- The primitive of a continuous speed, with one-sided derivatives at the endpoints. -/
theorem hasDerivWithinAt_timeIntegral {ρ : ℝ → ℝ} (hc : ContinuousOn ρ (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, ρ s) (ρ t) (Icc 0 T) t := by
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  apply intervalIntegral.integral_hasDerivWithinAt_right _
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact (hc.mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable

/-- Differentiate an inverse on the interval itself. -/
private theorem hasDerivWithinAt_inverse {s u : Set ℝ} {f g : ℝ → ℝ} {a r : ℝ}
    (ha : a ∈ u) (hmap : MapsTo g u s) (hc : ContinuousWithinAt g u a)
    (hfg : ∀ x ∈ u, f (g x) = x)
    (hd : HasDerivWithinAt f r s (g a)) (hr : r ≠ 0) :
    HasDerivWithinAt g r⁻¹ u a := by
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r hr)
  have hf : HasFDerivWithinAt f (e : ℝ →L[ℝ] ℝ) s (g a) := hd
  have hg := hf.of_local_left_inverse (hc.tendsto_nhdsWithin hmap) ha
    (eventually_mem_nhdsWithin.mono (fun x hx => hfg x hx))
  exact hg

/-- Old time `t` corresponds to true Hamiltonian time `τ t`. -/
structure TimeChange (ρ : ℝ → ℝ) (T T' : ℝ) (τ : ℝ → ℝ) : Prop where
  zero : τ 0 = 0
  last : τ T = T'
  strictMonoOn : StrictMonoOn τ (Icc 0 T)
  bijOn : BijOn τ (Icc 0 T) (Icc 0 T')
  deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (ρ t) (Icc 0 T) t

theorem timeChange_integral {ρ : ℝ → ℝ} (hT : 0 < T) (hc : ContinuousOn ρ (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 < ρ t) :
    0 < (∫ s in (0 : ℝ)..T, ρ s) ∧
    TimeChange ρ T (∫ s in (0 : ℝ)..T, ρ s) (fun t => ∫ s in (0 : ℝ)..t, ρ s) := by
  let τ := fun t => ∫ s in (0 : ℝ)..t, ρ s
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt τ (ρ t) (Icc 0 T) t :=
    fun _ ht => hasDerivWithinAt_timeIntegral hc ht
  have hcont : ContinuousOn τ (Icc 0 T) := fun t ht => (hd t ht).continuousWithinAt
  have hs : StrictMonoOn τ (Icc 0 T) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont (f' := ρ)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
      (fun t ht => hp t (interior_subset ht))
  have hz : τ 0 = 0 := by simp [τ]
  have hi := hcont.image_Icc_of_monotoneOn hT.le hs.monotoneOn
  rw [hz] at hi
  have hpos := hs (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  rw [hz] at hpos
  exact ⟨hpos, hz, rfl, hs, ⟨mapsTo_iff_image_subset.mpr hi.subset, hs.injOn, hi.symm.subset⟩, hd⟩

/-- Undo a change of time. No extension of the differential equation outside
the interval, or regularity of the ambient vector field, is required. -/
theorem TimeChange.reparametrize {ρ τ : ℝ → ℝ} {T' : ℝ} (h : TimeChange ρ T T' τ)
    (hT' : 0 < T') (hp : ∀ t ∈ Icc 0 T, 0 < ρ t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (ρ t • field H (y t)) (Icc 0 T) t) :
    ∃ z : ℝ → PhasePoint n, Arc H z T' ∧ ∀ t ∈ Icc 0 T, z (τ t) = y t := by
  let f := h.bijOn.mapsTo.restrict τ (Icc 0 T) (Icc 0 T')
  have hs : StrictMono f := fun x y hxy => h.strictMonoOn x.property y.property hxy
  let e := hs.orderIsoOfSurjective f
    (h.bijOn.mapsTo.restrict_surjective_iff.mpr h.bijOn.surjOn)
  let g : ℝ → ℝ := fun u => (e.symm (projIcc 0 T' hT'.le u)).val
  have hgc : Continuous g := continuous_subtypeVal.comp
    (e.symm.continuous.comp continuous_projIcc)
  have hm : MapsTo g (Icc 0 T') (Icc 0 T) := fun u _ =>
    (e.symm (projIcc 0 T' hT'.le u)).property
  have hr (u : ℝ) (hu : u ∈ Icc 0 T') : τ (g u) = u := by
    dsimp only [g]
    rw [projIcc_of_mem _ hu]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) : g (τ t) = t :=
    h.bijOn.injOn (hm (h.bijOn.mapsTo ht)) ht (hr _ (h.bijOn.mapsTo ht))
  refine ⟨y ∘ g, ?_, fun t ht => congrArg y (hl t ht)⟩
  intro u hu
  have hne := (hp (g u) (hm hu)).ne'
  have hg := hasDerivWithinAt_inverse hu hm hgc.continuousAt.continuousWithinAt
    hr (h.deriv (g u) (hm hu)) hne
  simpa only [Function.comp_apply, inv_smul_smul₀ hne] using
    (hd (g u) (hm hu)).scomp u hg hm

/-- A positive continuous scalar multiplying the field can be absorbed by a
strictly increasing bijection of closed time intervals. -/
theorem arc_of_pos_smul {ρ : ℝ → ℝ} (hT : 0 < T)
    (hc : ContinuousOn ρ (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < ρ t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (ρ t • field H (y t)) (Icc 0 T) t) :
    ∃ (T' : ℝ) (z : ℝ → PhasePoint n) (τ : ℝ → ℝ), 0 < T' ∧ Arc H z T' ∧
      TimeChange ρ T T' τ ∧ ∀ t ∈ Icc 0 T, z (τ t) = y t := by
  obtain ⟨hT', hτ⟩ := timeChange_integral hT hc hp
  obtain ⟨z, hz, he⟩ := hτ.reparametrize hT' hp hd
  exact ⟨_, z, _, hT', hz, hτ, he⟩

theorem Arc.timeChange {K : PhasePoint n → ℝ} {ρ : ℝ → ℝ} (arc : Arc K y T) (hT : 0 < T)
    (hc : ContinuousOn ρ (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < ρ t)
    (he : ∀ t ∈ Icc 0 T, field K (y t) = ρ t • field H (y t)) :
    ∃ (T' : ℝ) (z : ℝ → PhasePoint n) (τ : ℝ → ℝ), 0 < T' ∧ Arc H z T' ∧
      TimeChange ρ T T' τ ∧ ∀ t ∈ Icc 0 T, z (τ t) = y t := by
  refine arc_of_pos_smul hT hc hp ?_
  intro t ht
  rw [← he t ht]
  exact arc t ht

/-! ### Application to the factorization in the energy reduction -/

/-- Local differentiability along the trajectory suffices for conservation.
This matters for the reduced Hamiltonian, defined using a root on an open set. -/
theorem Arc.energy_local (arc : Arc H y T)
    (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ H (y t))
    (t : ℝ) (ht : t ∈ Icc 0 T) : H (y t) = H (y 0) := by
  have hzero (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (H ∘ y) 0 (Icc 0 T) s := by
    simpa only [Continuation.fderiv_field_eq_zero] using
      (hd s hs).hasFDerivAt.comp_hasDerivWithinAt s (arc s hs)
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hzero (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [sub_eq_zero] using h

theorem field_of_local_factor {K G : PhasePoint n → ℝ} {x : PhasePoint n} {h : ℝ}
    (hk : DifferentiableAt ℝ K x) (hg : DifferentiableAt ℝ G x) (h0 : K x = 0)
    (he : ∀ᶠ u in 𝓝 x, H u - h = K u * G u) :
    field H x = G x • field K x := by
  have hf : H =ᶠ[𝓝 x] fun u => K u * G u + h :=
    he.mono fun _ hu => sub_eq_iff_eq_add.mp hu
  have hd := ((hk.hasFDerivAt.fun_mul hg.hasFDerivAt).add_const h).congr_of_eventuallyEq hf
  funext i
  simp [field, hd.fderiv, h0]

/-- The reduced vector field may already have been computed in angle-action
coordinates. Apply the time change there, then pass to Cartesian coordinates. -/
theorem Arc.polar_timeChange {K : PhasePoint n → ℝ} {ρ : ℝ → ℝ} (arc : Arc K y T)
    (hT : 0 < T) (hy : ∀ t ∈ Icc 0 T, ∀ i, 0 < (y t i).2)
    (hc : ContinuousOn ρ (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < ρ t)
    (he : ∀ t ∈ Icc 0 T, field K (y t) = ρ t • field (H ∘ Elliptic.polar) (y t)) :
    ∃ (T' : ℝ) (z : ℝ → PhasePoint n) (τ : ℝ → ℝ), 0 < T' ∧ Arc H z T' ∧
      TimeChange ρ T T' τ ∧ ∀ t ∈ Icc 0 T, z (τ t) = Elliptic.polar (y t) := by
  obtain ⟨T', u, τ, hT', hu, hτ, hmatch⟩ := arc.timeChange hT hc hp he
  refine ⟨T', Elliptic.polar ∘ u, τ, hT', hu.polar ?_, hτ,
    fun t ht => congrArg Elliptic.polar (hmatch t ht)⟩
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hτ.bijOn.surjOn hs
  rw [hmatch t ht]
  exact hy t ht

/-- Suppose `H ∘ polar - h = K * G` near the positive-action arc, with
`K = 0` at the start, `K` and `G` differentiable and `G` positive along it.
Hamiltonian time has derivative `1 / G` with respect to reduced time.
The observable identities hold throughout the interval. -/
theorem Arc.polar_of_factor {K G : PhasePoint n → ℝ} {h : ℝ} (arc : Arc K y T)
    (hT : 0 < T) (hy : ∀ t ∈ Icc 0 T, ∀ i, 0 < (y t i).2)
    (h0 : K (y 0) = 0)
    (hk : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ K (y t))
    (hg : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ G (y t))
    (hp : ∀ t ∈ Icc 0 T, 0 < G (y t))
    (he : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 (y t), H (Elliptic.polar u) - h = K u * G u) :
    ∃ (T' : ℝ) (z : ℝ → PhasePoint n) (τ : ℝ → ℝ), 0 < T' ∧ Arc H z T' ∧
      TimeChange (fun t => (G (y t))⁻¹) T T' τ ∧ ∀ t ∈ Icc 0 T,
        z (τ t) = Elliptic.polar (y t) ∧ H (z (τ t)) = h ∧
        (∀ i, act (z (τ t) i) = (y t i).2) ∧
        radiusSq (z (τ t)) = ∑ i, 2 * (y t i).2 := by
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) : K (y t) = 0 :=
    (arc.energy_local hk t ht).trans h0
  have hc : ContinuousOn (G ∘ y) (Icc 0 T) := fun t ht =>
    (hg t ht).continuousAt.comp_continuousWithinAt (arc t ht).continuousWithinAt
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) :
      field K (y t) = (G (y t))⁻¹ • field (H ∘ Elliptic.polar) (y t) := by
    rw [field_of_local_factor (H := H ∘ Elliptic.polar) (hk t ht) (hg t ht)
      (hz t ht) (he t ht), inv_smul_smul₀ (hp t ht).ne']
  obtain ⟨T', z, τ, hT', ha, hτ, heq⟩ := arc.polar_timeChange hT hy
    (hc.inv₀ fun t ht => (hp t ht).ne') (fun t ht => inv_pos.mpr (hp t ht)) hf
  refine ⟨T', z, τ, hT', ha, hτ, ?_⟩
  intro t ht
  rw [heq t ht]
  refine ⟨rfl, ?_, fun i => act_polar i (hy t ht i).le,
    radiusSq_polar (fun i => (hy t ht i).le)⟩
  apply sub_eq_zero.mp
  rw [(he t ht).self_of_nhds, hz t ht, zero_mul]

/-! ### The third degree of freedom -/

/-- Append a third pair to the two active pairs. -/
def withThird (x : PhasePoint 2) (p : ℝ × ℝ) : PhasePoint 3 := ![x 0, x 1, p]

/-- Reduced Hamiltonian in Cartesian active coordinates, omitting the constant
`w * J` at fixed third action `J`. -/
def threeReduced (a b w : ℝ) (c : Bool) (J : ℝ) (x : PhasePoint 2) : ℝ :=
  let u := a * act (x 0)
  let v := b * act (x 1)
  let L := (1 + |w| * J) * u - v
  L * (factor (x 0) * factor (x 1)) + (if c then weight true u v else 1) * L^2

/-- The angular speed ∂H/∂I₃ at fixed active point. -/
def thirdRate (a b w : ℝ) (c : Bool) (J : ℝ) (x : PhasePoint 2) : ℝ :=
  let u := a * act (x 0)
  let v := b * act (x 1)
  let L := (1 + |w| * J) * u - v
  w + |w| * u * (factor (x 0) * factor (x 1) + 2 * (if c then weight true u v else 1) * L)

section Third

variable (a b w : ℝ) (c : Bool) (J : ℝ)

theorem three_withThird (x : PhasePoint 2) (p : ℝ × ℝ) :
    three a b w c (withThird x p) =
      w * act p + threeReduced a b w c (act p) x :=
  add_assoc _ _ _

theorem radiusSq_withThird (x : PhasePoint 2) (p : ℝ × ℝ) :
    radiusSq (withThird x p) = radiusSq x + 2 * act p := by
  simp [radiusSq, Fin.sum_univ_three, Fin.sum_univ_two, withThird, add_assoc]

theorem differentiable_threeReduced : Differentiable ℝ (threeReduced a b w c J) := by
  unfold threeReduced weight factor act
  cases c <;> simp <;> fun_prop

theorem continuous_thirdRate : Continuous (thirdRate a b w c J) := by
  unfold thirdRate weight factor act
  cases c <;> simp <;> fun_prop

theorem hasDerivAt_thirdAction (x : PhasePoint 2) :
    HasDerivAt (fun j => w * j + threeReduced a b w c j x) (thirdRate a b w c J x) J := by
  let u := a * act (x 0)
  let v := b * act (x 1)
  let B := factor (x 0) * factor (x 1)
  let C := if c then weight true u v else 1
  have h := hasDerivAt_id' J
  have hL := (((h.const_mul |w|).const_add 1).mul_const u).sub_const v
  convert (h.const_mul w).fun_add ((hL.mul_const B).fun_add ((hL.fun_pow 2).const_mul C)) using 1
  · rfl
  · change w + |w| * u * (B + 2 * C * ((1 + |w| * J) * u - v)) = _
    ring

private theorem three_active_deriv (x : PhasePoint 2) (p : ℝ × ℝ) (i : Fin 2) (v : ℝ × ℝ) :
    fderiv ℝ (three a b w c) (withThird x p) (Pi.single i.castSucc v) =
      fderiv ℝ (threeReduced a b w c (act p)) x (Pi.single i v) := by
  have hH := (three_analytic a b w c _ (mem_univ (withThird x p))).differentiableAt
  apply (hH.hasFDerivAt.hasLineDerivAt _).unique
  have h := (differentiable_threeReduced a b w c (act p) x).hasFDerivAt.hasLineDerivAt
    (Pi.single i v)
  have he (r : ℝ) :
      (withThird x p + r • (Pi.single i.castSucc v : PhasePoint 3)) =
        withThird (x + r • (Pi.single i v : PhasePoint 2)) p := by
    fin_cases i <;> funext j <;> fin_cases j <;> norm_num [withThird, Pi.single_apply]
  unfold HasLineDerivAt at h ⊢
  simp only [he, three_withThird]
  exact h.const_add _

private theorem three_last_deriv (x : PhasePoint 2) (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (three a b w c) (withThird x p) (Pi.single 2 v) =
      thirdRate a b w c (act p) x * (p.1 * v.1 + p.2 * v.2) := by
  have hH := (three_analytic a b w c _ (mem_univ (withThird x p))).differentiableAt
  apply (hH.hasFDerivAt.hasLineDerivAt _).unique
  have h := (differentiable_action 2 (withThird x p)).hasFDerivAt.hasLineDerivAt
    (Pi.single 2 v)
  rw [action_fderiv, Pi.single_eq_same] at h
  have he (r : ℝ) :
      (withThird x p + r • (Pi.single 2 v : PhasePoint 3)) = withThird x (p + r • v) := by
    funext j
    fin_cases j <;> norm_num [withThird, Pi.single_apply]
  unfold HasLineDerivAt at h ⊢
  simp only [he, three_withThird] at h ⊢
  change HasDerivAt (fun r : ℝ => act (p + r • v)) (p.1 * v.1 + p.2 * v.2) 0 at h
  have hd := hasDerivAt_thirdAction a b w c (act (p + (0 : ℝ) • v)) x
  have hcomp := hd.comp 0 h
  simpa only [zero_smul, add_zero, Function.comp_def] using hcomp

/-- At fixed third action the field splits into the reduced field and a
rotation with the third angular speed. -/
theorem field_three_withThird (x : PhasePoint 2) (p : ℝ × ℝ) (hp : act p = J) :
    field (three a b w c) (withThird x p) =
      withThird (field (threeReduced a b w c J) x)
        (thirdRate a b w c J x * p.2, -(thirdRate a b w c J x * p.1)) := by
  subst J
  have h (i : Fin 2) : field (three a b w c) (withThird x p) i.castSucc =
      field (threeReduced a b w c (act p)) x i := by
    simp only [field, three_active_deriv]
  funext i
  fin_cases i
  · exact h 0
  · exact h 1
  · change field (three a b w c) (withThird x p) 2 = (_, _)
    simp [field, three_last_deriv]

end Third

/-- Quadrature for the initial third angle `θ₀` and constant third action `J`. -/
def thirdAngle (a b w : ℝ) (c : Bool) (J θ₀ : ℝ) (x : ℝ → PhasePoint 2) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..t, thirdRate a b w c J (x s)

def liftThird (a b w : ℝ) (c : Bool) (J θ₀ : ℝ) (x : ℝ → PhasePoint 2) (t : ℝ) : PhasePoint 3 :=
  withThird (x t) (Polar.coord J (thirdAngle a b w c J θ₀ x t))

section Lift

variable {a b w J : ℝ} {c : Bool} {x : ℝ → PhasePoint 2}

theorem Arc.thirdAngle (arc : Arc (threeReduced a b w c J) x T)
    (θ₀ : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (Elliptic.thirdAngle a b w c J θ₀ x)
      (thirdRate a b w c J (x t)) (Icc 0 T) t := by
  have hx : ContinuousOn x (Icc 0 T) := fun s hs => (arc s hs).continuousWithinAt
  have hc := (continuous_thirdRate a b w c J).comp_continuousOn hx
  exact (hasDerivWithinAt_timeIntegral hc ht).const_add θ₀

private theorem coord_rotation {s : Set ℝ} {θ : ℝ → ℝ} {t u : ℝ}
    (hθ : HasDerivWithinAt θ u s t) (J : ℝ) :
    HasDerivWithinAt (fun r => Polar.coord J (θ r))
      (u * (Polar.coord J (θ t)).2, -(u * (Polar.coord J (θ t)).1)) s t := by
  convert (hθ.cos.const_mul (√(2 * J))).prodMk (hθ.sin.const_mul (-√(2 * J))) using 1
  · rfl
  · ext <;> simp [Polar.coord] <;> ring

/-- Lift an active Cartesian arc to the full three-degree Hamiltonian.
The lift also works at `J = 0`, where the appended pair is zero. -/
theorem Arc.liftThird (arc : Arc (threeReduced a b w c J) x T)
    (hJ : 0 ≤ J) (θ₀ : ℝ) :
    Arc (three a b w c) (Elliptic.liftThird a b w c J θ₀ x) T := by
  intro t ht
  unfold Elliptic.liftThird
  rw [field_three_withThird a b w c J _ _ (Polar.act_coord hJ _)]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivWithinAt_pi.mp (arc t ht) 0
  · exact hasDerivWithinAt_pi.mp (arc t ht) 1
  · exact coord_rotation (arc.thirdAngle θ₀ t ht) J

theorem Arc.liftThird_polar {u : ℝ → PhasePoint 2}
    (arc : Arc (threeReduced a b w c J ∘ Elliptic.polar) u T)
    (hu : ∀ t ∈ Icc 0 T, ∀ i, 0 < (u t i).2) (hJ : 0 ≤ J) (θ₀ : ℝ) :
    Arc (three a b w c) (Elliptic.liftThird a b w c J θ₀ (Elliptic.polar ∘ u)) T :=
  (arc.polar hu).liftThird hJ θ₀

end Lift

section LiftIdentities

variable (a b w : ℝ) (c : Bool) {J : ℝ} (θ₀ : ℝ) (x : ℝ → PhasePoint 2)

theorem liftThird_zero :
    liftThird a b w c J θ₀ x 0 = withThird (x 0) (Polar.coord J θ₀) := by
  simp [liftThird, thirdAngle]

theorem liftThird_first (t : ℝ) : liftThird a b w c J θ₀ x t 0 = x t 0 := rfl

theorem liftThird_second (t : ℝ) : liftThird a b w c J θ₀ x t 1 = x t 1 := rfl

theorem liftThird_action (hJ : 0 ≤ J) (t : ℝ) :
    act (liftThird a b w c J θ₀ x t 2) = J :=
  Polar.act_coord hJ _

theorem liftThird_energy (hJ : 0 ≤ J) (t : ℝ) :
    three a b w c (liftThird a b w c J θ₀ x t) = w * J + threeReduced a b w c J (x t) := by
  rw [liftThird, three_withThird, Polar.act_coord hJ]

theorem liftThird_radiusSq (hJ : 0 ≤ J) (t : ℝ) :
    radiusSq (liftThird a b w c J θ₀ x t) = radiusSq (x t) + 2 * J := by
  rw [liftThird, radiusSq_withThird, Polar.act_coord hJ]

theorem threeReduced_polar {y : PhasePoint 2} (h : ∀ i, 0 ≤ (y i).2) :
    threeReduced a b w c J (polar y) =
      let u := a * (y 0).2
      let v := b * (y 1).2
      let L := (1 + |w| * J) * u - v
      L * (Poisson.B (y 0).2 (y 0).1 * Poisson.B (y 1).2 (y 1).1) +
        (if c then weight true u v else 1) * L^2 := by
  simp only [threeReduced, act_polar _ (h _), factor_polar _ (h _)]

end LiftIdentities

end Elliptic
