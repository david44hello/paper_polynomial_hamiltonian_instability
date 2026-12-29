module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs

/-!
# Type-2 generating functions and reduction on an energy graph

All angles are real lifts. At the mixed point `z = (θ,J)` the two maps
read off canonical coordinates `(θ,I)` and `(φ,J)`. The pullback identity
uses only the symmetry of the second derivative. Local invertibility
enters when transporting a solution. Reduction is in physical time, so
the clock and the reduced pair have derivatives on the same time set.

* Use `transport_arc` for a continuous mixed curve with known old arc.
* Use `ChartAt.symplectic` and `ChartAt.transport_field` for a solved chart.
* Use `canonical_lift` or `lift_of_chart` with `D = Icc s t` and the
  observable composed with the physical arc for `Sampling.Normalization.lift`.

The local existence theorems choose branches at individual regular points.
The lift theorems take one solved action valid along the entire given arc.
-/

@[expose] public section
noncomputable section
namespace Elliptic.Canonical

open Set Filter Topology

variable {n : ℕ}

/-- The canonical form ∑ dθᵢ ∧ dIᵢ, with the sign used by `Elliptic.field`. -/
def omega (u v : PhasePoint n) : ℝ :=
  ∑ i, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

theorem omega_ext {u v : PhasePoint n} (h : ∀ w, omega u w = omega v w) : u = v := by
  funext i
  have aux (p : ℝ × ℝ) (a : PhasePoint n) :
      omega a (Pi.single i p) = (a i).1 * p.2 - (a i).2 * p.1 := by
    unfold omega
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  apply Prod.ext
  · simpa [aux] using h (Pi.single i (0, 1))
  · simpa [aux] using h (Pi.single i (1, 0))

theorem omega_smul (c : ℝ) (u v : PhasePoint n) : omega (c • u) v = c * omega u v := by
  simp only [omega, Finset.mul_sum, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_sub, mul_assoc]

private theorem expand (A : PhasePoint n →L[ℝ] ℝ) (v : PhasePoint n) :
    A v = ∑ i, ((v i).1 * A (Pi.single i (1, 0)) + (v i).2 * A (Pi.single i (0, 1))) := by
  have hv : v = ∑ i, ((v i).1 • (Pi.single i (1, 0) : PhasePoint n) +
      (v i).2 • (Pi.single i (0, 1) : PhasePoint n)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · ext <;> simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij.symm]
    · simp
  exact (congrArg A hv).trans (by simp only [map_sum, map_add, map_smul, smul_eq_mul])

theorem omega_field (K : PhasePoint n → ℝ) (x v : PhasePoint n) :
    omega (field K x) v = fderiv ℝ K x v := by
  rw [expand]
  apply Finset.sum_congr rfl
  intro i _
  simp only [field]
  ring

/-- Type-2 generating function, in mixed variables. The old angles are fixed. -/
def old (S : PhasePoint n → ℝ) (z : PhasePoint n) : PhasePoint n := fun i =>
  ((z i).1, fderiv ℝ S z (Pi.single i (1, 0)))

/-- The new actions are the other half of the mixed variables. -/
def new (S : PhasePoint n → ℝ) (z : PhasePoint n) : PhasePoint n := fun i =>
  (fderiv ℝ S z (Pi.single i (0, 1)), (z i).2)

variable {S K K' : PhasePoint n → ℝ} {z : PhasePoint n}

theorem contDiffAt_old (hS : ContDiffAt ℝ 2 S z) : ContDiffAt ℝ 1 (old S) z := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) z := hS.fderiv_right le_rfl
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_apply ℝ (fun _ : Fin n => ℝ × ℝ) i z).fst.prodMk
    (hD.clm_apply contDiffAt_const)

theorem contDiffAt_new (hS : ContDiffAt ℝ 2 S z) : ContDiffAt ℝ 1 (new S) z := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) z := hS.fderiv_right le_rfl
  apply contDiffAt_pi.mpr
  intro i
  exact (hD.clm_apply contDiffAt_const).prodMk
    (contDiffAt_apply ℝ (fun _ : Fin n => ℝ × ℝ) i z).snd

theorem fderiv_old (hS : ContDiffAt ℝ 2 S z) (v : PhasePoint n) (i : Fin n) :
    fderiv ℝ (old S) z v i =
      ((v i).1, fderiv ℝ (fderiv ℝ S) z v (Pi.single i (1, 0))) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) z := hS.fderiv_right le_rfl
  have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i z
  have hd := (hD.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (1, 0) : PhasePoint n) z (𝕜 := ℝ))
  have hi := hasFDerivAt_pi'.mp ((contDiffAt_old hS).differentiableAt one_ne_zero).hasFDerivAt i
  simpa using DFunLike.congr_fun (hi.unique (hp.fst.prodMk hd)) v

theorem fderiv_new (hS : ContDiffAt ℝ 2 S z) (v : PhasePoint n) (i : Fin n) :
    fderiv ℝ (new S) z v i =
      (fderiv ℝ (fderiv ℝ S) z v (Pi.single i (0, 1)), (v i).2) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ S) z := hS.fderiv_right le_rfl
  have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i z
  have hd := (hD.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i (0, 1) : PhasePoint n) z (𝕜 := ℝ))
  have hi := hasFDerivAt_pi'.mp ((contDiffAt_new hS).differentiableAt one_ne_zero).hasFDerivAt i
  simpa using DFunLike.congr_fun (hi.unique (hd.prodMk hp.snd)) v

/-- The two pullbacks agree even at a point where the mixed charts degenerate. -/
theorem pullback_eq (hS : ContDiffAt ℝ 2 S z) (u v : PhasePoint n) :
    omega (fderiv ℝ (old S) z u) (fderiv ℝ (old S) z v) =
    omega (fderiv ℝ (new S) z u) (fderiv ℝ (new S) z v) := by
  apply sub_eq_zero.mp
  calc
    _ = fderiv ℝ (fderiv ℝ S) z v u - fderiv ℝ (fderiv ℝ S) z u v := by
      rw [expand _ u, expand _ v]
      unfold omega
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [fderiv_old hS, fderiv_new hS]
      ring
    _ = 0 := sub_eq_zero.mpr (hS.isSymmSndFDerivAt (by simp) v u)

/-! ## Regularity and vector field transport -/

private theorem onto {A : PhasePoint n →L[ℝ] PhasePoint n} (ha : Function.Injective A) :
    Function.Surjective A :=
  (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp ha

private theorem injective_of_pullback {A B : PhasePoint n →L[ℝ] PhasePoint n}
    (h : ∀ u v, omega (A u) (A v) = omega (B u) (B v)) (ha : Function.Injective A) :
    Function.Injective B := by
  intro u v he
  apply ha
  apply omega_ext
  intro w
  obtain ⟨p, rfl⟩ := onto ha w
  rw [h, h, he]

/-- Either mixed chart suffices to check regularity. -/
theorem injective_new_iff_old (hS : ContDiffAt ℝ 2 S z) :
    Function.Injective (fderiv ℝ (new S) z) ↔ Function.Injective (fderiv ℝ (old S) z) :=
  ⟨injective_of_pullback (fun u v => (pullback_eq hS u v).symm),
   injective_of_pullback (pullback_eq hS)⟩

/-- A local differentiable left inverse certifies the derivative hypothesis. -/
theorem injective_of_local_inverse {f g : PhasePoint n → PhasePoint n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (h : g ∘ f =ᶠ[𝓝 z] id) : Function.Injective (fderiv ℝ f z) := by
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg hf, fderiv_id] at he
  exact Function.LeftInverse.injective (g := fderiv ℝ g (f z))
    (fun x => DFunLike.congr_fun he x)

/-- A local differentiable right inverse also suffices, as both spaces have
the same finite dimension. -/
theorem injective_of_local_right_inverse {f g : PhasePoint n → PhasePoint n}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z)
    (h : f ∘ g =ᶠ[𝓝 z] id) : Function.Injective (fderiv ℝ f (g z)) := by
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hf hg, fderiv_id] at he
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ f (g z)).toLinearMap)).mpr
  exact fun v => ⟨fderiv ℝ g z v, DFunLike.congr_fun he v⟩

theorem strict_equiv {f : PhasePoint n → PhasePoint n} (hf : ContDiffAt ℝ 1 f z)
    (hi : Function.Injective (fderiv ℝ f z)) :
    ∃ e : PhasePoint n ≃L[ℝ] PhasePoint n, HasStrictFDerivAt f (e : PhasePoint n →L[ℝ] PhasePoint n) z := by
  refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr (onto hi)), ?_⟩
  exact hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

/-- The local inverse also handles the zero-by-default convention for
`fderiv` when the Hamiltonian itself is not differentiable. -/
private theorem fderiv_comp_regular {f : PhasePoint n → PhasePoint n} (hf : ContDiffAt ℝ 1 f z)
    (hi : Function.Injective (fderiv ℝ f z)) (H : PhasePoint n → ℝ) :
    fderiv ℝ (H ∘ f) z = (fderiv ℝ H (f z)).comp (fderiv ℝ f z) := by
  by_cases h : DifferentiableAt ℝ H (f z)
  · exact fderiv_comp z h (hf.differentiableAt one_ne_zero)
  have hn : ¬ DifferentiableAt ℝ (H ∘ f) z := by
    intro hd
    apply h
    obtain ⟨e, he⟩ := strict_equiv hf hi
    rw [← he.localInverse_apply_image] at hd
    apply (hd.comp (f z) he.to_localInverse.hasFDerivAt.differentiableAt).congr_of_eventuallyEq
    exact he.eventually_right_inverse.mono fun x hx => congrArg H hx.symm
  rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt h]
  rfl

/-- A mixed tangent vector that realizes the old Hamiltonian velocity also
realizes the new one, with the very same time multiplier. -/
theorem transport_field_smul (hS : ContDiffAt ℝ 2 S z)
    (hi : Function.Injective (fderiv ℝ (old S) z))
    (he : K' ∘ new S =ᶠ[𝓝 z] K ∘ old S) {u : PhasePoint n} {c : ℝ}
    (hu : fderiv ℝ (old S) z u = c • field K (old S z)) :
    fderiv ℝ (new S) z u = c • field K' (new S z) := by
  have hj := (injective_new_iff_old hS).mpr hi
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_regular (contDiffAt_new hS) hj,
      fderiv_comp_regular (contDiffAt_old hS) hi] at hd
  apply omega_ext
  intro w
  obtain ⟨v, rfl⟩ := onto hj w
  rw [← pullback_eq hS, hu, omega_smul, omega_smul, omega_field, omega_field]
  exact congrArg (c * ·) (DFunLike.congr_fun hd.symm v)

theorem transport_field (hS : ContDiffAt ℝ 2 S z)
    (hi : Function.Injective (fderiv ℝ (old S) z))
    (he : K' ∘ new S =ᶠ[𝓝 z] K ∘ old S) {u : PhasePoint n}
    (hu : fderiv ℝ (old S) z u = field K (old S z)) :
    fderiv ℝ (new S) z u = field K' (new S z) := by
  simpa only [one_smul] using
    transport_field_smul hS hi he (u := u) (c := 1) (by rwa [one_smul])

variable {w : ℝ → PhasePoint n} {D : Set ℝ} {t c : ℝ}

/-- The mixed curve only has to be continuous within the time set, to keep
it on the chosen local branch. Its derivative follows from the old arc.
No uniqueness of one-sided derivatives is required. -/
theorem transport_derivWithin (hS : ContDiffAt ℝ 2 S (w t))
    (hi : Function.Injective (fderiv ℝ (old S) (w t)))
    (he : K' ∘ new S =ᶠ[𝓝 (w t)] K ∘ old S) (hw : ContinuousWithinAt w D t)
    (ha : HasDerivWithinAt (old S ∘ w) (c • field K (old S (w t))) D t) :
    HasDerivWithinAt (new S ∘ w) (c • field K' (new S (w t))) D t := by
  obtain ⟨e, hf⟩ := strict_equiv (contDiffAt_old hS) hi
  have hd : HasDerivWithinAt w (e.symm (c • field K (old S (w t)))) D t := by
    apply (hf.to_localInverse.hasFDerivAt.comp_hasDerivWithinAt t ha).congr_of_eventuallyEq
    · exact (hw.tendsto.eventually hf.eventually_left_inverse).mono fun _ h => h.symm
    · exact hf.localInverse_apply_image.symm
  have h := ((contDiffAt_new hS).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hd
  rw [transport_field_smul hS hi he (c := c) (u := e.symm _) (by
    rw [hf.hasFDerivAt.fderiv]
    exact e.apply_symm_apply _)] at h
  exact h

/-- Transport of an unscaled Hamiltonian arc, including both endpoints. -/
theorem transport_arc {T : ℝ} (ha : Arc K (old S ∘ w) T) (hw : ContinuousOn w (Icc 0 T))
    (hS : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 S (w t))
    (hi : ∀ t ∈ Icc 0 T, Function.Injective (fderiv ℝ (old S) (w t)))
    (he : ∀ t ∈ Icc 0 T, K' ∘ new S =ᶠ[𝓝 (w t)] K ∘ old S) :
    Arc K' (new S ∘ w) T := by
  intro t ht
  simpa only [one_smul, Function.comp_apply] using
    transport_derivWithin (hS t ht) (hi t ht) (he t ht) (hw t ht)
      (c := 1) (by rw [one_smul]; exact ha t ht)

/-! ## Using a solved mixed chart -/

/-- `m` computes mixed variables from old ones. Only a local right inverse
at the old point is needed. -/
structure ChartAt (S : PhasePoint n → ℝ) (m : PhasePoint n → PhasePoint n) (a : PhasePoint n) : Prop where
  smooth : ContDiffAt ℝ 2 S (m a)
  diff : DifferentiableAt ℝ m a
  inverse : old S ∘ m =ᶠ[𝓝 a] id

/-- The old chart can be solved throughout a neighborhood of a regular
mixed point. The chosen inverse takes the base point back to `z`. -/
theorem exists_local_chart (hS : ContDiffAt ℝ 2 S z)
    (hi : Function.Injective (fderiv ℝ (old S) z)) :
    ∃ m, m (old S z) = z ∧ ∀ᶠ a in 𝓝 (old S z), ChartAt S m a := by
  obtain ⟨e, he⟩ := strict_equiv (contDiffAt_old hS) hi
  let m := he.localInverse (old S) e z
  have hm : ContDiffAt ℝ 1 m (old S z) :=
    (contDiffAt_old hS).to_localInverse he.hasFDerivAt one_ne_zero
  refine ⟨m, he.localInverse_apply_image, ?_⟩
  filter_upwards [hm.eventually (by simp), he.localInverse_tendsto.eventually
    (hS.eventually (by simp)), eventually_eventually_nhds.mpr he.eventually_right_inverse]
    with a ha hs hr
  exact ⟨hs, ha.differentiableAt one_ne_zero, hr⟩

/-- Solving the new chart gives a local transformed Hamiltonian. -/
theorem exists_local_hamiltonian (hS : ContDiffAt ℝ 2 S z)
    (hi : Function.Injective (fderiv ℝ (old S) z)) (hK : ContDiffAt ℝ 1 K (old S z)) :
    ∃ K', ContDiffAt ℝ 1 K' (new S z) ∧ K' ∘ new S =ᶠ[𝓝 z] K ∘ old S := by
  obtain ⟨e, he⟩ := strict_equiv (contDiffAt_new hS) ((injective_new_iff_old hS).mpr hi)
  let g := he.localInverse (new S) e z
  have hg : ContDiffAt ℝ 1 g (new S z) :=
    (contDiffAt_new hS).to_localInverse he.hasFDerivAt one_ne_zero
  refine ⟨(K ∘ old S) ∘ g, ?_, ?_⟩
  · have hc := hK.comp z (contDiffAt_old hS)
    apply ContDiffAt.comp _ _ hg
    rwa [show g (new S z) = z from he.localInverse_apply_image]
  · exact he.eventually_left_inverse.mono fun _ h => congrArg (K ∘ old S) h

variable {m : PhasePoint n → PhasePoint n} {a : PhasePoint n}

theorem ChartAt.regular (h : ChartAt S m a) :
    Function.Injective (fderiv ℝ (old S) (m a)) :=
  injective_of_local_right_inverse ((contDiffAt_old h.smooth).differentiableAt one_ne_zero)
    h.diff h.inverse

theorem ChartAt.tangent (h : ChartAt S m a) (v : PhasePoint n) :
    fderiv ℝ (old S) (m a) (fderiv ℝ m a v) = v := by
  have hd := h.inverse.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp a ((contDiffAt_old h.smooth).differentiableAt one_ne_zero) h.diff,
    fderiv_id] at hd
  exact DFunLike.congr_fun hd v

/-- The actual coordinate change on old phase space is symplectic. -/
theorem ChartAt.symplectic (h : ChartAt S m a) (u v : PhasePoint n) :
    omega (fderiv ℝ (new S ∘ m) a u) (fderiv ℝ (new S ∘ m) a v) = omega u v := by
  rw [fderiv_comp a ((contDiffAt_new h.smooth).differentiableAt one_ne_zero) h.diff,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← pullback_eq h.smooth, h.tangent, h.tangent]

theorem ChartAt.transport_field (h : ChartAt S m a)
    (he : K' ∘ new S =ᶠ[𝓝 (m a)] K ∘ old S) :
    fderiv ℝ (new S ∘ m) a (field K a) = field K' (new S (m a)) := by
  rw [fderiv_comp a ((contDiffAt_new h.smooth).differentiableAt one_ne_zero) h.diff,
    ContinuousLinearMap.comp_apply]
  apply Canonical.transport_field h.smooth h.regular he
  rw [h.tangent, show old S (m a) = a from h.inverse.eq_of_nhds]

theorem ChartAt.transport_derivWithin (h : ChartAt S m (w t))
    (he : K' ∘ new S =ᶠ[𝓝 (m (w t))] K ∘ old S)
    (ha : HasDerivWithinAt w (c • field K (w t)) D t) :
    HasDerivWithinAt ((new S ∘ m) ∘ w) (c • field K' (new S (m (w t)))) D t := by
  have hd := ((contDiffAt_new h.smooth).differentiableAt one_ne_zero).comp (w t) h.diff
  have hv := hd.hasFDerivAt.comp_hasDerivWithinAt t ha
  rwa [map_smul, h.transport_field he] at hv

/-! ## Reduction in the clock σ = -φ₂ -/

/-- The solved action is curried in clock time, with the canonical pair
in angle-action order. Thus `F σ (φ,J)` denotes the paper's `F(J,φ,σ)`. -/
abbrev SolvedAction := ℝ → ℝ × ℝ → ℝ

/-- Embedding of a clock slice of the zero-energy graph. -/
def graph (F : SolvedAction) (σ : ℝ) (y : ℝ × ℝ) : PhasePoint 2 :=
  ![y, (-σ, F σ y)]

def clock (x : PhasePoint 2) : ℝ := -(x 1).1

/-- Clock speed per unit of normalized Hamiltonian time. -/
def rate (H : PhasePoint 2 → ℝ) (x : PhasePoint 2) : ℝ :=
  -fderiv ℝ H x (Pi.single 1 (0, 1))

/-- The nonautonomous Hamiltonian vector field of the solved second action. -/
def reducedField (F : SolvedAction) (σ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ (F σ) y (0, 1), -fderiv ℝ (F σ) y (1, 0))

variable {H : PhasePoint 2 → ℝ} {F : SolvedAction} {σ : ℝ} {y : ℝ × ℝ} {x : PhasePoint 2}

/-- For the normal form with all terms of order at least two collected in
`h² R`, the deviation of the clock rate from one is explicit. -/
theorem rate_normal_form {α h : ℝ} {R : PhasePoint 2 → ℝ}
    (he : H =ᶠ[𝓝 x] fun a => α * (a 0).2 - (a 1).2 - h + h^2 * R a)
    (hR : DifferentiableAt ℝ R x) :
    rate H x = 1 - h^2 * fderiv ℝ R x (Pi.single 1 (0, 1)) := by
  have hp (i : Fin 2) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ × ℝ) i x
  have hd := ((((hp 0).snd.const_mul α).fun_sub (hp 1).snd).sub_const h).fun_add
    (hR.hasFDerivAt.const_mul (h^2))
  unfold rate
  rw [he.fderiv_eq (𝕜 := ℝ), hd.fderiv]
  simp
  ring

theorem rate_bounds {α h C : ℝ} {R : PhasePoint 2 → ℝ}
    (he : H =ᶠ[𝓝 x] fun a => α * (a 0).2 - (a 1).2 - h + h^2 * R a)
    (hR : DifferentiableAt ℝ R x) (hb : |fderiv ℝ R x (Pi.single 1 (0, 1))| ≤ C)
    (hh : h^2 * C < 1) :
    |rate H x - 1| ≤ h^2 * C ∧ 0 < rate H x := by
  have ht : |rate H x - 1| ≤ h^2 * C := by
    rw [rate_normal_form he hR, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg h)
  exact ⟨ht, by linarith [(abs_le.mp ht).1]⟩

theorem graph_eq (hx : (x 1).2 = F (clock x) (x 0)) :
    graph F (clock x) (x 0) = x := by
  funext i
  fin_cases i
  · rfl
  · change (-clock x, F (clock x) (x 0)) = x 1
    rw [← hx, clock, neg_neg]

theorem hasFDerivAt_graph (hF : DifferentiableAt ℝ (F σ) y) :
    HasFDerivAt (graph F σ) (ContinuousLinearMap.pi
      ![ContinuousLinearMap.id ℝ (ℝ × ℝ), (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (fderiv ℝ (F σ) y)]) y := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact hasFDerivAt_id (𝕜 := ℝ) y
  · exact (hasFDerivAt_const (-σ) y (𝕜 := ℝ)).prodMk hF.hasFDerivAt

theorem fderiv_graph (hF : DifferentiableAt ℝ (F σ) y) (v : ℝ × ℝ) :
    fderiv ℝ (graph F σ) y v =
      Pi.single 0 v + fderiv ℝ (F σ) y v • (Pi.single 1 (0, 1) : PhasePoint 2) := by
  rw [(hasFDerivAt_graph hF).fderiv]
  funext i
  fin_cases i <;> simp

/-- Implicit differentiation at fixed clock. This undivided identity also
holds if the speed vanishes. Only the germ of the graph equation is used. -/
theorem implicit_derivative (hH : DifferentiableAt ℝ H (graph F σ y))
    (hF : DifferentiableAt ℝ (F σ) y) (he : H ∘ graph F σ =ᶠ[𝓝 y] fun _ => 0)
    (v : ℝ × ℝ) :
    fderiv ℝ H (graph F σ y) (Pi.single 0 v) =
      rate H (graph F σ y) * fderiv ℝ (F σ) y v := by
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hH (hasFDerivAt_graph hF).differentiableAt, fderiv_const_apply] at hd
  have hv := DFunLike.congr_fun hd v
  rw [ContinuousLinearMap.comp_apply, fderiv_graph hF, map_add, map_smul, smul_eq_mul] at hv
  change _ = (0 : ℝ) at hv
  unfold rate
  linear_combination hv

/-- The projected field is the clock speed times the Hamiltonian field
of the solved action. There is no derivative in the clock direction here. -/
theorem field_graph (hH : DifferentiableAt ℝ H (graph F σ y))
    (hF : DifferentiableAt ℝ (F σ) y) (he : H ∘ graph F σ =ᶠ[𝓝 y] fun _ => 0) :
    field H (graph F σ y) 0 = rate H (graph F σ y) • reducedField F σ y := by
  apply Prod.ext
  · exact implicit_derivative hH hF he (0, 1)
  · simp only [field, reducedField, Prod.smul_snd, smul_eq_mul,
      implicit_derivative hH hF he, mul_neg]

theorem field_reduced (hx : (x 1).2 = F (clock x) (x 0))
    (hH : DifferentiableAt ℝ H x) (hF : DifferentiableAt ℝ (F (clock x)) (x 0))
    (he : H ∘ graph F (clock x) =ᶠ[𝓝 (x 0)] fun _ => 0) :
    field H x 0 = rate H x • reducedField F (clock x) (x 0) := by
  have hg := graph_eq hx
  have hf := field_graph (by rw [hg]; exact hH) hF he
  rwa [hg] at hf

/-- The paper's two partial derivatives, written as ordinary real derivatives. -/
theorem reducedField_eq_deriv (hF : DifferentiableAt ℝ (F σ) y) :
    reducedField F σ y =
      (deriv (fun J => F σ (y.1, J)) y.2, -deriv (fun φ => F σ (φ, y.2)) y.1) := by
  have hJ := (hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2)
  have hφ := (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2)
  exact Prod.ext (hF.hasFDerivAt.comp_hasDerivAt y.2 hJ).deriv.symm
    (congrArg Neg.neg (hF.hasFDerivAt.comp_hasDerivAt y.1 hφ).deriv.symm)

/-! ## Pointwise data on a regular energy graph -/

/-- Pointwise data for reduction. The speed hypothesis is just negativity of
the second action partial of the normalized Hamiltonian. -/
structure ReductionAt (H : PhasePoint 2 → ℝ) (F : SolvedAction) (x : PhasePoint 2) : Prop where
  on_graph : (x 1).2 = F (clock x) (x 0)
  dH : DifferentiableAt ℝ H x
  dF : DifferentiableAt ℝ (F (clock x)) (x 0)
  solves : H ∘ graph F (clock x) =ᶠ[𝓝 (x 0)] fun _ => 0
  forward : 0 < rate H x

theorem ReductionAt.field (hr : ReductionAt H F x) :
    Elliptic.field H x 0 = rate H x • reducedField F (clock x) (x 0) :=
  field_reduced hr.on_graph hr.dH hr.dF hr.solves

theorem ReductionAt.level (hr : ReductionAt H F x) : H x = 0 := by
  have h : H (graph F (clock x) (x 0)) = 0 := hr.solves.eq_of_nhds
  rwa [graph_eq hr.on_graph] at h

/-- If the zero level is given as a local equivalence, its restriction to
the fixed-clock graph gives precisely the germ needed above. -/
theorem ReductionAt.of_level (hx : H x = 0) (hH : DifferentiableAt ℝ H x)
    (hF : DifferentiableAt ℝ (F (clock x)) (x 0)) (hp : 0 < rate H x)
    (hg : ∀ᶠ a in 𝓝 x, H a = 0 ↔ (a 1).2 = F (clock a) (a 0)) :
    ReductionAt H F x := by
  have he := hg.self_of_nhds.mp hx
  refine ⟨he, hH, hF, ?_, hp⟩
  have ht : Tendsto (graph F (clock x)) (𝓝 (x 0)) (𝓝 x) := by
    simpa only [graph_eq he] using (hasFDerivAt_graph hF).continuousAt.tendsto
  filter_upwards [ht.eventually hg] with y hy
  exact hy.mpr (by simp [clock, graph])

/-! ## The local implicit branch -/

open scoped ContDiff

/-- Order the independent variables as `(σ, (φ₁,J₁))` and put the
dependent action last, for the implicit function theorem. -/
private def assemble : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] PhasePoint 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => ![a.1.2, (-a.1.1, a.2)]
    map_add' := by
      intro a b
      funext i
      fin_cases i <;> simp
      exact add_comm _ _
    map_smul' := by
      intro r a
      funext i
      fin_cases i <;> simp }

private def splitPhase (x : PhasePoint 2) : (ℝ × ℝ × ℝ) × ℝ := ((clock x, x 0), (x 1).2)

private theorem assemble_split (x : PhasePoint 2) : assemble (splitPhase x) = x := by
  funext i
  fin_cases i
  · rfl
  · change (-clock x, (x 1).2) = x 1
    rw [clock, neg_neg]

private theorem partial_invertible (hH : DifferentiableAt ℝ H x) (hp : rate H x ≠ 0) :
    (fderiv ℝ (H ∘ assemble) (splitPhase x) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ).IsInvertible := by
  rw [fderiv_comp _ (by rw [assemble_split]; exact hH) assemble.differentiableAt,
    assemble_split]
  have hn : fderiv ℝ H x (Pi.single 1 (0, 1)) ≠ 0 := neg_ne_zero.mp hp
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hn), ?_⟩
  apply ContinuousLinearMap.ext
  intro r
  have hv : assemble ((0 : ℝ × ℝ × ℝ), r) = r • (Pi.single 1 (0, 1) : PhasePoint 2) := by
    change (![0, (-(0 : ℝ), r)] : PhasePoint 2) = _
    funext i
    fin_cases i <;> simp
  rw [assemble.hasFDerivAt.fderiv]
  change r * fderiv ℝ H x (Pi.single 1 (0, 1)) = fderiv ℝ H x (assemble (0, r))
  rw [hv, map_smul, smul_eq_mul]

/-- At a regular point, solve for the second action on a whole neighborhood.
The solution is as smooth as the Hamiltonian, including the analytic case. -/
theorem exists_local_graph {k : ℕ∞ω} (hk : k ≠ 0) (hH : ContDiffAt ℝ k H x)
    (hx : H x = 0) (hp : rate H x ≠ 0) :
    ∃ F : SolvedAction, ContDiffAt ℝ k (Function.uncurry F) (clock x, x 0) ∧
      ∀ᶠ a in 𝓝 x, H a = 0 ↔ (a 1).2 = F (clock a) (a 0) := by
  have hc : ContDiffAt ℝ k (H ∘ assemble) (splitPhase x) :=
    ContDiffAt.comp _ (by rw [assemble_split]; exact hH) assemble.contDiff.contDiffAt
  have hi := partial_invertible (hH.differentiableAt hk) hp
  refine ⟨Function.curry (hc.implicitFunction hk hi), hc.contDiffAt_implicitFunction hk hi, ?_⟩
  have hs : ContinuousAt splitPhase x := by unfold splitPhase clock; fun_prop
  filter_upwards [hs.eventually (hc.eventually_apply_eq_iff_implicitFunction hk hi)] with a ha
  simp only [Function.comp_apply, assemble_split, hx] at ha
  exact ha.trans eq_comm

/-- A single solved action works simultaneously at all nearby points of
the zero level where the clock runs forward. This is local in phase space. -/
theorem exists_local_reduction (hH : ContDiffAt ℝ 1 H x) (hx : H x = 0)
    (hp : 0 < rate H x) :
    ∃ F : SolvedAction, ∀ᶠ a in 𝓝 x, H a = 0 → ReductionAt H F a := by
  obtain ⟨F, hF, hg⟩ := exists_local_graph one_ne_zero hH hx hp.ne'
  refine ⟨F, ?_⟩
  have hc : ContinuousAt (fun a : PhasePoint 2 => (clock a, a 0)) x := by unfold clock; fun_prop
  have hr : ContinuousAt (rate H) x :=
    ((hH.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).neg
  filter_upwards [hH.eventually (by simp), hc.eventually (hF.eventually (by simp)),
    hr.eventually (lt_mem_nhds hp), eventually_eventually_nhds.mpr hg] with a ha hf hr' hg'
  intro he
  apply ReductionAt.of_level he (ha.differentiableAt one_ne_zero) _ hr' hg'
  exact (hf.differentiableAt one_ne_zero).comp (a 0)
    ((differentiableAt_const (clock a)).prodMk differentiableAt_id)

/-! ## Physical-time identities for sampling -/

variable {p : ℝ → PhasePoint 2}

/-- The reparametrizing speed includes the original orbit's time multiplier. -/
theorem clock_derivWithin
    (ha : HasDerivWithinAt p (c • field H (p t)) D t) :
    HasDerivWithinAt (clock ∘ p) (c * rate H (p t)) D t := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mp ha 1)
  rw [rate, mul_neg]
  exact hd.neg

/-- The scaled curve in the first canonical pair has the very same speed. -/
theorem pair_derivWithin (hr : ReductionAt H F (p t))
    (ha : HasDerivWithinAt p (c • field H (p t)) D t) :
    HasDerivWithinAt (fun q => p q 0)
      ((c * rate H (p t)) • reducedField F (clock (p t)) (p t 0)) D t := by
  have hd := hasDerivWithinAt_pi.mp ha 0
  rwa [Pi.smul_apply, hr.field, smul_smul] at hd

/-- Output in the form required by `Sampling.Normalization.lift`, for any
time set `D`. Take `J` to be the physical action observable along the arc. -/
theorem reduced_lift {ρ J : ℝ → ℝ}
    (hρ : ∀ q ∈ D, 0 < ρ q)
    (ha : ∀ q ∈ D, HasDerivWithinAt p (ρ q • field H (p q)) D q)
    (hr : ∀ q ∈ D, ReductionAt H F (p q))
    (hJ : ∀ q ∈ D, (p q 0).2 = J q) :
    ∃ (σ v : ℝ → ℝ) (y : ℝ → ℝ × ℝ), ∀ q ∈ D,
      0 < v q ∧ HasDerivWithinAt σ (v q) D q ∧
      HasDerivWithinAt y (v q • reducedField F (σ q) (y q)) D q ∧ (y q).2 = J q := by
  refine ⟨clock ∘ p, fun q => ρ q * rate H (p q), fun q => p q 0, ?_⟩
  intro q hq
  exact ⟨mul_pos (hρ q hq) (hr q hq).forward, clock_derivWithin (ha q hq),
    pair_derivWithin (hr q hq) (ha q hq), hJ q hq⟩

/-- Transport and reduce a lifted old-coordinate solution on an arbitrary
physical subarc. The first action in the conclusion is the mixed action. -/
theorem canonical_lift {S K : PhasePoint 2 → ℝ} {w : ℝ → PhasePoint 2} {ρ J : ℝ → ℝ}
    (hw : ContinuousOn w D)
    (hS : ∀ q ∈ D, ContDiffAt ℝ 2 S (w q))
    (hi : ∀ q ∈ D, Function.Injective (fderiv ℝ (old S) (w q)))
    (he : ∀ q ∈ D, H ∘ new S =ᶠ[𝓝 (w q)] K ∘ old S)
    (hρ : ∀ q ∈ D, 0 < ρ q)
    (ha : ∀ q ∈ D, HasDerivWithinAt (old S ∘ w) (ρ q • field K (old S (w q))) D q)
    (hr : ∀ q ∈ D, ReductionAt H F (new S (w q)))
    (hJ : ∀ q ∈ D, (w q 0).2 = J q) :
    ∃ (σ v : ℝ → ℝ) (y : ℝ → ℝ × ℝ), ∀ q ∈ D,
      0 < v q ∧ HasDerivWithinAt σ (v q) D q ∧
      HasDerivWithinAt y (v q • reducedField F (σ q) (y q)) D q ∧ (y q).2 = J q :=
  reduced_lift (p := new S ∘ w) (H := H) hρ
    (fun q hq => transport_derivWithin (hS q hq) (hi q hq) (he q hq) (hw q hq) (ha q hq))
    hr hJ

/-- A version of `canonical_lift` starting directly with an old-coordinate
curve and a differentiable function solving for the mixed variables. -/
theorem lift_of_chart {S K : PhasePoint 2 → ℝ} {m : PhasePoint 2 → PhasePoint 2} {ρ J : ℝ → ℝ}
    (hm : ∀ q ∈ D, ChartAt S m (p q))
    (he : ∀ q ∈ D, H ∘ new S =ᶠ[𝓝 (m (p q))] K ∘ old S)
    (hρ : ∀ q ∈ D, 0 < ρ q)
    (ha : ∀ q ∈ D, HasDerivWithinAt p (ρ q • field K (p q)) D q)
    (hr : ∀ q ∈ D, ReductionAt H F (new S (m (p q))))
    (hJ : ∀ q ∈ D, (m (p q) 0).2 = J q) :
    ∃ (σ v : ℝ → ℝ) (y : ℝ → ℝ × ℝ), ∀ q ∈ D,
      0 < v q ∧ HasDerivWithinAt σ (v q) D q ∧
      HasDerivWithinAt y (v q • reducedField F (σ q) (y q)) D q ∧ (y q).2 = J q :=
  reduced_lift (p := (new S ∘ m) ∘ p) (H := H) hρ
    (fun q hq => (hm q hq).transport_derivWithin (he q hq) (ha q hq)) hr hJ

end Elliptic.Canonical
