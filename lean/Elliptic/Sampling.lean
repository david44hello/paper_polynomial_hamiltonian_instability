module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Barrier
public import Elliptic.Expansion

@[expose] public section
noncomputable section
namespace Elliptic.Sampling

open Set Filter Topology
open Moser (τ tau_pos turns SectionMap)

/-- Real domain on which the one-turn map is controlled. -/
def wideBand (u : ℝ) : Set SectionPoint := {z | z.2 ∈ Icc (u/3) (3*u)}

/-- Estimates for a single return of the lift. -/
structure Step (u ε : ℝ) (S : SectionMap) : Prop where
  continuous : ContinuousOn S (wideBand u)
  injective : InjOn S (wideBand u)
  moves : ∀ z ∈ wideBand u, |(S z).2 - z.2| ≤ ε

variable {u ε h : ℝ} {S : SectionMap}

/-- If the complex one-turn domain covers the enlarged real band, the
expansion supplies both real continuity and the cubic action estimate. -/
theorem eventually_step_of_expansion {α d r E K B : ℝ} {V : Set ℂ} {Ω : Set (ℂ × ℂ)}
    {Z : ℂ → ℂ} {S : ℝ → SectionMap} {A : ℝ → Moser.ComplexMap}
    (series : Moser.Expansion α d r E K B V Ω Z S A)
    (wide : MapsTo Moser.embed (wideBand u) Ω)
    (inj : ∀ᶠ h in 𝓝[≠] 0, InjOn (S h) (wideBand u)) :
    ∀ᶠ h in 𝓝[≠] 0, Step u (E * |h|^3) (S h) := by
  filter_upwards [series.extend, series.step, inj] with h ext step hi
  refine ⟨?_,hi,?_⟩
  · have hc : Continuous Moser.embed := by unfold Moser.embed; fun_prop
    have ca := ext.1.continuousOn.comp hc.continuousOn wide
    have cr := (Complex.continuous_re.comp_continuousOn ca.fst).prodMk
      (Complex.continuous_re.comp_continuousOn ca.snd)
    apply cr.congr
    intro p hp
    change S h p = ((A h (Moser.embed p)).1.re, (A h (Moser.embed p)).2.re)
    rw [ext.2.1 p (wide hp)]
    rfl
  · intro p hp
    have he := (step _ (wide hp)).1
    rw [ext.2.1 p (wide hp)] at he
    simpa only [Moser.embed, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using he

/-- The error accumulated so far keeps the next input inside the real domain.
Continuity and injectivity only need to be composed on that domain. -/
theorem Step.returnBounds (step : Step u ε S) (hu : 0 < u) (hε : 0 ≤ ε)
    {m : ℕ} (hm : (m : ℝ) * ε ≤ u/8) : ReturnBounds u (S^[m]) := by
  have aux (n : ℕ) (hn : n ≤ m) :
      ContinuousOn (S^[n]) (band u) ∧ InjOn (S^[n]) (band u) ∧
      ∀ z ∈ band u, |(S^[n] z).2 - z.2| ≤ n * ε := by
    induction n with
    | zero =>
      exact ⟨continuousOn_id, injOn_id _, fun z _ => by simp⟩
    | succ n ih =>
      have hnm := Nat.le_of_succ_le hn
      obtain ⟨hc,hi,hd⟩ := ih hnm
      have stay : MapsTo (S^[n]) (band u) (wideBand u) := by
        intro z hz
        have e := (hd z hz).trans
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hε).trans hm)
        obtain ⟨hl,hr⟩ := abs_le.mp e
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [Function.iterate_succ']
      refine ⟨step.continuous.comp hc stay, step.injective.comp hi stay, ?_⟩
      intro z hz
      calc
        _ ≤ |(S (S^[n] z)).2 - (S^[n] z).2| + |(S^[n] z).2 - z.2| :=
          abs_sub_le _ _ _
        _ ≤ ε + n * ε := add_le_add (step.moves _ (stay hz)) (hd _ hz)
        _ = _ := by push_cast; ring
  obtain ⟨hc,hi,hd⟩ := aux m le_rfl
  exact ⟨hc,hi,fun z hz => (hd z hz).trans hm⟩

private theorem eventually_linear {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, C * |h| ≤ δ := by
  have hc : Continuous (fun h : ℝ => C * |h|) := by fun_prop
  have ht : Tendsto (fun h : ℝ => C * |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  exact (ht.eventually (gt_mem_nhds hδ)).mono fun _ he => he.le

/-- Uniformly for either sign of the energy, the ceiling number of cubic
errors has total size at most any fixed positive tolerance. -/
theorem eventually_turns {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, 0 < turns h ∧ (turns h : ℝ) * (C * |h|^3) ≤ δ := by
  filter_upwards [eventually_linear hδ (2*C), eventually_linear zero_lt_one 1,
    self_mem_nhdsWithin] with h he h1 hn
  have hh := abs_pos.mpr (show h ≠ 0 from hn)
  have hceil := ceiling_bound hh
  rw [sq_abs] at hceil
  change |(turns h : ℝ) * h^2 - 1| ≤ h^2 at hceil
  rw [← sq_abs h] at hceil
  have bound : (turns h : ℝ) * |h|^2 ≤ 2 := by nlinarith [(abs_le.mp hceil).2]
  refine ⟨Nat.ceil_pos.mpr (inv_pos.mpr (sq_pos_of_ne_zero hn)), ?_⟩
  calc
    _ = (turns h : ℝ) * |h|^2 * (C * |h|) := by ring
    _ ≤ 2 * (C * |h|) := mul_le_mul_of_nonneg_right bound (by positivity)
    _ ≤ δ := by rw [← mul_assoc]; exact he

theorem eventually_returnBounds (hu : 0 < u) {E : ℝ} (hE : 0 ≤ E)
    {S : ℝ → SectionMap} (step : ∀ᶠ h in 𝓝[≠] 0, Step u (E * |h|^3) (S h)) :
    ∀ᶠ h in 𝓝[≠] 0, ReturnBounds u ((S h)^[turns h]) := by
  filter_upwards [step, eventually_turns hE (show 0 < u/8 by positivity)] with h hs he
  exact hs.returnBounds hu (by positivity) he.2

/-! ## Real lifted solutions in the new time, minus the second angle -/

abbrev ReducedField := ℝ → SectionPoint → SectionPoint

/-- The reduced differential equation, including one-sided derivatives at the ends. -/
def Solves (F : ReducedField) (y : ℝ → SectionPoint) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, HasDerivWithinAt y (F r (y r)) I r

/-- Only the action velocity, periodicity, and the return on the single
interval from zero to one period are needed from the reduced flow. -/
structure Dynamics (u ε : ℝ) (F : ReducedField) (S : SectionMap) : Prop where
  velocity : ∀ r z, z ∈ band u → |(F r z).2| ≤ ε
  periodic : ∀ z ∈ band u, Function.Periodic (fun r => F r z) τ
  turn : ∀ y, Solves F y (Icc 0 τ) → MapsTo y (Icc 0 τ) (band u) → S (y 0) = y τ

variable {F : ReducedField} {y : ℝ → SectionPoint} {l r : ℝ}

/-- Integrate the action velocity on any portion of the trajectory. -/
theorem Dynamics.drift (d : Dynamics u ε F S)
    (sol : Solves F y (Icc l r)) (inside : MapsTo y (Icc l r) (band u))
    {s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    |(y t).2 - (y s).2| ≤ ε * |t - s| := by
  have hd (q : ℝ) (hq : q ∈ Icc l r) :
      HasDerivWithinAt (fun x => (y x).2) (F q (y q)).2 (Icc l r) q :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt q (sol q hq)
  have hb (q : ℝ) (hq : q ∈ Icc l r) : ‖(F q (y q)).2‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    exact d.velocity _ _ (inside hq)
  have he := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun q => (F q (y q)).2) hd hb hs ht
  simpa only [Real.norm_eq_abs] using he

/-- Translate a complete turn of an arbitrary lifted orbit to the defining
interval of the return. The index may be negative. -/
theorem Dynamics.next (d : Dynamics u ε F S)
    (sol : Solves F y (Icc l r)) (inside : MapsTo y (Icc l r) (band u))
    (k : ℤ) (hk : l ≤ k * τ) (hend : k * τ + τ ≤ r) :
    S (y (k * τ)) = y (k * τ + τ) := by
  let shift := fun q : ℝ => q + k * τ
  have hm : MapsTo shift (Icc 0 τ) (Icc l r) := by
    intro q hq
    unfold shift
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hsol : Solves F (y ∘ shift) (Icc 0 τ) := by
    intro q hq
    have hd : HasDerivWithinAt shift 1 (Icc 0 τ) q :=
      (hasDerivWithinAt_id q _).add_const _
    have hper : F (shift q) (y (shift q)) = F q (y (shift q)) :=
      (d.periodic _ (inside (hm hq))).int_mul k q
    have ht := (sol _ (hm hq)).scomp q hd hm
    rw [one_smul,hper] at ht
    exact ht
  have he := d.turn _ hsol (inside.comp hm)
  simpa only [Function.comp_apply, shift, zero_add, add_comm τ] using he

/-- Iterate the actual sampled solution for as long as the required integer
number of turns fits. No return at an extrapolated time is used. -/
theorem Dynamics.iterate (d : Dynamics u ε F S)
    (sol : Solves F y (Icc l r)) (inside : MapsTo y (Icc l r) (band u))
    (k : ℤ) (hk : l ≤ k * τ) (n : ℕ) (hend : k * τ + n * τ ≤ r) :
    S^[n] (y (k * τ)) = y (k * τ + n * τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : k * τ + (n.succ : ℝ) * τ = k * τ + n * τ + τ := by
      push_cast
      ring
    rw [he] at hend
    have hkn : ((k + n : ℤ) : ℝ) * τ = k * τ + n * τ := by push_cast; ring
    have hl : l ≤ ((k + n : ℤ) : ℝ) * τ := by
      rw [hkn]
      exact hk.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) tau_pos.le))
    have step := d.next sol inside (k+n) hl (by rwa [hkn])
    rw [hkn] at step
    rw [he, Function.iterate_succ_apply', ih (by linarith [tau_pos])]
    exact step

/-! ## Time conversion on an arbitrary compact physical subarc -/

/-- A positive clock speed gives a genuine solution in the new time. All the
differential identities on the input side are in the original time variable. -/
theorem reparametrize {s t : ℝ} (hst : s ≤ t) {σ v : ℝ → ℝ} {z : ℝ → SectionPoint}
    (hv : ∀ q ∈ Icc s t, 0 < v q)
    (hσ : ∀ q ∈ Icc s t, HasDerivWithinAt σ (v q) (Icc s t) q)
    (hz : ∀ q ∈ Icc s t, HasDerivWithinAt z (v q • F (σ q) (z q)) (Icc s t) q) :
    StrictMonoOn σ (Icc s t) ∧ σ '' Icc s t = Icc (σ s) (σ t) ∧
    ∃ y, Solves F y (Icc (σ s) (σ t)) ∧ ∀ q ∈ Icc s t, y (σ q) = z q := by
  have hc : ContinuousOn σ (Icc s t) := fun q hq => (hσ q hq).continuousWithinAt
  have hm : StrictMonoOn σ (Icc s t) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc s t) hc
      (f' := v) (fun q hq => (hσ q (interior_subset hq)).mono interior_subset)
      (fun q hq => hv q (interior_subset hq))
  have he := hc.image_Icc_of_monotoneOn hst hm.monotoneOn
  let g := Function.invFunOn σ (Icc s t)
  have left : LeftInvOn g σ (Icc s t) := hm.injOn.leftInvOn_invFunOn
  have onto : SurjOn σ (Icc s t) (Icc (σ s) (σ t)) := he.symm.subset
  have maps : MapsTo g (Icc (σ s) (σ t)) (Icc s t) := onto.mapsTo_invFunOn
  have right : RightInvOn g σ (Icc (σ s) (σ t)) := onto.rightInvOn_invFunOn
  have cg : ContinuousOn g (Icc (σ s) (σ t)) := by
    rw [continuousOn_iff_isClosed]
    intro K hK
    refine ⟨σ '' (Icc s t ∩ K),
      ((isCompact_Icc.inter_right hK).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
      ?_⟩
    ext x
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨g x,⟨maps h₂,h₁⟩,right h₂⟩,h₂⟩
    · rintro ⟨⟨q,⟨hq,hKq⟩,rfl⟩,hx⟩
      exact ⟨show g (σ q) ∈ K by rwa [left hq],hx⟩
  refine ⟨hm,he,z ∘ g,?_,fun q hq => by rw [Function.comp_apply,left hq]⟩
  intro p hp
  have hvp := (hv (g p) (maps hp)).ne'
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (v (g p)) hvp)
  have dσ : HasFDerivWithinAt σ (e : ℝ →L[ℝ] ℝ) (Icc s t) (g p) := hσ _ (maps hp)
  have dg : HasDerivWithinAt g (v (g p))⁻¹ (Icc (σ s) (σ t)) p :=
    dσ.of_local_left_inverse ((cg p hp).tendsto_nhdsWithin maps) hp
      (eventually_mem_nhdsWithin.mono fun _ h => right h)
  have dy := (hz _ (maps hp)).scomp p dg maps
  rw [inv_smul_smul₀ hvp, right hp] at dy
  exact dy

/-- The first section at or after the left end and the number of complete blocks
from that section. If the section is missed, the entire interval is short. -/
theorem section_times (l r : ℝ) {m : ℕ} (hm : 0 < m) :
    r - l < τ ∨ ∃ (k : ℤ) (n : ℕ),
      l ≤ k * τ ∧ k * τ - l < τ ∧
      k * τ + ((m*n : ℕ) : ℝ) * τ ≤ r ∧
      r - (k * τ + ((m*n : ℕ) : ℝ) * τ) < m * τ := by
  let k := ⌈l / τ⌉
  have hlo : l ≤ k * τ := (div_le_iff₀ tau_pos).mp (Int.le_ceil _)
  have hhi : k * τ - l < τ := by
    have he := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (l / τ)) tau_pos
    rw [add_mul,div_mul_cancel₀ _ tau_pos.ne'] at he
    unfold k
    linarith
  by_cases hkr : k * τ ≤ r
  · have hL := mul_pos (Nat.cast_pos.mpr hm : 0 < (m : ℝ)) tau_pos
    let q := (r - k * τ) / (m * τ)
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hkr) hL.le
    have ha := (le_div_iff₀ hL).mp (Nat.floor_le hq)
    have hb := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one q)
    refine Or.inr ⟨k,⌊q⌋₊,hlo,hhi,?_,?_⟩ <;> push_cast <;> linarith
  · exact Or.inl (by linarith)

/-! ## Return to the original Hamiltonian arcs -/

/-- The physical region appearing in `SamplesOn`. -/
def tube (a u h : ℝ) : Set (PhasePoint 2) :=
  {p | act (p 0) ∈ Icc (3*u/4) (9*u/4) ∧ |act (p 1) - a * act (p 0)| ≤ 2*|h|}

/-- The first action `J` is close to the original one. Each arc in the tube
admits a clock `σ` with positive speed and a trajectory `z` for the reduced
equation with that speed. The second coordinate of `z` equals `J` along
the arc. The derivatives here are in physical time. -/
structure Normalization (a : ℝ) (c : Bool) (u h δ : ℝ) (J : PhasePoint 2 → ℝ)
    (F : ReducedField) : Prop where
  close : ∀ p ∈ tube a u h, |J p - act (p 0)| ≤ δ
  lift : ∀ (T : ℝ) (x : ℝ → PhasePoint 2), Arc (two a c) x T → two a c (x 0) = h →
    ∀ s t, 0 ≤ s → s < t → t ≤ T → MapsTo x (Icc s t) (tube a u h) →
      ∃ (σ v : ℝ → ℝ) (z : ℝ → SectionPoint), ∀ q ∈ Icc s t,
        0 < v q ∧ HasDerivWithinAt σ (v q) (Icc s t) q ∧
        HasDerivWithinAt z (v q • F (σ q) (z q)) (Icc s t) q ∧ (z q).2 = J (x q)

variable {a δ : ℝ} {c : Bool} {J : PhasePoint 2 → ℝ}

/-- Sampling a physical arc. The coordinate loss and the drift over an
incomplete block each use at most half of the allowed endpoint error. -/
theorem Normalization.samplesOn (N : Normalization a c u h δ J F)
    (d : Dynamics u ε F S) (hu : 0 < u) (hε : 0 ≤ ε)
    {m : ℕ} (hm : 0 < m) (hc : δ ≤ u/16) (hd : ε * (m * τ) ≤ u/16) :
    SamplesOn a (two a c) u h (S^[m]) := by
  intro T x arc energy s t hs hst ht hx
  obtain ⟨σ,v,z,hz⟩ := N.lift T x arc energy s t hs hst ht (fun {_} hq => hx _ hq)
  obtain ⟨mono,image,y,sol,hy⟩ := reparametrize (σ := σ) (v := v) (z := z) (F := F)
    hst.le (fun q hq => (hz q hq).1) (fun q hq => (hz q hq).2.1)
    (fun q hq => (hz q hq).2.2.1)
  have near (q : ℝ) (hq : q ∈ Icc s t) :
      |(y (σ q)).2 - act (x q 0)| ≤ u/16 := by
    rw [hy q hq,(hz q hq).2.2.2]
    exact (N.close _ (hx q hq)).trans hc
  have inside : MapsTo y (Icc (σ s) (σ t)) (band u) := by
    rw [← image]
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hl,hr⟩ := abs_le.mp (near q hq)
    exact ⟨by linarith [(hx q hq).1.1],by linarith [(hx q hq).1.2]⟩
  have compare (q : ℝ) (hq : q ∈ Icc s t) (p : ℝ) (hp : p ∈ Icc (σ s) (σ t))
      (hfit : |p - σ q| ≤ m * τ) : |(y p).2 - act (x q 0)| ≤ u/8 := by
    have hmem : σ q ∈ Icc (σ s) (σ t) := image ▸ mem_image_of_mem σ hq
    have he := (d.drift sol inside hmem hp).trans
      ((mul_le_mul_of_nonneg_left hfit hε).trans hd)
    exact (abs_sub_le _ (y (σ q)).2 _).trans ((add_le_add he (near q hq)).trans (by linarith))
  have hs' := left_mem_Icc.mpr hst.le
  have ht' := right_mem_Icc.mpr hst.le
  have hστ := (mono hs' ht' hst).le
  have hperiod : τ ≤ m * τ := le_mul_of_one_le_left tau_pos.le (by exact_mod_cast hm)
  rcases section_times (σ s) (σ t) hm with short | ⟨k,n,hk,first,last,tailBound⟩
  · have he := compare s hs' (σ t) (right_mem_Icc.mpr hστ) (by
      rw [abs_of_nonneg (sub_nonneg.mpr hστ)]
      exact short.le.trans hperiod)
    have hf := near t ht'
    rw [abs_sub_comm] at hf
    exact Or.inl ((abs_sub_le _ (y (σ t)).2 _).trans ((add_le_add hf he).trans (by linarith)))
  · let time := fun j : ℕ => k * τ + ((m*j : ℕ) : ℝ) * τ
    have hit (j : ℕ) (hj : j ≤ n) : time j ∈ Icc (σ s) (σ t) := by
      refine ⟨hk.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) tau_pos.le)),?_⟩
      exact (add_le_add (le_refl (k * τ)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mul_le_mul_left m hj)) tau_pos.le)).trans last
    have sample (j : ℕ) (hj : j ≤ n) : (S^[m])^[j] (y (k * τ)) = y (time j) := by
      rw [← Function.iterate_mul]
      exact d.iterate sol inside k hk (m*j) (hit j hj).2
    have hk' : k * τ ∈ Icc (σ s) (σ t) := by simpa [time] using hit 0 (Nat.zero_le n)
    refine Or.inr ⟨n,y (k * τ),compare s hs' _ hk' ?_,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hk)]
      exact first.le.trans hperiod
    · rw [sample n le_rfl]
      apply compare t ht' _ (hit n le_rfl)
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr last)]
      exact tailBound.le
    · intro j hj
      rw [sample j hj]
      exact inside (hit j hj)

variable {C D E : ℝ}

/-- For sufficiently small nonzero energies, the joint normalization and
return dynamics with the stated error bounds give samples of the iterate. -/
theorem eventually_samplesOn (hu : 0 < u) (hD : 0 ≤ D) {S : ℝ → SectionMap}
    (flow : ∀ᶠ h in 𝓝[≠] 0, ∃ J F, Normalization a c u h (C * |h|) J F ∧
      Dynamics u (D * |h|^3) F (S h)) :
    ∀ᶠ h in 𝓝[≠] 0, SamplesOn a (two a c) u h ((S h)^[turns h]) := by
  have htol : 0 < u/16 := by positivity
  filter_upwards [flow, eventually_linear htol C,
    eventually_turns (mul_nonneg hD tau_pos.le) htol] with h H hc he
  obtain ⟨J,F,N,d⟩ := H
  apply N.samplesOn d hu (by positivity) he.1 hc
  calc
    _ = (turns h : ℝ) * (D * τ * |h|^3) := by ring
    _ ≤ _ := he.2

/-- The real field of `SectionData` in the criterion. The constants controlling
the change of action, action velocity and one-turn action step may differ. -/
theorem real (hu : 0 < u) (hD : 0 ≤ D) (hE : 0 ≤ E) {S : ℝ → SectionMap}
    (step : ∀ᶠ h in 𝓝[≠] 0, Step u (E * |h|^3) (S h))
    (flow : ∀ᶠ h in 𝓝[≠] 0, ∃ J F, Normalization a c u h (C * |h|) J F ∧
      Dynamics u (D * |h|^3) F (S h)) :
    ∀ᶠ h in 𝓝[≠] 0, ReturnBounds u ((S h)^[Moser.turns h]) ∧
      SamplesOn a (two a c) u h ((S h)^[Moser.turns h]) :=
  (eventually_returnBounds hu hE step).and (eventually_samplesOn hu hD flow)

end Elliptic.Sampling
