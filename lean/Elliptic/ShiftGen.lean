module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Tube
public import Elliptic.Generating
public import Elliptic.Charts
public import Elliptic.Inverse

/-!
# Periodic coordinates from the generating function in §4

The mixed coordinates in `Ray.State` have order (h, J, θ). On the Fourier
domain, `oldMap_update` and `newMap_update` identify the two gradient maps
with energy-preserving updates. Their coefficients are globally periodic.

Use `simultaneous` to obtain both `Chart` proofs with common radii and a
common bound. For charts `ho` and `hn`, `ho.transition_bound hn` estimates
the change from old to new coordinates. Swap the proofs for the reverse
change. The inverse itself is equivariant under angular periods, so its
displacement from the identity is periodic.
-/

@[expose] public section
noncomputable section
namespace Elliptic.ShiftGen

open Set Metric Filter Topology
open Elliptic.Fourier Generating
open Ray (State)

variable {a D R u : ℝ} {c : Bool} {z : State}

/-- Energy projection, in the order used by the tube. -/
def π := ContinuousLinearMap.fst ℂ ℂ (V × V)

/-- From mixed coordinates to the old coordinates. -/
def oldMap (a : ℝ) (c : Bool) (z : State) : State :=
  (z.1, I a c z.1 z.2, z.2.2)

/-- From mixed coordinates to the new coordinates. -/
def newMap (a : ℝ) (c : Bool) (z : State) : State :=
  (z.1, z.2.1, φ a c z.1 z.2)

def oldA (a : ℝ) (c : Bool) (z : State) : State :=
  (0, -gradθ (X a) z.2 + z.1 • gradθ (Q a c) z.2, 0)

def newA (a : ℝ) (c : Bool) (z : State) : State :=
  (0, 0, -gradJ (X a) z.2 + z.1 • gradJ (Q a c) z.2)

/-- The gradient expansion only needs the mixed point in the Fourier domain.
The energy itself can be any complex number. -/
theorem oldMap_update (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    oldMap a c z = Charts.update π (oldA a c) z := by
  obtain ⟨e,J,θ⟩ := z
  simp [oldMap, Charts.update, π, oldA, I_eq H hz, smul_add, smul_smul,
    pow_two, sub_eq_add_neg, add_assoc]

theorem newMap_update (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    newMap a c z = Charts.update π (newA a c) z := by
  obtain ⟨e,J,θ⟩ := z
  simp [newMap, Charts.update, π, newA, φ_eq H hz, smul_add, smul_smul,
    pow_two, sub_eq_add_neg, add_assoc]

theorem oldA_analytic (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    AnalyticAt ℂ (oldA a c) z := by
  have hp : AnalyticAt ℂ (@Prod.snd ℂ Point) z := analyticAt_snd
  have h := ((gradθ_analytic (X_analytic H hz)).comp hp).neg.add
    (analyticAt_fst.smul ((gradθ_analytic (Q_analytic H hz)).comp hp))
  exact analyticAt_const.prod (h.prod analyticAt_const)

theorem newA_analytic (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    AnalyticAt ℂ (newA a c) z := by
  have hp : AnalyticAt ℂ (@Prod.snd ℂ Point) z := analyticAt_snd
  have h := ((gradJ_analytic (X_analytic H hz)).comp hp).neg.add
    (analyticAt_fst.smul ((gradJ_analytic (Q_analytic H hz)).comp hp))
  exact analyticAt_const.prod (analyticAt_const.prod h)

theorem oldMap_analytic (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    AnalyticAt ℂ (oldMap a c) z := by
  have hi := (I_joint H hz z.1).comp (f := fun x : State => (x.2,x.1))
    (analyticAt_snd.prod analyticAt_fst)
  exact analyticAt_fst.prod (hi.prod (analyticAt_snd.comp analyticAt_snd))

theorem newMap_analytic (H : Divisions a D R c) (hz : z.2 ∈ domain D R) :
    AnalyticAt ℂ (newMap a c) z := by
  have hp := (φ_joint H hz z.1).comp (f := fun x : State => (x.2,x.1))
    (analyticAt_snd.prod analyticAt_fst)
  exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod hp)

/- Periods of the coefficients and both gradients, including outside the
analyticity domain. The translation lemma holds for the total fderiv. -/

theorem series_periodic (f : Coeff) (k : ℤ × ℤ) :
    Function.Periodic (fun p : Point => series f p.1 p.2) (0, Tube.periods k) := by
  have h : Tube.periods k =
      ((2*Real.pi : ℝ) * (k.1:ℂ), (2*Real.pi : ℝ) * (k.2:ℂ)) := by
    simp [Tube.periods, Tube.τ, mul_comm]
  intro p
  simp only [Prod.fst_add, Prod.snd_add, add_zero, h, series_periods]

theorem periodic_fderiv {F : Point → ℂ} {l : Point} (hf : Function.Periodic F l) :
    Function.Periodic (fderiv ℂ F) l := by
  intro p
  rw [← fderiv_comp_add_right, show (fun x => F (x+l)) = F from funext hf]

theorem gradθ_periodic {F : Point → ℂ} {l : Point} (hf : Function.Periodic F l) :
    Function.Periodic (gradθ F) l := by
  intro p
  simp only [gradθ, d, periodic_fderiv hf p]

theorem gradJ_periodic {F : Point → ℂ} {l : Point} (hf : Function.Periodic F l) :
    Function.Periodic (gradJ F) l := by
  intro p
  simp only [gradJ, d, periodic_fderiv hf p]

theorem X_periodic (a : ℝ) (k : ℤ × ℤ) :
    Function.Periodic (X a) (0, Tube.periods k) :=
  series_periodic (χ a) k

theorem Q_periodic (a : ℝ) (c : Bool) (k : ℤ × ℤ) :
    Function.Periodic (Q a c) (0, Tube.periods k) := by
  have hy : Function.Periodic (Y a c) (0, Tube.periods k) := series_periodic (ψ a c) k
  intro p
  rw [Q, Q, gradθ_periodic (X_periodic a k) p, gradJ_periodic (X_periodic a k) p, hy p]

theorem oldA_periodic (a : ℝ) (c : Bool) (l : State) (hl : l ∈ Tube.lattice) (z : State) :
    oldA a c (z+l) = oldA a c z := by
  obtain ⟨k,rfl⟩ := hl
  simp only [oldA, Tube.shift, Prod.fst_add, Prod.snd_add, add_zero,
    gradθ_periodic (X_periodic a k) z.2, gradθ_periodic (Q_periodic a c k) z.2]

theorem newA_periodic (a : ℝ) (c : Bool) (l : State) (hl : l ∈ Tube.lattice) (z : State) :
    newA a c (z+l) = newA a c z := by
  obtain ⟨k,rfl⟩ := hl
  simp only [newA, Tube.shift, Prod.fst_add, Prod.snd_add, add_zero,
    gradJ_periodic (X_periodic a k) z.2, gradJ_periodic (Q_periodic a c k) z.2]

/- The positive ray and its full angular lift. -/

theorem core_domain (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) (hz : z ∈ Tube.core a u) :
    z.2 ∈ domain D R := by
  obtain ⟨_,⟨⟨t,s,w⟩,ht,rfl⟩,rfl⟩ := hz
  have ht₁ : u/4 ≤ t := ht.1.1
  have ht₂ : t ≤ 4*u := ht.1.2
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht₁
  have hb : 0 < 2*D+9 := by linarith [H.Dpos]
  constructor
  · change ((t:ℂ), (a:ℂ)*t) ∈ ball (0:V) R
    rw [mem_ball, dist_zero_right, Prod.norm_def, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀, abs_of_pos ha]
    refine max_lt (ht₂.trans_lt h₁) ?_
    exact (mul_le_mul_of_nonneg_left ht₂ ha.le).trans_lt (by linarith)
  · change ((s:ℂ), (w:ℂ)) ∈ strip (2*D+9)
    simpa [strip] using hb

theorem domain_add (hz : z.2 ∈ domain D R) {l : State} (hl : l ∈ Tube.lattice) :
    (z+l).2 ∈ domain D R := by
  obtain ⟨k,rfl⟩ := hl
  simpa [domain, strip, Tube.shift, Tube.periods] using hz

theorem near_domain (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) :
    ∃ r > 0, ∀ z ∈ Tube.near a u r, z.2 ∈ domain D R := by
  obtain ⟨r,hr,h⟩ := Charts.uniform (Tube.compact_core a u)
    (P := fun z => z.2 ∈ domain D R) (by
      intro x hx
      exact continuous_snd.continuousAt
        ((domain_open D R).mem_nhds (core_domain H ha hu h₁ h₂ hx)))
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨l,hl,ht⟩ := Charts.lift_thick.mp hx
  simpa only [sub_add_cancel] using domain_add (h _ ht) hl

theorem core_zero (hz : z ∈ Tube.core a u) : π z = 0 := by
  obtain ⟨x,_,rfl⟩ := hz
  rfl

theorem lattice_zero (hz : z ∈ Tube.lattice) : π z = 0 := by
  obtain ⟨k,rfl⟩ := hz
  rfl

theorem old_data (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) :
    Charts.Data π (oldA a c) (Tube.core a u) Tube.lattice :=
  ⟨Tube.compact_core a u, fun _ hx => core_zero hx, fun _ => rfl,
    fun _ hx => oldA_analytic H (core_domain H ha hu h₁ h₂ hx),
    fun _ hl => lattice_zero hl, oldA_periodic a c⟩

theorem new_data (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) :
    Charts.Data π (newA a c) (Tube.core a u) Tube.lattice :=
  ⟨Tube.compact_core a u, fun _ hx => core_zero hx, fun _ => rfl,
    fun _ hx => newA_analytic H (core_domain H ha hu h₁ h₂ hx),
    fun _ hl => lattice_zero hl, newA_periodic a c⟩

/- Uniform estimates and regularity for energy-preserving updates. -/

variable {A F g : State → State} {r δ : ℝ}

theorem update_fderiv_zero (hA : AnalyticAt ℂ A z) (hz : π z = 0)
    (hf : π (A z) = 0) :
    fderiv ℂ (Charts.update π A) z = (Charts.shear π (A z) hf).toContinuousLinearMap := by
  have hd : HasFDerivAt (Charts.update π A) (Charts.shear π (A z) hf).toContinuousLinearMap z := by
    have h := (hasFDerivAt_id (𝕜 := ℂ) z).add
      (π.hasFDerivAt.smul hA.differentiableAt.hasFDerivAt)
    convert h using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro y
    change y + π y • A z = _
    simp [hz]
  exact hd.fderiv

theorem update_fderiv_periodic (h : Charts.Data π A (Tube.core a u) Tube.lattice)
    {l : State} (hl : l ∈ Tube.lattice) (z : State) :
    fderiv ℂ (Charts.update π A) (z+l) = fderiv ℂ (Charts.update π A) z := by
  rw [← fderiv_comp_add_right,
    show (fun x => Charts.update π A (x+l)) = (fun x => Charts.update π A x + l)
      from funext (h.equivariant l hl), fderiv_add_const]

/-- A single bound and an invertible differential on the whole periodic tube. -/
theorem update_regular (h : Charts.Data π A (Tube.core a u) Tube.lattice) :
    ∃ C > 0, ∃ r > 0, ∀ x ∈ Tube.near a u r,
      ‖A x‖ ≤ C ∧ (fderiv ℂ (Charts.update π A) x).IsInvertible := by
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn h.analytic.continuousOn
  let C := max M 0 + 1
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨r,hr,ht⟩ := Charts.uniform h.compact (P := fun x =>
      ‖A x‖ ≤ C ∧ (fderiv ℂ (Charts.update π A) x).IsInvertible) (by
    intro x hx
    have ha := h.analytic x hx
    have hu : AnalyticAt ℂ (Charts.update π A) x :=
      analyticAt_id.add ((π.analyticAt x).smul ha)
    have hi : (fderiv ℂ (Charts.update π A) x).IsInvertible :=
      ⟨_, (update_fderiv_zero ha (h.zero x hx) (h.fixed x)).symm⟩
    have hb : ‖A x‖ < C :=
      lt_of_le_of_lt ((hM x hx).trans (le_max_left _ _)) (lt_add_one _)
    filter_upwards [ha.continuousAt.norm.eventually (gt_mem_nhds hb),
      hu.fderiv.continuousAt.eventually hi.eventually_nhds] with y hy hyi
    exact ⟨le_of_lt hy, hyi⟩)
  refine ⟨C,hC,r,hr,?_⟩
  intro x hx
  obtain ⟨l,hl,hy⟩ := Charts.lift_thick.mp hx
  have hb := ht _ hy
  rw [← h.periodic l hl (x-l), ← update_fderiv_periodic h hl (x-l), sub_add_cancel] at hb
  exact hb

/-- Properties of the actual gradient map and its inverse. The source radius
is r and the inverse is analytic on the target tube of radius δ. -/
structure Chart (a u D R : ℝ) (F A g : State → State) (r δ C : ℝ) : Prop
    extends Charts.Inverse F g Tube.lattice (Tube.core a u) r δ where
  domain : ∀ x ∈ Tube.near a u r, x.2 ∈ Generating.domain D R
  update : EqOn F (Charts.update π A) (Tube.near a u r)
  analyticMap : AnalyticOnNhd ℂ F (Tube.near a u r)
  invertible : ∀ x ∈ Tube.near a u r, (fderiv ℂ F x).IsInvertible
  equivariant : ∀ x ∈ Tube.near a u r, ∀ l ∈ Tube.lattice, F (x+l) = F x + l
  fst : ∀ x ∈ Tube.near a u r, (F x).1 = x.1
  bound : ∀ x ∈ Tube.near a u r, dist (F x) x ≤ C * ‖x.1‖

variable {C : ℝ}

namespace Chart

variable (h : Chart a u D R F A g r δ C)
include h

theorem inv_fst (hz : z ∈ Tube.near a u δ) : (g z).1 = z.1 := by
  rw [← h.fst _ (h.maps hz), h.right hz]

theorem inv_bound (hz : z ∈ Tube.near a u δ) :
    dist (g z) z ≤ C * ‖z.1‖ := by
  have hb := h.bound _ (h.maps hz)
  rwa [h.right hz, dist_comm, h.inv_fst hz] at hb

theorem inv_fderiv (hz : z ∈ Tube.near a u δ) :
    fderiv ℂ g z = (fderiv ℂ F (g z)).inverse := by
  have he : F ∘ g =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_thickening.mem_nhds hz] with y hy using h.right hy
  have hg := (h.analytic _ hz).differentiableAt
  have hf := (h.analyticMap _ (h.maps hz)).differentiableAt
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z hf hg, fderiv_id] at hd
  obtain ⟨e, he⟩ := h.invertible _ (h.maps hz)
  rw [← he] at hd ⊢
  rw [ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.ext
  intro v
  apply e.injective
  have hx := DFunLike.congr_fun hd v
  simpa using hx

theorem inv_invertible (hz : z ∈ Tube.near a u δ) :
    (fderiv ℂ g z).IsInvertible := by
  obtain ⟨e, he⟩ := h.invertible _ (h.maps hz)
  rw [h.inv_fderiv hz, ← he, ContinuousLinearMap.inverse_equiv]
  exact ⟨e.symm,rfl⟩

end Chart

/-- Transfer the inverse from the polynomial-in-energy update to the
gradient map. Both inverse identities are restricted to where the
Fourier formulas apply, including the image of the inverse. -/
theorem inverse_of_update (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R)
    (h : Charts.Data π A (Tube.core a u) Tube.lattice)
    (heq : ∀ x : State, x.2 ∈ domain D R → F x = Charts.update π A x)
    (han : ∀ x : State, x.2 ∈ domain D R → AnalyticAt ℂ F x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∃ g C, 0 < C ∧ Chart a u D R F A g r δ C := by
  obtain ⟨b,hb,hd⟩ := near_domain H ha hu h₁ h₂
  obtain ⟨C,hC,s,hs,hreg⟩ := update_regular h
  obtain ⟨r,hr,hle,δ,hδ,g,hg⟩ :=
    h.inverse (min ε (min b s)) (lt_min hε (lt_min hb hs))
  obtain ⟨hrε,hmin⟩ := le_min_iff.mp hle
  obtain ⟨hrb,hrs⟩ := le_min_iff.mp hmin
  have hdom (x : State) (hx : x ∈ Tube.near a u r) : x.2 ∈ domain D R :=
    hd x (thickening_mono hrb _ hx)
  have he : EqOn F (Charts.update π A) (Tube.near a u r) :=
    fun x hx => heq x (hdom x hx)
  have hi : Charts.Inverse F g Tube.lattice (Tube.core a u) r δ := by
    refine ⟨?_,?_,?_,hg.maps,hg.analytic,hg.deck⟩
    · intro x hx y hy hxy
      apply hg.inj hx hy
      rwa [← he hx, ← he hy]
    · intro x hx
      rw [he hx, hg.left hx]
    · intro y hy
      rw [he (hg.maps hy), hg.right hy]
  refine ⟨r,hr,hrε,δ,hδ,g,C,hC,hi,hdom,he,fun x hx => han x (hdom x hx),?_,?_,?_,?_⟩
  · intro x hx
    have hloc : F =ᶠ[𝓝 x] Charts.update π A := by
      filter_upwards [isOpen_thickening.mem_nhds hx] with y hy using he hy
    rw [hloc.fderiv_eq]
    exact (hreg _ (thickening_mono hrs _ hx)).2
  · intro x hx l hl
    rw [he (Charts.shift_mem hx hl), he hx, h.equivariant l hl]
  · intro x hx
    change π (F x) = π x
    rw [he hx, Charts.update, map_add, map_smul, h.fixed, smul_zero, add_zero]
  · intro x hx
    rw [he hx, Charts.update, dist_eq_norm, add_sub_cancel_left, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hreg _ (thickening_mono hrs _ hx)).1 (norm_nonneg _)

theorem old_inverse (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∃ g C, 0 < C ∧
      Chart a u D R (oldMap a c) (oldA a c) g r δ C :=
  inverse_of_update H ha hu h₁ h₂ (old_data H ha hu h₁ h₂)
    (fun _ => oldMap_update H) (fun _ => oldMap_analytic H) ε hε

theorem new_inverse (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, ∃ g C, 0 < C ∧
      Chart a u D R (newMap a c) (newA a c) g r δ C :=
  inverse_of_update H ha hu h₁ h₂ (new_data H ha hu h₁ h₂)
    (fun _ => newMap_update H) (fun _ => newMap_analytic H) ε hε

/- A common pair of radii lets either inverse feed directly into either
forward map. The bound is uniform across all four functions. -/

theorem near_energy (hz : z ∈ Tube.near a u r) : ‖z.1‖ < r := by
  obtain ⟨_,⟨x,hx,l,hl,rfl⟩,hd⟩ := mem_thickening_iff.mp hz
  rw [Prod.dist_eq] at hd
  have ht : dist z.1 (x+l).1 < r := (le_max_left _ _).trans_lt hd
  have hz₀ : (x+l).1 = 0 := by
    change π (x+l) = 0
    rw [map_add, core_zero hx, lattice_zero hl, add_zero]
  rwa [hz₀, dist_zero_right] at ht

theorem Chart.restrict (h : Chart a u D R F A g r δ C) {s d M : ℝ}
    (hs : s ≤ r) (hd : d ≤ δ) (hC : 0 < C) (hM : C ≤ M) (hsmall : (C+1)*d ≤ s) :
    Chart a u D R F A g s d M := by
  have hs' : Tube.near a u s ⊆ Tube.near a u r := thickening_mono hs _
  have hd' : Tube.near a u d ⊆ Tube.near a u δ := thickening_mono hd _
  have hm : MapsTo g (Tube.near a u d) (Tube.near a u s) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_thickening_iff.mp hy
    refine mem_thickening_iff.mpr ⟨x,hx,?_⟩
    calc
      dist (g y) x ≤ dist (g y) y + dist y x := dist_triangle _ _ _
      _ ≤ C * ‖y.1‖ + dist y x := add_le_add_left (h.inv_bound (hd' hy)) _
      _ < C*d + d := add_lt_add (mul_lt_mul_of_pos_left (near_energy hy) hC) hxy
      _ ≤ s := by simpa [add_mul] using hsmall
  have hi : Charts.Inverse F g Tube.lattice (Tube.core a u) s d :=
    ⟨h.inj.mono hs', fun _ hx => h.left (hs' hx), fun _ hy => h.right (hd' hy), hm,
     h.analytic.mono hd', fun y hy => h.deck y (hd' hy)⟩
  exact ⟨hi, fun x hx => h.domain x (hs' hx), h.update.mono hs', h.analyticMap.mono hs',
    fun x hx => h.invertible x (hs' hx), fun x hx => h.equivariant x (hs' hx),
    fun x hx => h.fst x (hs' hx), fun x hx => (h.bound x (hs' hx)).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))⟩

/-- Both coordinate systems on a common complex tube. The upper bound ε
on the source radius is arbitrary. -/
theorem simultaneous (H : Divisions a D R c) (ha : 0 < a) (hu : 0 < u)
    (h₁ : 4*u < R) (h₂ : 4*a*u < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, r ≤ ε ∧ ∃ δ > 0, δ ≤ r ∧ ∃ C > 0, ∃ go gn,
      Chart a u D R (oldMap a c) (oldA a c) go r δ C ∧
      Chart a u D R (newMap a c) (newA a c) gn r δ C := by
  obtain ⟨s,hs,hse,d,hd,go,B,hB,ho⟩ := old_inverse H ha hu h₁ h₂ ε hε
  obtain ⟨r,hr,hrs,t,ht,gn,K,hK,hn⟩ := new_inverse H ha hu h₁ h₂ s hs
  let C := max B K
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  let δ := min (min d t) (min r (r/(C+1)))
  have hδ : 0 < δ := lt_min (lt_min hd ht) (lt_min hr (by positivity))
  have hdt : δ ≤ min d t := min_le_left _ _
  have hδr : δ ≤ min r (r/(C+1)) := min_le_right _ _
  have hb : (C+1)*δ ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C+1)).mp (hδr.trans (min_le_right _ _))
  have small (N : ℝ) (hN : N ≤ C) : (N+1)*δ ≤ r :=
    (mul_le_mul_of_nonneg_right (by gcongr : N+1 ≤ C+1) hδ.le).trans hb
  exact ⟨r,hr,hrs.trans hse,δ,hδ,hδr.trans (min_le_left _ _),C,hC,go,gn,
    ho.restrict hrs (hdt.trans (min_le_left _ _)) hB (le_max_left _ _) (small _ (le_max_left _ _)),
    hn.restrict le_rfl (hdt.trans (min_le_right _ _)) hK (le_max_right _ _)
      (small _ (le_max_right _ _))⟩

/- Restriction of the differential to the real fixed-energy slice. The
only input about reality is local compatibility with the given real map. -/

private theorem realPart_state (t : ℝ) (x : PhasePoint 2) :
    Tube.realPart (Tube.realState t x) = x := by
  funext i
  fin_cases i <;> rfl

private def tangent : PhasePoint 2 →L[ℝ] State where
  toFun := Tube.realState 0
  map_add' := by intro x y; ext <;> simp [Tube.realState]
  map_smul' := by intro b x; ext <;> simp [Tube.realState, Complex.real_smul]
  cont := by unfold Tube.realState; fun_prop

private theorem state_deriv (t : ℝ) (x : PhasePoint 2) :
    HasFDerivAt (Tube.realState t) tangent x := by
  have he : Tube.realState t = fun y => tangent y + ((t:ℂ), (0:Point)) := by
    funext y
    change Tube.realState t y = Tube.realState 0 y + _
    simp [Tube.realState]
  rw [he]
  exact tangent.hasFDerivAt.add_const _

variable {t : ℝ} {x : PhasePoint 2} {f : PhasePoint 2 → PhasePoint 2}

/-- A local real restriction of a regular energy-preserving map has a
regular differential on the four-dimensional phase space. -/
theorem real_invertible (ha : AnalyticAt ℂ F (Tube.realState t x))
    (hi : (fderiv ℂ F (Tube.realState t x)).IsInvertible)
    (he : F ∘ Tube.realState t =ᶠ[𝓝 x] Tube.realState t ∘ f) :
    (fderiv ℝ f x).IsInvertible := by
  have hp : Differentiable ℝ Tube.realPart := by
    intro z
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [Tube.realPart] <;> fun_prop
  have hd := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x (state_deriv t x)
  have hf : DifferentiableAt ℝ f x := by
    apply ((hp _).comp x hd.differentiableAt).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change f y = Tube.realPart ((F ∘ Tube.realState t) y)
    rw [hy, Function.comp_apply, realPart_state]
  have eq := (hd.congr_of_eventuallyEq he.symm).unique
    ((state_deriv t (f x)).comp x hf.hasFDerivAt)
  have hinj : Function.Injective (fderiv ℝ f x) := by
    intro v w hv
    have htan : Function.Injective tangent :=
      Function.LeftInverse.injective (g := Tube.realPart) (realPart_state 0)
    apply htan
    have hi' : Function.Injective (fderiv ℂ F (Tube.realState t x)) := by
      obtain ⟨e,he'⟩ := hi
      rw [← he']
      exact e.injective
    apply hi'
    exact (DFunLike.congr_fun eq v).trans
      ((congrArg tangent hv).trans (DFunLike.congr_fun eq w).symm)
  have hsurj := (LinearMap.injective_iff_surjective (f := (fderiv ℝ f x).toLinearMap)).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), rfl⟩

theorem Chart.real_invertible (h : Chart a u D R F A g r δ C)
    (hx : Tube.realState t x ∈ Tube.near a u r)
    (he : F ∘ Tube.realState t =ᶠ[𝓝 x] Tube.realState t ∘ f) :
    (fderiv ℝ f x).IsInvertible :=
  ShiftGen.real_invertible (h.analyticMap _ hx) (h.invertible _ hx) he

theorem Chart.inv_real_invertible (h : Chart a u D R F A g r δ C)
    (hx : Tube.realState t x ∈ Tube.near a u δ)
    (he : g ∘ Tube.realState t =ᶠ[𝓝 x] Tube.realState t ∘ f) :
    (fderiv ℝ f x).IsInvertible :=
  ShiftGen.real_invertible (h.analytic _ hx) (h.inv_invertible hx) he

namespace Chart

variable (h : Chart a u D R F A g r δ C)
include h

theorem invertible_over_real (hz : z ∈ Tube.near a u r) :
    (fderiv ℝ F z).IsInvertible := by
  obtain ⟨e,he⟩ := h.invertible _ hz
  rw [(h.analyticMap _ hz).differentiableAt.fderiv_restrictScalars ℝ, ← he]
  exact ⟨e.restrictScalars ℝ,rfl⟩

theorem inv_invertible_over_real (hz : z ∈ Tube.near a u δ) :
    (fderiv ℝ g z).IsInvertible := by
  obtain ⟨e,he⟩ := h.inv_invertible hz
  rw [(h.analytic _ hz).differentiableAt.fderiv_restrictScalars ℝ, ← he]
  exact ⟨e.restrictScalars ℝ,rfl⟩

theorem inv_displacement_periodic (hz : z ∈ Tube.near a u δ)
    {l : State} (hl : l ∈ Tube.lattice) :
    g (z+l) - (z+l) = g z - z := by
  rw [h.deck z hz l hl, add_sub_add_right_eq_sub]

variable {G B j : State → State} (k : Chart a u D R G B j r δ C)
include k

theorem transition_analytic : AnalyticOnNhd ℂ (G ∘ g) (Tube.near a u δ) :=
  fun _ hx => (k.analyticMap _ (h.maps hx)).comp (h.analytic _ hx)

theorem transition_left : LeftInvOn (F ∘ j) (G ∘ g) (Tube.near a u δ) := by
  intro y hy
  simp only [Function.comp_apply, k.left (h.maps hy), h.right hy]

theorem transition_fst (hz : z ∈ Tube.near a u δ) : (G (g z)).1 = z.1 :=
  (k.fst _ (h.maps hz)).trans (h.inv_fst hz)

theorem transition_deck (hz : z ∈ Tube.near a u δ) {l : State} (hl : l ∈ Tube.lattice) :
    G (g (z+l)) = G (g z) + l := by
  rw [h.deck z hz l hl, k.equivariant _ (h.maps hz) l hl]

theorem transition_invertible (hz : z ∈ Tube.near a u δ) :
    (fderiv ℂ (G ∘ g) z).IsInvertible := by
  rw [fderiv_comp z (k.analyticMap _ (h.maps hz)).differentiableAt
    (h.analytic _ hz).differentiableAt]
  exact (k.invertible _ (h.maps hz)).comp (h.inv_invertible hz)

theorem transition_bound (hz : z ∈ Tube.near a u δ) :
    dist (G (g z)) z ≤ 2 * C * ‖z.1‖ := by
  have hb := k.bound _ (h.maps hz)
  rw [h.inv_fst hz] at hb
  rw [mul_assoc, two_mul]
  exact (dist_triangle _ (g z) _).trans (add_le_add hb (h.inv_bound hz))

end Chart

end Elliptic.ShiftGen
