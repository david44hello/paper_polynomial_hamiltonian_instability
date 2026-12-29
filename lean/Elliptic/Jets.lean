module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Energy

/-!
# Linearization of the Hamiltonian fields at the origin

We compute the mixed second derivatives by differentiating the first derivative
in each fixed direction. In particular, multiplying a Hamiltonian with vanishing
value and differential by a smooth function only scales its Hessian at zero.
-/

@[expose] public section
noncomputable section
namespace Elliptic

variable {n : ℕ} {F G : PhasePoint n → ℝ} {Q R : PhasePoint n → PhasePoint n → ℝ}

/-- A Hamiltonian vanishing to second order with Hessian `Q` at zero. -/
private structure Jet (F : PhasePoint n → ℝ) (Q : PhasePoint n → PhasePoint n → ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  value : F 0 = 0
  critical : fderiv ℝ F 0 = 0
  hessian : ∀ v u, fderiv ℝ (fun x => fderiv ℝ F x u) 0 v = Q v u

private theorem diff_partial (h : ContDiff ℝ 2 F) (u : PhasePoint n) :
    DifferentiableAt ℝ (fun x => fderiv ℝ F x u) 0 := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := h.fderiv_right (by norm_num)
  exact (hd.differentiable_one 0).clm_apply (differentiableAt_const u)

private theorem Jet.add (h : Jet F Q) (k : Jet G R) :
    Jet (fun x => F x + G x) (fun v u => Q v u + R v u) := by
  have hf := h.smooth.differentiable (by norm_num)
  have hg := k.smooth.differentiable (by norm_num)
  refine ⟨h.smooth.add k.smooth, by simp [h.value, k.value], ?_, ?_⟩
  · rw [fderiv_fun_add (hf 0) (hg 0), h.critical, k.critical, add_zero]
  · intro v u
    simp [fderiv_fun_add (hf _) (hg _)]
    rw [fderiv_fun_add (diff_partial h.smooth u) (diff_partial k.smooth u)]
    simp [h.hessian, k.hessian]

private theorem Jet.mulLeft (h : Jet F Q) (hg : ContDiff ℝ 2 G) :
    Jet (fun x => G x * F x) (fun v u => G 0 * Q v u) := by
  have df := h.smooth.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  refine ⟨hg.mul h.smooth, by simp [h.value], ?_, ?_⟩
  · rw [fderiv_fun_mul (dg 0) (df 0), h.value, h.critical]
    simp
  · intro v u
    simp [fderiv_fun_mul (dg _) (df _)]
    have dFu := diff_partial h.smooth u
    have dGu := diff_partial hg u
    rw [(((dg 0).hasFDerivAt.fun_mul dFu.hasFDerivAt).fun_add
      ((df 0).hasFDerivAt.fun_mul dGu.hasFDerivAt)).fderiv]
    simp [h.value, h.critical, h.hessian]

private theorem Jet.sub (h : Jet F Q) (k : Jet G R) :
    Jet (fun x => F x - G x) (fun v u => Q v u - R v u) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    h.add (k.mulLeft (contDiff_const (c := (-1 : ℝ))))

private theorem action_jet (i : Fin n) :
    Jet (fun x : PhasePoint n => act (x i))
      (fun v u => (v i).1 * (u i).1 + (v i).2 * (u i).2) := by
  refine ⟨by unfold act; fun_prop, by simp [act], ?_, ?_⟩
  · ext u
    simp [action_fderiv]
  · intro v u
    simp only [action_fderiv]
    have hp := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ × ℝ) i 0
    rw [((hp.fst.mul_const (u i).1).fun_add (hp.snd.mul_const (u i).2)).fderiv]
    simp [mul_comm]

/-- The active part factors as `(B + C * F) * F`, with multiplier one at zero. -/
private theorem Jet.active {B C : PhasePoint n → ℝ} (h : Jet F Q)
    (hB : ContDiff ℝ 2 B) (hB0 : B 0 = 1) (hC : ContDiff ℝ 2 C) :
    Jet (fun x => F x * B x + C x * F x ^ 2) Q := by
  have eq : (fun x => F x * B x + C x * F x ^ 2) =
      (fun x => (B x + C x * F x) * F x) := by
    funext x
    ring
  rw [eq]
  simpa only [h.value, hB0, mul_zero, add_zero, one_mul] using
    h.mulLeft (hB.add (hC.mul h.smooth))

private theorem Jet.elliptic (h : Jet F Q) (ω : Fin n → ℝ)
    (hQ : ∀ v i, (Q v (Pi.single i (0, 1)), -Q v (Pi.single i (1, 0))) =
      (ω i * (v i).2, -ω i * (v i).1)) : EllipticAtZero F ω := by
  have hd := diff_partial h.smooth
  have df : DifferentiableAt ℝ (field F) 0 := differentiableAt_pi.mpr fun i =>
    (hd (Pi.single i (0, 1))).prodMk (hd (Pi.single i (1, 0))).fun_neg
  refine ⟨?_, df, ?_⟩
  · funext i
    simp [field, h.critical]
  · intro v i
    have eq : fderiv ℝ (fun x => field F x i) 0 v = fderiv ℝ (field F) 0 v i := by
      rw [fderiv_apply df i]
      rfl
    rw [← eq]
    unfold field
    rw [(hd (Pi.single i (0, 1))).fderiv_prodMk (hd (Pi.single i (1, 0))).fun_neg]
    simpa [h.hessian] using hQ v i

/-- The two planar blocks have signed frequencies `a` and `-1` in both versions. -/
theorem two_elliptic (a : ℝ) (complete : Bool) :
    EllipticAtZero (two a complete) ![a, -1] := by
  have hL := ((action_jet (0 : Fin 2)).mulLeft (contDiff_const (c := a))).sub
    (action_jet 1)
  have hB : ContDiff ℝ 2 (fun x : PhasePoint 2 => factor (x 0) * factor (x 1)) := by
    unfold factor act
    fun_prop
  have hC : ContDiff ℝ 2 (fun x : PhasePoint 2 =>
      weight complete (a * act (x 0)) (act (x 1))) := by
    cases complete <;> simp [weight, act] <;> fun_prop
  apply (hL.active hB (by simp [factor, act]) hC).elliptic
  intro v i
  fin_cases i <;> simp

/-- The third action contributes its signed frequency `w`. Its occurrence in
the coefficient of the first action leaves that block unchanged at zero. -/
theorem three_elliptic (a b w : ℝ) (complete : Bool) :
    EllipticAtZero (three a b w complete) ![a, -b, w] := by
  have hs : ContDiff ℝ 2 (fun x : PhasePoint 3 => 1 + |w| * act (x 2)) := by
    unfold act
    fun_prop
  have hu := (action_jet (0 : Fin 3)).mulLeft (contDiff_const (c := a))
  have hv := (action_jet (1 : Fin 3)).mulLeft (contDiff_const (c := b))
  have hw := (action_jet (2 : Fin 3)).mulLeft (contDiff_const (c := w))
  have hL := (hu.mulLeft hs).sub hv
  have hB : ContDiff ℝ 2 (fun x : PhasePoint 3 => factor (x 0) * factor (x 1)) := by
    unfold factor act
    fun_prop
  have hC : ContDiff ℝ 2 (fun x : PhasePoint 3 =>
      if complete then weight true (a * act (x 0)) (b * act (x 1)) else 1) := by
    cases complete <;> simp [weight, act] <;> fun_prop
  have h := hw.add (hL.active hB (by simp [factor, act]) hC)
  unfold three
  simp only [add_assoc]
  apply h.elliptic
  intro v i
  fin_cases i <;> simp [act]

end Elliptic
