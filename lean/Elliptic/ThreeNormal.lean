module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Definitions
public import Elliptic.KAM

@[expose] public section
noncomputable section
namespace Elliptic.KAM

open Filter Asymptotics
open scoped Topology

variable {n : ℕ}

/-- The finite Lie transform itself agrees with the action polynomial
through the required order. -/
theorem QuarticBNF.transformed {H : PhasePoint n → ℝ} {ω : Coordinates n} {P : ActionPoly n}
    (h : QuarticBNF H ω P) :
    ∃ χ : PhasePoint n → ℝ, HomogeneousHamiltonian 4 χ ∧
      (fun x => H x + cartesianBracket χ (diagonalQuadratic ω) x - value P (actions x))
        =O[𝓝 0] (fun x => ‖x‖ ^ 5) := by
  obtain ⟨-, -, -, H₄, χ, -, hχ, herr, hbr⟩ := h
  exact ⟨χ, hχ, herr.congr_left fun x => by rw [← hbr x]; ring⟩

/-- Coordinate expansion of the canonical Hamiltonian derivation. -/
theorem cartesianBracket_eq_field (F G : PhasePoint n → ℝ) (x : PhasePoint n) :
    cartesianBracket F G x = fderiv ℝ F x (field G x) := by
  have h : field G x = ∑ i,
      (fderiv ℝ G x (Pi.single i (0, 1)) • (Pi.single i (1, 0) : PhasePoint n) -
       fderiv ℝ G x (Pi.single i (1, 0)) • (Pi.single i (0, 1) : PhasePoint n)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [field]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  rw [h, map_sum]
  unfold cartesianBracket
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul, mul_comm]

theorem fderiv_action (x v : PhasePoint n) (i : Fin n) :
    fderiv ℝ (fun y : PhasePoint n => act (y i)) x v =
      (x i).1 * (v i).1 + (x i).2 * (v i).2 := by
  have c := hasFDerivAt_apply (𝕜 := ℝ) i x
  have d := ((c.fst.pow 2).add (c.snd.pow 2)).mul_const (2 : ℝ)⁻¹
  simp only [Pi.add_apply] at d
  simp only [act, div_eq_mul_inv, d.fderiv]
  simp [smul_eq_mul, nsmul_eq_mul]
  ring

theorem fderiv_diagonalQuadratic (ω : Coordinates n) (x v : PhasePoint n) :
    fderiv ℝ (diagonalQuadratic ω) x v =
      ∑ i, ω i * ((x i).1 * (v i).1 + (x i).2 * (v i).2) := by
  unfold diagonalQuadratic
  rw [fderiv_fun_sum (fun i _ => (analytic_action x i).differentiableAt.const_mul (ω i))]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_const_mul (analytic_action x i).differentiableAt]
  simp [smul_eq_mul, fderiv_action]

theorem field_diagonalQuadratic (ω : Coordinates n) (x : PhasePoint n) (i : Fin n) :
    field (diagonalQuadratic ω) x i = (ω i * (x i).2, -(ω i * (x i).1)) := by
  have hd (u : ℝ × ℝ) :
      fderiv ℝ (diagonalQuadratic ω) x (Pi.single i u) =
        ω i * ((x i).1 * u.1 + (x i).2 * u.2) := by
    rw [fderiv_diagonalQuadratic, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp [field, hd]

namespace HomogeneousHamiltonian
open MvPolynomial

variable {d e : ℕ} {F G : PhasePoint n → ℝ}

theorem q (i : Fin n) : HomogeneousHamiltonian 1 (fun x : PhasePoint n => (x i).1) :=
  ⟨X (i, false), isHomogeneous_X _ _, fun x => by simp [cartesianVars]⟩

theorem p (i : Fin n) : HomogeneousHamiltonian 1 (fun x : PhasePoint n => (x i).2) :=
  ⟨X (i, true), isHomogeneous_X _ _, fun x => by simp [cartesianVars]⟩

theorem add (hf : HomogeneousHamiltonian d F) (hg : HomogeneousHamiltonian d G) :
    HomogeneousHamiltonian d (fun x => F x + G x) := by
  obtain ⟨f, hf, ef⟩ := hf
  obtain ⟨g, hg, eg⟩ := hg
  exact ⟨f + g, hf.add hg, fun x => by rw [map_add, ef, eg]⟩

theorem sub (hf : HomogeneousHamiltonian d F) (hg : HomogeneousHamiltonian d G) :
    HomogeneousHamiltonian d (fun x => F x - G x) := by
  obtain ⟨f, hf, ef⟩ := hf
  obtain ⟨g, hg, eg⟩ := hg
  exact ⟨f - g, hf.sub hg, fun x => by rw [map_sub, ef, eg]⟩

theorem mul (hf : HomogeneousHamiltonian d F) (hg : HomogeneousHamiltonian e G) :
    HomogeneousHamiltonian (d + e) (fun x => F x * G x) := by
  obtain ⟨f, hf, ef⟩ := hf
  obtain ⟨g, hg, eg⟩ := hg
  exact ⟨f * g, hf.mul hg, fun x => by rw [map_mul, ef, eg]⟩

theorem const_mul (hf : HomogeneousHamiltonian d F) (a : ℝ) :
    HomogeneousHamiltonian d (fun x => a * F x) := by
  obtain ⟨f, hf, ef⟩ := hf
  exact ⟨C a * f, hf.C_mul a, fun x => by rw [map_mul, eval_C, ef]⟩

theorem sq (hf : HomogeneousHamiltonian d F) :
    HomogeneousHamiltonian (d * 2) (fun x => F x ^ 2) := by
  obtain ⟨f, hf, ef⟩ := hf
  exact ⟨f ^ 2, hf.pow 2, fun x => by rw [map_pow, ef]⟩

theorem action (i : Fin n) : HomogeneousHamiltonian 2 (fun x : PhasePoint n => act (x i)) := by
  simpa only [act, div_eq_inv_mul] using
    (((q i).sq.add (p i).sq).const_mul (2 : ℝ)⁻¹)

end HomogeneousHamiltonian

namespace ThreeNormal

/-- The active quadratic part, omitting the third frequency. -/
def L (a b : ℝ) (x : PhasePoint 3) : ℝ := a * act (x 0) - b * act (x 1)

/-- The quartic correction to the active linear combination. -/
def M (a w : ℝ) (x : PhasePoint 3) : ℝ := a * |w| * act (x 0) * act (x 2)

/-- Quadratic term in the product of the two factors. -/
def F (x : PhasePoint 3) : ℝ := -2 * ((x 0).1 * (x 0).2 + (x 1).1 * (x 1).2)

def quartic (a b w : ℝ) (x : PhasePoint 3) : ℝ :=
  M a w x + L a b x * F x + L a b x ^ 2

/-- Signed frequencies a and -b give opposite signs in the primitive. -/
def G (a b : ℝ) (x : PhasePoint 3) : ℝ :=
  (2 * a)⁻¹ * ((x 0).1 ^ 2 - (x 0).2 ^ 2) -
  (2 * b)⁻¹ * ((x 1).1 ^ 2 - (x 1).2 ^ 2)

def generator (a b : ℝ) (x : PhasePoint 3) : ℝ := L a b x * G a b x

open HomogeneousHamiltonian in
theorem homogeneous_L (a b : ℝ) : HomogeneousHamiltonian 2 (L a b) :=
  ((action 0).const_mul a).sub ((action 1).const_mul b)

open HomogeneousHamiltonian in
theorem homogeneous_quartic (a b w : ℝ) : HomogeneousHamiltonian 4 (quartic a b w) := by
  have hl := homogeneous_L a b
  have hm : HomogeneousHamiltonian 4 (M a w) :=
    ((action 0).const_mul (a * |w|)).mul (action 2)
  have hf : HomogeneousHamiltonian 2 F :=
    (((q 0).mul (p 0)).add ((q 1).mul (p 1))).const_mul (-2)
  exact (hm.add (hl.mul hf)).add hl.sq

open HomogeneousHamiltonian in
theorem homogeneous_generator (a b : ℝ) : HomogeneousHamiltonian 4 (generator a b) := by
  have hg : HomogeneousHamiltonian 2 (G a b) :=
    ((((q 0).sq).sub (p 0).sq).const_mul (2 * a)⁻¹).sub
      ((((q 1).sq).sub (p 1).sq).const_mul (2 * b)⁻¹)
  exact (homogeneous_L a b).mul hg

theorem d_generator (a b : ℝ) (x v : PhasePoint 3) :
    fderiv ℝ (generator a b) x v =
      L a b x *
        ((2 * a)⁻¹ * (2 * (x 0).1 * (v 0).1 - 2 * (x 0).2 * (v 0).2) -
         (2 * b)⁻¹ * (2 * (x 1).1 * (v 1).1 - 2 * (x 1).2 * (v 1).2)) +
      G a b x *
        (a * ((x 0).1 * (v 0).1 + (x 0).2 * (v 0).2) -
         b * ((x 1).1 * (v 1).1 + (x 1).2 * (v 1).2)) := by
  have h₀ := (analytic_action x 0).differentiableAt.hasFDerivAt
  have h₁ := (analytic_action x 1).differentiableAt.hasFDerivAt
  have hl := (h₀.const_mul a).sub (h₁.const_mul b)
  have u := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have v' := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have hg := (((u.fst.pow 2).sub (u.snd.pow 2)).const_mul (2 * a)⁻¹).sub
    (((v'.fst.pow 2).sub (v'.snd.pow 2)).const_mul (2 * b)⁻¹)
  exact (congrArg (fun D : PhasePoint 3 →L[ℝ] ℝ => D v) (hl.mul hg).fderiv).trans (by
    simp [L, G, fderiv_action, smul_eq_mul, nsmul_eq_mul])

/-- The one quartic Lie generator removes the entire angle-dependent
part of H₄, including both signs of the active frequencies. -/
theorem bracket_generator {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) (x : PhasePoint 3) :
    cartesianBracket (generator a b) (diagonalQuadratic ![a, -b, w]) x =
      -(L a b x * F x) := by
  rw [cartesianBracket_eq_field, d_generator]
  simp [field_diagonalQuadratic, F]
  field_simp
  ring

theorem normalized {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) (x : PhasePoint 3) :
    diagonalQuadratic ![a, -b, w] x + quartic a b w x +
      cartesianBracket (generator a b) (diagonalQuadratic ![a, -b, w]) x =
      value (normalThree a b w) (actions x) := by
  rw [bracket_generator ha hb, value_normalThree]
  simp [diagonalQuadratic, Fin.sum_univ_three, quartic, L, M, actions]
  ring

/-! ### Bounds for the discarded terms -/

/-- Cartesian order at the origin, with estimates uniform in direction. -/
def OrderBound (d : ℕ) (f : PhasePoint n → ℝ) : Prop :=
  f =O[𝓝 0] (fun x => ‖x‖ ^ d)

namespace OrderBound
variable {d e : ℕ} {f g : PhasePoint n → ℝ}

theorem add (hf : OrderBound d f) (hg : OrderBound d g) :
    OrderBound d (fun x => f x + g x) :=
  IsBigO.add hf hg

theorem sub (hf : OrderBound d f) (hg : OrderBound d g) :
    OrderBound d (fun x => f x - g x) :=
  IsBigO.sub hf hg

theorem mul (hf : OrderBound d f) (hg : OrderBound e g) :
    OrderBound (d + e) (fun x => f x * g x) :=
  (IsBigO.mul hf hg).congr_right (fun x => (pow_add ‖x‖ d e).symm)

theorem sq (hf : OrderBound d f) : OrderBound (d * 2) (fun x => f x ^ 2) :=
  (IsBigO.pow hf 2).congr_right (fun x => (pow_mul ‖x‖ d 2).symm)

theorem const_mul (hf : OrderBound d f) (r : ℝ) :
    OrderBound d (fun x => r * f x) :=
  IsBigO.const_mul_left hf r

theorem weaken (hf : OrderBound d f) (hle : e ≤ d) : OrderBound e f := by
  refine IsBigO.trans hf (IsBigO.of_bound' ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : PhasePoint n) one_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  simp only [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_of_le_one (norm_nonneg x) hx.le hle

theorem congr (hf : OrderBound d f) (he : ∀ x, f x = g x) :
    OrderBound d g :=
  IsBigO.congr_left hf he

theorem q (i : Fin n) : OrderBound 1 (fun x : PhasePoint n => (x i).1) :=
  IsBigO.of_bound' (Eventually.of_forall fun x => by
    simpa only [pow_one, norm_norm] using (norm_fst_le (x i)).trans (norm_le_pi_norm x i))

theorem p (i : Fin n) : OrderBound 1 (fun x : PhasePoint n => (x i).2) :=
  IsBigO.of_bound' (Eventually.of_forall fun x => by
    simpa only [pow_one, norm_norm] using (norm_snd_le (x i)).trans (norm_le_pi_norm x i))

theorem action (i : Fin n) : OrderBound 2 (fun x : PhasePoint n => act (x i)) := by
  simpa only [act, div_eq_inv_mul] using
    (((q i).sq.add (p i).sq).const_mul (2 : ℝ)⁻¹)

theorem factor_tail (i : Fin n) : OrderBound 4 (fun x : PhasePoint n =>
    factor (x i) - 1 - (-2 * ((x i).1 * (x i).2))) := by
  have h := action i
  refine ((h.sq.const_mul 2).add (h.mul ((q i).sq.sub (p i).sq))).congr ?_
  intro x
  unfold factor
  ring

theorem factor_sub_one (i : Fin n) : OrderBound 2 (fun x : PhasePoint n => factor (x i) - 1) := by
  have ht := (factor_tail i).weaken (show 2 ≤ 4 by decide)
  refine (ht.add (((q i).mul (p i)).const_mul (-2))).congr ?_
  intro x
  ring

end OrderBound

def B (x : PhasePoint 3) : ℝ := factor (x 0) * factor (x 1)

def D (a b : ℝ) (c : Bool) (x : PhasePoint 3) : ℝ :=
  if c then weight true (a * act (x 0)) (b * act (x 1)) else 1

open OrderBound in
theorem B_tail : OrderBound 4 (fun x => B x - 1 - F x) := by
  refine (((factor_tail 0).add (factor_tail 1)).add
    ((factor_sub_one 0).mul (factor_sub_one 1))).congr ?_
  intro x
  unfold B F
  ring

open OrderBound in
theorem B_sub_one : OrderBound 2 (fun x => B x - 1) := by
  have hf : OrderBound 2 F :=
    (((q 0).mul (p 0)).add ((q 1).mul (p 1))).const_mul (-2)
  refine ((B_tail.weaken (show 2 ≤ 4 by decide)).add hf).congr ?_
  intro x
  ring

theorem D_sub_one (a b : ℝ) (c : Bool) : OrderBound 2 (fun x => D a b c x - 1) := by
  cases c
  · simp only [D, Bool.false_eq_true, ↓reduceIte, sub_self]
    exact isBigO_zero _ _
  · let u : PhasePoint 3 → ℝ := fun x => a * act (x 0) + b * act (x 1)
    have hu : OrderBound 2 u := ((OrderBound.action 0).const_mul a).add
      ((OrderBound.action 1).const_mul b)
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt u 0 := by unfold u act; fun_prop
      simpa [u, act] using hc.tendsto
    have hd : DifferentiableAt ℝ (fun t : ℝ => (1 + t) ^ 7) 0 := by fun_prop
    have h := hd.isBigO_sub.comp_tendsto ht
    simp only [Function.comp_def, add_zero, one_pow, sub_zero] at h
    simp only [D, weight, ↓reduceIte, add_assoc]
    exact h.trans hu

/-- The error splits into four products of respective orders
2 + 4, 4 + 2, 2 + 4 and 4 + 2. -/
theorem remainder_identity (a b w : ℝ) (c : Bool) (x : PhasePoint 3) :
    three a b w c x - (diagonalQuadratic ![a, -b, w] x + quartic a b w x) =
      L a b x * (B x - 1 - F x) + M a w x * (B x - 1) +
      (D a b c x - 1) * (L a b x + M a w x) ^ 2 +
      M a w x * (2 * L a b x + M a w x) := by
  have h : three a b w c x = w * act (x 2) +
      (L a b x + M a w x) * B x + D a b c x * (L a b x + M a w x) ^ 2 := by
    have hL : (1 + |w| * act (x 2)) * (a * act (x 0)) - b * act (x 1) =
        L a b x + M a w x := by unfold L M; ring
    simp only [three, hL, B, D]
  have hq : diagonalQuadratic ![a, -b, w] x = L a b x + w * act (x 2) := by
    simp [diagonalQuadratic, Fin.sum_univ_three, L, sub_eq_add_neg]
  rw [h, hq, quartic]
  ring

/-- The actual Hamiltonian has the indicated fourth-order jet. The error
even vanishes to sixth order, uniformly in direction. -/
theorem remainder (a b w : ℝ) (c : Bool) :
    (fun x => three a b w c x - (diagonalQuadratic ![a, -b, w] x + quartic a b w x))
      =O[𝓝 0] (fun x => ‖x‖ ^ 6) := by
  have hl : OrderBound 2 (L a b) :=
    ((OrderBound.action 0).const_mul a).sub ((OrderBound.action 1).const_mul b)
  have hm : OrderBound 4 (M a w) :=
    ((OrderBound.action 0).const_mul (a * |w|)).mul (OrderBound.action 2)
  have hm' := hm.weaken (show 2 ≤ 4 by decide)
  have h₁ := hl.mul B_tail
  have h₂ := hm.mul B_sub_one
  have h₃ := (D_sub_one a b c).mul (hl.add hm').sq
  have h₄ := hm.mul ((hl.const_mul 2).add hm')
  exact (((h₁.add h₂).add h₃).add h₄).congr fun x => (remainder_identity a b w c x).symm

/-- In particular the initial Hamiltonian has EFK's form (∗). -/
theorem quadratic_part (a b w : ℝ) (c : Bool) :
    (fun x => three a b w c x - diagonalQuadratic ![a, -b, w] x)
      =O[𝓝 0] (fun x => ‖x‖ ^ 3) := by
  have hl : OrderBound 2 (L a b) :=
    ((OrderBound.action 0).const_mul a).sub ((OrderBound.action 1).const_mul b)
  have hm : OrderBound 4 (M a w) :=
    ((OrderBound.action 0).const_mul (a * |w|)).mul (OrderBound.action 2)
  have hf : OrderBound 2 F := (((OrderBound.q 0).mul (OrderBound.p 0)).add
    ((OrderBound.q 1).mul (OrderBound.p 1))).const_mul (-2)
  have hq : OrderBound 4 (quartic a b w) := (hm.add (hl.mul hf)).add hl.sq
  have hr := OrderBound.weaken (remainder a b w c) (by decide : 4 ≤ 6)
  refine ((hr.add hq).weaken (show 3 ≤ 4 by decide)).congr ?_
  intro x
  ring

theorem second_derivative (a b w : ℝ) (u v : Coordinates 3) :
    fderiv ℝ (fun I => fderiv ℝ (value (normalThree a b w)) I v) 0 u =
      (a * |w| * u 0 * v 2 + a * |w| * v 0 * u 2) +
      2 * (a * u 0 - b * u 1) * (a * v 0 - b * v 1) := by
  have x := hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Coordinates 3)
  have y := hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Coordinates 3)
  have z := hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : Coordinates 3)
  have hc := hasFDerivAt_const (𝕜 := ℝ) (a * v 0 - b * v 1 + w * v 2) (0 : Coordinates 3)
  have hm := ((x.const_mul (a * |w|)).mul_const (v 2)).add (z.const_mul (a * |w| * v 0))
  have hl := (((x.const_mul a).sub (y.const_mul b)).const_mul 2).mul_const (a * v 0 - b * v 1)
  simp_rw [derivative_normalThree]
  exact (congrArg (fun D : Coordinates 3 →L[ℝ] ℝ => D u) ((hc.add hm).add hl).fderiv).trans
    (by simp [smul_eq_mul]; ring)

/-- The determinant printed in the paper, for the Hessian of the actual
action polynomial obtained by normalization. -/
theorem det_actionHessian (a b w : ℝ) :
    (actionHessian (normalThree a b w)).det = -2 * b ^ 2 * (a * |w|) ^ 2 := by
  simp [Matrix.det_fin_three, actionHessian, second_derivative, Pi.single_apply]
  ring

end ThreeNormal

/-- The printed quartic Birkhoff normal form in both three-degree
examples. The generator only needs the two active frequencies nonzero. -/
theorem three_quarticBNF {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (w : ℝ) (c : Bool) :
    QuarticBNF (three a b w c) ![a, -b, w] (normalThree a b w) := by
  refine ⟨degree_normalThree a b w, ?_, ?_, ThreeNormal.quartic a b w,
    ThreeNormal.generator a b, ThreeNormal.homogeneous_quartic a b w,
    ThreeNormal.homogeneous_generator a b, ?_, ThreeNormal.normalized ha hb w⟩
  · simp [value_normalThree]
  · intro v
    simp [derivative_normalThree, Fin.sum_univ_three, sub_eq_add_neg]
  · exact ThreeNormal.OrderBound.weaken (ThreeNormal.remainder a b w c) (by decide : 5 ≤ 6)

/-- All inputs for the finite formal quartic case of EFK, with the
action polynomial exhibited explicitly. -/
theorem three_formal_nondegenerate {a b w : ℝ} (c : Bool) (ha : 0 < a) (hb : 0 < b)
    (hnr : Nonresonant ![a, -b, w]) :
    AnalyticAt ℝ (three a b w c) 0 ∧ Nonresonant ![a, -b, w] ∧
      QuarticBNF (three a b w c) ![a, -b, w] (normalThree a b w) ∧
      NoAnnihilator (normalThree a b w) := by
  have hw : w ≠ 0 := by
    intro hw
    have h := hnr ![0, 0, 1] (by simp [Fin.sum_univ_three, hw])
    simpa using congrFun h 2
  exact ⟨analytic_three a b w c 0, hnr, three_quarticBNF ha.ne' hb.ne' w c,
    noAnnihilator_three ha.ne' hb.ne' hw⟩

end Elliptic.KAM
