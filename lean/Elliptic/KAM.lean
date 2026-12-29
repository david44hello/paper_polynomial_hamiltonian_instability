module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Definitions

@[expose] public section
noncomputable section
namespace Elliptic.KAM

open Filter MeasureTheory Asymptotics
open scoped Topology

variable {n : ℕ}

/-- A germ of a real analytic canonical change tangent to the identity.
The derivative at zero ensures local invertibility. -/
structure CanonicalChange (Φ : PhasePoint n → PhasePoint n) : Prop where
  analytic : AnalyticAt ℝ Φ 0
  fixed : Φ 0 = 0
  tangent : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) 0
  canonical : ∀ᶠ x in 𝓝 0, ∀ u v,
    symplectic (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = symplectic u v

/-- Order m in actions means order 2m in Cartesian variables. -/
def NormalizingChart (H : PhasePoint n → ℝ) (m : ℕ) (P : ActionPoly n)
    (Φ : PhasePoint n → PhasePoint n) : Prop :=
  CanonicalChange Φ ∧
    (fun x => H (Φ x) - value P (actions x)) =O[𝓝 0] (fun x => ‖x‖ ^ (2 * m + 1))

/-- Vanishing identically as a polynomial is tested on all real action
vectors. This is the derivative of the action polynomial, not its Hessian. -/
def NoAnnihilator (P : ActionPoly n) : Prop :=
  ∀ v : Coordinates n, (∀ I, fderiv ℝ (value P) I v = 0) → v = 0

/-- A finite witness to Rüssmann nondegeneracy. The degree bound prevents
adding higher order terms invisible to the chart. The fixed point,
tangent and linear term conditions give EFK's quadratic part (∗). -/
def FiniteNondegenerate (H : PhasePoint n → ℝ) (ω : Coordinates n) : Prop :=
  ∃ (m : ℕ) (P : ActionPoly n), 0 < m ∧ P.totalDegree ≤ m ∧
    value P 0 = 0 ∧ (∀ v, fderiv ℝ (value P) 0 v = ∑ i, ω i * v i) ∧
    (∃ Φ, NormalizingChart H m P Φ) ∧ NoAnnihilator P

section Polynomials
open MvPolynomial

def delta (complete : Bool) : ℝ := if complete then 1 else 0

/-- Two actions, including the sextic term in phase coordinates. -/
def normalTwo (a : ℝ) (complete : Bool) : ActionPoly 2 :=
  let L := C a * X 0 - X 1
  L + C (delta complete) * L ^ 2 + L ^ 2 *
    (C (-2) * (X 0 * C a⁻¹ - X 1) + C (7 * delta complete) * (C a * X 0 + X 1))

/-- Three actions through quartic order, common to both variants. -/
def normalThree (a b w : ℝ) : ActionPoly 3 :=
  C a * X 0 - C b * X 1 + C w * X 2 +
    C (a * |w|) * X 0 * X 2 + (C a * X 0 - C b * X 1) ^ 2

theorem value_normalTwo (a : ℝ) (c : Bool) (I : Coordinates 2) :
    value (normalTwo a c) I =
      (a * I 0 - I 1) + delta c * (a * I 0 - I 1) ^ 2 +
      (a * I 0 - I 1) ^ 2 * (-2 * (I 0 / a - I 1) + 7 * delta c * (a * I 0 + I 1)) := by
  simp [normalTwo, value, div_eq_mul_inv]

theorem value_normalThree (a b w : ℝ) (I : Coordinates 3) :
    value (normalThree a b w) I =
      a * I 0 - b * I 1 + w * I 2 + a * |w| * I 0 * I 2 +
      (a * I 0 - b * I 1) ^ 2 := by
  simp [normalThree, value]

end Polynomials

attribute [local fun_prop] analyticAt_fst analyticAt_snd

@[local fun_prop] theorem analytic_act (x : ℝ × ℝ) : AnalyticAt ℝ act x := by
  unfold act
  fun_prop (disch := norm_num)

@[local fun_prop] theorem analytic_factor (x : ℝ × ℝ) : AnalyticAt ℝ factor x := by
  unfold factor
  fun_prop

theorem analytic_coord (x : PhasePoint n) (i : Fin n) :
    AnalyticAt ℝ (fun y : PhasePoint n => y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x

theorem analytic_action (x : PhasePoint n) (i : Fin n) :
    AnalyticAt ℝ (fun y : PhasePoint n => act (y i)) x :=
  (analytic_act _).comp (analytic_coord x i)

theorem analytic_factor_coord (x : PhasePoint n) (i : Fin n) :
    AnalyticAt ℝ (fun y : PhasePoint n => factor (y i)) x :=
  (analytic_factor _).comp (analytic_coord x i)

theorem analytic_two (a : ℝ) (c : Bool) (x : PhasePoint 2) :
    AnalyticAt ℝ (two a c) x := by
  have u := (analyticAt_const (v := a)).mul (analytic_action x 0)
  have v := analytic_action x 1
  have l := u.sub v
  have f := (analytic_factor_coord x 0).mul (analytic_factor_coord x 1)
  have d := (((analyticAt_const (v := (1 : ℝ))).add u).add v).pow 7
  cases c
  · exact (l.mul f).add ((analyticAt_const (v := (0 : ℝ))).mul (l.pow 2))
  · exact (l.mul f).add (d.mul (l.pow 2))

theorem analytic_three (a b w : ℝ) (c : Bool) (x : PhasePoint 3) :
    AnalyticAt ℝ (three a b w c) x := by
  have u := (analyticAt_const (v := a)).mul (analytic_action x 0)
  have v := (analyticAt_const (v := b)).mul (analytic_action x 1)
  have z := analytic_action x 2
  have s := (analyticAt_const (v := |w|)).mul z
  have e := analyticAt_const (𝕜 := ℝ) (x := x) (v := (1 : ℝ))
  have l := ((e.add s).mul u).sub v
  have f := (analytic_factor_coord x 0).mul (analytic_factor_coord x 1)
  have h := ((analyticAt_const (v := w)).mul z).add (l.mul f)
  cases c
  · exact h.add (e.mul (l.pow 2))
  · exact h.add ((((e.add u).add v).pow 7).mul (l.pow 2))

section Degrees
open MvPolynomial

theorem degree_normalTwo (a : ℝ) (c : Bool) : (normalTwo a c).totalDegree ≤ 3 := by
  have hl : (C a * X (0 : Fin 2) - X 1).totalDegree ≤ 1 := by
    refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) ?_) <;> simp
  have hs := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 hl)
  unfold normalTwo
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · refine (totalDegree_add ..).trans (max_le (hl.trans (by decide)) ?_)
    exact (totalDegree_mul ..).trans (by rw [totalDegree_C, zero_add]; exact hs.trans (by decide))
  · refine (totalDegree_mul ..).trans (Nat.add_le_add hs (show _ ≤ 1 from ?_))
    refine (totalDegree_add ..).trans (max_le ?_ ?_)
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans ?_) ?_) <;> simp
    · refine (totalDegree_mul ..).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans ?_) ?_) <;> simp

theorem degree_normalThree (a b w : ℝ) : (normalThree a b w).totalDegree ≤ 2 := by
  have hl : (C a * X (0 : Fin 3) - C b * X 1).totalDegree ≤ 1 := by
    refine (totalDegree_sub ..).trans
      (max_le ((totalDegree_mul ..).trans ?_) ((totalDegree_mul ..).trans ?_)) <;> simp
  unfold normalThree
  refine (totalDegree_add ..).trans
    (max_le ?_ ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hl)))
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · refine (totalDegree_add ..).trans (max_le (hl.trans (by decide))
      ((totalDegree_mul ..).trans ?_))
    simp
  · refine (totalDegree_mul ..).trans (Nat.add_le_add
      (show _ ≤ 1 from (totalDegree_mul ..).trans ?_) (show _ ≤ 1 from ?_)) <;>
        simp only [totalDegree_C, totalDegree_X, zero_add, le_refl]

end Degrees

theorem derivative_normalTwo (a : ℝ) (c : Bool) (I v : Coordinates 2) :
    fderiv ℝ (value (normalTwo a c)) I v =
      let L := fun J : Coordinates 2 => a * J 0 - J 1
      let M := fun J : Coordinates 2 => -2 * (J 0 / a - J 1) + 7 * delta c * (a * J 0 + J 1)
      L v + delta c * (2 * L I * L v) + (L I ^ 2 * M v + M I * (2 * L I * L v)) := by
  have x := hasFDerivAt_apply (𝕜 := ℝ) 0 I
  have y := hasFDerivAt_apply (𝕜 := ℝ) 1 I
  have l := (x.const_mul a).sub y
  have m := (((x.mul_const a⁻¹).sub y).const_mul (-2)).add
    (((x.const_mul a).add y).const_mul (7 * delta c))
  have d := (l.add ((l.pow 2).const_mul (delta c))).add ((l.pow 2).mul m)
  rw [show value (normalTwo a c) = _ from funext (value_normalTwo a c)]
  simp only [div_eq_mul_inv]
  exact (congrArg (fun D : Coordinates 2 →L[ℝ] ℝ => D v) d.fderiv).trans (by
    simp [smul_eq_mul, Pi.add_apply, Pi.sub_apply, nsmul_eq_mul]; ring)

theorem derivative_normalThree (a b w : ℝ) (I v : Coordinates 3) :
    fderiv ℝ (value (normalThree a b w)) I v =
      a * v 0 - b * v 1 + w * v 2 + (a * |w| * I 0 * v 2 + a * |w| * v 0 * I 2) +
      2 * (a * I 0 - b * I 1) * (a * v 0 - b * v 1) := by
  have x := hasFDerivAt_apply (𝕜 := ℝ) 0 I
  have y := hasFDerivAt_apply (𝕜 := ℝ) 1 I
  have z := hasFDerivAt_apply (𝕜 := ℝ) 2 I
  have l := (x.const_mul a).sub (y.const_mul b)
  have d := ((l.add (z.const_mul w)).add ((x.const_mul (a * |w|)).mul z)).add (l.pow 2)
  rw [show value (normalThree a b w) = _ from funext (value_normalThree a b w)]
  exact (congrArg (fun D : Coordinates 3 →L[ℝ] ℝ => D v) d.fderiv).trans (by
    simp [smul_eq_mul, Pi.sub_apply, nsmul_eq_mul]; ring)

/-- The constant frequency and the independent linear form in the
sextic term already detect every direction. -/
theorem noAnnihilator_two {a : ℝ} (c : Bool) (ha : a ≠ 0)
    (hdet : (1 + 7 * delta c) * a ^ 2 ≠ 1) : NoAnnihilator (normalTwo a c) := by
  intro v hv
  have hl : a * v 0 - v 1 = 0 := by
    simpa [derivative_normalTwo] using hv 0
  have hm : -2 * (v 0 / a - v 1) + 7 * delta c * (a * v 0 + v 1) = 0 := by
    simpa [derivative_normalTwo, hl] using hv ![0, -1]
  have hv₁ := (sub_eq_zero.mp hl).symm
  rw [hv₁] at hm
  have hz : ((1 + 7 * delta c) * a ^ 2 - 1) * v 0 = 0 := by
    field_simp [ha] at hm
    linear_combination hm / 2
  have hv₀ := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hdet)
  funext i
  fin_cases i <;> simp [hv₁, hv₀]

/-- Evaluate the frequency in the third and second action directions,
then use its constant term. -/
theorem noAnnihilator_three {a b w : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) :
    NoAnnihilator (normalThree a b w) := by
  intro v hv
  have h := hv 0
  have h₃ := hv ![0, 0, 1]
  have h₂ := hv ![0, 1, 0]
  simp [derivative_normalThree] at h h₂ h₃
  have hv₀ : v 0 = 0 := by
    apply (mul_eq_zero.mp (show a * |w| * v 0 = 0 from by linear_combination h₃ - h)).resolve_left
    exact mul_ne_zero ha (abs_ne_zero.mpr hw)
  have hv₁ : v 1 = 0 := by
    rw [hv₀] at h₂ h
    have hz : b ^ 2 * v 1 = 0 := by linear_combination (h₂ - h) / 2
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have hv₂ : v 2 = 0 := by
    have hz : w * v 2 = 0 := by simpa [hv₀, hv₁] using h
    exact (mul_eq_zero.mp hz).resolve_left hw
  funext i
  fin_cases i <;> simp [hv₀, hv₁, hv₂]

theorem finite_two {a : ℝ} {c : Bool} (ha : a ≠ 0)
    (hdet : (1 + 7 * delta c) * a ^ 2 ≠ 1)
    (hchart : ∃ Φ, NormalizingChart (two a c) 3 (normalTwo a c) Φ) :
    FiniteNondegenerate (two a c) ![a, -1] := by
  refine ⟨3, normalTwo a c, by decide, degree_normalTwo a c, ?_, ?_, hchart,
    noAnnihilator_two c ha hdet⟩
  · simp [value_normalTwo]
  · intro v
    simp [derivative_normalTwo, Fin.sum_univ_two, sub_eq_add_neg]

theorem finite_three {a b w : ℝ} {c : Bool} (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0)
    (hchart : ∃ Φ, NormalizingChart (three a b w c) 2 (normalThree a b w) Φ) :
    FiniteNondegenerate (three a b w c) ![a, -b, w] := by
  refine ⟨2, normalThree a b w, by decide, degree_normalThree a b w, ?_, ?_, hchart,
    noAnnihilator_three ha hb hw⟩
  · simp [value_normalThree]
  · intro v
    simp [derivative_normalThree, Fin.sum_univ_three, sub_eq_add_neg]

theorem nonresonant_two {a : ℝ} (ha : Irrational a) : Nonresonant ![a, -1] := by
  intro k h
  simp [Fin.sum_univ_two] at h
  have h₀ : k 0 = 0 := by
    by_contra hk
    apply ha.ne_rational (k 1) (k 0)
    apply (eq_div_iff (by exact_mod_cast hk : (k 0 : ℝ) ≠ 0)).mpr
    linarith
  have h₁ : k 1 = 0 := by simpa [h₀] using h
  funext i
  fin_cases i <;> simp [h₀, h₁]

/-- If d a² = 1, the approximation would make the absolute value of the
nonzero integer q² - d p² strictly less than one. -/
theorem exceptional_ne_reciprocal_square {a : ℝ} (ha : 0 < a)
    (hnr : Nonresonant ![a, -1]) (he : Exceptional a) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * a ^ 2 ≠ 1 := by
  intro hda
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let D := (d : ℝ) * (2 * a + 1)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨q, -, hq, p, hp⟩ := he D hD 1
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsmall : |(q : ℝ) * a - p| < 1 :=
    hp.trans (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hD)
      (by positivity)))
  have hbound : (d : ℝ) * |(q : ℝ) * a + p| ≤ Real.exp (D * q) := by
    have hu : |(q : ℝ) * a + p| ≤ (2 * a + 1) * q := by
      rcases abs_lt.mp hsmall with ⟨h₁, h₂⟩
      exact abs_le.mpr (by constructor <;> nlinarith [show 0 < (q : ℝ) * a by positivity])
    have hl := mul_le_mul_of_nonneg_left hu hd'.le
    unfold D
    rw [← mul_assoc] at hl
    exact hl.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have hne (r : ℤ) : (q : ℝ) * a - (r : ℝ) ≠ 0 := by
    intro hr
    have hh := hnr ![(q : ℤ), r] (by simp [Fin.sum_univ_two]; linarith)
    have hz : (q : ℤ) = 0 := congrFun hh 0
    omega
  have heq : (q : ℝ) ^ 2 - d * (p : ℝ) ^ 2 =
      (q * a - p) * (d * (q * a + p)) := by
    linear_combination -(q : ℝ)^2 * hda
  have hn : (q : ℝ)^2 - d * (p : ℝ)^2 ≠ 0 := by
    rw [heq]
    exact mul_ne_zero (hne p) (mul_ne_zero hd'.ne' (by simpa using hne (-p)))
  have hnz : (q : ℤ)^2 - d * p^2 ≠ 0 := by exact_mod_cast hn
  have hlow : (1 : ℝ) ≤ |(q : ℝ)^2 - d * (p : ℝ)^2| := by
    have hi : (1 : ℤ) ≤ |(q : ℤ)^2 - d * p^2| := Int.add_one_le_iff.mpr (abs_pos.mpr hnz)
    exact_mod_cast hi
  rw [heq, abs_mul, abs_mul, abs_of_pos hd'] at hlow
  rw [neg_mul, Real.exp_neg, ← one_div] at hp
  exact (not_lt.mpr (hlow.trans (mul_le_mul_of_nonneg_left hbound (abs_nonneg _))))
    ((lt_div_iff₀ (Real.exp_pos _)).mp hp)

theorem exceptional_det {a : ℝ} (c : Bool) (ha : 0 < a) (hnr : Nonresonant ![a, -1])
    (he : Exceptional a) : (1 + 7 * delta c) * a ^ 2 ≠ 1 := by
  cases c
  · simpa [delta] using exceptional_ne_reciprocal_square ha hnr he (d := 1) (by decide)
  · norm_num [delta]
    simpa using exceptional_ne_reciprocal_square ha hnr he (d := 8) (by decide)

/-- In the definition of a quasiperiodic torus the explicit
nonresonance clause follows from the small divisor estimate. -/
theorem Diophantine.nonresonant {ω : Coordinates n} (h : Diophantine ω) :
    Nonresonant ω := by
  obtain ⟨κ, τ, hκ, -, h⟩ := h
  intro k hk
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! heq
    exact hne (funext heq)
  have hsum : 0 < ∑ j, |(k j : ℝ)| :=
    Finset.sum_pos' (fun j _ => abs_nonneg _)
      ⟨i, Finset.mem_univ i, abs_pos.mpr (by exact_mod_cast hi)⟩
  have hle := h k hne
  rw [hk, abs_zero] at hle
  exact (not_lt_of_ge hle) (div_pos hκ (Real.rpow_pos_of_pos hsum τ))

theorem AnalyticTorusLift.periodic {K : Coordinates n → PhasePoint n} (h : AnalyticTorusLift K)
    (θ : Coordinates n) (k : Fin n → ℤ) :
    K (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = K θ :=
  (h.fibers _ _).mpr ⟨k, fun i => by simp⟩

abbrev Torus (d : ℕ) := Fin d → Real.Angle

def project (θ : Coordinates n) : Torus n := fun i => θ i

/-- The fiber condition on the lift is precisely injectivity on the
quotient. In particular, the parametrization does not wrap multiple times. -/
theorem AnalyticTorusLift.eq_iff {K : Coordinates n → PhasePoint n} (h : AnalyticTorusLift K)
    (θ φ : Coordinates n) : K θ = K φ ↔ project θ = project φ := by
  rw [h.fibers]
  constructor
  · rintro ⟨k, hk⟩
    funext i
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨k i, hk i⟩
  · intro he
    choose k hk using fun i =>
      Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
        (show (θ i : Real.Angle) = (φ i : Real.Angle) from congrFun he i)
    exact ⟨k, hk⟩

theorem project_quotient : IsOpenQuotientMap (project (n := n)) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : Real.Angle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (2 * Real.pi))
  exact IsOpenQuotientMap.piMap (f := fun _ : Fin n => fun x : ℝ => (x : Real.Angle))
    (fun _ => h)

/-- The periodic analytic immersion really does come from a closed
embedding of the compact torus. -/
theorem AnalyticTorusLift.embedding {K : Coordinates n → PhasePoint n} (h : AnalyticTorusLift K) :
    ∃ f : Torus n → PhasePoint n, Topology.IsClosedEmbedding f ∧ f ∘ project = K := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have q := project_quotient (n := n)
  let f := K ∘ Function.surjInv q.surjective
  have he : f ∘ project = K :=
    funext fun θ => (h.eq_iff _ _).mpr (Function.surjInv_eq q.surjective (project θ))
  have hc : Continuous f := by
    rw [← q.continuous_comp_iff, he]
    exact continuous_iff_continuousAt.mpr fun θ => (h.analytic θ).continuousAt
  refine ⟨f, hc.isClosedEmbedding ?_, he⟩
  intro x y hxy
  have e := (h.eq_iff (Function.surjInv q.surjective x)
    (Function.surjInv q.surjective y)).mp hxy
  simpa only [Function.surjInv_eq] using e

/-- The change has an actual two-sided local analytic inverse. -/
theorem CanonicalChange.local_inverse {Φ : PhasePoint n → PhasePoint n} (h : CanonicalChange Φ) :
    ∃ Ψ : PhasePoint n → PhasePoint n, AnalyticAt ℝ Ψ 0 ∧
      (∀ᶠ x in 𝓝 0, Ψ (Φ x) = x) ∧ (∀ᶠ y in 𝓝 0, Φ (Ψ y) = y) := by
  let e := ContinuousLinearEquiv.refl ℝ (PhasePoint n)
  have hd : HasStrictFDerivAt Φ (e : PhasePoint n →L[ℝ] PhasePoint n) 0 := by
    have ht := h.analytic.hasStrictFDerivAt
    rw [h.tangent.fderiv] at ht
    exact ht
  refine ⟨hd.localInverse Φ e 0, ?_, hd.eventually_left_inverse, ?_⟩
  · have hi : AnalyticAt ℝ (hd.localInverse Φ e 0) (Φ 0) :=
      (hd.toOpenPartialHomeomorph Φ).analyticAt_symm' (i := e)
        hd.mem_toOpenPartialHomeomorph_source h.analytic h.tangent.fderiv
    simpa only [h.fixed] using hi
  · simpa only [h.fixed] using hd.eventually_right_inverse

open scoped ENNReal

/-- In particular the usual relative volume converges to one. -/
theorem DensityOneAtZero.ratio {S : Set (PhasePoint n)} (h : DensityOneAtZero S) :
    Tendsto (fun r : ℝ => volume (Metric.ball 0 r ∩ S) / volume (Metric.ball (0 : PhasePoint n) r))
      (𝓝[>] 0) (𝓝 1) := by
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    apply tsub_le_iff_right.mpr
    rw [← ENNReal.add_div]
    have hb := Metric.measure_ball_pos volume (0 : PhasePoint n) hr
    exact (ENNReal.div_self hb.ne' measure_ball_lt_top.ne).symm.le.trans
      (ENNReal.div_le_div_right (measure_le_inter_add_sdiff _ _ _) _)
  · exact Eventually.of_forall fun _ =>
      (ENNReal.div_le_div_right (measure_mono Set.inter_subset_left) _).trans
        ENNReal.div_self_le_one

theorem DensityOneAtZero.positive {S : Set (PhasePoint n)} (h : DensityOneAtZero S) :
    0 < volume S := by
  by_contra! hn
  obtain ⟨r, hr⟩ := (h.ratio.eventually (lt_mem_nhds zero_lt_one)).exists
  have hz : volume (Metric.ball 0 r ∩ S) = 0 :=
    measure_mono_null Set.inter_subset_right (nonpos_iff_eq_zero.mp hn)
  simp [hz] at hr

theorem KAMStable.positive {H : PhasePoint n → ℝ} (h : KAMStable H)
    {U : Set (PhasePoint n)} (hU : U ∈ 𝓝 0) : 0 < volume (torusUnion H U) :=
  (h U hU).positive

/-- Every integrable model written exactly in actions has the identity
as a canonical chart. -/
theorem model_chart (m : ℕ) (P : ActionPoly n) :
    NormalizingChart (fun x => value P (actions x)) m P id := by
  refine ⟨⟨analyticAt_id, rfl, hasFDerivAt_id _, ?_⟩, ?_⟩
  · exact Eventually.of_forall fun x u v => by simp
  · simp only [id_eq, sub_self]
    exact isBigO_zero _ _

/-! ### A direct example, independent of the external theorem -/

namespace Oscillator

def energy (x : PhasePoint 1) : ℝ := act (x 0)

def circle (r : ℝ) (θ : Coordinates 1) : PhasePoint 1 :=
  fun _ => (r * Real.cos (θ 0), -r * Real.sin (θ 0))

theorem field_energy (x : PhasePoint 1) (i : Fin 1) :
    field energy x i = ((x 0).2, -(x 0).1) := by
  have c := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have d := ((c.fst.pow 2).add (c.snd.pow 2)).mul_const (2 : ℝ)⁻¹
  fin_cases i
  unfold field energy act
  simp only [div_eq_mul_inv]
  simp only [Pi.add_apply] at d
  rw [d.fderiv]
  simp [smul_eq_mul, nsmul_eq_mul]

theorem analytic_circle (r : ℝ) (θ : Coordinates 1) : AnalyticAt ℝ (circle r) θ := by
  have hc : AnalyticAt ℝ (fun t : Coordinates 1 => t 0) θ :=
    (ContinuousLinearMap.proj (R := ℝ) 0).analyticAt θ
  have x := (analyticAt_const (v := r)).mul (Real.analyticAt_cos.comp hc)
  have y := (analyticAt_const (v := -r)).mul (Real.analyticAt_sin.comp hc)
  exact AnalyticAt.pi (f := fun _ : Fin 1 => fun t : Coordinates 1 =>
    (r * Real.cos (t 0), -r * Real.sin (t 0))) (fun _ => x.prod y)

theorem derivative_circle (r : ℝ) (θ v : Coordinates 1) (i : Fin 1) :
    fderiv ℝ (circle r) θ v i =
      (-r * Real.sin (θ 0) * v 0, -r * Real.cos (θ 0) * v 0) := by
  have c := hasFDerivAt_apply (𝕜 := ℝ) 0 θ
  have d := (c.cos.const_mul r).prodMk (c.sin.const_mul (-r))
  have he := fderiv_apply (analytic_circle r θ).differentiableAt i
  change ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (circle r) θ)) v = _
  rw [← he]
  exact (congrArg (fun D : Coordinates 1 →L[ℝ] (ℝ × ℝ) => D v) d.fderiv).trans
    (by simp [smul_eq_mul, mul_assoc])

theorem lift {r : ℝ} (hr : r ≠ 0) : AnalyticTorusLift (circle r) := by
  refine ⟨analytic_circle r, ?_, ?_, ?_⟩
  · intro θ φ
    constructor
    · intro h
      have hc : Real.cos (θ 0) = Real.cos (φ 0) :=
        mul_left_cancel₀ hr (congrArg Prod.fst (congrFun h 0))
      have hs : Real.sin (θ 0) = Real.sin (φ 0) :=
        mul_left_cancel₀ (neg_ne_zero.mpr hr) (congrArg Prod.snd (congrFun h 0))
      have he : Real.cos (θ 0 - φ 0) = 1 := by
        rw [Real.cos_sub, hc, hs]
        nlinarith [Real.sin_sq_add_cos_sq (φ 0)]
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp he
      refine ⟨fun _ => k, fun i => ?_⟩
      fin_cases i
      exact hk.symm.trans (mul_comm _ _)
    · rintro ⟨k, hk⟩
      have hh : θ 0 = φ 0 + k 0 * (2 * Real.pi) := by linarith [hk 0]
      funext i
      simp only [circle, hh, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · intro θ u v h
    have he := congrFun h 0
    simp only [derivative_circle, Prod.mk.injEq] at he
    funext i
    fin_cases i
    by_cases hs : Real.sin (θ 0) = 0
    · have hc : Real.cos (θ 0) ≠ 0 := by
        intro hc
        simpa [hs, hc] using Real.sin_sq_add_cos_sq (θ 0)
      exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hr) hc) he.2
    · exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hr) hs) he.1
  · intro θ u v
    simp [symplectic, derivative_circle]
    ring

theorem diophantine_one : Diophantine (1 : Coordinates 1) := by
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  intro k hk
  have h : k 0 ≠ 0 := by
    intro he
    apply hk
    funext i
    fin_cases i
    exact he
  have hi : (1 : ℤ) ≤ |k 0| := Int.add_one_le_iff.mpr (abs_pos.mpr h)
  have h' : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast hi
  simpa using (inv_le_one_of_one_le₀ h').trans h'

theorem torus {r : ℝ} (hr : r ≠ 0) : IsKAMTorus energy (circle r) := by
  refine ⟨lift hr, 1, diophantine_one.nonresonant, diophantine_one, ?_⟩
  intro θ t
  have hl : HasDerivAt (fun s : ℝ => θ + s • (1 : Coordinates 1)) (1 : Coordinates 1) t := by
    simpa using ((hasDerivAt_id' t).smul_const (1 : Coordinates 1)).const_add θ
  have hd := (analytic_circle r (θ + t • 1)).differentiableAt.hasFDerivAt
  have he : fderiv ℝ (circle r) (θ + t • 1) 1 = field energy (circle r (θ + t • 1)) := by
    funext i
    rw [field_energy, derivative_circle]
    simp [circle]
  rw [← he]
  exact hd.comp_hasDerivAt t hl

def point (x : PhasePoint 1) : ℂ :=
  ((x 0).1 : ℂ) - ((x 0).2 : ℂ) * Complex.I

theorem polar (x : PhasePoint 1) :
    circle ‖point x‖ (fun _ => (point x).arg) = x := by
  funext i
  fin_cases i
  simp only [circle, neg_mul, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  simp [point]

theorem norm_circle (r : ℝ) (hr : 0 ≤ r) (θ : Coordinates 1) :
    ‖circle r θ‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  simp only [circle, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hr]
  exact max_le (mul_le_of_le_one_right hr (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right hr (Real.abs_sin_le_one _))

/-- Every nonzero point sufficiently near zero lies on a full circle
inside the prescribed neighborhood. -/
theorem covered {U : Set (PhasePoint 1)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 (0 : PhasePoint 1), x ≠ 0 → x ∈ torusUnion energy U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hc : Continuous (fun x : PhasePoint 1 => ‖point x‖) := by
    unfold point
    fun_prop
  have hz : ‖point 0‖ < ε := by simpa [point] using hε
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hz)] with x hx
  intro hne
  have hn : ‖point x‖ ≠ 0 := by
    intro h
    apply hne
    rw [← polar x, h]
    funext i
    simp [circle]
  refine ⟨circle ‖point x‖, torus hn, ?_, _, polar x⟩
  rintro y ⟨θ, rfl⟩
  apply hsub
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_circle _ (norm_nonneg _) θ).trans_lt hx

/-- Unconditional KAM stability, proved directly without an EFK input. -/
theorem stable : KAMStable energy := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp (covered hU)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε)] with r hr
  have hs : Metric.ball (0 : PhasePoint 1) r \ torusUnion energy U ⊆ {0} := by
    rintro x ⟨hx, hnt⟩
    by_contra hn
    exact hnt (hsub (lt_trans (Metric.mem_ball.mp hx) hr) hn)
  let _ : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hzero : volume ({0} : Set (PhasePoint 1)) = 0 := measure_singleton _
  rw [measure_mono_null hs hzero, ENNReal.zero_div]

/-- The same example also realizes every dynamical and jet hypothesis
in the finite-order statement of EFK. -/
theorem efk_hypotheses :
    AnalyticAt ℝ energy 0 ∧ Nonresonant (1 : Coordinates 1) ∧
      FiniteNondegenerate energy 1 := by
  refine ⟨analytic_action _ _, diophantine_one.nonresonant,
    1, MvPolynomial.X 0, by decide, by simp, ?_, ?_, ⟨id, ?_⟩, ?_⟩
  · simp [value]
  · intro v
    simp only [show value (MvPolynomial.X (0 : Fin 1)) = (fun I : Coordinates 1 => I 0)
      from by funext I; simp [value]]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Coordinates 1)).fderiv]
    simp
  · have hfun : energy = fun x => value (MvPolynomial.X 0) (actions x) := by
      funext x
      simp [energy, value, actions]
    rw [hfun]
    exact model_chart _ _
  · intro v h
    have hv := h 0
    rw [show value (MvPolynomial.X (0 : Fin 1)) = (fun I : Coordinates 1 => I 0)
      from by funext I; simp [value],
      (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Coordinates 1)).fderiv] at hv
    funext i
    fin_cases i
    exact hv

end Oscillator

end Elliptic.KAM
