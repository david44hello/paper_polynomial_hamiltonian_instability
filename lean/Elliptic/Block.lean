module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs

/-!
# Freezing one block of the rotating equation (§2)

The clock starts at zero. Only the frozen field must be continuous in time.
The estimates use derivatives within the closed time interval, including its
endpoints, so they also apply to a block stopped at first exit.
-/

@[expose] public section
noncomputable section
namespace Elliptic
namespace Block

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate an affine bound on the speed without any continuity assumption
on the derivative. Used for both freezing and the Taylor remainder. -/
private theorem quadratic_bound {u du : ℝ → E} {a b T : ℝ}
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt u (du s) (Icc 0 T) s)
    (h0 : u 0 = 0) (hb : ∀ s ∈ Icc 0 T, ‖du s‖ ≤ a * s + b)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖u t‖ ≤ a / 2 * t ^ 2 + b * t := by
  have hB (s : ℝ) :
      HasDerivAt (fun z => a / 2 * z ^ 2 + b * z) (a * s + b) s := by
    convert! (((hasDerivAt_id' s).pow 2).const_mul (a / 2)).add
      ((hasDerivAt_id' s).const_mul b) using 1
    norm_num
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [h0]) hB (fun s hs => hb s (Ico_subset_Icc_self hs)) ht

/-- On this block `M` bounds `f t (y t)`, and `R * h^2` bounds the remainder.
The bound with `L` compares `f t (y t)` with `f t (y 0)` at the same time. -/
structure Bounds (y : ℝ → E) (f : ℝ → E → E) (r : ℝ → E)
    (h T M L R : ℝ) : Prop where
  small : h ∈ Icc (0 : ℝ) 1
  lip_nonneg : 0 ≤ L
  rem_nonneg : 0 ≤ R
  ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (h • f t (y t) + r t) (Icc 0 T) t
  bounded : ∀ t ∈ Icc 0 T, ‖f t (y t)‖ ≤ M
  lip : ∀ t ∈ Icc 0 T, ‖f t (y t) - f t (y 0)‖ ≤ L * ‖y t - y 0‖
  remainder : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ R * h ^ 2
  frozen : ContinuousOn (fun t => f t (y 0)) (Icc 0 T)

variable {y r : ℝ → E} {f : ℝ → E → E} {h T M L R : ℝ}

/-- Uniform bounds on a convex state domain imply the hypotheses along
any solution that stays in it. This is the bounded state derivative
version of the Lipschitz assumption in §2. -/
theorem Bounds.of_fderiv {S : Set E} (hS : Convex ℝ S) (hT : 0 ≤ T)
    (hy : MapsTo y (Icc 0 T) S) (hh : h ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hode : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (h • f t (y t) + r t) (Icc 0 T) t)
    (hr : ∀ t ∈ Icc 0 T, ‖r t‖ ≤ R * h ^ 2)
    (hc : ∀ x ∈ S, ContinuousOn (fun t => f t x) (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, ∀ x ∈ S, ‖f t x‖ ≤ M)
    (hd : ∀ t ∈ Icc 0 T, ∀ x ∈ S, DifferentiableAt ℝ (f t) x)
    (hdL : ∀ t ∈ Icc 0 T, ∀ x ∈ S, ‖fderiv ℝ (f t) x‖ ≤ L) :
    Bounds y f r h T M L R := by
  have h0 := hy (left_mem_Icc.mpr hT)
  exact ⟨hh, hL, hR, hode, fun t ht => hb t ht _ (hy ht),
    fun t ht => hS.norm_image_sub_le_of_norm_fderiv_le (hd t ht) (hdL t ht) h0 (hy ht),
    hr, hc _ h0⟩

/-- Motion over any partial block. -/
theorem Bounds.displacement (B : Bounds y f r h T M L R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - y 0‖ ≤ (M + R) * h * t := by
  have hs (s : ℝ) (hs : s ∈ Ico 0 T) : ‖h • f s (y s) + r s‖ ≤ (M + R) * h := by
    have hm := Ico_subset_Icc_self hs
    calc
      _ ≤ ‖h • f s (y s)‖ + ‖r s‖ := norm_add_le _ _
      _ ≤ h * M + R * h ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg B.small.1]
        exact add_le_add (mul_le_mul_of_nonneg_left (B.bounded s hm) B.small.1)
          (B.remainder s hm)
      _ ≤ h * M + R * h := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right B.small.1 B.small.2)
          B.rem_nonneg)
      _ = _ := by ring
  simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment' B.ode hs t ht

/-- The normalized time average at a fixed state. -/
def average (f : ℝ → E → E) (T : ℝ) (x : E) : E :=
  T⁻¹ • (∫ s in (0 : ℝ)..T, f s x)

theorem integral_eq_smul_average (f : ℝ → E → E) {T : ℝ} (hT : 0 < T) (x : E) :
    (∫ s in (0 : ℝ)..T, f s x) = T • average f T x := by
  rw [average, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]

/-- Resetting the clock at any starting time `a` gives the same leading
vector over a period. Use this identity as `havg` for the shifted field. -/
theorem integral_shift_eq_smul_average (a : ℝ) {x : E} (hT : 0 < T)
    (hp : Function.Periodic (fun t => f t x) T) :
    (∫ s in (0 : ℝ)..T, f (a + s) x) = T • average f T x := by
  calc
    _ = ∫ s in a + 0..a + T, f s x :=
      intervalIntegral.integral_comp_add_left (fun s => f s x) a
    _ = ∫ s in (0 : ℝ)..T, f s x := by
      simpa only [add_zero, zero_add] using hp.intervalIntegral_add_eq a 0
    _ = _ := integral_eq_smul_average f hT x

section Integral

variable [CompleteSpace E]

/-- Freezing the state in the integral costs a quadratic term in time.
The remainder in the equation contributes a term linear in time. -/
theorem Bounds.freeze (B : Bounds y f r h T M L R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖y t - y 0 - h • (∫ s in (0 : ℝ)..t, f s (y 0))‖ ≤
      L * (M + R) / 2 * h ^ 2 * t ^ 2 + R * h ^ 2 * t := by
  let F := fun u => ∫ s in (0 : ℝ)..u, f s (y 0)
  let err := fun u => y u - y 0 - h • F u
  let d := fun u => h • (f u (y u) - f u (y 0)) + r u
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt err (d s) (Icc 0 T) s := by
    have hF : HasDerivWithinAt F (f s (y 0)) (Icc 0 T) s := by
      have := Fact.mk hs
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((B.frozen.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
        (B.frozen.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (B.frozen s hs)
    have heq : d s = h • f s (y s) + r s - h • f s (y 0) := by
      simp only [d, smul_sub]
      abel
    rw [heq]
    exact ((B.ode s hs).sub_const (y 0)).sub (hF.const_smul h)
  have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖d s‖ ≤ L * (M + R) * h ^ 2 * s + R * h ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ (B.remainder s hs))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg B.small.1]
    calc
      _ ≤ h * (L * ((M + R) * h * s)) := mul_le_mul_of_nonneg_left
        ((B.lip s hs).trans (mul_le_mul_of_nonneg_left (B.displacement hs) B.lip_nonneg))
        B.small.1
      _ = _ := by ring
  exact (quadratic_bound hd (by simp [err, F]) hb ht).trans_eq (by ring)

/-- The one-turn estimate in §2. The integral identity identifies the average
`v` at the starting state. For `T ≥ 1` the error constant is uniform in `T`. -/
theorem Bounds.oneTurn (B : Bounds y f r h T M L R) (hT : 1 ≤ T) {v : E}
    (havg : (∫ s in (0 : ℝ)..T, f s (y 0)) = T • v) :
    ‖y T - y 0 - (h * T) • v‖ ≤ (L * (M + R) / 2 + R) * h ^ 2 * T ^ 2 := by
  have he := B.freeze (right_mem_Icc.mpr (zero_le_one.trans hT))
  rw [havg, smul_smul] at he
  refine he.trans ?_
  calc
    _ ≤ L * (M + R) / 2 * h ^ 2 * T ^ 2 + R * h ^ 2 * T ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_self_pow₀ hT (by decide : 2 ≠ 0))
        (mul_nonneg B.rem_nonneg (sq_nonneg h)))
    _ = _ := by ring

theorem Bounds.oneTurn_average (B : Bounds y f r h T M L R) (hT : 1 ≤ T) :
    ‖y T - y 0 - (h * T) • average f T (y 0)‖ ≤
      (L * (M + R) / 2 + R) * h ^ 2 * T ^ 2 :=
  B.oneTurn hT (integral_eq_smul_average f (zero_lt_one.trans_le hT) _)

end Integral

variable {S : Set E} {W : E → ℝ} {D : E → E →L[ℝ] ℝ} {G K : ℝ}

/-- Taylor estimate with Lipschitz derivative on a convex set. Comparing
the derivatives only to the one at the base point suffices. -/
theorem taylor_le (hS : Convex ℝ S) {x z : E} (hx : x ∈ S) (hz : z ∈ S)
    (hW : ∀ p ∈ S, HasFDerivWithinAt W (D p) S p)
    (hlip : ∀ p ∈ S, ‖D p - D x‖ ≤ K * ‖p - x‖) :
    |W z - W x - D x (z - x)| ≤ K / 2 * ‖z - x‖ ^ 2 := by
  let g := (AffineMap.lineMap x z : ℝ → E)
  have hg : MapsTo g (Icc 0 1) S := hS.mapsTo_lineMap hx hz
  let u := fun t => W (g t) - W x - t * D x (z - x)
  let d := fun t => D (g t) (z - x) - D x (z - x)
  have hd (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivWithinAt u (d s) (Icc 0 1) s := by
    have hw : HasDerivWithinAt (W ∘ g) (D (g s) (z - x)) (Icc 0 1) s :=
      (hW (g s) (hg hs)).comp_hasDerivWithinAt s AffineMap.hasDerivWithinAt_lineMap hg
    have hlin : HasDerivAt (fun t => t * D x (z - x)) (D x (z - x)) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (D x (z - x))
    exact (hw.sub_const (W x)).sub hlin.hasDerivWithinAt
  have hb (s : ℝ) (hs : s ∈ Icc 0 1) : ‖d s‖ ≤ K * ‖z - x‖ ^ 2 * s + 0 := by
    have he : ‖g s - x‖ = s * ‖z - x‖ := by
      rw [show g s = s • (z - x) + x from AffineMap.lineMap_apply_module' _ _ _,
        add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc
      _ ≤ ‖D (g s) - D x‖ * ‖z - x‖ := (D (g s) - D x).le_opNorm _
      _ ≤ K * ‖g s - x‖ * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right (hlip _ (hg hs)) (norm_nonneg _)
      _ = _ := by rw [he]; ring
  have he := quadratic_bound hd (by simp [u, g]) hb (right_mem_Icc.mpr zero_le_one)
  simpa [u, g, Real.norm_eq_abs, div_mul_eq_mul_div] using he

/-- The derivative at the initial point kills the leading displacement.
Only the two remainder bounds are left. -/
theorem drift_of_taylor {x z v : E} {A : E →L[ℝ] ℝ} {c ε δ : ℝ}
    (htay : |W z - W x - A (z - x)| ≤ δ)
    (herr : ‖z - x - c • v‖ ≤ ε) (hann : A v = 0) (hA : ‖A‖ ≤ G) :
    |W z - W x| ≤ δ + G * ε := by
  have he : A (z - x - c • v) = A (z - x) := by simp [hann]
  calc
    _ = |(W z - W x - A (z - x)) + A (z - x - c • v)| := by
      rw [he, sub_add_cancel]
    _ ≤ |W z - W x - A (z - x)| + |A (z - x - c • v)| := abs_add_le _ _
    _ ≤ δ + G * ε := by
      refine add_le_add htay ?_
      rw [← Real.norm_eq_abs]
      exact (A.le_opNorm _).trans (mul_le_mul hA herr (norm_nonneg _) ((norm_nonneg A).trans hA))

/-- First-order control of a scalar observable over any partial turn. -/
theorem Bounds.partial_drift (B : Bounds y f r h T M L R) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hS : Convex ℝ S) (h0 : y 0 ∈ S) (hts : y t ∈ S)
    (hW : ∀ p ∈ S, HasFDerivWithinAt W (D p) S p)
    (hG : ∀ p ∈ S, ‖D p‖ ≤ G) :
    |W (y t) - W (y 0)| ≤ G * (M + R) * h * t := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ G * ‖y t - y 0‖ := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hW hG h0 hts
    _ ≤ G * ((M + R) * h * t) := mul_le_mul_of_nonneg_left (B.displacement ht)
      ((norm_nonneg _).trans (hG _ h0))
    _ = _ := by ring

variable [CompleteSpace E]

/-- Drift over one full turn, with the Taylor and freezing contributions
displayed separately in the coefficient of `h^2 * T^2`. -/
theorem Bounds.drift (B : Bounds y f r h T M L R) (hT : 1 ≤ T)
    {v : E} (havg : (∫ s in (0 : ℝ)..T, f s (y 0)) = T • v)
    (hS : Convex ℝ S) (h0 : y 0 ∈ S) (hTs : y T ∈ S)
    (hW : ∀ p ∈ S, HasFDerivWithinAt W (D p) S p)
    (hG : ‖D (y 0)‖ ≤ G) (hK : 0 ≤ K)
    (hlip : ∀ p ∈ S, ‖D p - D (y 0)‖ ≤ K * ‖p - y 0‖)
    (hann : D (y 0) v = 0) :
    |W (y T) - W (y 0)| ≤
      (K / 2 * (M + R) ^ 2 + G * (L * (M + R) / 2 + R)) * h ^ 2 * T ^ 2 := by
  have hm := B.displacement (right_mem_Icc.mpr (zero_le_one.trans hT))
  have htay := taylor_le hS h0 hTs hW hlip
  have htay' := htay.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hm 2) (div_nonneg hK (by norm_num)))
  exact (drift_of_taylor htay' (B.oneTurn hT havg) hann hG).trans_eq (by ring)

/-- Specialization to the normalized average and a bound on the Hessian.
Only the endpoints need to lie in the convex Taylor domain. -/
theorem Bounds.drift_of_hessian (B : Bounds y f r h T M L R) (hT : 1 ≤ T)
    (hS : Convex ℝ S) (h0 : y 0 ∈ S) (hTs : y T ∈ S)
    (hW : ∀ p ∈ S, DifferentiableAt ℝ W p)
    (hD : ∀ p ∈ S, DifferentiableAt ℝ (fderiv ℝ W) p)
    (hG : ‖fderiv ℝ W (y 0)‖ ≤ G) (hK : 0 ≤ K)
    (hess : ∀ p ∈ S, ‖fderiv ℝ (fderiv ℝ W) p‖ ≤ K)
    (hann : fderiv ℝ W (y 0) (average f T (y 0)) = 0) :
    |W (y T) - W (y 0)| ≤
      (K / 2 * (M + R) ^ 2 + G * (L * (M + R) / 2 + R)) * h ^ 2 * T ^ 2 :=
  B.drift hT (integral_eq_smul_average f (zero_lt_one.trans_le hT) _) hS h0 hTs
    (fun p hp => (hW p hp).hasFDerivAt.hasFDerivWithinAt) hG hK
    (fun _ hp => hS.norm_image_sub_le_of_norm_fderiv_le hD hess h0 hp) hann

end Block
end Elliptic
