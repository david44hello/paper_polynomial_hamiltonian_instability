module

-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Mathlib

/-!
# The twist on the zero-energy ray (§4)

We start with the spectral expression for the second-order normal term.
An opposite pair of modes is counted once, with the factor -1/2 already
included. The indices of positive modes start at 1, encoded by successors.

* `Wcoeff_mul_neg` and `Wcoeff_other` compute the mode products from the
  angular integrals. `hasSum_spectralTerm` justifies the lattice regrouping.
* `hasSum_pure`, `first_mixed_expansion` and `hasSum_mixed_tail` separate the
  linear and cubic contributions. The higher terms converge normally after
  factoring out J³ and complexifying t = J².
* `meanW3_eq` computes the complete example's extra angular factor exactly.
* `spectral_twist_interval` is the conclusion for both spectral expressions.
  It uses positivity of a and `Denominators a D`, a consequence of the
  preceding paragraph's arithmetic estimate via `Denominators.of_lattice`.
  No regularity or remainder hypothesis on the spectral sum is needed.
-/

@[expose] public section
noncomputable section

namespace Elliptic.Twist

open Filter Topology

/-- Squared Poisson parameter for one action. -/
def u (x : ℝ) : ℝ := x ^ 2 / (1 + x ^ 2)

theorem u_nonneg (x : ℝ) : 0 ≤ u x := by unfold u; positivity

theorem u_lt_one (x : ℝ) : u x < 1 := by
  unfold u
  rw [div_lt_one (by positivity)]
  linarith

theorem norm_u_lt_one (x : ℝ) : ‖u x‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (u_nonneg x)]
  exact u_lt_one x

theorem hasSum_u (x : ℝ) : HasSum (fun m : ℕ => u x ^ (m + 1)) (x ^ 2) := by
  have h := (hasSum_geometric_of_lt_one (u_nonneg x) (u_lt_one x)).mul_right (u x)
  simp_rw [pow_succ]
  convert h using 1
  unfold u
  have hx : 0 < 1 + x ^ 2 := by positivity
  rw [show 1 - x ^ 2 / (1 + x ^ 2) = 1 / (1 + x ^ 2) by field_simp; ring]
  field_simp

/-- Explicit derivative of a positive power of the Poisson parameter. -/
def duPow (m : ℕ) (x : ℝ) : ℝ :=
  (m + 1 : ℝ) * u x ^ m * (2 * x / (1 + x ^ 2) ^ 2)

theorem hasDerivAt_u (x : ℝ) : HasDerivAt u (2 * x / (1 + x ^ 2) ^ 2) x := by
  have h := (hasDerivAt_id' x).fun_pow 2
  convert h.fun_div (h.const_add 1) (by positivity) using 1
  · rfl
  norm_num
  ring

theorem hasDerivAt_u_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => u t ^ (m + 1)) (duPow m x) x := by
  simpa [duPow] using (hasDerivAt_u x).fun_pow (m + 1)

theorem hasSum_duPow (x : ℝ) : HasSum (fun m => duPow m x) (2 * x) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 (norm_u_lt_one x)).mul_right
    (2 * x / (1 + x ^ 2) ^ 2)
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at h
  unfold duPow
  convert h using 1
  unfold u
  have hx : 0 < 1 + x ^ 2 := by positivity
  rw [show 1 - x ^ 2 / (1 + x ^ 2) = 1 / (1 + x ^ 2) by field_simp; ring]
  norm_num
  field_simp

/-- Contribution of a single representative of an opposite pair in (ell-twist).
The vector (m,n) is the frequency before doubling. -/
def single (a m n : ℝ) (F : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / 2) * (deriv (fun t => F (x + 2 * m * t) (y + 2 * n * t)) 0 /
    (2 * (m * a - n)))

theorem single_eq (a m n x y : ℝ) {f g : ℝ → ℝ} {p q : ℝ}
    (hf : HasDerivAt f p x) (hg : HasDerivAt g q y) :
    single a m n (fun v w => f v * g w) x y =
    -(1 / 2) * ((m * p * g y + n * f x * q) / (m * a - n)) := by
  have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * m)).const_add x
  have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * n)).const_add y
  have hf' : HasDerivAt f p (x + 2 * m * 0) := by simpa using hf
  have hg' : HasDerivAt g q (y + 2 * n * 0) := by simpa using hg
  unfold single
  have hd := ((hf'.comp 0 h1).fun_mul (hg'.comp 0 h2)).deriv
  simp only [Function.comp_def] at hd
  rw [hd]
  simp only [mul_zero, add_zero, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two opposite modes together, specialized to a separated product. -/
theorem pair_eq (a m n x y : ℝ) {f g : ℝ → ℝ} {p q : ℝ}
    (hf : HasDerivAt f p x) (hg : HasDerivAt g q y) :
    single a m n (fun v w => f v * g w) x y +
      single a (-m) (-n) (fun v w => f v * g w) x y =
    -(m * p * g y + n * f x * q) / (m * a - n) := by
  rw [single_eq _ _ _ _ _ hf hg, single_eq _ _ _ _ _ hf hg,
    show -m * a - -n = -(m * a - n) by ring, div_neg]
  ring

/-- Both axes, including their negative modes and the prefactor. -/
def pure (a x y : ℝ) (m : ℕ) : ℝ :=
  let b := (m : ℝ) + 1
  let F := fun v (_ : ℝ) => u v ^ (m + 1)
  let G := fun (_ : ℝ) w => u w ^ (m + 1)
  single a b 0 F x y + single a (-b) 0 F x y +
    (single a 0 b G x y + single a 0 (-b) G x y)

theorem pure_eq (a x y : ℝ) (m : ℕ) :
    pure a x y m = -(duPow m x / a) + duPow m y := by
  have hx := pair_eq a (m + 1) 0 x y (hasDerivAt_u_pow m x) (hasDerivAt_const y (1 : ℝ))
  have hy := pair_eq a 0 (m + 1) x y (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_u_pow m y)
  simp only [neg_zero, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add,
    zero_sub, sub_zero] at hx hy
  unfold pure
  dsimp only
  rw [hx, hy]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [neg_div_neg_eq, mul_div_cancel_left₀ _ hm, neg_div, mul_div_mul_left _ _ hm]

theorem hasSum_pure (a x y : ℝ) :
    HasSum (pure a x y) (-2 * (x / a - y)) := by
  simp_rw [show pure a x y = fun m => -(duPow m x / a) + duPow m y from funext (pure_eq a x y)]
  convert ((hasSum_duPow x).div_const a).neg.add (hasSum_duPow y) using 1
  ring

/-! ## Mixed modes -/

/-- Opposite directions (m, s n) and (-m, -s n), with s = 1 or -1 and
m = i+1, n = j+1. The two signs are summed separately. -/
def mixedPair (a s x y : ℝ) (k : ℕ × ℕ) : ℝ :=
  let m := (k.1 : ℝ) + 1
  let n := (k.2 : ℝ) + 1
  let F := fun v w => u v ^ (k.1 + 1) * u w ^ (k.2 + 1)
  single a m (s * n) F x y + single a (-m) (-(s * n)) F x y

theorem mixedPair_eq (a s x y : ℝ) (k : ℕ × ℕ) :
    mixedPair a s x y k =
    -(((k.1 : ℝ) + 1) * duPow k.1 x * u y ^ (k.2 + 1) +
      s * (k.2 + 1) * u x ^ (k.1 + 1) * duPow k.2 y) /
      ((k.1 + 1) * a - s * (k.2 + 1)) :=
  pair_eq _ _ _ _ _ (hasDerivAt_u_pow _ _) (hasDerivAt_u_pow _ _)

/-- The two scalar weights, with t = J². -/
def w₁ (a t : ℝ) := 2 * a ^ 2 / ((1 + t) ^ 2 * (1 + a ^ 2 * t))
def w₂ (a t : ℝ) := 2 * a / ((1 + t) * (1 + a ^ 2 * t) ^ 2)

def c₁ (a s : ℝ) (k : ℕ × ℕ) : ℝ :=
  -((k.1 + 1 : ℝ) ^ 2) / ((k.1 + 1) * a - s * (k.2 + 1))
def c₂ (a s : ℝ) (k : ℕ × ℕ) : ℝ :=
  -(s * (k.2 + 1 : ℝ) ^ 2) / ((k.1 + 1) * a - s * (k.2 + 1))

def monomial (a t : ℝ) (k : ℕ × ℕ) : ℝ :=
  (t / (1 + t)) ^ k.1 * (a ^ 2 * t / (1 + a ^ 2 * t)) ^ k.2

theorem mixedPair_ray (a s J : ℝ) (k : ℕ × ℕ) :
    mixedPair a s J (a * J) k =
      J ^ 3 * (w₁ a (J ^ 2) * (c₁ a s k * monomial a (J ^ 2) k) +
               w₂ a (J ^ 2) * (c₂ a s k * monomial a (J ^ 2) k)) := by
  rw [mixedPair_eq, pow_succ, pow_succ]
  simp only [duPow, u, c₁, c₂, w₁, w₂, monomial, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem first_mixed (a s x y : ℝ) :
    mixedPair a s x y (0, 0) =
      -(2 * x * y ^ 2 / ((1 + x ^ 2) ^ 2 * (1 + y ^ 2)) +
        s * (2 * x ^ 2 * y / ((1 + x ^ 2) * (1 + y ^ 2) ^ 2))) / (a - s) := by
  rw [mixedPair_eq]
  simp only [duPow, u, Nat.cast_zero, zero_add, pow_zero, pow_one, mul_one, one_mul,
    div_eq_mul_inv, mul_inv_rev]
  ring

/-- Cubic coefficient of the sum of the four first mixed modes. -/
def cubic (a : ℝ) : ℝ :=
  -2 * a * ((a + 1) / (a - 1) + (a - 1) / (a + 1))

theorem cubic_ne_zero {a : ℝ} (ha : 0 < a) (h : a ≠ 1) : cubic a ≠ 0 := by
  have h₁ : a - 1 ≠ 0 := sub_ne_zero.mpr h
  have h₂ : a + 1 ≠ 0 := by positivity
  unfold cubic
  rw [div_add_div _ _ h₁ h₂]
  apply mul_ne_zero (by positivity)
  apply div_ne_zero _ (mul_ne_zero h₁ h₂)
  nlinarith [sq_nonneg a]

/-! ## Normal convergence after extracting J³ -/

/-- The exponential lower bound on the two families of mixed denominators.
Only positive indices are used. A factor of two for doubled angles may be
absorbed in D. -/
def Denominators (a D : ℝ) : Prop :=
  ∀ (s : ℝ), |s| = 1 → ∀ i j : ℕ,
    Real.exp (-(D * ((i + 1 : ℝ) + (j + 1)))) ≤
      |(i + 1 : ℝ) * a - s * (j + 1)|

theorem Denominators.ne_one {a D : ℝ} (h : Denominators a D) : a ≠ 1 := by
  intro he
  have hd := h 1 (by simp) 0 0
  simp [he] at hd
  exact (Real.exp_pos _).not_ge hd

private def Normal (c : ℕ × ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Summable (fun k : ℕ × ℕ => |c k| * (r ^ k.1 * r ^ k.2))

private theorem normal_of_bound {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1)
    (c : ℕ × ℕ → ℝ)
    (hc : ∀ k : ℕ × ℕ, |c k| ≤
      ((k.1 + 1 : ℝ) ^ 2 * (k.2 + 1 : ℝ) ^ 2) /
        |(k.1 + 1 : ℝ) * a - s * (k.2 + 1)|) :
    Normal c := by
  let b := Real.exp D
  have hb : 0 < b := Real.exp_pos _
  let r := (1 / 2 : ℝ) / b
  have hr : 0 < r := by unfold r; positivity
  have he : b * r = 1 / 2 := by unfold r; field_simp
  have hp : Summable (fun i : ℕ => (i + 1 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i) := by
    have hsq := (hasSum_sq_mul_geometric_of_norm_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num)).summable
    have hsh := ((summable_nat_add_iff 1).mpr hsq).mul_right 2
    apply hsh.congr
    intro i
    push_cast
    rw [pow_succ]
    ring
  refine ⟨r, hr, Summable.of_nonneg_of_le (fun k => by positivity) ?_
    ((hp.mul_of_nonneg hp (fun i => by positivity) (fun i => by positivity)).mul_left (b ^ 2))⟩
  rintro ⟨i, j⟩
  have hd := h s hs i j
  have hpos := Real.exp_pos (-(D * ((i + 1 : ℝ) + (j + 1))))
  have hinv := one_div_le_one_div_of_le hpos hd
  rw [one_div, one_div, Real.exp_neg, inv_inv] at hinv
  have hpow : Real.exp (D * ((i + 1 : ℝ) + (j + 1))) = b ^ 2 * (b ^ i * b ^ j) := by
    unfold b
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul,
      ← Real.exp_add, ← Real.exp_add]
    push_cast
    ring_nf
  rw [hpow] at hinv
  calc
    _ ≤ (((i + 1 : ℝ) ^ 2 * (j + 1 : ℝ) ^ 2) /
        |(i + 1 : ℝ) * a - s * (j + 1)|) * (r ^ i * r ^ j) :=
      mul_le_mul_of_nonneg_right (hc (i, j)) (by positivity)
    _ ≤ ((i + 1 : ℝ) ^ 2 * (j + 1 : ℝ) ^ 2) *
        (b ^ 2 * (b ^ i * b ^ j)) * (r ^ i * r ^ j) := by
      rw [div_eq_mul_inv]
      gcongr
    _ = _ := by
      dsimp only
      rw [← he, mul_pow, mul_pow]
      ring

private theorem normal_c₁ {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1) :
    Normal (c₁ a s) := by
  apply normal_of_bound h hs
  intro k
  rw [c₁, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ (by simp))) (abs_nonneg _)

private theorem normal_c₂ {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1) :
    Normal (c₂ a s) := by
  apply normal_of_bound h hs
  intro k
  rw [c₂, abs_div, abs_neg, abs_mul, hs, one_mul, abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _)
    (one_le_pow₀ (by simp))) (abs_nonneg _)

def series (a : ℝ) (c : ℕ × ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k, c k * monomial a t k

theorem series_zero (a : ℝ) (c : ℕ × ℕ → ℝ) : series a c 0 = c (0, 0) := by
  unfold series
  rw [tsum_eq_single (0, 0)]
  · simp [monomial]
  rintro ⟨i,j⟩ hk
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by intro hj; exact hk (by simp [hi, hj])
    simp [monomial, hj]
  · simp [monomial, hi]

/-- Complexify only the one variable t. A fixed geometric majorant gives
both real summability and analyticity of the sum. -/
private theorem Normal.series_spec {c : ℕ × ℕ → ℝ} (h : Normal c) (a : ℝ) :
    AnalyticAt ℝ (series a c) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Summable (fun k => c k * monomial a t k) := by
  obtain ⟨r, hr, hsum⟩ := h
  let f : ℂ → ℂ := fun z => z / (1 + z)
  let g : ℂ → ℂ := fun z => a ^ 2 * z / (1 + a ^ 2 * z)
  have hf : AnalyticAt ℂ f 0 := by unfold f; fun_prop (disch := norm_num)
  have hg : AnalyticAt ℂ g 0 := by unfold g; fun_prop (disch := norm_num)
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      ‖f z‖ < r ∧ ‖g z‖ < r :=
    hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
      ((hf.continuousAt.norm.eventually (gt_mem_nhds (by simpa [f] using hr))).and
       (hg.continuousAt.norm.eventually (gt_mem_nhds (by simpa [g] using hr)))))
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hn
  let F : ℕ × ℕ → ℂ → ℂ := fun k z => c k * (f z ^ k.1 * g z ^ k.2)
  have hd : ∀ k, DifferentiableOn ℂ (F k) U := by
    intro k z hzu
    have h1 := (hU hzu).1.differentiableAt
    have h2 := (hU hzu).2.1.differentiableAt
    exact ((h1.pow k.1 |>.mul (h2.pow k.2)).const_mul (c k : ℂ)).differentiableWithinAt
  have hb : ∀ k z, z ∈ U → ‖F k z‖ ≤ |c k| * (r ^ k.1 * r ^ k.2) := by
    intro k z hzu
    obtain ⟨_, _, hfz, hgz⟩ := hU hzu
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have he : ∀ (k : ℕ × ℕ) (t : ℝ), F k t = (↑(c k * monomial a t k) : ℂ) := by
    intro k t
    simp [F, f, g, monomial]
  constructor
  · have ha := (Complex.differentiableOn_tsum_of_summable_norm hsum hd ho hb).analyticAt
      (ho.mem_nhds hz)
    have heq : (fun t : ℝ => (∑' k, F k t).re) = series a c := by
      ext t
      simp_rw [he, ← Complex.ofReal_tsum, Complex.ofReal_re]
      rfl
    rw [← heq]
    apply AnalyticAt.re_ofReal (f := fun z => ∑' k, F k z)
    rw [Complex.ofReal_zero]
    exact ha
  · have hn' : ∀ᶠ (t : ℝ) in 𝓝 0, (t : ℂ) ∈ U :=
      Complex.continuous_ofReal.continuousAt.eventually
        (show U ∈ 𝓝 ((0 : ℝ) : ℂ) by simpa using ho.mem_nhds hz)
    filter_upwards [hn'] with t ht
    apply Summable.of_norm_bounded hsum
    intro k
    simpa only [he, Complex.norm_real] using hb k t ht

/-- Analytic amplitude for one sign, after extracting J³. -/
def amplitude (a s t : ℝ) :=
  w₁ a t * series a (c₁ a s) t + w₂ a t * series a (c₂ a s) t

theorem amplitude_analytic {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1) :
    AnalyticAt ℝ (amplitude a s) 0 := by
  have h₁ := ((normal_c₁ h hs).series_spec a).1
  have h₂ := ((normal_c₂ h hs).series_spec a).1
  unfold amplitude w₁ w₂
  fun_prop (disch := norm_num)

theorem amplitude_zero (a s : ℝ) :
    amplitude a s 0 = -2 * a * ((a + s) / (a - s)) := by
  rw [amplitude, series_zero, series_zero]
  simp only [w₁, w₂, c₁, c₂, Nat.cast_zero, zero_add, add_zero, mul_zero, one_pow, one_mul,
    mul_one, div_one]
  ring

theorem hasSum_mixedPair {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1) :
    ∀ᶠ J in 𝓝 (0 : ℝ), HasSum (mixedPair a s J (a * J)) (J ^ 3 * amplitude a s (J ^ 2)) := by
  have ht : Tendsto (fun J : ℝ => J ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun J : ℝ => J ^ 2) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually ((normal_c₁ h hs).series_spec a).2,
    ht.eventually ((normal_c₂ h hs).series_spec a).2] with J h₁ h₂
  rw [show mixedPair a s J (a * J) = _ from funext (mixedPair_ray a s J)]
  exact ((h₁.hasSum.mul_left (w₁ a (J ^ 2))).add
    (h₂.hasSum.mul_left (w₂ a (J ^ 2)))).mul_left (J ^ 3)


/-! ## The first four mixed modes and the remaining mixed sum -/

/-- Amplitude of the pair (1,s), (-1,-s) on the ray. -/
def firstAmp (a s t : ℝ) :=
  w₁ a t * c₁ a s (0, 0) + w₂ a t * c₂ a s (0, 0)

theorem firstAmp_zero (a s : ℝ) : firstAmp a s 0 = -2 * a * ((a + s) / (a - s)) := by
  rw [← amplitude_zero, amplitude, series_zero, series_zero]
  rfl

theorem firstAmp_analytic (a s : ℝ) : AnalyticAt ℝ (firstAmp a s) 0 := by
  unfold firstAmp w₁ w₂
  fun_prop (disch := norm_num)

theorem first_mixed_ray (a s J : ℝ) :
    mixedPair a s J (a * J) (0, 0) = J ^ 3 * firstAmp a s (J ^ 2) := by
  rw [mixedPair_ray]
  simp only [monomial, pow_zero, mul_one, firstAmp]

private theorem cubic_expansion {F : ℝ → ℝ} (hf : AnalyticAt ℝ F 0) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ J : ℝ, J ^ 3 * F (J ^ 2) = F 0 * J ^ 3 + J ^ 5 * R J := by
  refine ⟨fun J => dslope F 0 (J ^ 2), ?_, fun J => ?_⟩
  · have ha : AnalyticAt ℝ (dslope F 0) ((0 : ℝ) ^ 2) := by simpa using hf.dslope 0
    exact ha.comp (f := fun J : ℝ => J ^ 2) (x := 0) (by fun_prop)
  · have hd := sub_smul_dslope F 0 (J ^ 2)
    rw [sub_zero, smul_eq_mul] at hd
    rw [sub_eq_iff_eq_add.mp hd.symm]
    ring

/-- The two numerators give respectively the (a+1)/(a-1) and (a-1)/(a+1)
contributions. This identity alone does not require a small-divisor bound. -/
theorem first_mixed_expansion (a s : ℝ) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ J : ℝ,
      mixedPair a s J (a * J) (0,0) =
        -2 * a * ((a + s) / (a - s)) * J ^ 3 + J ^ 5 * R J := by
  obtain ⟨R, hr, he⟩ := cubic_expansion (firstAmp_analytic a s)
  exact ⟨R, hr, fun J => by rw [first_mixed_ray, he, firstAmp_zero]⟩

/-- After deleting the first pair, the remaining sum for each sign is
J⁵ times an analytic function. In particular no uncomputed mixed modes
can change the cubic coefficient. -/
theorem hasSum_mixed_tail {a s D : ℝ} (h : Denominators a D) (hs : |s| = 1) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ ∀ᶠ J in 𝓝 (0 : ℝ),
      HasSum (fun k => if k = (0,0) then 0 else mixedPair a s J (a * J) k) (J ^ 5 * R J) := by
  obtain ⟨R, hr, he⟩ := cubic_expansion ((amplitude_analytic h hs).sub (firstAmp_analytic a s))
  refine ⟨R, hr, ?_⟩
  filter_upwards [hasSum_mixedPair h hs] with J hj
  have hs' : J ^ 3 * amplitude a s (J ^ 2) - mixedPair a s J (a * J) (0,0) =
      J ^ 5 * R J := by
    simpa only [Pi.sub_apply, amplitude_zero, firstAmp_zero, sub_self, zero_mul, zero_add,
      mul_sub, first_mixed_ray] using he J
  rw [← hs']
  apply (hj.sub (hasSum_ite_eq (0,0) (mixedPair a s J (a * J) (0,0)))).congr_fun
  intro k
  by_cases hk : k = (0,0) <;> simp [hk]

/-- The mixed amplitude includes the two sign choices of the second index. -/
def totalAmp (a t : ℝ) := amplitude a 1 t + amplitude a (-1) t

theorem totalAmp_analytic {a D : ℝ} (h : Denominators a D) :
    AnalyticAt ℝ (totalAmp a) 0 :=
  (amplitude_analytic h (s := 1) (by simp)).add (amplitude_analytic h (s := -1) (by simp))

theorem totalAmp_zero (a : ℝ) : totalAmp a 0 = cubic a := by
  rw [totalAmp, amplitude_zero, amplitude_zero, cubic, sub_neg_eq_add]
  ring

/-- Grouped spectral sum for C = 0 on the ray. No Taylor approximation is
used in its definition. -/
def Z₀ (a J : ℝ) : ℝ :=
  (∑' i, pure a J (a * J) i) + (∑' k, mixedPair a 1 J (a * J) k) +
    (∑' k, mixedPair a (-1) J (a * J) k)

def linear (a : ℝ) : ℝ := -2 * (1 / a - a)

theorem Z₀_factor {a D : ℝ} (h : Denominators a D) :
    Z₀ a =ᶠ[𝓝 0] fun J => linear a * J + J ^ 3 * totalAmp a (J ^ 2) := by
  filter_upwards [hasSum_mixedPair h (s := 1) (by simp),
    hasSum_mixedPair h (s := -1) (by simp)] with J hp hn
  rw [Z₀, (hasSum_pure a J (a * J)).tsum_eq, hp.tsum_eq, hn.tsum_eq, totalAmp, linear]
  ring

/-- Exact analytic J⁵ remainder, stronger than a pointwise big-O bound. -/
theorem Z₀_expansion {a D : ℝ} (h : Denominators a D) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      Z₀ a =ᶠ[𝓝 0] fun J => linear a * J + cubic a * J ^ 3 + J ^ 5 * R J := by
  obtain ⟨R, hr, he⟩ := cubic_expansion (totalAmp_analytic h)
  refine ⟨R, hr, ?_⟩
  filter_upwards [Z₀_factor h] with J hj
  rw [hj, he, totalAmp_zero, add_assoc]

theorem Z₀_analytic {a D : ℝ} (h : Denominators a D) : AnalyticAt ℝ (Z₀ a) 0 := by
  obtain ⟨R, hr, he⟩ := Z₀_expansion h
  exact (show AnalyticAt ℝ (fun J => linear a * J + cubic a * J ^ 3 + J ^ 5 * R J) 0
    by fun_prop).congr he.symm

/-! ## Differentiating the analytic expansion -/

/-- Product rule twice on a neighborhood. The hypothesis allows equality
only as germs, so the statement also applies to other realizations of Z. -/
theorem second_of_factor {F G : ℝ → ℝ} {b c : ℝ} (hg : AnalyticAt ℝ G 0)
    (h : F =ᶠ[𝓝 0] fun J => b + c * J + J ^ 2 * G J) :
    deriv (deriv F) =ᶠ[𝓝 0] fun J => 2 * G J + 4 * J * deriv G J + J ^ 2 * deriv (deriv G) J := by
  have h₁ : deriv F =ᶠ[𝓝 0] fun J => c + 2 * J * G J + J ^ 2 * deriv G J := by
    refine h.deriv.trans ?_
    filter_upwards [hg.eventually_analyticAt] with J hj
    have hx := hasDerivAt_id' J
    have hd := (((hx.const_mul c).const_add b).fun_add
      ((hx.fun_pow 2).fun_mul hj.differentiableAt.hasDerivAt)).deriv
    rw [hd]
    norm_num
    ring
  refine h₁.deriv.trans ?_
  filter_upwards [hg.eventually_analyticAt] with J hj
  have hx := hasDerivAt_id' J
  have hd := ((((hx.const_mul 2).fun_mul hj.differentiableAt.hasDerivAt).const_add c).fun_add
    ((hx.fun_pow 2).fun_mul hj.deriv.differentiableAt.hasDerivAt)).deriv
  rw [hd]
  norm_num
  ring

/-- The leading factor after two differentiations is exactly 6 times the
cubic coefficient. -/
theorem second_of_cubic {F G : ℝ → ℝ} {b c : ℝ} (hg : AnalyticAt ℝ G 0)
    (h : F =ᶠ[𝓝 0] fun J => b + c * J + J ^ 3 * G J) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ P 0 = 6 * G 0 ∧
      deriv (deriv F) =ᶠ[𝓝 0] fun J => J * P J := by
  let H : ℝ → ℝ := fun J => J * G J
  have hH : AnalyticAt ℝ H 0 := by unfold H; fun_prop
  have hh : F =ᶠ[𝓝 0] fun J => b + c * J + J ^ 2 * H J := by
    filter_upwards [h] with J hj
    rw [hj]
    unfold H
    ring
  refine ⟨fun J => 2 * G J + 4 * deriv H J + J * deriv (deriv H) J, by fun_prop, ?_, ?_⟩
  · have h0 : deriv H 0 = G 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).fun_mul hg.differentiableAt.hasDerivAt).deriv
    dsimp only
    rw [h0]
    ring
  · filter_upwards [second_of_factor hH hh] with J hj
    rw [hj]
    unfold H
    ring

/-- Differentiating the fifth order analytic remainder twice leaves a
third order analytic remainder. -/
theorem Z₀_second_expansion {a D : ℝ} (h : Denominators a D) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      deriv (deriv (Z₀ a)) =ᶠ[𝓝 0] fun J => 6 * cubic a * J + J ^ 3 * R J := by
  obtain ⟨S, hs, he⟩ := Z₀_expansion h
  let G : ℝ → ℝ := fun J => 0 + cubic a * J + J ^ 3 * S J
  have hg : AnalyticAt ℝ G 0 := by unfold G; fun_prop
  have hz : Z₀ a =ᶠ[𝓝 0] fun J => 0 + linear a * J + J ^ 2 * G J := by
    filter_upwards [he] with J hj
    rw [hj]
    unfold G
    ring
  have hd : deriv G =ᶠ[𝓝 0] fun J => cubic a + 3 * J ^ 2 * S J + J ^ 3 * deriv S J := by
    filter_upwards [hs.eventually_analyticAt] with J hj
    have hx := hasDerivAt_id' J
    have h₁ := (((hx.const_mul (cubic a)).const_add 0).fun_add
      ((hx.fun_pow 3).fun_mul hj.differentiableAt.hasDerivAt)).deriv
    unfold G
    rw [h₁]
    norm_num
    ring
  obtain ⟨P, hp, _, hP⟩ := second_of_cubic (F := G) (b := 0) (c := cubic a) hs
    (EventuallyEq.refl _ _)
  refine ⟨fun J => 14 * S J + 4 * J * deriv S J + P J, by fun_prop, ?_⟩
  filter_upwards [second_of_factor hg hz, hd, hP] with J hj h₁ h₂
  rw [hj, h₂, h₁]
  unfold G
  ring

theorem Z₀_second_factor {a D : ℝ} (h : Denominators a D) :
    ∃ P : ℝ → ℝ, AnalyticAt ℝ P 0 ∧ P 0 = 6 * cubic a ∧
      deriv (deriv (Z₀ a)) =ᶠ[𝓝 0] fun J => J * P J := by
  obtain ⟨R, hr, he⟩ := Z₀_second_expansion h
  refine ⟨fun J => 6 * cubic a + J ^ 2 * R J, by fun_prop, by simp, ?_⟩
  filter_upwards [he] with J hj
  rw [hj]
  ring

theorem Z₀_second_ne_zero {a D : ℝ} (ha : 0 < a) (h : Denominators a D) :
    ∀ᶠ J in 𝓝[≠] (0 : ℝ), deriv (deriv (Z₀ a)) J ≠ 0 := by
  obtain ⟨P, hp, h0, he⟩ := Z₀_second_factor h
  have hp0 : P 0 ≠ 0 := by rw [h0]; exact mul_ne_zero (by norm_num) (cubic_ne_zero ha h.ne_one)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hp.continuousAt.eventually_ne hp0).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with J hj hn hn0
  rw [hj]
  exact mul_ne_zero hn0 hn

/-! ## Exact cubic reciprocal mean in the complete example -/

open Real (sin cos arctan)
open scoped Real

/-- Single-angle polynomial factor of the Hamiltonian in action-angle coordinates. -/
def B (x θ : ℝ) : ℝ :=
  1 + 2 * x ^ 2 + 2 * x * sin (2 * θ) + 2 * x ^ 2 * cos (2 * θ)

private def center (x : ℝ) : ℝ := 1 + 2 * x ^ 2

private def T (x θ : ℝ) : ℝ :=
  2 * x * cos (2 * θ) - 2 * x ^ 2 * sin (2 * θ)

private theorem T_sq (x θ : ℝ) :
    T x θ ^ 2 = 2 * center x * B x θ - B x θ ^ 2 - 1 := by
  unfold T B center
  linear_combination (4 * x ^ 2 + 4 * x ^ 4) * Real.sin_sq_add_cos_sq (2 * θ)

theorem B_pos (x θ : ℝ) : 0 < B x θ := by
  have hc : 0 < center x := by unfold center; positivity
  by_contra! h
  nlinarith [T_sq x θ, sq_nonneg (T x θ), sq_nonneg (B x θ),
    mul_nonpos_of_nonneg_of_nonpos hc.le h]

private theorem hasDerivAt_B (x θ : ℝ) : HasDerivAt (B x) (2 * T x θ) θ := by
  have ht := (hasDerivAt_id' θ).const_mul 2
  have hd := ((ht.sin.const_mul (2 * x)).const_add (1 + 2 * x ^ 2)).fun_add
    (ht.cos.const_mul (2 * x ^ 2))
  unfold B T
  convert hd using 1
  ring

private theorem hasDerivAt_T (x θ : ℝ) :
    HasDerivAt (T x) (2 * (center x - B x θ)) θ := by
  have ht := (hasDerivAt_id' θ).const_mul 2
  have hd := (ht.cos.const_mul (2 * x)).fun_sub (ht.sin.const_mul (2 * x ^ 2))
  unfold B T center
  convert hd using 1
  ring

private theorem phase_deriv (x θ : ℝ) :
    HasDerivAt (fun t => t + arctan (T x t / (1 + B x t))) (1 / B x θ) θ := by
  have hb := B_pos x θ
  have hc : 0 < center x := by unfold center; positivity
  have hd := (hasDerivAt_id' θ).fun_add
    ((hasDerivAt_T x θ).fun_div ((hasDerivAt_B x θ).const_add 1) (by positivity)).arctan
  convert hd using 1
  field_simp
  linear_combination (B x θ + 1) * T_sq x θ

private theorem quotient_deriv (x θ : ℝ) :
    HasDerivAt (fun t => T x t / B x t)
      (2 / B x θ ^ 2 - 2 * center x / B x θ) θ := by
  have hb := B_pos x θ
  convert (hasDerivAt_T x θ).fun_div (hasDerivAt_B x θ) hb.ne' using 1
  field_simp
  linear_combination T_sq x θ

private theorem quotient_sq_deriv (x θ : ℝ) :
    HasDerivAt (fun t => T x t / B x t ^ 2)
      (2 / B x θ - 6 * center x / B x θ ^ 2 + 4 / B x θ ^ 3) θ := by
  have hb := B_pos x θ
  convert (hasDerivAt_T x θ).fun_div ((hasDerivAt_B x θ).fun_pow 2) (by positivity) using 1
  norm_num
  field_simp
  linear_combination 4 * T_sq x θ

/-- Exact value of the normalized mean of B⁻³. -/
def meanPoly (x : ℝ) := 1 + 6 * x ^ 2 + 6 * x ^ 4

private def primitive (x θ : ℝ) :=
  T x θ / B x θ ^ 2 / 4 + (3 * center x / 4) * (T x θ / B x θ) +
    meanPoly x * (θ + arctan (T x θ / (1 + B x θ)))

private theorem hasDerivAt_primitive (x θ : ℝ) :
    HasDerivAt (primitive x) (1 / B x θ ^ 3) θ := by
  have hd := (((quotient_sq_deriv x θ).div_const 4).fun_add
    ((quotient_deriv x θ).const_mul (3 * center x / 4))).fun_add
      ((phase_deriv x θ).const_mul (meanPoly x))
  unfold primitive
  convert hd using 1
  unfold meanPoly center
  ring

def meanCube (x : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * π, 1 / B x θ ^ 3) / (2 * π)

theorem meanCube_eq (x : ℝ) : meanCube x = meanPoly x := by
  have hc : Continuous (fun θ => 1 / B x θ ^ 3) :=
    continuous_const.div ((continuous_iff_continuousAt.mpr
      (fun θ => (hasDerivAt_B x θ).continuousAt)).pow 3)
      (fun θ => pow_ne_zero _ (B_pos x θ).ne')
  rw [meanCube, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_primitive x θ) (hc.intervalIntegrable _ _)]
  have hb : B x (2 * π) = B x 0 := by
    simp [B, show 2 * (2 * π) = 2 * π + 2 * π by ring]
  have ht : T x (2 * π) = T x 0 := by
    simp [T, show 2 * (2 * π) = 2 * π + 2 * π by ring]
  unfold primitive
  rw [hb, ht]
  have := Real.pi_pos
  field_simp
  ring

/-- Actual normalized iterated angular integral of W³. -/
def meanW3 (x y : ℝ) :=
  (∫ θ in (0 : ℝ)..2 * π, (∫ φ in (0 : ℝ)..2 * π,
    (1 / (B x θ * B y φ)) ^ 3) / (2 * π)) / (2 * π)

theorem meanW3_eq (x y : ℝ) : meanW3 x y = meanPoly x * meanPoly y := by
  have hf : ∀ θ φ, (1 / (B x θ * B y φ)) ^ 3 = 1 / B x θ ^ 3 * (1 / B y φ ^ 3) := by
    intros
    rw [div_pow, one_pow, mul_pow, one_div, mul_inv, one_div, one_div]
  unfold meanW3
  simp_rw [hf, intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [intervalIntegral.integral_mul_const, ← meanCube_eq, ← meanCube_eq]
  unfold meanCube
  ring

/-- The extra summand C ⟨W³⟩ on the ray in the complete example. -/
def extra (a J : ℝ) := (1 + a * J + a * J) ^ 7 * meanW3 J (a * J)

def quadratic (a : ℝ) := 84 * a ^ 2 + 6 * (1 + a ^ 2)

theorem quadratic_pos (a : ℝ) : 0 < quadratic a := by unfold quadratic; positivity

private def binomialTail (z : ℝ) :=
  21 + 35 * z + 35 * z ^ 2 + 21 * z ^ 3 + 7 * z ^ 4 + z ^ 5

private def extraAmp (a J : ℝ) :=
  4 * a ^ 2 * binomialTail (2 * a * J) + (1 + 2 * a * J) ^ 7 *
    ((6 + 6 * J ^ 2) * meanPoly (a * J) + 6 * a ^ 2 + 6 * a ^ 4 * J ^ 2)

private theorem extra_factor (a J : ℝ) :
    extra a J = 1 + 14 * a * J + J ^ 2 * extraAmp a J := by
  have h₁ : (1 + 2 * a * J) ^ 7 =
      1 + 14 * a * J + J ^ 2 * (4 * a ^ 2 * binomialTail (2 * a * J)) := by
    unfold binomialTail
    ring
  have h₂ : meanPoly J * meanPoly (a * J) =
      1 + J ^ 2 * ((6 + 6 * J ^ 2) * meanPoly (a * J) + 6 * a ^ 2 + 6 * a ^ 4 * J ^ 2) := by
    unfold meanPoly
    ring
  rw [extra, meanW3_eq, show 1 + a * J + a * J = 1 + 2 * a * J by ring, h₂, extraAmp, h₁]
  ring

theorem extra_expansion (a : ℝ) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧
      ∀ J, extra a J = 1 + 14 * a * J + quadratic a * J ^ 2 + J ^ 3 * R J := by
  have ha : AnalyticAt ℝ (extraAmp a) 0 := by
    unfold extraAmp binomialTail meanPoly
    fun_prop
  have h0 : extraAmp a 0 = quadratic a := by
    unfold extraAmp binomialTail quadratic meanPoly
    ring
  refine ⟨dslope (extraAmp a) 0, ha.dslope 0, fun J => ?_⟩
  have hd := sub_smul_dslope (extraAmp a) 0 J
  rw [sub_zero, smul_eq_mul, h0] at hd
  rw [extra_factor, sub_eq_iff_eq_add.mp hd.symm]
  ring

def Zcomplete (a J : ℝ) := Z₀ a J + extra a J

theorem Zcomplete_expansion {a D : ℝ} (h : Denominators a D) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 0 ∧ Zcomplete a =ᶠ[𝓝 0]
      fun J => 1 + (linear a + 14 * a) * J + quadratic a * J ^ 2 + J ^ 3 * R J := by
  obtain ⟨R, hr, he⟩ := extra_expansion a
  obtain ⟨S, hs, hz⟩ := Z₀_expansion h
  refine ⟨fun J => R J + cubic a + J ^ 2 * S J, by fun_prop, ?_⟩
  filter_upwards [hz] with J hj
  rw [Zcomplete, he, hj]
  ring

theorem Zcomplete_analytic {a D : ℝ} (h : Denominators a D) :
    AnalyticAt ℝ (Zcomplete a) 0 := by
  obtain ⟨R, hr, he⟩ := Zcomplete_expansion h
  exact (show AnalyticAt ℝ (fun J => 1 + (linear a + 14 * a) * J + quadratic a * J ^ 2 +
    J ^ 3 * R J) 0 by fun_prop).congr he.symm

theorem Zcomplete_second {a D : ℝ} (h : Denominators a D) :
    AnalyticAt ℝ (deriv (deriv (Zcomplete a))) 0 ∧
      deriv (deriv (Zcomplete a)) 0 = 2 * quadratic a := by
  obtain ⟨R, hr, he⟩ := Zcomplete_expansion h
  let G : ℝ → ℝ := fun J => quadratic a + J * R J
  have hg : AnalyticAt ℝ G 0 := by unfold G; fun_prop
  have hz : Zcomplete a =ᶠ[𝓝 0] fun J => 1 + (linear a + 14 * a) * J + J ^ 2 * G J := by
    filter_upwards [he] with J hj
    rw [hj]
    unfold G
    ring
  have hd := second_of_factor hg hz
  constructor
  · exact (show AnalyticAt ℝ (fun J => 2 * G J + 4 * J * deriv G J +
        J ^ 2 * deriv (deriv G) J) 0 by fun_prop).congr hd.symm
  · simpa [G] using hd.eq_of_nhds

theorem Zcomplete_second_pos {a D : ℝ} (h : Denominators a D) :
    ∀ᶠ J in 𝓝 (0 : ℝ), 0 < deriv (deriv (Zcomplete a)) J := by
  obtain ⟨ha, h0⟩ := Zcomplete_second h
  have hp : 0 < deriv (deriv (Zcomplete a)) 0 := by
    rw [h0]
    exact mul_pos (by norm_num) (quadratic_pos a)
  exact ha.continuousAt.eventually (lt_mem_nhds hp)

/-- Transfer the twist to any two functions which agree with the computed
series near the origin. Both conclusions hold on the same interval. -/
theorem twist_interval_of_eq {a D : ℝ} (ha : 0 < a) (h : Denominators a D)
    {F G : ℝ → ℝ} (hf : F =ᶠ[𝓝 0] Z₀ a) (hg : G =ᶠ[𝓝 0] Zcomplete a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℝ, 0 < J → J < ε →
      deriv (deriv F) J ≠ 0 ∧ deriv (deriv G) J ≠ 0 := by
  have hp : ∀ᶠ J in 𝓝[>] (0 : ℝ), deriv (deriv (Z₀ a)) J ≠ 0 :=
    (Z₀_second_ne_zero ha h).filter_mono (nhdsWithin_mono _
      (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hJ => (Set.mem_Ioi.mp hJ).ne'))
  have ht : ∀ᶠ J in 𝓝[>] (0 : ℝ), deriv (deriv F) J ≠ 0 ∧ deriv (deriv G) J ≠ 0 := by
    filter_upwards [hp, (Zcomplete_second_pos h).filter_mono nhdsWithin_le_nhds,
      hf.deriv.deriv.filter_mono nhdsWithin_le_nhds,
      hg.deriv.deriv.filter_mono nhdsWithin_le_nhds] with J h₁ h₂ e₁ e₂
    rw [e₁, e₂]
    exact ⟨h₁, h₂.ne'⟩
  obtain ⟨ε, hε, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  exact ⟨ε, hε, fun J hJ hJ' => he ⟨hJ, hJ'⟩⟩

/-- Both examples on the same open positive interval. -/
theorem twist_interval {a D : ℝ} (ha : 0 < a) (h : Denominators a D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℝ, 0 < J → J < ε →
      deriv (deriv (Z₀ a)) J ≠ 0 ∧ deriv (deriv (Zcomplete a)) J ≠ 0 :=
  twist_interval_of_eq ha h (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)

/-! ## Fourier coefficients and the mode products

We identify the spectral input from the actual one-angle integrals, using
the two geometric series of the Poisson kernel. -/

open scoped ComplexConjugate

def d (x : ℝ) : ℂ :=
  - (x : ℂ) * (x - Complex.I) / ↑(1 + x ^ 2 : ℝ)

theorem d_mul_conj (x : ℝ) : d x * conj (d x) = ↑(u x) := by
  have h : (↑(1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + x ^ 2 ≠ 0 by positivity)
  unfold d u
  rw [map_div₀, map_mul, map_neg, map_sub, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_pow]
  field_simp
  push_cast
  linear_combination - (x : ℂ) ^ 2 * Complex.I_sq

theorem d_norm_sq (x : ℝ) : ‖d x‖ ^ 2 = u x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', d_mul_conj]

theorem d_norm_lt (x : ℝ) : ‖d x‖ < 1 := by
  nlinarith [d_norm_sq x, u_lt_one x]

/-- Exponential in the undoubled angle. -/
def wave (k : ℤ) (θ : ℝ) : ℂ := Complex.exp (k * Complex.I * θ)

theorem wave_norm (k : ℤ) (θ : ℝ) : ‖wave k θ‖ = 1 := by
  rw [wave, show (k : ℂ) * Complex.I * θ = ↑((k : ℝ) * θ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem wave_add (k l : ℤ) (θ : ℝ) : wave (k + l) θ = wave k θ * wave l θ := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_neg (k : ℤ) (θ : ℝ) : wave (-k) θ = conj (wave k θ) := by
  simp [wave, ← Complex.exp_conj]

theorem wave_mul_nat (k : ℤ) (m : ℕ) (θ : ℝ) :
    wave (k * (m : ℤ)) θ = wave k θ ^ m := by
  rw [wave, wave, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

private theorem poisson_denom (x θ : ℝ) :
    (1 - d x * wave 2 θ) * (1 - conj (d x * wave 2 θ)) =
      (1 - ↑(u x)) * ↑(B x θ) := by
  let z := d x * wave 2 θ
  have hzz : z * conj z = ↑(u x) := by
    rw [Complex.mul_conj', show ‖z‖ = ‖d x‖ by simp [z, wave_norm],
      ← Complex.mul_conj', d_mul_conj]
  have hw : wave 2 θ = ↑(cos (2 * θ)) + ↑(sin (2 * θ)) * Complex.I := by
    rw [wave, show ((2 : ℤ) : ℂ) * Complex.I * θ = ↑(2 * θ : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  change (1 - z) * (1 - conj z) = _
  rw [show (1 - z) * (1 - conj z) = 1 - (z + conj z) + z * conj z by ring, hzz]
  have h : (↑(1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 1 + x ^ 2 ≠ 0 by positivity)
  unfold z d u B
  rw [hw, map_mul, map_div₀, map_mul, map_neg, map_sub, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_div]
  field_simp
  push_cast
  linear_combination -2 * (x : ℂ) * Complex.sin (2 * θ) * Complex.I_sq

/-- Coefficient with respect to the doubled angle. -/
def coeff (x : ℝ) : ℤ → ℂ :=
  Int.rec (fun m => d x ^ m) (fun m => conj (d x) ^ (m + 1))

@[simp] theorem coeff_nat (x : ℝ) (m : ℕ) : coeff x m = d x ^ m := rfl

@[simp] theorem coeff_neg_succ (x : ℝ) (m : ℕ) :
    coeff x (-(m + 1)) = conj (d x) ^ (m + 1) := rfl

@[simp] theorem coeff_zero (x : ℝ) : coeff x 0 = 1 := pow_zero (d x)

theorem coeff_mul_neg (x : ℝ) (m : ℤ) :
    coeff x m * coeff x (-m) = ↑(u x ^ m.natAbs) := by
  have hp : ∀ n : ℕ, coeff x (↑n) * coeff x (-↑n) = ↑(u x ^ n) := by
    rintro (_|n)
    · simp
    rw [coeff_nat, show (↑(n + 1) : ℤ) = (n : ℤ) + 1 by simp, coeff_neg_succ,
      ← mul_pow, d_mul_conj, Complex.ofReal_pow]
  cases m with
  | ofNat n => exact hp n
  | negSucc n =>
    change coeff x (-↑(n+1 : ℕ)) * coeff x (- -↑(n+1 : ℕ)) = ↑(u x ^ (n+1))
    rw [neg_neg, mul_comm]
    exact hp (n+1)

theorem coeff_summable (x : ℝ) : Summable (fun m : ℤ => ‖coeff x m‖) := by
  have h := summable_geometric_of_lt_one (norm_nonneg _) (d_norm_lt x)
  apply Summable.of_nat_of_neg_add_one
  · simpa only [coeff_nat, norm_pow] using h
  · simpa only [coeff_neg_succ, norm_pow, RCLike.norm_conj] using
      ((summable_nat_add_iff 1).mpr h)

theorem poisson_hasSum (x θ : ℝ) :
    HasSum (fun m : ℤ => coeff x m * wave (2 * m) θ) (1 / ↑(B x θ)) := by
  let z := d x * wave 2 θ
  have hz : ‖z‖ < 1 := by simpa [z, wave_norm] using d_norm_lt x
  have hc : ‖conj z‖ < 1 := by simpa using hz
  have hz' : 1 - z ≠ 0 := sub_ne_zero.mpr (by intro e; simp [← e] at hz)
  have hc' : 1 - conj z ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e, norm_one] at hc; exact lt_irrefl _ hc)
  have hb : (B x θ : ℂ) ≠ 0 := by exact_mod_cast (B_pos x θ).ne'
  have he : 1 / (B x θ : ℂ) = (1 - z)⁻¹ + (1 - conj z)⁻¹ * conj z := by
    have hzz : z * conj z = ↑(u x) := by
      rw [Complex.mul_conj', show ‖z‖ = ‖d x‖ by simp [z, wave_norm],
        ← Complex.mul_conj', d_mul_conj]
    have hh : (1 - z) * (1 - conj z) = (1 - z * conj z) * ↑(B x θ) := by
      rw [hzz]
      exact poisson_denom x θ
    field_simp
    linear_combination hh
  rw [he]
  apply HasSum.of_nat_of_neg_add_one
  · exact (hasSum_geometric_of_norm_lt_one hz).congr_fun
      (fun n => by rw [coeff_nat, wave_mul_nat, ← mul_pow])
  · apply ((hasSum_geometric_of_norm_lt_one hc).mul_right (conj z)).congr_fun
    intro n
    rw [coeff_neg_succ, mul_neg, wave_neg, ← Nat.cast_succ, wave_mul_nat, ← pow_succ]
    simp [z, mul_pow]

theorem integral_wave (k : ℤ) :
    (∫ θ in (0 : ℝ)..2 * π, wave k θ) = if k = 0 then ↑(2 * π : ℝ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, wave, intervalIntegral.integral_const, Complex.real_smul]
  rw [ite_eq_right hk]
  unfold wave
  have hn : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [integral_exp_mul_complex hn]
  push_cast
  rw [show (k : ℂ) * Complex.I * (2 * π) = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

def fourier (x : ℝ) (k : ℤ) : ℂ :=
  (∫ θ in (0 : ℝ)..2 * π, 1 / ↑(B x θ) * wave (-k) θ) / ↑(2 * π : ℝ)

private theorem fourier_hasSum (x : ℝ) (k : ℤ) :
    HasSum (fun m : ℤ => if 2 * m = k then coeff x m else 0) (fourier x k) := by
  let F : ℤ → ℝ → ℂ := fun m θ => coeff x m * wave (2 * m - k) θ
  have hs : HasSum (fun m => ∫ θ in (0 : ℝ)..2 * π, F m θ)
      (∫ θ in (0 : ℝ)..2 * π, 1 / ↑(B x θ) * wave (-k) θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m (_ : ℝ) => ‖coeff x m‖)
    · intro m
      exact (show Continuous (F m) by unfold F wave; fun_prop).aestronglyMeasurable
    · intro m
      filter_upwards with θ _
      simp [F, wave_norm]
    · filter_upwards with θ _
      exact coeff_summable x
    · exact intervalIntegrable_const
    · filter_upwards with θ _
      apply ((poisson_hasSum x θ).mul_right (wave (-k) θ)).congr_fun
      intro m
      dsimp only [F]
      rw [sub_eq_add_neg, wave_add, mul_assoc]
  apply (hs.div_const (↑(2 * π : ℝ) : ℂ)).congr_fun
  intro m
  rw [show (∫ θ in (0 : ℝ)..2 * π, F m θ) =
      coeff x m * (∫ θ in (0 : ℝ)..2 * π, wave (2 * m - k) θ) from
        intervalIntegral.integral_const_mul _ _, integral_wave]
  simp only [sub_eq_zero]
  split
  · have hp : (↑(2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * π ≠ 0 by positivity)
    rw [mul_div_cancel_right₀ _ hp]
  · simp

theorem fourier_even (x : ℝ) (m : ℤ) : fourier x (2 * m) = coeff x m := by
  rw [← (fourier_hasSum x (2 * m)).tsum_eq, tsum_eq_single m]
  · simp
  intro n hn
  rw [ite_eq_right (by omega)]

theorem fourier_other (x : ℝ) (k : ℤ) (hk : ∀ m : ℤ, 2 * m ≠ k) :
    fourier x k = 0 := by
  rw [← (fourier_hasSum x k).tsum_eq]
  simp [hk]

/-- Fourier coefficient of the two-angle W = 1/(B₁ B₂). -/
def Wcoeff (k : ℤ × ℤ) (x y : ℝ) : ℂ :=
  (∫ θ in (0 : ℝ)..2 * π, (∫ φ in (0 : ℝ)..2 * π,
    1 / ↑(B x θ * B y φ) * (wave (-k.1) θ * wave (-k.2) φ)) /
      ↑(2 * π : ℝ)) / ↑(2 * π : ℝ)

theorem Wcoeff_eq (k : ℤ × ℤ) (x y : ℝ) :
    Wcoeff k x y = fourier x k.1 * fourier y k.2 := by
  have he : ∀ θ φ, 1 / ↑(B x θ * B y φ) * (wave (-k.1) θ * wave (-k.2) φ) =
      1 / ↑(B x θ) * wave (-k.1) θ * (1 / ↑(B y φ) * wave (-k.2) φ) := by
    intro θ φ
    rw [Complex.ofReal_mul, one_div, mul_inv, one_div, one_div]
    ring
  unfold Wcoeff fourier
  simp_rw [he, intervalIntegral.integral_const_mul, mul_div_assoc]
  rw [intervalIntegral.integral_mul_const]
  ring

def double (m : ℤ × ℤ) : ℤ × ℤ := (2 * m.1, 2 * m.2)

theorem Wcoeff_double (m : ℤ × ℤ) (x y : ℝ) :
    Wcoeff (double m) x y = coeff x m.1 * coeff y m.2 := by
  simp [Wcoeff_eq, double, fourier_even]

theorem Wcoeff_other (k : ℤ × ℤ) (h : k ∉ Set.range double) (x y : ℝ) :
    Wcoeff k x y = 0 := by
  rw [Wcoeff_eq]
  by_cases h₁ : ∃ m : ℤ, 2 * m = k.1
  · obtain ⟨m, hm⟩ := h₁
    have h₂ : ∀ n : ℤ, 2 * n ≠ k.2 := fun n hn =>
      h ⟨(m,n), Prod.ext hm hn⟩
    rw [fourier_other _ _ h₂, mul_zero]
  · rw [fourier_other _ _ (not_exists.mp h₁), zero_mul]

theorem Wcoeff_mul_neg (m : ℤ × ℤ) (x y : ℝ) :
    Wcoeff (double m) x y * Wcoeff (-(double m)) x y =
      ↑(u x ^ m.1.natAbs * u y ^ m.2.natAbs) := by
  rw [show -(double m) = double (-m) by simp [double], Wcoeff_double, Wcoeff_double,
    Prod.fst_neg, Prod.snd_neg, mul_mul_mul_comm, coeff_mul_neg, coeff_mul_neg,
    Complex.ofReal_mul]

theorem Wcoeff_zero (x y : ℝ) : Wcoeff (0, 0) x y = 1 := by
  simpa [double] using Wcoeff_double (0, 0) x y

/-! ## Regrouping the full integer lattice -/

/-- The mode product is real even before restricting to the ray. -/
theorem Wcoeff_product_real (k : ℤ × ℤ) (x y : ℝ) :
    Wcoeff k x y * Wcoeff (-k) x y = ↑(Wcoeff k x y * Wcoeff (-k) x y).re := by
  by_cases hk : k ∈ Set.range double
  · obtain ⟨m,rfl⟩ := hk
    rw [Wcoeff_mul_neg, Complex.ofReal_re]
  · simp [Wcoeff_other k hk]

/-- One term of the normal-form sum, with the prefactor included.
The zero index has value zero, so this can be summed over the entire lattice. -/
def spectralTerm (a x y : ℝ) (k : ℤ × ℤ) : ℝ :=
  let F := fun t : ℝ =>
    (Wcoeff k (x + k.1 * t) (y + k.2 * t) *
      Wcoeff (-k) (x + k.1 * t) (y + k.2 * t)).re
  (-(1 / 2)) * (deriv F 0 / (k.1 * a - k.2))

@[simp] theorem spectralTerm_zero (a x y : ℝ) : spectralTerm a x y (0, 0) = 0 := by
  simp [spectralTerm]

theorem spectralTerm_other (a x y : ℝ) (k : ℤ × ℤ) (hk : k ∉ Set.range double) :
    spectralTerm a x y k = 0 := by
  simp [spectralTerm, Wcoeff_other _ hk]

def reducedTerm (a x y : ℝ) (m : ℤ × ℤ) : ℝ :=
  single a m.1 m.2 (fun v w => u v ^ m.1.natAbs * u w ^ m.2.natAbs) x y

theorem spectralTerm_double (a x y : ℝ) (m : ℤ × ℤ) :
    spectralTerm a x y (double m) = reducedTerm a x y m := by
  unfold spectralTerm
  simp only [Wcoeff_mul_neg, Complex.ofReal_re]
  simp only [double, reducedTerm, single, Int.cast_mul, Int.cast_ofNat]
  rw [show 2 * (m.1 : ℝ) * a - 2 * m.2 = 2 * (m.1 * a - m.2) by ring]

theorem reducedTerm_neg (a x y : ℝ) (m : ℤ × ℤ) :
    reducedTerm a x y (-m) = reducedTerm a x y m := by
  have hx := ((hasDerivAt_u x).fun_pow m.1.natAbs)
  have hy := ((hasDerivAt_u y).fun_pow m.2.natAbs)
  simp only [reducedTerm, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.cast_neg]
  rw [single_eq _ _ _ _ _ hx hy, single_eq _ _ _ _ _ hx hy,
    show -(m.1 : ℝ) * a - -m.2 = -(m.1 * a - m.2) by ring, div_neg]
  ring

private theorem double_injective : Function.Injective double := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [double] at h
  exact Prod.ext h.1 h.2

theorem hasSum_spectralTerm_iff (a x y z : ℝ) :
    HasSum (spectralTerm a x y) z ↔ HasSum (reducedTerm a x y) z := by
  rw [← double_injective.hasSum_iff (spectralTerm_other a x y)]
  simp only [Function.comp_def, spectralTerm_double]

/-- The four disjoint parts of the half-lattice are the positive horizontal
and vertical axes and the open upper and lower right quadrants. -/
private abbrev Half := (ℕ ⊕ ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

private def rep : Half → ℤ × ℤ
  | .inl (.inl i) => (i + 1, 0)
  | .inl (.inr j) => (0, j + 1)
  | .inr (.inl (i,j)) => (i + 1, j + 1)
  | .inr (.inr (i,j)) => (i + 1, -(j + 1))

private theorem rep_injective : Function.Injective rep := by
  rintro ((i|j)|(⟨i,j⟩|⟨i,j⟩)) ((k|l)|(⟨k,l⟩|⟨k,l⟩)) h <;>
    simp [rep] at h ⊢ <;> omega

private theorem rep_ne_neg (m n : Half) : rep m ≠ - rep n := by
  rcases m with ((i|j)|(⟨i,j⟩|⟨i,j⟩)) <;>
    rcases n with ((k|l)|(⟨k,l⟩|⟨k,l⟩)) <;>
    simp [rep] <;> omega

private def lattice : Half ⊕ Half → ℤ × ℤ
  | .inl m => rep m
  | .inr n => -rep n

private theorem lattice_injective : Function.Injective lattice := by
  rintro (m|m) (n|n) h
  · exact congrArg Sum.inl (rep_injective h)
  · exact (rep_ne_neg m n h).elim
  · exact (rep_ne_neg n m h.symm).elim
  · exact congrArg Sum.inr (rep_injective (neg_injective h))

private theorem lattice_covers (m : ℤ × ℤ) (hm : m ∉ Set.range lattice) : m = (0, 0) := by
  rcases m with ⟨(_|i)|i, (_|j)|j⟩
  · rfl
  · exact (hm ⟨.inl (.inl (.inr j)), rfl⟩).elim
  · exact (hm ⟨.inr (.inl (.inr j)), rfl⟩).elim
  · exact (hm ⟨.inl (.inl (.inl i)), rfl⟩).elim
  · exact (hm ⟨.inl (.inr (.inl (i,j))), rfl⟩).elim
  · exact (hm ⟨.inl (.inr (.inr (i,j))), rfl⟩).elim
  · exact (hm ⟨.inr (.inl (.inl i)), rfl⟩).elim
  · exact (hm ⟨.inr (.inr (.inr (i,j))), by simp [lattice, rep]; omega⟩).elim
  · exact (hm ⟨.inr (.inr (.inl (i,j))), rfl⟩).elim

private theorem hasSum_by_pairs {f : ℤ × ℤ → ℝ} {z : ℝ} (h0 : f (0,0) = 0)
    (he : ∀ m, f (-m) = f m) (h : HasSum (fun k => f (rep k) + f (-rep k)) z) :
    HasSum f z := by
  rw [← lattice_injective.hasSum_iff (f := f) (fun m hm => by rw [lattice_covers m hm, h0])]
  have hh : HasSum (fun k => f (rep k)) (z / 2) := by
    apply (h.div_const 2).congr_fun
    intro k
    rw [he]
    ring
  rw [show z = z / 2 + z / 2 by ring]
  apply HasSum.sum
  · exact hh
  · exact hh.congr_fun (fun k => he (rep k))

private theorem natAbs_succ (i : ℕ) : ((i : ℤ) + 1).natAbs = i + 1 := by omega

theorem reducedTerm_horizontal (a x y : ℝ) (i : ℕ) :
    reducedTerm a x y (i + 1, 0) + reducedTerm a x y (-(i + 1), 0) =
      -(duPow i x / a) := by
  have hx := pair_eq a (i + 1) 0 x y (hasDerivAt_u_pow i x) (hasDerivAt_const y (1 : ℝ))
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  simp only [neg_zero, zero_mul, mul_zero, mul_one, add_zero, sub_zero,
    neg_div, mul_div_mul_left _ _ hi] at hx
  simpa only [reducedTerm, Int.natAbs_neg, natAbs_succ, Int.cast_neg, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Int.cast_zero, Int.natAbs_zero, pow_zero, mul_one] using hx

theorem reducedTerm_vertical (a x y : ℝ) (j : ℕ) :
    reducedTerm a x y (0, j + 1) + reducedTerm a x y (0, -(j + 1)) =
      duPow j y := by
  have hy := pair_eq a 0 (j + 1) x y (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_u_pow j y)
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  simp only [neg_zero, zero_mul, mul_one, zero_add, zero_sub, neg_div_neg_eq,
    mul_div_cancel_left₀ _ hj] at hy
  simpa only [reducedTerm, Int.natAbs_neg, natAbs_succ, Int.cast_neg, Int.cast_add,
    Int.cast_natCast, Int.cast_one, Int.cast_zero, Int.natAbs_zero, pow_zero, one_mul] using hy

private theorem reducedTerm_mixed_pos (a x y : ℝ) (i j : ℕ) :
    reducedTerm a x y (i + 1, j + 1) + reducedTerm a x y (-(i + 1), -(j + 1)) =
      mixedPair a 1 x y (i,j) := by
  simp only [reducedTerm, mixedPair, Int.natAbs_neg, natAbs_succ, Int.cast_neg,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  simp

private theorem reducedTerm_mixed_neg (a x y : ℝ) (i j : ℕ) :
    reducedTerm a x y (i + 1, -(j + 1)) + reducedTerm a x y (-(i + 1), j + 1) =
      mixedPair a (-1) x y (i,j) := by
  simp only [reducedTerm, mixedPair, Int.natAbs_neg, natAbs_succ, Int.cast_neg,
    Int.cast_add, Int.cast_natCast, Int.cast_one]
  simp

/-- Near zero, the full Fourier sum converges absolutely to the grouped
expression. Thus the computation is independent of the order of summation. -/
theorem hasSum_spectralTerm {a D : ℝ} (h : Denominators a D) :
    ∀ᶠ J in 𝓝 (0 : ℝ), HasSum (spectralTerm a J (a * J)) (Z₀ a J) := by
  filter_upwards [hasSum_mixedPair h (s := 1) (by simp),
    hasSum_mixedPair h (s := -1) (by simp)] with J hp hn
  rw [hasSum_spectralTerm_iff, Z₀, (hasSum_pure a J (a * J)).tsum_eq,
    show -2 * (J / a - a * J) = -(2 * J / a) + 2 * (a * J) by ring, add_assoc]
  apply hasSum_by_pairs _ (reducedTerm_neg a J (a * J))
  · apply HasSum.sum
    · apply HasSum.sum
      · apply ((hasSum_duPow J).div_const a).neg.congr_fun
        intro i
        simpa only [Function.comp_apply, rep, Prod.neg_mk, neg_zero] using
          reducedTerm_horizontal a J (a * J) i
      · apply (hasSum_duPow (a * J)).congr_fun
        intro j
        simpa only [Function.comp_apply, rep, Prod.neg_mk, neg_zero] using
          reducedTerm_vertical a J (a * J) j
    · apply HasSum.sum
      · apply hp.summable.hasSum.congr_fun
        rintro ⟨i,j⟩
        exact reducedTerm_mixed_pos a J (a * J) i j
      · apply hn.summable.hasSum.congr_fun
        rintro ⟨i,j⟩
        simpa only [Function.comp_apply, rep, Prod.neg_mk, neg_neg] using
          reducedTerm_mixed_neg a J (a * J) i j
  · simp [reducedTerm, single]

/-- The exact lattice denominator hypothesis in §4 implies the restricted
mixed-mode estimate used here. -/
theorem Denominators.of_lattice {a D : ℝ}
    (h : ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 →
      Real.exp (-(D * (|(m : ℝ)| + |(n : ℝ)|))) ≤ |(m : ℝ) * a - n|) :
    Denominators a D := by
  intro s hs i j
  have hi : 0 ≤ (i : ℝ) + 1 := by positivity
  have hj : 0 ≤ (j : ℝ) + 1 := by positivity
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · simpa [abs_of_nonneg hi, abs_of_nonneg hj] using h (i + 1) (j + 1) (by omega)
  · simpa only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, abs_neg,
      abs_of_nonneg hi, abs_of_nonneg hj, neg_one_mul] using h (i + 1) (-(j + 1)) (by omega)

/-- Z on the ray written directly as in (ell-twist), in terms of angular integrals. -/
def spectralRay (a : ℝ) (C : ℝ → ℝ → ℝ) (J : ℝ) : ℝ :=
  C J (a * J) * meanW3 J (a * J) + ∑' k, spectralTerm a J (a * J) k

def completeC (a x y : ℝ) := (1 + a * x + y) ^ 7

theorem spectralRay_zero {a D : ℝ} (h : Denominators a D) :
    spectralRay a (fun _ _ => 0) =ᶠ[𝓝 0] Z₀ a := by
  filter_upwards [hasSum_spectralTerm h] with J hj
  rw [spectralRay, hj.tsum_eq, zero_mul, zero_add]

theorem spectralRay_complete {a D : ℝ} (h : Denominators a D) :
    spectralRay a (completeC a) =ᶠ[𝓝 0] Zcomplete a := by
  filter_upwards [hasSum_spectralTerm h] with J hj
  rw [spectralRay, hj.tsum_eq, add_comm]
  rfl

/-- The conclusion of the twist paragraph for the original spectral formula. -/
theorem spectral_twist_interval {a D : ℝ} (ha : 0 < a) (h : Denominators a D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℝ, 0 < J → J < ε →
      deriv (deriv (spectralRay a (fun _ _ => 0))) J ≠ 0 ∧
      deriv (deriv (spectralRay a (completeC a))) J ≠ 0 :=
  twist_interval_of_eq ha h (spectralRay_zero h) (spectralRay_complete h)

end Elliptic.Twist
