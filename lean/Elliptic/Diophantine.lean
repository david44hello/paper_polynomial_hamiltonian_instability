-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Elliptic.Definitions

/-!
# The Diophantine example in §2

For the frequencies `(√2, -1, √3)`, multiply the linear form by the three
forms obtained by changing signs of the radicals. The product is a nonzero
integer for every nonzero integer triple. Bounding the other three factors
by twice the sum of the absolute coefficients gives exponent three.
-/

@[expose] public section
noncomputable section

namespace Elliptic.Diophantine

open Real

/-- The pairing with the signed frequencies of the rational example. -/
def linearForm (a b c : ℤ) : ℝ :=
  (a : ℝ) * √2 - (b : ℝ) + (c : ℝ) * √3

/-- Integer expression for the product of the four conjugates. -/
def normInt (a b c : ℤ) : ℤ :=
  (b ^ 2 - 2 * a ^ 2 - 3 * c ^ 2) ^ 2 - 6 * (2 * a * c) ^ 2

/-- Flipping both radicals leaves a product in the quadratic field of `√6`. -/
theorem pair_product (a b c : ℤ) :
    linearForm a b c * linearForm (-a) b (-c) =
      ((b ^ 2 - 2 * a ^ 2 - 3 * c ^ 2 : ℤ) : ℝ) - ((2 * a * c : ℤ) : ℝ) * √6 := by
  calc
    _ = (b : ℝ) ^ 2 - (a : ℝ) ^ 2 * (√2) ^ 2 - (c : ℝ) ^ 2 * (√3) ^ 2 -
        2 * a * c * (√2 * √3) := by
      simp only [linearForm, Int.cast_neg]
      ring
    _ = _ := by
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 3 = 6 by norm_num]
      push_cast
      ring

/-- The four conjugates, grouped in pairs with opposite radical signs. -/
theorem normInt_eq_product (a b c : ℤ) :
    (normInt a b c : ℝ) =
      (linearForm a b c * linearForm (-a) b (-c)) *
      (linearForm (-a) b c * linearForm a b (-c)) := by
  have hp := pair_product (-a) b c
  rw [neg_neg] at hp
  rw [pair_product, hp, normInt]
  push_cast
  linear_combination (2 * (a : ℝ) * c) ^ 2 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

/-- A zero would make `2ac√6` an integer, so one of the radical terms
vanishes. Irrationality of the remaining radical then forces all three coefficients to vanish. -/
theorem linearForm_eq_zero_iff (a b c : ℤ) :
    linearForm a b c = 0 ↔ (a, b, c) = (0, 0, 0) := by
  constructor
  · intro h
    have hp := pair_product a b c
    rw [h, zero_mul] at hp
    have hac : 2 * a * c = 0 := by
      by_contra hn
      have hirr : Irrational √6 := by norm_num
      exact (hirr.intCast_mul hn).ne_int _ (sub_eq_zero.mp hp.symm).symm
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hac
    rcases hac with rfl | rfl
    · have hc : c = 0 := by
        by_contra hn
        have hirr : Irrational √3 := by norm_num
        apply (hirr.intCast_mul hn).ne_int b
        simp only [linearForm, Int.cast_zero, zero_mul] at h
        linarith
      subst c
      simpa [linearForm] using h
    · have ha : a = 0 := by
        by_contra hn
        apply (irrational_sqrt_two.intCast_mul hn).ne_int b
        simpa [linearForm, sub_eq_zero] using h
      subst a
      simpa [linearForm] using h
  · simp only [Prod.mk.injEq]
    rintro ⟨rfl, rfl, rfl⟩
    simp [linearForm]

/-- Nonresonance of `(√2, -1, √3)` over the integers. -/
theorem nonresonance (a b c : ℤ) (h : (a, b, c) ≠ (0, 0, 0)) :
    linearForm a b c ≠ 0 :=
  mt (linearForm_eq_zero_iff a b c).mp h

/-- Nonresonance also applies to every sign change in the norm. -/
theorem normInt_ne_zero (a b c : ℤ) (h : (a, b, c) ≠ (0, 0, 0)) :
    normInt a b c ≠ 0 := by
  apply (Int.cast_ne_zero (α := ℝ)).mp
  rw [normInt_eq_product]
  refine mul_ne_zero (mul_ne_zero (nonresonance a b c h) ?_) (mul_ne_zero ?_ ?_)
  all_goals apply nonresonance; simpa using h

/-- The ℓ¹ norm of the integer coefficients, viewed as a real number. -/
def height (a b c : ℤ) : ℝ :=
  |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)|

theorem height_pos (a b c : ℤ) (h : (a, b, c) ≠ (0, 0, 0)) :
    0 < height a b c := by
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at h
  unfold height
  rcases h with ha | hb | hc <;> positivity

/-- This bound also holds for every conjugate since signs do not affect the height. -/
theorem abs_linearForm_le (a b c : ℤ) :
    |linearForm a b c| ≤ 2 * height a b c := by
  have h₂ : √2 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have h₃ : √3 ≤ 2 := by rw [sqrt_le_iff]; norm_num
  calc
    |linearForm a b c| ≤ |(a : ℝ) * √2 - b| + |(c : ℝ) * √3| := abs_add_le _ _
    _ ≤ |(a : ℝ) * √2| + |(b : ℝ)| + |(c : ℝ) * √3| :=
      add_le_add_left (abs_sub _ _) _
    _ = |(a : ℝ)| * √2 + |(b : ℝ)| + |(c : ℝ)| * √3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_nonneg (sqrt_nonneg _)]
    _ ≤ |(a : ℝ)| * 2 + |(b : ℝ)| + |(c : ℝ)| * 2 := by gcongr
    _ ≤ 2 * height a b c := by
      unfold height
      linarith only [abs_nonneg (b : ℝ)]

/-- The norm has absolute value at least one. Each of the three other factors
has absolute value at most twice the coefficient height. -/
theorem one_le_abs_mul (a b c : ℤ) (h : (a, b, c) ≠ (0, 0, 0)) :
    1 ≤ |linearForm a b c| * (2 * height a b c) ^ 3 := by
  have hN : (1 : ℝ) ≤ |(normInt a b c : ℝ)| := by
    exact_mod_cast Int.one_le_abs (normInt_ne_zero a b c h)
  rw [normInt_eq_product, abs_mul, abs_mul, abs_mul] at hN
  have h₁ : |linearForm (-a) b (-c)| ≤ 2 * height a b c := by
    simpa [height] using abs_linearForm_le (-a) b (-c)
  have h₂ : |linearForm (-a) b c| ≤ 2 * height a b c := by
    simpa [height] using abs_linearForm_le (-a) b c
  have h₃ : |linearForm a b (-c)| ≤ 2 * height a b c := by
    simpa [height] using abs_linearForm_le a b (-c)
  have hpos := height_pos a b c h
  refine hN.trans ?_
  calc
    _ ≤ (|linearForm a b c| * (2 * height a b c)) *
        ((2 * height a b c) * (2 * height a b c)) := by gcongr
    _ = _ := by ring

/-- Explicit Diophantine inequality with constant `1/8` and exponent `3`. -/
theorem lower_bound (a b c : ℤ) (h : (a, b, c) ≠ (0, 0, 0)) :
    1 / (8 * height a b c ^ 3) ≤ |linearForm a b c| := by
  have hpos := height_pos a b c h
  apply (div_le_iff₀ (by positivity : 0 < 8 * height a b c ^ 3)).mpr
  simpa only [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] using one_le_abs_mul a b c h

theorem dotProduct_frequency (k : Fin 3 → ℤ) :
    (fun i ↦ (k i : ℝ)) ⬝ᵥ frequency = linearForm (k 0) (k 1) (k 2) := by
  simp [dotProduct, Fin.sum_univ_three, frequency, linearForm, sub_eq_add_neg]

private theorem triple_ne_zero {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (k 0, k 1, k 2) ≠ (0, 0, 0) := by
  simp only [ne_eq, Prod.mk.injEq]
  rintro ⟨h₀, h₁, h₂⟩
  apply hk
  funext i
  fin_cases i <;> simp [h₀, h₁, h₂]

/-- No nonzero integer mode annihilates the frequency vector. -/
theorem frequency_nonresonant (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    (fun i ↦ (k i : ℝ)) ⬝ᵥ frequency ≠ 0 := by
  rw [dotProduct_frequency]
  exact nonresonance _ _ _ (triple_ne_zero hk)

/-- Vector form of the Diophantine bound with the ℓ¹ coefficient norm. -/
theorem frequency_lower_bound (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    1 / (8 * (∑ i, |(k i : ℝ)|) ^ 3) ≤ |(fun i ↦ (k i : ℝ)) ⬝ᵥ frequency| := by
  rw [dotProduct_frequency, Fin.sum_univ_three]
  exact lower_bound _ _ _ (triple_ne_zero hk)

end Elliptic.Diophantine
