module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Ratios

/-!
# Exclusion of the two degenerate ratios in §3

The sextic calculation singles out the rational squares 1 and 1/8.
Liouville's theorem rules out every rational square for irrational exceptional ratios.
-/

@[expose] public section

noncomputable section

namespace Elliptic

variable {a : ℝ}

/-- An irrational exceptional ratio cannot satisfy a nonzero integer polynomial. -/
theorem Exceptional.transcendental (ha : Exceptional a) (hi : Irrational a) :
    Transcendental ℤ a :=
  (ha.liouville hi).transcendental

/-- The ratio is also transcendental over the rationals. -/
theorem Exceptional.transcendental_rat (ha : Exceptional a) (hi : Irrational a) :
    Transcendental ℚ a := by
  let : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact (ha.transcendental hi).extendScalars ℚ

theorem Exceptional.sq_irrational (ha : Exceptional a) (hi : Irrational a) :
    Irrational (a ^ 2) :=
  ((ha.transcendental_rat hi).pow (by decide : 0 < 2)).irrational

theorem Exceptional.sq_ne_one (ha : Exceptional a) (hi : Irrational a) :
    a ^ 2 ≠ 1 :=
  (ha.sq_irrational hi).ne_one

theorem Exceptional.sq_ne_one_div_eight (ha : Exceptional a) (hi : Irrational a) :
    a ^ 2 ≠ 1 / 8 := by
  simpa using (ha.sq_irrational hi).ne_rat (1 / 8)

/-- The degree-ten and complete examples both avoid the degeneracy in §3. -/
theorem Exceptional.exclusion (ha : Exceptional a) (hi : Irrational a) (_hpos : 0 < a) :
    a ^ 2 ≠ 1 ∧ a ^ 2 ≠ 1 / 8 :=
  ⟨ha.sq_ne_one hi, ha.sq_ne_one_div_eight hi⟩

end Elliptic

end
