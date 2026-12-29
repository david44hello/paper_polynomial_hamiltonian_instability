-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Elliptic.Defs

/-!
# Exceptional frequency ratios

Sections 1 and 2. The approximation condition is a dense Gδ
since it is a countable intersection of open sets containing all rationals.
For nullity we compare irrational solutions with the Liouville numbers.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace Elliptic

/-- Positive integer rates suffice for all positive real rates. -/
theorem exceptional_eq_iInter_iUnion :
    {a : ℝ | Exceptional a} =
      ⋂ k : ℕ, ⋂ N : ℕ, ⋃ q : ℕ, ⋃ (_ : N ≤ q), ⋃ (_ : 0 < q), ⋃ p : ℤ,
        {a : ℝ | |(q : ℝ) * a - p| < Real.exp (-((k : ℝ) + 1) * q)} := by
  ext a
  simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
  constructor
  · exact fun ha k => ha (k + 1) (by positivity)
  · intro ha D _ N
    obtain ⟨k, hk⟩ := exists_nat_gt D
    obtain ⟨q, hN, hq, p, hp⟩ := ha k N
    exact ⟨q, hN, hq, p, hp.trans_le (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) q.cast_nonneg))⟩

theorem isGδ_exceptional : IsGδ {a : ℝ | Exceptional a} := by
  rw [exceptional_eq_iInter_iUnion]
  refine .iInter fun k => .iInter_of_isOpen fun N => ?_
  refine isOpen_iUnion fun q => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun p => ?_
  exact isOpen_lt (by fun_prop) continuous_const

/-- Repeating a rational's numerator and denominator gives exact approximations. -/
theorem exceptional_rat (r : ℚ) : Exceptional (r : ℝ) := by
  intro D _ N
  have heq : (r.den : ℝ) * (r : ℝ) = r.num := by
    rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero)]
  refine ⟨(N + 1) * r.den, (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ r.pos),
    Nat.mul_pos (Nat.succ_pos N) r.pos, (↑(N + 1 : ℕ) : ℤ) * r.num, ?_⟩
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, heq, sub_self, abs_zero]
  exact Real.exp_pos _

theorem dense_exceptional : Dense {a : ℝ | Exceptional a} := by
  refine Rat.isDenseEmbedding_coe_real.dense.mono ?_
  rintro _ ⟨r, rfl⟩
  exact exceptional_rat r

/-- The irrational exceptional ratios form a residual set in the real line. -/
theorem residual_irrational_exceptional :
    {a : ℝ | Irrational a ∧ Exceptional a} ∈ residual ℝ :=
  eventually_residual_irrational.and (residual_of_dense_Gδ isGδ_exceptional dense_exceptional)

theorem dense_irrational_exceptional : Dense {a : ℝ | Irrational a ∧ Exceptional a} :=
  dense_of_mem_residual residual_irrational_exceptional

/-- Rate n + 1 dominates the inverse power of order n since q ≤ exp q. -/
theorem Exceptional.liouville {a : ℝ} (ha : Exceptional a) (hi : Irrational a) :
    Liouville a := by
  intro n
  obtain ⟨q, hq, hpos, p, hp⟩ := ha ((n : ℝ) + 1) (by positivity) 2
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hpos
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hpos
  refine ⟨p, q, by omega, hi.ne_rational _ _, ?_⟩
  rw [Int.cast_natCast, sub_div' hq0.ne', abs_div, abs_of_pos hq0, mul_comm a]
  refine (div_le_self (abs_nonneg _) hq1).trans_lt (hp.trans_le ?_)
  calc
    Real.exp (-((n : ℝ) + 1) * q) ≤ Real.exp (-(n : ℝ) * q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hq0.le)
    _ = 1 / Real.exp q ^ n := by
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, one_div]
    _ ≤ 1 / (q : ℝ) ^ n := by
      apply one_div_le_one_div_of_le (pow_pos hq0 n)
      exact pow_le_pow_left₀ hq0.le (by linarith [Real.add_one_le_exp q]) n

/-- Lebesgue nullity via Mathlib's Borel–Cantelli theorem for Liouville numbers. -/
theorem volume_irrational_exceptional :
    volume {a : ℝ | Irrational a ∧ Exceptional a} = 0 :=
  measure_mono_null (fun _ ha => ha.2.liouville ha.1) volume_setOfPred_liouville

/-- Density in the subspace of positive irrational frequency ratios. -/
theorem dense_exceptional_positive_irrational :
    Dense {a : {x : ℝ // 0 < x ∧ Irrational x} | Exceptional a.val} := by
  intro a
  apply closure_subtype.mpr
  refine closure_mono ?_ (dense_irrational_exceptional.open_subset_closure_inter
    (isOpen_Ioi (a := (0 : ℝ))) a.property.1)
  rintro x ⟨hx, hi, he⟩
  exact ⟨⟨x, hx, hi⟩, he, rfl⟩

/-- Residuality in the topology of the positive irrational ratios. -/
theorem residual_exceptional_positive_irrational :
    {a : {x : ℝ // 0 < x ∧ Irrational x} | Exceptional a.val} ∈
      residual {x : ℝ // 0 < x ∧ Irrational x} :=
  residual_of_dense_Gδ (isGδ_exceptional.preimage continuous_subtypeVal)
    dense_exceptional_positive_irrational

/-- Nullity for Lebesgue measure restricted to positive irrational ratios. -/
theorem volume_restrict_exceptional_positive_irrational :
    volume.restrict {x : ℝ | 0 < x ∧ Irrational x} {a | Exceptional a} = 0 := by
  rw [Measure.restrict_apply isGδ_exceptional.measurableSet]
  refine measure_mono_null ?_ volume_irrational_exceptional
  exact fun _ ha => ⟨ha.2.2, ha.1⟩

/-- Equivalently, the exceptional subset is null for the induced measure on the subtype. -/
theorem volume_exceptional_positive_irrational :
    volume.comap (Subtype.val : {x : ℝ // 0 < x ∧ Irrational x} → ℝ)
      {a | Exceptional a.val} = 0 := by
  have hs : MeasurableSet {x : ℝ | 0 < x ∧ Irrational x} :=
    measurableSet_Ioi.inter IsGδ.setOfPred_irrational.measurableSet
  erw [(MeasurableEmbedding.subtypeVal hs).comap_apply]
  refine measure_mono_null ?_ volume_irrational_exceptional
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a.property.2, ha⟩

end Elliptic

end
