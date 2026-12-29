-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Elliptic.Definitions

@[expose] public section

noncomputable section

namespace Elliptic

open Filter

private theorem infDist_int_eq_abs_sub_round (x : ℝ) :
    Metric.infDist x (Set.range ((↑) : ℤ → ℝ)) = |x - round x| := by
  apply le_antisymm
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem (Set.mem_range_self (round x))
  · apply (Metric.le_infDist (Set.range_nonempty _)).2
    rintro _ ⟨p, rfl⟩
    rw [Real.dist_eq]
    exact round_le x p

variable {a : ℝ}

/-- A logarithmic threshold is crossed exactly when some integer attains the
corresponding exponential accuracy. -/
theorem lt_logApproxRate_iff (ha : Irrational a) {q : ℕ} (hq : 0 < q) (D : ℝ) :
    D < logApproxRate a q ↔ ∃ p : ℤ, |(q : ℝ) * a - p| < Real.exp (-D * q) := by
  have hd : 0 < |(q : ℝ) * a - round ((q : ℝ) * a)| :=
    abs_pos.mpr (sub_ne_zero.mpr ((ha.natCast_mul hq.ne').ne_int _))
  rw [logApproxRate, infDist_int_eq_abs_sub_round, one_div_mul_eq_div,
    lt_div_iff₀ (Nat.cast_pos.mpr hq), one_div, Real.log_inv, lt_neg,
    Real.log_lt_iff_lt_exp hd, neg_mul]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨p, hp⟩ => (round_le _ p).trans_lt hp⟩

/-- The approximation condition in Theorem 1.1(a), with limsup in the extended reals. -/
theorem exceptional_iff_limsup_eq_top (ha : Irrational a) :
    Exceptional a ↔ limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤ := by
  rw [eq_top_iff, le_limsup_iff]
  constructor
  · intro h y hy
    obtain ⟨D, hyD, _⟩ := EReal.exists_between_coe_real hy
    apply frequently_atTop.mpr
    intro N
    obtain ⟨q, hN, hq, hp⟩ := h (max D 1) (lt_max_of_lt_right zero_lt_one) N
    exact ⟨q, hN, hyD.trans (EReal.coe_lt_coe
      ((le_max_left D 1).trans_lt ((lt_logApproxRate_iff ha hq _).mpr hp)))⟩
  · intro h D _ N
    obtain ⟨q, hq, hD⟩ := frequently_atTop.mp (h D (EReal.coe_lt_top D)) (max N 1)
    obtain ⟨hN, hpos⟩ := max_le_iff.mp hq
    exact ⟨q, hN, hpos, (lt_logApproxRate_iff ha hpos D).mp (EReal.coe_lt_coe_iff.mp hD)⟩

/-- Increasing the exponent excludes every positive denominator below a fixed cutoff. -/
private theorem bound_small_denominators (ha : Irrational a) (D : ℝ) (N : ℕ) :
    ∃ C : ℝ, D ≤ C ∧ ∀ q : ℕ, 0 < q → q < N →
      ∀ p : ℤ, Real.exp (-C * q) ≤ |(q : ℝ) * a - p| := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iio N).image (logApproxRate a)).bddAbove
  refine ⟨max D B, le_max_left _ _, ?_⟩
  intro q hq hN p
  have hle : logApproxRate a q ≤ B := hB ⟨q, hN, rfl⟩
  exact le_of_not_gt fun hp =>
    (hle.trans (le_max_right D B)).not_gt ((lt_logApproxRate_iff ha hq _).mpr ⟨p, hp⟩)

/-- Reduction of a positive fraction preserves the strict error bound for its
integer linear form. The reduced denominator is no larger than the original. -/
private theorem reduce_approx {C : ℝ} (hC : 0 < C) {P Q : ℕ} (hP : 0 < P)
    (hQ : 0 < Q) (h : |(Q : ℝ) * a - P| < Real.exp (-C * Q)) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
      |(q : ℝ) * a - p| < Real.exp (-C * q) := by
  obtain ⟨g, p, q, hg, hcop, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right P hQ)
  refine ⟨p, q, Nat.pos_of_mul_pos_right hP, Nat.pos_of_mul_pos_right hQ, hcop, ?_⟩
  have hqg : (q : ℝ) ≤ ↑(q * g) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right q hg)
  have h' := h.trans_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hqg (neg_nonpos.mpr hC.le)))
  rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm (q : ℝ) (g : ℝ) a,
    ← sub_mul, abs_mul, Nat.abs_cast] at h'
  exact (le_mul_of_one_le_right (abs_nonneg _) (Nat.one_le_cast.mpr hg)).trans_lt h'

/-- §2. For any prescribed exponent and cutoff, the approximant can be taken
positive and reduced, with the cutoff imposed *after* reduction. -/
theorem Exceptional.exists_reduced_approx (h : Exceptional a) (ha : Irrational a)
    (ha₀ : 0 < a) (D : ℝ) (hD : 0 < D) (N : ℕ) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ N ≤ q ∧ Nat.Coprime p q ∧
      |a - (p : ℝ) / q| ≤ Real.exp (-D * q) := by
  obtain ⟨C, hDC, hsmall⟩ := bound_small_denominators ha D N
  have hC := hD.trans_le hDC
  -- Make the unreduced numerator positive.
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / a)
  obtain ⟨Q, hMQ, hQ, P, hPQ⟩ := h C hC M
  have hQa := (div_lt_iff₀ ha₀).mp (hM.trans_le (Nat.cast_le.mpr hMQ))
  have hP : 0 < P := by
    have he : Real.exp (-C * Q) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le)
        (Nat.cast_nonneg _))
    have hlt := (abs_lt.mp (hPQ.trans_le he)).2
    exact_mod_cast (show (0 : ℝ) < P by linarith only [hlt, hQa])
  lift P to ℕ using hP.le
  rw [Int.cast_natCast] at hPQ
  norm_cast at hP
  obtain ⟨p, q, hp, hq, hcop, herr⟩ := reduce_approx hC hP hQ hPQ
  have hN : N ≤ q := by
    by_contra! hlt
    have hb := hsmall q hq hlt p
    rw [Int.cast_natCast] at hb
    exact herr.not_ge hb
  refine ⟨p, q, hp, hq, hN, hcop, ?_⟩
  calc
    |a - (p : ℝ) / q| ≤ (q : ℝ) * |a - (p : ℝ) / q| :=
      le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr hq)
    _ = |(q : ℝ) * a - p| := by
      rw [← Nat.abs_cast q, ← abs_mul, Nat.abs_cast, mul_sub,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    _ ≤ Real.exp (-C * q) := herr.le
    _ ≤ Real.exp (-D * q) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hDC) (Nat.cast_nonneg _))

/-- Rational numbers have exact approximations at all positive multiples of
their denominator. Thus failure of the approximation property implies irrationality. -/
theorem irrational_of_not_exceptional (h : ¬ Exceptional a) : Irrational a := by
  rintro ⟨r, rfl⟩
  apply h
  intro D _ N
  refine ⟨(N + 1) * r.den, (Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ r.den_pos),
    Nat.mul_pos (Nat.succ_pos _) r.den_pos, ((N + 1 : ℕ) : ℤ) * r.num, ?_⟩
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_ne_zero), sub_self, abs_zero]
  exact Real.exp_pos _

/-- Failure of exceptionality is equivalent to a single exponential lower bound
valid for every positive denominator and every integer numerator. -/
theorem not_exceptional_iff_uniform_lower_bound :
    ¬ Exceptional a ↔ ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 0 < q →
      ∀ p : ℤ, Real.exp (-D * q) ≤ |(q : ℝ) * a - p| := by
  constructor
  · intro h
    have ha := irrational_of_not_exceptional h
    unfold Exceptional at h
    push Not at h
    obtain ⟨D, hD, N, hlarge⟩ := h
    obtain ⟨C, hDC, hsmall⟩ := bound_small_denominators ha D N
    refine ⟨C, hD.trans_le hDC, ?_⟩
    intro q hq p
    rcases lt_or_ge q N with hN | hN
    · exact hsmall q hq hN p
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hDC)
        (Nat.cast_nonneg q))).trans (hlarge q hN hq p)
  · rintro ⟨D, hD, hbound⟩ h
    obtain ⟨q, _, hq, p, hp⟩ := h D hD 0
    exact hp.not_ge (hbound q hq p)

/-- §4. The exponent can even use the absolute value of the first coordinate
alone. When this coordinate vanishes the divisor has absolute value at least one. -/
theorem small_divisor_lower_bound_first (h : ¬ Exceptional a) :
    ∃ D : ℝ, 0 < D ∧ ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 →
      Real.exp (-D * |(m : ℝ)|) ≤ |(m : ℝ) * a - n| := by
  obtain ⟨D, hD, hb⟩ := not_exceptional_iff_uniform_lower_bound.mp h
  have hpos (m n : ℤ) (hm : 0 < m) :
      Real.exp (-D * |(m : ℝ)|) ≤ |(m : ℝ) * a - n| := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simpa only [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hm'] using
      hb m.natAbs (Int.natAbs_pos.mpr hm.ne') n
  refine ⟨D, hD, ?_⟩
  intro m n hmn
  rcases lt_trichotomy 0 m with hm | hm | hm
  · exact hpos m n hm
  · subst m
    have hn : n ≠ 0 := hmn.resolve_left (by simp)
    have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    simpa using hn'
  · have hneg := hpos (-m) (-n) (neg_pos.mpr hm)
    rwa [Int.cast_neg, Int.cast_neg, abs_neg, neg_mul (m : ℝ), neg_sub_neg,
      abs_sub_comm] at hneg

/-- §4, in coordinates. The same exponent works for all nonzero integer modes. -/
theorem small_divisor_lower_bound (h : ¬ Exceptional a) :
    ∃ D : ℝ, 0 < D ∧ ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 →
      Real.exp (-D * (|(m : ℝ)| + |(n : ℝ)|)) ≤ |(m : ℝ) * a - n| := by
  obtain ⟨D, hD, hb⟩ := small_divisor_lower_bound_first h
  refine ⟨D, hD, ?_⟩
  intro m n hmn
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_right (abs_nonneg _)) (neg_nonpos.mpr hD.le))).trans (hb m n hmn)

/-- The §4 estimate for modes represented by integer pairs. -/
theorem small_divisor_lower_bound_pair (h : ¬ Exceptional a) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℤ × ℤ, k ≠ 0 →
      Real.exp (-D * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ≤ |(k.1 : ℝ) * a - k.2| := by
  obtain ⟨D, hD, hb⟩ := small_divisor_lower_bound h
  refine ⟨D, hD, ?_⟩
  intro k hk
  apply hb
  by_contra! hz
  exact hk (Prod.ext hz.1 hz.2)

/-- The small-divisor estimate for the frequency vector of §4, with the
one-norm of a Fourier mode written as a sum. -/
theorem small_divisor_lower_bound_fin (h : ¬ Exceptional a) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : Fin 2 → ℤ, k ≠ 0 →
      Real.exp (-D * ∑ i, |(k i : ℝ)|) ≤ |(fun i => (k i : ℝ)) ⬝ᵥ ![a, -1]| := by
  obtain ⟨D, hD, hb⟩ := small_divisor_lower_bound h
  refine ⟨D, hD, ?_⟩
  intro k hk
  have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra! hz
    apply hk
    funext i
    fin_cases i
    · exact hz.1
    · exact hz.2
  simpa [dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hb (k 0) (k 1) hne

end Elliptic

end
