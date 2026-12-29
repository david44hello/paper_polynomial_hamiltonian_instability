module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Defs
@[expose] public section
noncomputable section
namespace Elliptic

theorem factor_squares (x : ℝ × ℝ) :
    factor x = (1 - x.1 * x.2)^2 + (x.1^2)^2 := by
  unfold factor act
  ring

theorem factor_pos (x : ℝ × ℝ) : 0 < factor x := by
  rw [factor_squares]
  by_cases h : x.1 = 0
  · simp [h]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)

theorem act_nonneg (x : ℝ × ℝ) : 0 ≤ act x := by
  unfold act
  positivity

theorem two_zero_iff (a : ℝ) (x : PhasePoint 2) :
    two a false x = 0 ↔ a * act (x 0) = act (x 1) := by
  have h := (mul_pos (factor_pos (x 0)) (factor_pos (x 1))).ne'
  simp [two, weight, h, sub_eq_zero]

@[local fun_prop] private theorem analytic_q {n : ℕ} (i : Fin n) (x : PhasePoint n) :
    AnalyticAt ℝ (fun y : PhasePoint n => (y i).1) x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ × ℝ) i)).analyticAt x

@[local fun_prop] private theorem analytic_p {n : ℕ} (i : Fin n) (x : PhasePoint n) :
    AnalyticAt ℝ (fun y : PhasePoint n => (y i).2) x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ × ℝ) i)).analyticAt x

theorem two_analytic (a : ℝ) (c : Bool) :
    AnalyticOnNhd ℝ (two a c) Set.univ := by
  intro x _
  unfold two weight factor act
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem three_analytic (a b w : ℝ) (c : Bool) :
    AnalyticOnNhd ℝ (three a b w c) Set.univ := by
  intro x _
  unfold three weight factor act
  cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

theorem pair_nonresonant {a : ℝ} (ha : Irrational a) :
    Nonresonant ![a,-1] := by
  intro k hk
  simp [Fin.sum_univ_two] at hk
  have hk0 : k 0 = 0 := by
    by_contra h
    apply ha
    refine ⟨(k 1 : ℚ) / (k 0 : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff (by exact_mod_cast h : (k 0 : ℝ) ≠ 0)]
    linarith
  have hk1 : k 1 = 0 := by simpa [hk0] using hk
  funext i
  fin_cases i
  · exact hk0
  · exact hk1

theorem excursions_unstable {n : ℕ} {H : PhasePoint n → ℝ} (h : Excursions H) :
    ¬ Stable H := by
  intro hs
  obtain ⟨δ, hd, stay⟩ := hs 1 one_pos
  obtain ⟨T,x,ht,arc,hx,hy⟩ := h δ 1 hd one_pos
  exact (stay T x ht arc hx).not_ge hy.le

theorem criterion {n : ℕ} (a : ℝ) (H : PhasePoint n → ℝ)
    (outward : Exceptional a → Excursions H) (inward : ¬ Exceptional a → Stable H) :
    (¬ Stable H ↔ Exceptional a) ∧ (Excursions H ↔ Exceptional a) := by
  have hm : ¬ Stable H → Exceptional a := fun hn => by
    by_contra h
    exact hn (inward h)
  exact ⟨⟨hm, fun ha => excursions_unstable (outward ha)⟩,
    ⟨fun he => hm (excursions_unstable he), outward⟩⟩

/-- A nonzero point on the zero level when the two actions coincide. -/
theorem zero_level_example :
    two 1 false ![(1,0), (0,1)] = 0 ∧
    radiusSq ![(1,0), (0,1)] = 2 := by
  rw [two_zero_iff]
  norm_num [radiusSq, act, Fin.sum_univ_two]

end Elliptic
