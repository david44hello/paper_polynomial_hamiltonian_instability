module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.Defs
public import Elliptic.Branch
public import Elliptic.Averaging
public import Elliptic.MeanField

@[expose] public section
noncomputable section
namespace Elliptic.Initial

open Set
open scoped ContDiff

/-! ## Initial data on the small real branch

Vary the first angle with the second action. For positive coprime `p, q`,
positive `ν` and nonnegative actions, the resonant mean stays equal to one
along this path. Solving the energy equation on it preserves the mean.
-/

variable {lo u hi ν margin : ℝ} {c : ℝ × ℝ → ℝ} {p q : ℕ}

/-- Lift the negative arccosine of the amplitude with second angle zero. -/
def theta (p q : ℕ) (u y : ℝ) : ℝ :=
  (-Real.arccos ‖Poisson.resonant p q u y 0 0‖ - q * Polar.diskAngle u -
    p * Polar.diskAngle y) / (2 * q)

/-- A path of angle-action data parametrized by the second action. -/
def path (p q : ℕ) (u y : ℝ) : PhasePoint 2 := ![(theta p q u y, u), (0, y)]

theorem continuous_theta (p q : ℕ) (u : ℝ) : Continuous (theta p q u) := by
  have hd : Continuous Poisson.d := by
    unfold Poisson.d
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro x
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  unfold theta Polar.diskAngle
  simp only [Poisson.norm_resonant]
  fun_prop

theorem continuous_path (p q : ℕ) (u : ℝ) : Continuous (path p q u) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_theta p q u).prodMk continuous_const
  · exact continuous_const.prodMk continuous_id

theorem psi_path (p : ℕ) (hq : 0 < q) (u y : ℝ) :
    Averaging.ψ p q (path p q u y) = -Real.arccos ‖Poisson.resonant p q u y 0 0‖ := by
  change Polar.psi p q u y (theta p q u y) 0 = _
  unfold Polar.psi theta
  field_simp
  ring

theorem path_spec (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hν : 0 < ν) (hu : 0 ≤ u) {y : ℝ} (hy : 0 ≤ y) :
    Real.sin (Averaging.ψ p q (path p q u y)) < 0 ∧
      Averaging.W p q ν (path p q u y) = 1 := by
  have ha := norm_nonneg (Poisson.resonant p q u y 0 0)
  have hlt := Poisson.norm_resonant_lt_one hp hq u y 0 0
  constructor
  · rw [psi_path p hq, Real.sin_neg, Real.sin_arccos]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (by nlinarith))
  · apply Polar.mean_eq_one_of_cos hp hq hcop hν
      (Polar.resonant_polar p q hu hy (theta p q u y) 0)
    change Real.cos (Averaging.ψ p q (path p q u y)) = _
    rw [psi_path p hq, Real.cos_neg, Real.cos_arccos (by linarith) hlt.le]
    simp only [Poisson.norm_resonant]

private theorem path_mem (p q : ℕ) (hu : u ∈ Ioo lo hi) {y : ℝ} (hy : y ∈ Ioo lo hi) :
    ∀ i, (path p q u y i).2 ∈ Ioo lo hi := by
  intro i
  fin_cases i
  · exact hu
  · exact hy

/-- A lower bound for the coefficient, uniform in both lifted angles. -/
private theorem angleB_lower (lo hi : ℝ) :
    ∃ b > 0, ∀ z : PhasePoint 2, (∀ i, (z i).2 ∈ Ioo lo hi) → b ≤ Branch.angleB z := by
  obtain ⟨C, hC, hbound⟩ :=
    MeanField.bound_on_rectangle (fun _ => lo) (fun _ => hi)
      MeanField.contDiff_W0.continuous MeanField.W0_shift
  refine ⟨1 / (C + 1), by positivity, ?_⟩
  intro z hz
  have h := hbound z (fun i => Ioo_subset_Icc_self (hz i))
  rw [Real.norm_eq_abs, MeanField.W0, div_mul_div_comm, one_mul] at h
  have hup : 1 / Branch.angleB z ≤ C + 1 :=
    (le_abs_self _).trans (h.trans (le_add_of_nonneg_right one_pos.le))
  rw [div_le_iff₀ (by positivity : 0 < C + 1), mul_comm]
  exact (div_le_iff₀ (Branch.angleB_pos z)).mp hup

/-- On the interval to the left of the unadjusted action, the linear
Hamiltonian is nonnegative. Thus a solution of the energy equation there
lies on the small branch. -/
private theorem exists_level (p q : ℕ) {α a h : ℝ}
    (hu : u ∈ Ioo lo hi) (hν : 0 < ν)
    (hc : ContinuousOn c (Icc lo hi ×ˢ Icc lo hi))
    (hc0 : ∀ x ∈ Icc lo hi ×ˢ Icc lo hi, 0 ≤ c x)
    (ha : lo < a) (hat : a ≤ α * u) (ht : α * u < hi)
    (hh : 0 < h) (hsmall : h ≤ ν * (α * u - a) * Branch.angleB (path p q u a)) :
    ∃ y ∈ Icc a (α * u),
      Branch.angleL ν α (path p q u y) = Branch.angleRoot c h (path p q u y) := by
  let L := fun y : ℝ => ν * (α * u - y)
  let F := fun y : ℝ => L y * Branch.angleB (path p q u y) + c (u, y) * L y ^ 2
  have hmem (y : ℝ) (hy : y ∈ Icc a (α * u)) : (u, y) ∈ Icc lo hi ×ˢ Icc lo hi :=
    ⟨Ioo_subset_Icc_self hu, ha.le.trans hy.1, hy.2.trans ht.le⟩
  have hC : ContinuousOn (fun y : ℝ => c (u, y)) (Icc a (α * u)) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => hmem y hy)
  have hB : Continuous (fun y => Branch.angleB (path p q u y)) :=
    Branch.contDiff_angleB.continuous.comp (continuous_path p q u)
  have hL : Continuous L := by unfold L; fun_prop
  have hF : ContinuousOn F (Icc a (α * u)) :=
    (hL.mul hB).continuousOn.add (hC.mul (hL.pow 2).continuousOn)
  have hleft : h ≤ F a :=
    hsmall.trans (le_add_of_nonneg_right
      (mul_nonneg (hc0 _ (hmem a (left_mem_Icc.mpr hat))) (sq_nonneg _)))
  have hright : F (α * u) ≤ h := by simpa [F, L] using hh.le
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hat hF
    (show h ∈ Icc (F (α * u)) (F a) from ⟨hright, hleft⟩)
  have hb := Branch.angleB_pos (path p q u y)
  have hc' : 0 ≤ c (u, y) := hc0 _ (hmem y hy)
  have hl : 0 ≤ L y := mul_nonneg hν.le (sub_nonneg.mpr hy.2)
  have hd : 0 < Branch.angleB (path p q u y) ^ 2 + 4 * c (u, y) * h := by positivity
  exact ⟨y, hy, (Branch.eq_smallRoot_iff hb hd (L y)).mpr ⟨he, by positivity⟩⟩

/-- Exact initialization, uniform in the ratio and all positive reduced
frequencies. Only continuity and nonnegativity on the action square are used. -/
theorem exists_exact (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hν : 0 < ν) (hm : 0 < margin)
    (hc : ContinuousOn c (Icc lo hi ×ˢ Icc lo hi))
    (hc0 : ∀ x ∈ Icc lo hi ×ˢ Icc lo hi, 0 ≤ c x) :
    ∃ δ > 0, ∀ α : ℝ, lo + margin ≤ α * u → α * u ≤ hi - margin →
      ∀ p q : ℕ, 0 < p → 0 < q → Nat.Coprime p q →
      ∀ h : ℝ, 0 < h → h ≤ δ → ∃ z : PhasePoint 2,
        (∀ i, (z i).2 ∈ Ioo lo hi) ∧ (z 0).2 = u ∧ (z 1).2 ≤ α * u ∧
        Branch.angleL ν α z = Branch.angleRoot c h z ∧
        Real.sin (Averaging.ψ p q z) < 0 ∧ Averaging.W p q ν z = 1 := by
  obtain ⟨b, hb, hB⟩ := angleB_lower lo hi
  refine ⟨ν * (margin / 2) * b, by positivity, ?_⟩
  intro α hlow hhigh p q hp hq hcop h hh hδ
  let a := α * u - margin / 2
  have ha : lo < a := by unfold a; linarith
  have hat : a ≤ α * u := by unfold a; linarith
  have ht : α * u < hi := by linarith
  have hu : u ∈ Ioo lo hi := ⟨hlu, huh⟩
  have hsmall : h ≤ ν * (α * u - a) * Branch.angleB (path p q u a) := by
    rw [show α * u - a = margin / 2 by unfold a; ring]
    exact hδ.trans (mul_le_mul_of_nonneg_left
      (hB _ (path_mem p q hu ⟨ha, hat.trans_lt ht⟩)) (by positivity))
  obtain ⟨y, hy, he⟩ := exists_level p q hu hν hc hc0 ha hat ht hh hsmall
  have hy' : y ∈ Ioo lo hi := ⟨ha.trans_le hy.1, hy.2.trans_lt ht⟩
  exact ⟨path p q u y, path_mem p q hu hy', rfl, hy.2, he,
    path_spec hp hq hcop hν (hlo.trans hlu).le (hlo.trans hy'.1).le⟩

/-- The error-budget formulation of the initialization lemma. The uniform
initial mean error constant can be taken to be zero. -/
theorem exists_initial (hlo : 0 < lo) (hlu : lo < u) (huh : u < hi)
    (hν : 0 < ν) (hm : 0 < margin)
    (hc : ContDiff ℝ ∞ c) (hc0 : ∀ x ∈ Icc lo hi ×ˢ Icc lo hi, 0 ≤ c x) (P : ℝ) :
    ∃ δ > 0, ∃ I ≥ 0, ∀ α : ℝ, 0 < α → lo + margin ≤ α * u → α * u ≤ hi - margin →
      ∀ p q : ℕ, 0 < p → 0 < q → Nat.Coprime p q → (p : ℝ) ≤ P * q →
      ∀ h : ℝ, 0 < h → h ≤ δ → (q : ℝ) * h ≤ δ → ∃ z : PhasePoint 2,
        (∀ i, (z i).2 ∈ Ioo lo hi) ∧ (z 0).2 = u ∧ (z 1).2 ≤ α * u ∧
        Branch.angleL ν α z = Branch.angleRoot c h z ∧
        Real.sin (Averaging.ψ p q z) < 0 ∧ |Averaging.W p q ν z - 1| ≤ I * h := by
  obtain ⟨δ, hδ, init⟩ := exists_exact hlo hlu huh hν hm hc.continuous.continuousOn hc0
  refine ⟨δ, hδ, 0, le_rfl, ?_⟩
  intro α _ hlow hhigh p q hp hq hcop _ h hh hsmall _
  obtain ⟨z, hz, hu, hy, he, hs, hw⟩ := init α hlow hhigh p q hp hq hcop h hh hsmall
  exact ⟨z, hz, hu, hy, he, hs, by simp [hw]⟩

end Elliptic.Initial
