module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Elliptic.Ratios
public import Elliptic.Approx

@[expose] public section

noncomputable section

namespace Elliptic

open Set Filter MeasureTheory

/-- Among positive irrational ratios, unbounded logarithmic approximation rate is residual. -/
theorem residual_log_rate :
    {a : {x : ℝ // 0 < x ∧ Irrational x} |
      limsup (fun q : ℕ => (logApproxRate a.val q : EReal)) atTop = ⊤} ∈
      residual {x : ℝ // 0 < x ∧ Irrational x} :=
  mem_of_superset residual_exceptional_positive_irrational fun a =>
    (exceptional_iff_limsup_eq_top a.property.2).mp

/-- Positive irrational ratios with unbounded logarithmic approximation rate have measure zero. -/
theorem null_log_rate :
    volume {a : ℝ | 0 < a ∧ Irrational a ∧
      limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤} = 0 := by
  refine measure_mono_null ?_ volume_irrational_exceptional
  exact fun _ ⟨_, hi, hlim⟩ => ⟨hi, (exceptional_iff_limsup_eq_top hi).mpr hlim⟩

/-- Every positive open interval contains an irrational ratio with unbounded logarithmic
approximation rate. -/
theorem exists_log_rate_between {u v : ℝ} (_ : 0 < u) (huv : u < v) :
    ∃ a ∈ Ioo u v, Irrational a ∧
      limsup (fun q : ℕ => (logApproxRate a q : EReal)) atTop = ⊤ := by
  obtain ⟨a, ⟨hi, he⟩, ha⟩ := dense_irrational_exceptional.exists_between huv
  exact ⟨a, ha, hi, (exceptional_iff_limsup_eq_top hi).mp he⟩

end Elliptic

end
