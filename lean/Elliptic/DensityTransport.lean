module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Mathlib
public import Elliptic.KAM

@[expose] public section
noncomputable section
namespace Elliptic.Transport

open Filter MeasureTheory
open scoped Topology ENNReal

private theorem rescale_ratio (J K a b : ℝ≥0∞) (hK : K ≠ 0) (hK' : K ≠ ∞) :
    J * a / b = J * K * (a / (K * b)) := by
  rw [← ENNReal.mul_div_mul_left _ _ hK hK']
  simp only [div_eq_mul_inv]
  ac_rfl

theorem density_preimage {n : ℕ} (S : PhasePoint n ≃L[ℝ] PhasePoint n)
    {A : Set (PhasePoint n)} (hA : KAM.DensityOneAtZero A) :
    KAM.DensityOneAtZero (S ⁻¹' A) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨C, hC, hbound⟩ := (S : PhasePoint n →L[ℝ] PhasePoint n).bound
  have hscale : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ => C * r) (Set.Ioi 0) 0 := by
      fun_prop
    have hm : Set.MapsTo (fun r : ℝ => C * r) (Set.Ioi 0) (Set.Ioi 0) :=
      fun _ hr => mul_pos hC hr
    simpa only [mul_zero] using hc.tendsto_nhdsWithin hm
  let J := ENNReal.ofReal |LinearMap.det (S.symm : PhasePoint n →ₗ[ℝ] PhasePoint n)|
  let K := ENNReal.ofReal (C ^ Module.finrank ℝ (PhasePoint n))
  have hK : 0 < K := ENNReal.ofReal_pos.mpr (pow_pos hC _)
  have hfin : J * K ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold KAM.DensityOneAtZero at hA ⊢
  have hlim := ENNReal.Tendsto.const_mul (hA.comp hscale) (Or.inr hfin)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) ?_
  intro r
  have hsub : Metric.ball (0 : PhasePoint n) r \ (S ⁻¹' A) ⊆
      S ⁻¹' (Metric.ball 0 (C * r) \ A) := by
    rintro x ⟨hx, ha⟩
    refine ⟨?_, ha⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (hbound x).trans_lt (mul_lt_mul_of_pos_left hx hC)
  calc
    _ ≤ volume (S ⁻¹' (Metric.ball 0 (C * r) \ A)) /
          volume (Metric.ball (0 : PhasePoint n) r) :=
      ENNReal.div_le_div_right (measure_mono hsub) _
    _ = J * K * (volume (Metric.ball 0 (C * r) \ A) /
          volume (Metric.ball (0 : PhasePoint n) (C * r))) := by
      rw [Measure.addHaar_preimage_continuousLinearEquiv volume S,
        Measure.addHaar_ball_mul_of_pos volume (0 : PhasePoint n) hC r]
      exact rescale_ratio J K _ _ hK.ne' ENNReal.ofReal_ne_top

end Elliptic.Transport
