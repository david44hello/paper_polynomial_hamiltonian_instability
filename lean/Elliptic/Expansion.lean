module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Domain
public import Elliptic.Moser
@[expose] public section
noncomputable section
namespace Elliptic

namespace Moser
open Set Filter Topology

/-- Bounds on just one turn in the larger complex neighborhood Ω.
The constants and action domain V are independent of the small energy. -/
structure Expansion (α d r E K B : ℝ) (V : Set ℂ) (Ω : Set (ℂ × ℂ))
    (Z : ℂ → ℂ) (S : ℝ → SectionMap) (A : ℝ → ComplexMap) : Prop where
  width : 0 < d
  radius : 0 < r
  error : 0 ≤ E
  lip : 0 ≤ K
  size : ∀ v ∈ V, ‖(τ:ℂ)*Z v‖ ≤ B
  imag : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r → |((τ:ℂ)*Z y).im| ≤ d/8
  lipschitz : ∀ v ∈ V, ∀ y : ℂ, ‖y-v‖ < r →
    ‖(τ:ℂ)*Z y - (τ:ℂ)*Z v‖ ≤ K * ‖y-v‖
  wide : ∀ v ∈ V, ∀ x y : ℂ, |x.im| < d → ‖y-v‖ < r → (x,y) ∈ Ω
  extend : ∀ᶠ h in 𝓝[≠] 0, AnalyticOnNhd ℂ (A h) Ω ∧
    (∀ p, embed p ∈ Ω → A h (embed p) = embed (S h p)) ∧
    (∀ p, embed p ∈ Ω → S h (p.1 + τ, p.2) = ((S h p).1 + τ, (S h p).2))
  step : ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ Ω, ‖(A h z).2 - z.2‖ ≤ E*|h|^3 ∧
    ‖(A h z).1 - z.1 - ((τ*α:ℝ):ℂ) - ((|h|:ℝ):ℂ)^2 * ((τ:ℂ)*Z z.2)‖ ≤ E*|h|^3

variable {α d r E K B : ℝ} {V : Set ℂ} {Ω : Set (ℂ × ℂ)}
    {Z : ℂ → ℂ} {S : ℝ → SectionMap} {A : ℝ → ComplexMap}

theorem Expansion.iterates (H : Expansion α d r E K B V Ω Z S A) :
    (∀ᶠ h in 𝓝[≠] 0, OneTurn (d/2) V Ω (turns h) (S h) (A h)) ∧
    IterateEstimate α (d/2) V Z (fun h => (A h)^[turns h]) := by
  have ht : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_right (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
      (a := (0:ℝ)))).abs
  have ht' : Tendsto (fun h : ℝ => 2*E*|h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2*E)).mul ht
  have small := ht'.eventually (gt_mem_nhds
    (show 0 < min (d/4) (r/2) from lt_min (by linarith [H.width]) (by linarith [H.radius])))
  have both : ∀ᶠ h in 𝓝[≠] 0, ∀ z ∈ strip (d/2) ×ˢ V,
      (∀ i < turns h, (A h)^[i] z ∈ Ω) ∧
      ‖((A h)^[turns h] z).1 - (z.1 + (τ:ℂ)*(turns h:ℂ)*α + (τ:ℂ)*Z z.2)‖ ≤
        (2*E+4*K*E+B)*|h| ∧
      ‖((A h)^[turns h] z).2 - z.2‖ ≤ (2*E)*|h| := by
    filter_upwards [H.step,small,ht.eventually (gt_mem_nhds zero_lt_one),
      self_mem_nhdsWithin] with h step tiny unit hn
    intro z hz
    have hh := abs_pos.mpr (show h ≠ 0 from hn)
    have hm := ceiling_bound hh
    rw [sq_abs] at hm
    change |(turns h : ℝ)*h^2 - 1| ≤ h^2 at hm
    rw [← sq_abs h] at hm
    have h2 : (turns h : ℝ)*|h|^2 ≤ 2 := by nlinarith [(abs_le.mp hm).2]
    let X := fun i : ℕ => ((A h)^[i] z).1
    let Y := fun i : ℕ => ((A h)^[i] z).2
    let F := fun w : ℂ => (τ:ℂ)*Z w
    have hs (n : ℕ) (hx : |(X n).im| < d) (hy : ‖Y n - z.2‖ < r) :
        ‖Y (n+1) - Y n‖ ≤ E*|h|^3 ∧
        ‖X (n+1) - X n - ((τ*α:ℝ):ℂ) - ((|h|:ℝ):ℂ)^2 * F (Y n)‖ ≤ E*|h|^3 := by
      simp only [X,Y,Function.iterate_succ_apply']
      exact step ((A h)^[n] z) (H.wide z.2 hz.2 _ _ hx hy)
    have stay := iterate_in_domain (turns h) X Y z.2 (τ*α) F |h| E d r hh H.error
      H.width H.radius h2 tiny (abs_lt.mpr hz.1)
      (by simpa [Y] using (half_pos H.radius)) (H.imag z.2 hz.2)
      (fun n _ => hs n)
    have hi (n : ℕ) (hn : n < turns h) := hs n (stay n hn.le).1 (stay n hn.le).2
    obtain ⟨hy,hx⟩ := iterate_estimate (turns h) X Y ((τ*α:ℝ):ℂ) F |h| E K hh H.error H.lip
      (fun n hn => (hi n hn).1) (fun n hn => (hi n hn).2)
      (fun n hn => H.lipschitz z.2 hz.2 _ (stay n hn.le).2) hm unit.le
    refine ⟨fun i hi' => H.wide z.2 hz.2 _ _ (stay i hi'.le).1 (stay i hi'.le).2,?_,hy⟩
    have heq : X (turns h) - (z.1 + (τ:ℂ)*(turns h:ℂ)*α + (τ:ℂ)*Z z.2) =
        X (turns h) - X 0 - (turns h:ℂ)*((τ*α:ℝ):ℂ) - F (Y 0) := by
      change _ = X (turns h) - z.1 - (turns h:ℂ)*((τ*α:ℝ):ℂ) - (τ:ℂ)*Z z.2
      push_cast
      ring
    rw [show ((A h)^[turns h] z).1 = X (turns h) from rfl,heq]
    exact hx.trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) (H.size z.2 hz.2)) hh.le)
  constructor
  · filter_upwards [H.extend,both] with h he hb
    exact ⟨he.1,he.2.1,he.2.2,fun z hz => (hb z hz).1⟩
  · exact IterateEstimate.of_components (Cθ := 2*E+4*K*E+B) (CJ := 2*E)
      (both.mono fun _ h z hz => (h z hz).2)

end Moser
end Elliptic
