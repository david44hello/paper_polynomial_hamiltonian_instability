module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Definitions

@[expose] public section
noncomputable section

/-!
# Formal Cartesian Hamiltonian normalization

Index `j` represents Cartesian degree `2*(j+1)` and action degree `j+1`.
The Poisson bracket adds indices, so the exponential of a generator of
positive index is a finite sum at each coefficient.

The homological splitting is supplied as a hypothesis. The recursion
constructs a single sequence of generators whose successive Lie
exponentials stabilize coefficientwise.
-/

namespace Elliptic.FormalSeries

open MvPolynomial

variable {n : ℕ}

@[simp]
theorem inActions_X (i : Fin n) :
    inActions n (X i) = actionPoly i := by
  simp [inActions]

theorem actionPoly_homogeneous (i : Fin n) :
    (actionPoly i).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (R := ℝ) (i, false) 2).add
    (isHomogeneous_X_pow (i, true) 2)).C_mul _

def NormalizedThrough (d : ℕ) (K : ℕ → Cart n) (Q : ℕ → Act n) : Prop :=
  ∀ j, j ≤ d → (Q j).IsHomogeneous (j+1) ∧ K j = inActions n (Q j)

theorem homogeneous_pderiv {σ : Type} {P : MvPolynomial σ ℝ} {k : ℕ}
    (hP : P.IsHomogeneous (k+1)) (i : σ) :
    (pderiv i P).IsHomogeneous k := by
  intro d hd
  rw [coeff_pderiv] at hd
  have he := hP (left_ne_zero_of_mul hd)
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one, map_add,
    Finsupp.degree_single] at he
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  exact Nat.succ.inj he

theorem poisson_homogeneous {U P : Cart n} {a b : ℕ}
    (hu : U.IsHomogeneous (2*(a+1)))
    (hp : P.IsHomogeneous (2*(b+1))) :
    (poisson U P).IsHomogeneous (2*(a+b+1)) := by
  rw [show 2*(a+1) = (2*a+1)+1 by omega] at hu
  rw [show 2*(b+1) = (2*b+1)+1 by omega] at hp
  rw [show 2*(a+b+1) = (2*a+1)+(2*b+1) by omega]
  have hm (i j : Fin n × Bool) :=
    (homogeneous_pderiv hu i).mul (homogeneous_pderiv hp j)
  unfold poisson
  apply IsHomogeneous.sum
  intro i _
  exact (hm (i, false) (i, true)).sub (hm (i, true) (i, false))

theorem cartAd_homogeneous {U P : Cart n} {d j : ℕ}
    (hu : U.IsHomogeneous (2*(d+1)))
    (hp : P.IsHomogeneous (2*(j+1))) (k : ℕ) :
    (cartAd U P k).IsHomogeneous (2*(k*d+j+1)) := by
  induction k with
  | zero => simpa [cartAd] using hp
  | succ k ih =>
    rw [cartAd, Nat.succ_mul k d, show k*d+d+j+1 = d+(k*d+j)+1 by omega]
    exact poisson_homogeneous hu ih

theorem cartExp_graded {U : Cart n} {d : ℕ} {K : ℕ → Cart n}
    (hd : 0 < d) (hu : U.IsHomogeneous (2*(d+1))) (hk : Graded K) :
    Graded (cartExp d U K) := by
  intro j
  apply IsHomogeneous.sum
  intro k hk'
  have hle := (Nat.le_div_iff_mul_le hd).mp
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk'))
  have h := cartAd_homogeneous hu (hk (j-k*d)) k
  rw [Nat.add_sub_of_le hle] at h
  exact h.C_mul _

theorem cartExp_of_lt {j d : ℕ} (h : j < d) (U : Cart n) (K : ℕ → Cart n) :
    cartExp d U K j = K j := by
  simp [cartExp, Nat.div_eq_of_lt h, cartAd]

/-- At the index of the generator only the first bracket contributes
besides the original coefficient. -/
theorem cartExp_self {d : ℕ} (hd : 0 < d) (U : Cart n) (K : ℕ → Cart n) :
    cartExp d U K d = K d + poisson U (K 0) := by
  rw [cartExp, Nat.div_self hd, Finset.sum_range_succ, Finset.sum_range_one]
  simp [cartAd, Nat.factorial]

theorem cartExp_zero (d : ℕ) (K : ℕ → Cart n) :
    cartExp d 0 K = K := by
  funext j
  rw [cartExp, Finset.sum_eq_single 0]
  · simp [cartAd]
  · intro k _ hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ k => simp [cartAd, poisson]
  · simp

/-! ## Successive homogeneous Lie transformations -/

theorem lieStage_graded {K U : ℕ → Cart n} (hk : Graded K) (hu : Graded U)
    (t : ℕ) : Graded (lieStage K U t) := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    rw [lieStage]
    exact cartExp_graded (Nat.succ_pos t) (hu (t+1)) ih

theorem lieStage_initial (K : ℕ → Cart n) {U : ℕ → Cart n} {d t : ℕ}
    (hu : ∀ j, j ≤ d → U j = 0) (ht : t ≤ d) :
    lieStage K U t = K := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lieStage, hu _ ht, cartExp_zero]
    exact ih (by omega)

theorem lieStage_eq_lieSeries (K U : ℕ → Cart n) {j t : ℕ} (hj : j ≤ t) :
    lieStage K U t j = lieSeries K U j := by
  induction t with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ t ih =>
    by_cases he : j = t+1
    · subst j
      rfl
    rw [lieStage, cartExp_of_lt (by omega : j < t+1)]
    exact ih (by omega)

theorem lieStage_stable (K U : ℕ → Cart n) {j s t : ℕ}
    (hj : j ≤ s) (hst : s ≤ t) :
    lieStage K U t j = lieStage K U s j :=
  (lieStage_eq_lieSeries K U (hj.trans hst)).trans
    (lieStage_eq_lieSeries K U hj).symm

theorem lieStage_zero (K U : ℕ → Cart n) (t : ℕ) :
    lieStage K U t 0 = K 0 :=
  lieStage_eq_lieSeries K U (Nat.zero_le t)

theorem lieSeries_graded {K U : ℕ → Cart n} (hk : Graded K) (hu : Graded U) :
    Graded (lieSeries K U) :=
  fun j => lieStage_graded hk hu j j

/-- The homological equation determining the new coefficient at index `j`.
All preceding transformations preserve the quadratic Hamiltonian `K 0`. -/
theorem lieSeries_of_pos (K U : ℕ → Cart n) {j : ℕ} (hj : 0 < j) :
    lieSeries K U j =
      lieStage K U j.pred j + poisson (U j) (K 0) := by
  cases j with
  | zero => omega
  | succ j =>
    change lieStage K U (j+1) (j+1) =
      lieStage K U j (j+1) + poisson (U (j+1)) (K 0)
    rw [lieStage, cartExp_self (Nat.succ_pos j), lieStage_zero]

/-! ## Recursion from the local homological splitting -/

/-- A rule choosing a generator from the current coefficient determines
a single sequence of generators. The auxiliary recursion keeps the
entire transformed Hamiltonian at each finite stage. -/
private theorem realize_generators (K : ℕ → Cart n)
    (u : ℕ → Cart n → Cart n) :
    ∃ U : ℕ → Cart n, ∀ j, U j = u j (lieStage K U j.pred j) := by
  let S : ℕ → ℕ → Cart n :=
    Nat.rec (motive := fun _ => ℕ → Cart n) K
      (fun j L => cartExp (j+1) (u (j+1) (L (j+1))) L)
  let U : ℕ → Cart n := fun j => u j (S j.pred j)
  have hS (j : ℕ) :
      S (j+1) = cartExp (j+1) (U (j+1)) (S j) := by
    rfl
  have h (j : ℕ) : lieStage K U j = S j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [lieStage, hS j, ih]
  refine ⟨U, ?_⟩
  intro j
  change u j (S j.pred j) = u j (lieStage K U j.pred j)
  rw [h j.pred]

/-- A full formal normalization continuing the prescribed coefficients
through index `d`. The same generators work at every finite order. -/
structure FormalNormalization (d : ℕ) (K : ℕ → Cart n) (Q : ℕ → Act n)
    (U : ℕ → Cart n) (Z : ℕ → Act n) : Prop where
  generators : Graded U
  zero_through : ∀ j, j ≤ d → U j = 0
  initial : lieStage K U d = K
  agrees : ∀ j, j ≤ d → Z j = Q j
  actions : ∀ j, (Z j).IsHomogeneous (j+1)
  series_eq : ∀ j, lieSeries K U j = inActions n (Z j)
  stage_graded : ∀ t, Graded (lieStage K U t)
  stage_normalized : ∀ t, NormalizedThrough t (lieStage K U t) Z
  stable : ∀ s t, s ≤ t → ∀ j, j ≤ s →
    lieStage K U t j = lieStage K U s j

/-- Continue a prescribed finite Cartesian normal form to all orders.
At every index above `d`, the only additional hypothesis is the
homological splitting against the fixed quadratic Hamiltonian. -/
theorem formal_continuation {d : ℕ} {K : ℕ → Cart n} {Q : ℕ → Act n}
    (hk : Graded K) (hq : NormalizedThrough d K Q)
    (hsplit : ∀ j > d, ∀ P : Cart n, P.IsHomogeneous (2*(j+1)) →
      ∃ U : Cart n, ∃ Z : Act n,
        U.IsHomogeneous (2*(j+1)) ∧ Z.IsHomogeneous (j+1) ∧
        P + poisson U (K 0) = inActions n Z) :
    ∃ U : ℕ → Cart n, ∃ Z : ℕ → Act n, FormalNormalization d K Q U Z := by
  classical
  have hchoice : ∀ (j : ℕ) (P : Cart n), ∃ V : Cart n, ∃ W : Act n,
      V.IsHomogeneous (2*(j+1)) ∧
      (j ≤ d → V = 0 ∧ W = Q j) ∧
      (d < j → P.IsHomogeneous (2*(j+1)) →
        W.IsHomogeneous (j+1) ∧ P + poisson V (K 0) = inActions n W) := by
    intro j P
    by_cases h : d < j ∧ P.IsHomogeneous (2*(j+1))
    · obtain ⟨V, W, hv, hw, he⟩ := hsplit j h.1 P h.2
      exact ⟨V, W, hv, fun hj => (not_lt_of_ge hj h.1).elim,
        fun _ _ => ⟨hw, he⟩⟩
    · refine ⟨0, Q j, ?_, fun _ => ⟨rfl, rfl⟩,
        fun hj hp => (h ⟨hj, hp⟩).elim⟩
      intro m hm
      simp at hm
  choose u z hs using hchoice
  obtain ⟨U, hU⟩ := realize_generators K u
  let P : ℕ → Cart n := fun j => lieStage K U j.pred j
  let Z : ℕ → Act n := fun j => z j (P j)
  have hu : Graded U := by
    intro j
    rw [hU j]
    exact (hs j (P j)).1
  have hu0 (j : ℕ) (hj : j ≤ d) : U j = 0 := by
    rw [hU j]
    exact ((hs j (P j)).2.1 hj).1
  have hz0 (j : ℕ) (hj : j ≤ d) : Z j = Q j :=
    ((hs j (P j)).2.1 hj).2
  have hg (t : ℕ) : Graded (lieStage K U t) :=
    lieStage_graded hk hu t
  have hn (j : ℕ) :
      (Z j).IsHomogeneous (j+1) ∧ lieSeries K U j = inActions n (Z j) := by
    by_cases hj : j ≤ d
    · rw [hz0 j hj, lieSeries, lieStage_initial K hu0 hj]
      exact hq j hj
    · have hgt : d < j := by omega
      have hp : (P j).IsHomogeneous (2*(j+1)) := hg j.pred j
      have he := (hs j (P j)).2.2 hgt hp
      refine ⟨he.1, ?_⟩
      rw [lieSeries_of_pos K U (by omega : 0 < j), hU j]
      exact he.2
  refine ⟨U, Z, ?_⟩
  exact {
    generators := hu
    zero_through := hu0
    initial := lieStage_initial K hu0 le_rfl
    agrees := hz0
    actions := fun j => (hn j).1
    series_eq := fun j => (hn j).2
    stage_graded := hg
    stage_normalized := fun t j hj =>
      ⟨(hn j).1, (lieStage_eq_lieSeries K U hj).trans (hn j).2⟩
    stable := fun s t hst j hj => lieStage_stable K U hj hst
  }

end Elliptic.FormalSeries