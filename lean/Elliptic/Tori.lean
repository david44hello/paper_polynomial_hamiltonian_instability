module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.
public import Elliptic.Families
public import Elliptic.ThreeNormal
public import Elliptic.Birkhoff
public import Elliptic.Excursions
@[expose] public section
noncomputable section
namespace Elliptic

/-- The only outside input for the density-one assertion is Theorem 1.4
of Eliasson, Fayad and Krikorian, on a full formal normal form. -/
abbrev EFK := BNF.External

theorem two_formal {a : ℝ} (ha : 0 < a) (hi : Irrational a) (he : Exceptional a)
    (c : Bool) :
    Normal.Birkhoff6 (two a c) ![a,-1] (Normal.twoZ4 a c) (Normal.twoZ6 a c) ∧
    Normal.Nondegenerate6 ![a,-1] (Normal.twoZ4 a c) (Normal.twoZ6 a c) := by
  apply Normal.two_certificate ha (pair_nonresonant hi)
  cases c
  · simpa [Normal.completionCoeff] using he.sq_ne_one hi
  · norm_num [Normal.completionCoeff]
    exact he.sq_ne_one_div_eight hi

theorem kam_two (efk : EFK) {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (he : Exceptional a) (c : Bool) : KAM.KAMStable (two a c) := by
  obtain ⟨Z,hz,hcoeff⟩ := BNF.extend_two (two_formal ha hi he c).1
  rw [BNF.two_sum] at hcoeff
  exact efk (by decide : 0 < 2) _ _ Z (two_analytic a c 0 (Set.mem_univ _))
    (pair_nonresonant hi) hz (BNF.nondegenerate_of_truncation hcoeff
      (KAM.noAnnihilator_two c ha.ne' (KAM.exceptional_det c ha (pair_nonresonant hi) he)))

theorem kam_three (efk : EFK) {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : Nonresonant ![a,-b,w]) (c : Bool) : KAM.KAMStable (three a b w c) := by
  obtain ⟨Z,hz,hcoeff⟩ := BNF.extend_three ha hb hr c
  exact efk (by decide : 0 < 3) _ _ Z (three_analytic a b w c 0 (Set.mem_univ _))
    hr hz (BNF.nondegenerate_of_truncation hcoeff
      (KAM.noAnnihilator_three ha.ne' hb.ne' (hr.ne_zero 2)))

theorem diophantine_example : KAM.Diophantine Diophantine.frequency := by
  refine ⟨1/8,3,by norm_num,by norm_num,?_⟩
  intro k hk
  have h := Diophantine.frequency_lower_bound k hk
  change 1/8 / (∑ i, |(k i : ℝ)|) ^ (3:ℝ) ≤ |(fun i => (k i:ℝ)) ⬝ᵥ Diophantine.frequency|
  rw [div_div]
  convert h using 2
  norm_num

theorem coexistence_two (efk : EFK) {a : ℝ} (ha : 0 < a) (hi : Irrational a)
    (he : Exceptional a) (c : Bool) :
    Excursions (two a c) ∧ KAM.KAMStable (two a c) :=
  ⟨two_excursions ha hi (all_two_turns ha c) he,kam_two efk ha hi he c⟩

theorem coexistence_three (efk : EFK) {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : Nonresonant ![a,-b,w]) (c : Bool) :
    Excursions (three a b w c) ∧ KAM.KAMStable (three a b w c) :=
  ⟨three_excursions ha hb (show w ≠ 0 from hr.ne_zero 2) (all_three_turns ha hb (hr.ne_zero 2) c),kam_three efk ha hb hr c⟩

end Elliptic
