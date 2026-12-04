/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Domestic
import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Tubular
import TauCeti.Algebra.Order.Field.OrbifoldDeficit

/-!
# Sharp Hurwitz Wild Bound, Extremality of $(2, 3, 7)$, and Concrete Witnesses

Wild-branch theory for `PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy`,
formalized under `namespace PaperLib.AlgebraicGeometry`: Hurwitz's sharp upper bound
`orbifoldEulerChar p ≤ -(1 / 42 : ℚ)` for every positive wild weight sequence, characterization of
normalized equality by rearrangements of $(2, 3, 7)$, and concrete Hurwitz and
trichotomy-predicate witnesses on `Fin 3 → ℕ`. All results are proved unconditionally under standard
Lean axioms.

## Main results

* `PaperLib.AlgebraicGeometry.orbifoldEulerChar_le_neg_one_div_42_of_isWildWeight`: sharp upper
  bound `orbifoldEulerChar p ≤ -(1 / 42 : ℚ)` for every positive wild weight sequence `p`.
* `PaperLib.AlgebraicGeometry.orbifoldEulerChar_fin_three_eq_neg_one_div_42_iff`,
  `PaperLib.AlgebraicGeometry.orbifoldEulerChar_eq_neg_one_div_42_iff_of_isNormalizedWeight`:
  characterizations of normalized equality `orbifoldEulerChar p = -1 / 42` by `t = 3` and
  `p ∘ Tuple.sort p = ![2, 3, 7]`.
* `PaperLib.AlgebraicGeometry.isNormalizedWeight_two_three_seven`,
  `PaperLib.AlgebraicGeometry.orbifoldEulerChar_two_three_seven`,
  `PaperLib.AlgebraicGeometry.isWildWeight_two_three_seven`,
  `PaperLib.AlgebraicGeometry.lcmWeight_two_three_seven`,
  `PaperLib.AlgebraicGeometry.isAddTorsionFree_stringGroup_two_three_seven`,
  `PaperLib.AlgebraicGeometry.bijective_degree_two_three_seven`,
  `PaperLib.AlgebraicGeometry.degree_dualizing_two_three_seven`,
  `PaperLib.AlgebraicGeometry.not_isOfFinAddOrder_dualizing_two_three_seven`,
  `PaperLib.AlgebraicGeometry.not_isFiniteType_starCartanMatrix_two_three_seven`: invariants of the
  extremal Hurwitz triple `![2, 3, 7]`.
* `PaperLib.AlgebraicGeometry.exists_isNormalizedWeight_and_not_fin_three`,
  `PaperLib.AlgebraicGeometry.exists_isDomesticWeight_and_not_fin_three`,
  `PaperLib.AlgebraicGeometry.exists_isTubularWeight_and_not_fin_three`,
  `PaperLib.AlgebraicGeometry.exists_isWildWeight_and_not_fin_three`: non-vacuity witnesses for the
  normalization and trichotomy predicates on `Fin 3 → ℕ`.

## References

* W. Geigle and H. Lenzing, *A class of weighted projective curves arising in representation theory
  of finite-dimensional algebras* (1987), Singularities, Representation of Algebras, and Vector
  Bundles (Lambrecht, 1985), Lecture Notes in Mathematics 1273, 265–297.
* C. L. Siegel, *Some remarks on discontinuous groups* (1945), Ann. of Math. (2) 46, 708–718.
* A. Hurwitz, *Ueber algebraische Gebilde mit eindeutigen Transformationen in sich* (1893), Math.
  Ann. 41, 403–442.
* I. Assem, D. Simson, and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory* (2006), London Mathematical Society
  Student Texts 65, Cambridge University Press, Chapters III and VII, ISBN 978-0-521-58423-4.
* S. Katok, *Fuchsian Groups* (1992), Chicago Lectures in Mathematics, University of Chicago
  Press, Section 4.3, ISBN 978-0-226-42583-2.

## Tags

weighted projective line, Hurwitz bound, orbifold Euler characteristic, wild weight sequence,
Geigle-Lenzing string group, Fuchsian triangle group
-/

public section

open AlgebraicGeometry AlgebraicGeometry.StringGroup

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Sharp Hurwitz $-1/42$ wild bound, extremality of $(2, 3, 7)$, and concrete witnesses -/

section HurwitzWildBoundAndWitnesses

private lemma neg_orbifoldEulerChar_eq_multiset_sum {t : ℕ} (p : Fin t → ℕ) :
    -orbifoldEulerChar p =
      -((2 : ℤ) : ℚ) + ((Finset.univ.val.map p).map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum := by
  rw [orbifoldEulerChar_def]
  have hsum : (∑ i : Fin t, (1 - (p i : ℚ)⁻¹)) =
      ((Finset.univ.val.map p).map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum := by
    rw [Multiset.map_map]
    simp only [Function.comp_apply, one_div]
    rfl
  rw [hsum]
  push_cast
  ring

private lemma one_notMem_map_univ_of_isNormalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) : 1 ∉ Finset.univ.val.map p := by
  intro h1
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h1
  have hi2 := isNormalizedWeight_iff.mp hp i
  omega

private lemma orbifoldEulerChar_eq_neg_one_div_42_iff_map {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) :
    orbifoldEulerChar p = -(1 / 42 : ℚ) ↔ Finset.univ.val.map p = {2, 3, 7} := by
  have hiff := TauCeti.neg_intCast_add_sum_one_sub_one_div_eq_one_div_forty_two_iff
    (K := ℚ) (χ := 2) (e := Finset.univ.val.map p) (le_refl 2)
    (one_notMem_map_univ_of_isNormalizedWeight hp)
  rw [← neg_orbifoldEulerChar_eq_multiset_sum] at hiff
  refine ⟨fun heq ↦ (hiff.mp (by linarith)).2, fun hmap ↦ ?_⟩
  have hneg := hiff.mpr ⟨rfl, hmap⟩
  linarith

private lemma sorted_fin_three_eq_two_three_seven_of_map {q : Fin 3 → ℕ}
    (hmap : Finset.univ.val.map q = {2, 3, 7}) : q ∘ Tuple.sort q = ![2, 3, 7] := by
  set r : Fin 3 → ℕ := q ∘ Tuple.sort q
  have hmap_r : Finset.univ.val.map r = {2, 3, 7} := by
    calc Finset.univ.val.map r = (Finset.univ.val.map (Tuple.sort q)).map q := by
          rw [Multiset.map_map]
      _ = Finset.univ.val.map q := by
          rw [show Finset.univ.val.map (Tuple.sort q) =
              (Finset.univ.map (Tuple.sort q).toEmbedding).val from rfl,
            Finset.map_univ_equiv]
      _ = {2, 3, 7} := hmap
  have hmem : ∀ i : Fin 3, r i = 2 ∨ r i = 3 ∨ r i = 7 := fun i ↦ by
    have hi : r i ∈ Finset.univ.val.map r := Multiset.mem_map_of_mem r (Finset.mem_univ i)
    rw [hmap_r] at hi
    simpa using hi
  have hex : ∀ n ∈ ({2, 3, 7} : Multiset ℕ), ∃ i : Fin 3, r i = n := fun n hn ↦ by
    rw [← hmap_r] at hn
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hn
    exact ⟨i, hi⟩
  obtain ⟨i2, hi2⟩ := hex 2 (by simp)
  obtain ⟨i3, hi3⟩ := hex 3 (by simp)
  obtain ⟨i7, hi7⟩ := hex 7 (by simp)
  have hi2_le : r 0 ≤ r i2 := Tuple.monotone_sort q (Fin.zero_le i2)
  have hi7_le : r i7 ≤ r 2 := Tuple.monotone_sort q (by omega)
  have hr0 : r 0 = 2 := by rcases hmem 0 with h | h | h <;> omega
  have hr2 : r 2 = 7 := by rcases hmem 2 with h | h | h <;> omega
  have hr1 : r 1 = 3 := by
    rcases (by omega : i3 = 0 ∨ i3 = 1 ∨ i3 = 2) with h | h | h <;> simp_all
  ext i
  fin_cases i <;> simp [hr0, hr1, hr2]

/-- **Hurwitz Wild Bound**: every positive wild weight sequence `p : Fin t → ℕ` (`0 < p i`)
satisfies the sharp inequality `orbifoldEulerChar p ≤ -(1 / 42 : ℚ)`. -/
theorem orbifoldEulerChar_le_neg_one_div_42_of_isWildWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (hw : IsWildWeight p) : orbifoldEulerChar p ≤ -(1 / 42 : ℚ) := by
  rw [← orbifoldEulerChar_normalizedWeight hp]
  have hpos : 0 < -((2 : ℤ) : ℚ) +
      ((Finset.univ.val.map (normalizedWeight p)).map fun n : ℕ ↦ 1 - 1 / (n : ℚ)).sum := by
    rw [← neg_orbifoldEulerChar_eq_multiset_sum]
    exact neg_pos.mpr (isWildWeight_iff.mp ((isWildWeight_normalizedWeight_iff hp).mpr hw))
  have hle := TauCeti.one_div_forty_two_le_neg_intCast_add_sum_one_sub_one_div
    (K := ℚ) (χ := 2) (e := Finset.univ.val.map (normalizedWeight p)) (le_refl 2) hpos
  rw [← neg_orbifoldEulerChar_eq_multiset_sum] at hle
  linarith

/-- **Sharp Extremality of $(2, 3, 7)$** for three-arm weights: for normalized `p : Fin 3 → ℕ`,
`orbifoldEulerChar p = -1 / 42` iff sorting `p` gives `![2, 3, 7]`. -/
theorem orbifoldEulerChar_fin_three_eq_neg_one_div_42_iff {p : Fin 3 → ℕ}
    (hp : IsNormalizedWeight p) :
    orbifoldEulerChar p = -(1 / 42 : ℚ) ↔ p ∘ Tuple.sort p = ![2, 3, 7] :=
  ⟨fun heq ↦ sorted_fin_three_eq_two_three_seven_of_map
      ((orbifoldEulerChar_eq_neg_one_div_42_iff_map hp).mp heq),
    fun hsort ↦ by
      rw [← orbifoldEulerChar_comp_equiv p (Tuple.sort p), hsort, orbifoldEulerChar_fin_three]
      norm_num⟩

/-- For normalized `p : Fin t → ℕ`, `orbifoldEulerChar p = -1 / 42` iff `t = 3` and sorted `p` is
`![2, 3, 7]`. -/
theorem orbifoldEulerChar_eq_neg_one_div_42_iff_of_isNormalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) : orbifoldEulerChar p = -(1 / 42 : ℚ) ↔
      ∃ ht : t = 3, let q : Fin 3 → ℕ := p ∘ finCongr ht.symm; q ∘ Tuple.sort q = ![2, 3, 7] := by
  refine ⟨fun heq ↦ ?_, fun ⟨ht, hsort⟩ ↦ ?_⟩
  · have hmap := (orbifoldEulerChar_eq_neg_one_div_42_iff_map hp).mp heq
    have ht : t = 3 := by
      simpa using congrArg Multiset.card hmap
    refine ⟨ht, ?_⟩
    subst ht
    exact sorted_fin_three_eq_two_three_seven_of_map hmap
  · subst ht
    exact (orbifoldEulerChar_fin_three_eq_neg_one_div_42_iff hp).mpr hsort

/-- The Hurwitz triple `![2, 3, 7]` is a normalized weight sequence. -/
theorem isNormalizedWeight_two_three_seven : IsNormalizedWeight ![2, 3, 7] := by
  rw [isNormalizedWeight_iff]; decide

/-- `orbifoldEulerChar ![2, 3, 7] = -(1 / 42 : ℚ)`. -/
theorem orbifoldEulerChar_two_three_seven :
    orbifoldEulerChar ![2, 3, 7] = -(1 / 42 : ℚ) := by rw [orbifoldEulerChar_fin_three]; norm_num

/-- `![2, 3, 7]` is a wild weight sequence. -/
theorem isWildWeight_two_three_seven : IsWildWeight ![2, 3, 7] := by
  rw [isWildWeight_iff, orbifoldEulerChar_two_three_seven]; norm_num

/-- `lcmWeight ![2, 3, 7] = 42`. -/
theorem lcmWeight_two_three_seven : lcmWeight ![2, 3, 7] = 42 := by rw [lcmWeight_def]; decide

private lemma pairwise_coprime_two_three_seven :
    Pairwise fun i j : Fin 3 ↦ Nat.Coprime (![2, 3, 7] i) (![2, 3, 7] j) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- `StringGroup ![2, 3, 7]` is torsion-free (`IsAddTorsionFree`). -/
theorem isAddTorsionFree_stringGroup_two_three_seven : IsAddTorsionFree (StringGroup ![2, 3, 7]) :=
  (StringGroup.isAddTorsionFree_iff_pairwise_coprime isNormalizedWeight_two_three_seven.pos).mpr
    pairwise_coprime_two_three_seven

/-- `StringGroup.degree ![2, 3, 7]` is bijective onto `ℤ`. -/
theorem bijective_degree_two_three_seven : Function.Bijective (StringGroup.degree ![2, 3, 7]) :=
  (StringGroup.bijective_degree_iff_pairwise_coprime isNormalizedWeight_two_three_seven.pos).mpr
    pairwise_coprime_two_three_seven

/-- `StringGroup.degree ![2, 3, 7] (StringGroup.dualizing ![2, 3, 7]) = 1`. -/
theorem degree_dualizing_two_three_seven :
    StringGroup.degree ![2, 3, 7] (StringGroup.dualizing ![2, 3, 7]) = 1 := by
  have hcast := StringGroup.degree_dualizing_cast isNormalizedWeight_two_three_seven.pos
  rw [lcmWeight_two_three_seven, orbifoldEulerChar_two_three_seven] at hcast
  norm_num at hcast; exact_mod_cast hcast

/-- `StringGroup.dualizing ![2, 3, 7]` has infinite additive order (`¬ IsOfFinAddOrder`). -/
theorem not_isOfFinAddOrder_dualizing_two_three_seven :
    ¬ IsOfFinAddOrder (StringGroup.dualizing ![2, 3, 7]) := by
  rw [← StringGroup.mem_ker_degree_iff_isOfFinAddOrder isNormalizedWeight_two_three_seven.pos,
    AddMonoidHom.mem_ker, degree_dualizing_two_three_seven]; exact one_ne_zero

/-- The star Cartan matrix of `![2, 3, 7]` is not of finite Cartan–Killing type. -/
theorem not_isFiniteType_starCartanMatrix_two_three_seven :
    ¬ TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess ![2, 3, 7])) := by
  rw [← isDomesticWeight_iff_isFiniteType_starCartanMatrix isNormalizedWeight_two_three_seven.pos]
  exact isWildWeight_two_three_seven.not_isDomesticWeight

/-- Positive and negative witnesses for `IsNormalizedWeight` on `Fin 3 → ℕ`. -/
theorem exists_isNormalizedWeight_and_not_fin_three :
    (∃ p : Fin 3 → ℕ, IsNormalizedWeight p) ∧ ∃ p : Fin 3 → ℕ, ¬ IsNormalizedWeight p :=
  ⟨⟨![2, 3, 5], by rw [isNormalizedWeight_iff]; decide⟩,
    ⟨![1, 2, 3], by rw [isNormalizedWeight_iff]; decide⟩⟩

/-- Positive and negative witnesses for `IsDomesticWeight` on `Fin 3 → ℕ`. -/
theorem exists_isDomesticWeight_and_not_fin_three :
    (∃ p : Fin 3 → ℕ, IsDomesticWeight p) ∧ ∃ p : Fin 3 → ℕ, ¬ IsDomesticWeight p :=
  ⟨⟨![2, 3, 5], by
      rw [isDomesticWeight_iff, StringGroup.orbifoldEulerChar_two_three_five]; norm_num⟩,
    ⟨![2, 3, 6], isTubularWeight_two_three_six.not_isDomesticWeight⟩⟩

/-- Positive and negative witnesses for `IsTubularWeight` on `Fin 3 → ℕ`. -/
theorem exists_isTubularWeight_and_not_fin_three :
    (∃ p : Fin 3 → ℕ, IsTubularWeight p) ∧ ∃ p : Fin 3 → ℕ, ¬ IsTubularWeight p :=
  ⟨⟨![2, 3, 6], isTubularWeight_two_three_six⟩,
    ⟨![2, 3, 7], isWildWeight_two_three_seven.not_isTubularWeight⟩⟩

/-- Positive and negative witnesses for `IsWildWeight` on `Fin 3 → ℕ`. -/
theorem exists_isWildWeight_and_not_fin_three :
    (∃ p : Fin 3 → ℕ, IsWildWeight p) ∧ ∃ p : Fin 3 → ℕ, ¬ IsWildWeight p :=
  ⟨⟨![2, 3, 7], isWildWeight_two_three_seven⟩,
    ⟨![2, 3, 6], isTubularWeight_two_three_six.not_isWildWeight⟩⟩

end HurwitzWildBoundAndWitnesses

end PaperLib.AlgebraicGeometry
