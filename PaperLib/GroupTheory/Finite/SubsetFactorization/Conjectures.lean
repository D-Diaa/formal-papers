module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Finite.SubsetFactorization.Basic

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import PaperLib.GroupTheory.Finite.SubsetFactorization.Families
import PaperLib.GroupTheory.Finite.SubsetFactorization.Reduction

/-!
# Canonical Subset-Factorization Conjectures and Partial Normal-Subgroup Reductions

This module defines the open conjecture for alternating groups
(`PaperLib.Group.AlternatingGroupMultifoldConjecture`), proves that no symmetric group of degree
`≥ 3` possesses a normal subgroup of order `2` (`PaperLib.Equiv.Perm.not_exists_normal_card_two`),
and derives the sharp even-endpoint conditional bridge from
`PaperLib.Group.AlternatingGroupMultifoldConjecture` to `Equiv.Perm (Fin n)` (`n > 5`), alongside
unconditional low-degree verification for `S_2, S_3, S_4, S_5`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.AlternatingGroupMultifoldConjecture`.

## Main results

- `PaperLib.Group.alternatingGroupMultifoldConjecture_def`,
  `PaperLib.Group.alternatingGroupMultifoldConjecture_iff`, and (in `PaperLib.Group`)
  `AlternatingGroupMultifoldConjecture.hasShapeFactorization_perm_of_two_dvd_endpoint`.
- `PaperLib.Equiv.Perm.not_exists_normal_card_two`,
  `PaperLib.Equiv.Perm.isMultifoldFactorizable_fin_two`,
  `PaperLib.Equiv.Perm.isMultifoldFactorizable_of_le_five`.

## References

- M. Kabenyuk, *Factorizations of simple groups of order 168 and 360*, arXiv:2401.09306 (2024),
  `doi:10.48550/arxiv.2401.09306`.
- S. Szabó and A. D. Sands, *Factoring Groups into Subsets*, Chapman and Hall/CRC (2009),
  `doi:10.1201/9781420090475`.
-/

public section

namespace PaperLib

namespace Group

/-- **Alternating Group Multifold Factorization Conjecture** (Kabenyuk 2024, Conjecture 6.1):
every finite alternating group `alternatingGroup (Fin n)` with `n > 5` is multifold-factorizable.
Sharp: `alternatingGroup (Fin 4)` and `alternatingGroup (Fin 5)` are not multifold-factorizable.
-/
@[expose]
def AlternatingGroupMultifoldConjecture : Prop :=
  ∀ n : ℕ, 5 < n → IsMultifoldFactorizable (alternatingGroup (Fin n))

/-- Definitional unfolding of `PaperLib.Group.AlternatingGroupMultifoldConjecture`. -/
theorem alternatingGroupMultifoldConjecture_def :
    AlternatingGroupMultifoldConjecture =
      ∀ n : ℕ, 5 < n → IsMultifoldFactorizable (alternatingGroup (Fin n)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Group.AlternatingGroupMultifoldConjecture`. -/
@[grind =]
theorem alternatingGroupMultifoldConjecture_iff :
    AlternatingGroupMultifoldConjecture ↔
      ∀ n : ℕ, 5 < n → IsMultifoldFactorizable (alternatingGroup (Fin n)) :=
  Iff.rfl

/-- Conditional even-endpoint reduction: assuming
`PaperLib.Group.AlternatingGroupMultifoldConjecture`, for every `n > 5` the symmetric group
`Equiv.Perm (Fin n)` realizes every shape factorization `m` of length `≥ 2` (with entries `> 1`
and product `n!`) satisfying `2 ∣ m.head! ∨ 2 ∣ m.getLast!`. -/
theorem AlternatingGroupMultifoldConjecture.hasShapeFactorization_perm_of_two_dvd_endpoint
    (hAn : AlternatingGroupMultifoldConjecture) {n : ℕ} (hn : 5 < n) {m : List ℕ}
    (hlen : 2 ≤ m.length) (hgt1 : ∀ x ∈ m, 1 < x)
    (hprod : m.prod = Nat.card (_root_.Equiv.Perm (Fin n)))
    (hbound : 2 ∣ m.head! ∨ 2 ∣ m.getLast!) :
    HasShapeFactorization (_root_.Equiv.Perm (Fin n)) m := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact HasShapeFactorization.of_subgroup_prime_index
    (H := alternatingGroup (Fin n)) alternatingGroup.index_eq_two Nat.prime_two
    (hAn n hn) hlen hgt1 hprod hbound

end Group

namespace Equiv.Perm

/-- For every `n ≥ 3`, the symmetric group `Equiv.Perm (Fin n)` has no normal subgroup of order `2`.
-/
theorem not_exists_normal_card_two {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ N : Subgroup (_root_.Equiv.Perm (Fin n)), N.Normal ∧ Nat.card N = 2 := by
  rintro ⟨N, hNnorm, hNcard⟩
  have hnt : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by rw [hNcard]; decide)
  by_cases h5 : 5 ≤ n
  · have hle : alternatingGroup (Fin n) ≤ N :=
      _root_.Equiv.Perm.alternatingGroup_le_of_normal (by simpa using h5) hnt
    have hdvd : Nat.card (alternatingGroup (Fin n)) ∣ Nat.card N :=
      Subgroup.card_dvd_of_le hle
    have hge60 : 60 ≤ Nat.card (alternatingGroup (Fin n)) := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      rw [nat_card_alternatingGroup, Nat.card_fin]
      have h120 : 120 ≤ n.factorial := (by decide : 120 ≤ (5 : ℕ).factorial).trans
        (Nat.factorial_le h5)
      omega
    have hle2 : Nat.card (alternatingGroup (Fin n)) ≤ 2 :=
      hNcard ▸ Nat.le_of_dvd (by rw [hNcard]; decide) hdvd
    omega
  · obtain ⟨x, hxN, hx1⟩ : ∃ x : _root_.Equiv.Perm (Fin n), x ∈ N ∧ x ≠ 1 := by
      obtain ⟨⟨x, hx⟩, hne⟩ := _root_.exists_ne (1 : N)
      exact ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩
    have hN_eq : (N : _root_.Set (_root_.Equiv.Perm (Fin n))) = {1, x} := by
      have hsub : ({1, x} : _root_.Set (_root_.Equiv.Perm (Fin n))) ⊆ N := by
        rintro y (rfl | rfl)
        · exact N.one_mem
        · exact hxN
      exact (_root_.Set.eq_of_subset_of_ncard_le hsub (by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hNcard,
          _root_.Set.ncard_pair hx1.symm])).symm
    have hconj : ∀ g : _root_.Equiv.Perm (Fin n),
        g * x * g⁻¹ ∈ ({1, x} : _root_.Set (_root_.Equiv.Perm (Fin n))) := by
      intro g
      rw [← hN_eq]
      exact hNnorm.conj_mem x hxN g
    have hcomm : ∀ g : _root_.Equiv.Perm (Fin n), g * x * g⁻¹ = x := fun g ↦ by
      rcases hconj g with h1 | h2
      · exfalso
        have h1' := congrArg (fun z ↦ g⁻¹ * z * g) h1
        group at h1'
        exact hx1 h1'
      · exact h2
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ i := by
      by_contra hfix
      push Not at hfix
      exact hx1 (_root_.Equiv.ext hfix)
    have hex_k : ∃ k : Fin n, k ≠ i ∧ k ≠ x i := by
      have hcard_lt : ({i, x i} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        exact (Finset.card_le_two).trans_lt (by omega)
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2⟩
    obtain ⟨k, hki, hkx⟩ := hex_k
    have hneq := congrArg (fun p : _root_.Equiv.Perm (Fin n) ↦ p i)
      (hcomm (_root_.Equiv.swap (x i) k))
    have hinv_i : (_root_.Equiv.swap (x i) k)⁻¹ i = i := by
      rw [_root_.Equiv.Perm.inv_def, _root_.Equiv.symm_swap]
      exact _root_.Equiv.swap_apply_of_ne_of_ne hi.symm hki.symm
    have hleft : (_root_.Equiv.swap (x i) k * x * (_root_.Equiv.swap (x i) k)⁻¹) i = k := by
      simp only [_root_.Equiv.Perm.mul_apply, hinv_i, _root_.Equiv.swap_apply_left]
    rw [hleft] at hneq
    exact hkx hneq

/-- `Equiv.Perm (Fin 2)` (abelian of order `2`) is multifold-factorizable. -/
theorem isMultifoldFactorizable_fin_two :
    PaperLib.Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin 2)) := by
  have : IsMulCommutative (_root_.Equiv.Perm (Fin 2)) := ⟨⟨by decide⟩⟩
  exact PaperLib.Group.isMultifoldFactorizable_of_isMulCommutative

/-- Every symmetric group `Equiv.Perm (Fin n)` of degree `n ≤ 5` is multifold-factorizable. -/
theorem isMultifoldFactorizable_of_le_five {n : ℕ} (hn : n ≤ 5) :
    PaperLib.Group.IsMultifoldFactorizable (_root_.Equiv.Perm (Fin n)) := by
  interval_cases n
  · exact PaperLib.Group.isMultifoldFactorizable_of_isMulCommutative
  · exact PaperLib.Group.isMultifoldFactorizable_of_isMulCommutative
  · exact isMultifoldFactorizable_fin_two
  · exact isMultifoldFactorizable_fin_three.2.1
  · exact isMultifoldFactorizable_fin_four
  · exact isMultifoldFactorizable_fin_five

end Equiv.Perm

end PaperLib
