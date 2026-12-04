/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Combinatorial.Submodular

import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Matroid Intersection, Matroid Union, and Disjoint Base Packing

Under standard Lean axioms, this module develops Edmonds' matroid intersection min-max theorem,
common basis criteria, Nash-Williams' matroid union min-max formula, and Edmonds' disjoint-base
packing and covering criteria for arbitrary matroids `M₁ M₂ M : Matroid E` over any (possibly
infinite) ground type `E` restricted to finite subsets `U : Finset E`, together with global
specializations on `[Fintype E]`:

* **Minor finite-set rank formulas**: singleton rank characterizations via `Matroid.finsetRk`,
  restriction and deletion rank identities, finite-set contraction rank identities
  `PaperLib.Matroid.finsetRk_contract_add_finsetRk` and `PaperLib.Matroid.finsetRk_contract_coe`
  built on `Matroid.contract_eRk_add_eRk`, compatibility with `contractSetFn`, and
  `PaperLib.Matroid.finsetRk_contractElem_add_one`.
* **Edmonds' matroid intersection min-max theorem**: `PaperLib.Matroid.maxCommonIndepCard`,
  `PaperLib.Matroid.minRankCut`, weak duality, and strong duality
  `PaperLib.Matroid.maxCommonIndepCard_eq_minRankCut` via
  `PaperLib.Combinatorics.Matroid.Intersection` applied to `M₁ ↾ U` and `M₂ ↾ U`.
* **Common independent sets and common bases**: cut criteria for common independent subsets of size
  at least `k` (or equal to `k`), common bases of `U` (`Matroid.IsBasis'`), and global common bases
  (`Matroid.IsBase`) on `[Fintype E]`.
* **Nash-Williams' matroid union min-max formula**: `PaperLib.Matroid.maxUnionIndepCard`,
  `PaperLib.Matroid.minUnionRankBound`, disjoint-pair attainment, and
  `PaperLib.Matroid.maxUnionIndepCard_eq_minUnionRankBound` via `Matroid.matroidUnion` from
  `PaperLib.Combinatorics.Matroid.Intersection` applied to `M₁ ↾ U` and `M₂ ↾ U`.
* **Disjoint base packing, covering, and separation examples**: rank-defect criteria for disjoint
  bases in `(M₁, M₂)` and in `M`, covering `U` by `I₁ ∪ I₂ = U`, and explicit `Fin 2` matroids.

## Main definitions

* `PaperLib.Matroid.maxCommonIndepCard`, `PaperLib.Matroid.minRankCut`: maximum common independent
  cardinality and minimum rank-cut bipartition objective on `U : Finset E`.
* `PaperLib.Matroid.maxUnionIndepCard`, `PaperLib.Matroid.minUnionRankBound`: maximum union
  independent cardinality and Nash-Williams rank-bound minimum on `U : Finset E`.
* `PaperLib.Matroid.uniformRankOneFinTwo`, `PaperLib.Matroid.uniqueBaseZeroFinTwo`,
  `PaperLib.Matroid.uniqueBaseOneFinTwo`: rank-one matroids on `Fin 2`.

## Main results

* `PaperLib.Matroid.finsetRk_contract_add_finsetRk`, `PaperLib.Matroid.finsetRk_contract_coe`,
  `PaperLib.Matroid.finsetRk_contractElem_add_one`: finite-set contraction rank identities.
* `PaperLib.Matroid.maxCommonIndepCard_eq_minRankCut`,
  `PaperLib.Matroid.exists_common_indep_and_cut_eq`: Edmonds' matroid intersection min-max theorem.
* `PaperLib.Matroid.exists_common_indep_le_card_iff`,
  `PaperLib.Matroid.exists_common_indep_card_eq_iff`,
  `PaperLib.Matroid.exists_common_isBasis'_iff`, `PaperLib.Matroid.exists_common_isBase_iff`:
  common basis criteria.
* `PaperLib.Matroid.maxUnionIndepCard_eq_minUnionRankBound`,
  `PaperLib.Matroid.exists_disjoint_indep_and_union_cut_eq`: Nash-Williams' matroid union min-max
  formula.
* `PaperLib.Matroid.exists_disjoint_isBasis'_iff`,
  `PaperLib.Matroid.exists_disjoint_pair_isBase_iff`,
  `PaperLib.Matroid.exists_indep_union_eq_iff`: Edmonds' disjoint-base packing and covering
  criteria.

## References

* J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur.
  Standards Sect. B **69B** (1965), 67–72.
* C. St. J. A. Nash-Williams, *An application of matroids to graph theory*, in *Theory of Graphs*
  (Internat. Sympos., Rome, 1966), Gordon and Breach, New York, 1967, pp. 263–265.
* J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in *Combinatorial Structures
  and Their Applications* (Proc. Calgary Internat. Conf., 1969), Gordon and Breach, New York,
  1970, pp. 69–87.
* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, Oxford, 2011.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Springer, Berlin,
  2003.

## Tags

matroid intersection, matroid union, disjoint bases, min-max theorem, Edmonds, Nash-Williams
-/

public section

open _root_.Matroid

namespace PaperLib.Matroid

/-! ### Singleton rank characterizations and minor rank identities -/

section MinorRankGeneral

variable {E : Type*}

/-- A singleton `{e}` has finite-subset rank `1` in `M` if and only if `{e}` is independent in
`M`. -/
@[simp, grind =] theorem finsetRk_singleton_eq_one_iff (M : Matroid E) {e : E} :
    M.finsetRk {e} = 1 ↔ M.Indep {e} := by
  simpa using (M.indep_coe_finset_iff_finsetRk_eq_card {e}).symm

/-- A singleton `{e}` has finite-subset rank `0` in `M` if and only if `{e}` is not independent in
`M`. -/
@[simp, grind =] theorem finsetRk_singleton_eq_zero_iff (M : Matroid E) {e : E} :
    M.finsetRk {e} = 0 ↔ ¬ M.Indep {e} := by
  rw [← finsetRk_singleton_eq_one_iff M]; have hle := M.finsetRk_singleton_le e; omega

/-- Restricting `M` to `R : Set E` leaves `Matroid.finsetRk` unchanged on subsets `S ⊆ R`. -/
theorem finsetRk_restrict_of_subset (M : Matroid E) {R : Set E} {S : Finset E}
    (hSR : (S : Set E) ⊆ R) : (M ↾ R).finsetRk S = M.finsetRk S :=
  M.restrict_rk_eq hSR

/-- Deleting `D : Set E` from `M` leaves `Matroid.finsetRk` unchanged when `Disjoint S D`. -/
theorem finsetRk_delete_of_disjoint (M : Matroid E) {D : Set E} {S : Finset E}
    (hSD : Disjoint (S : Set E) D) : (M ＼ D).finsetRk S = M.finsetRk S := by
  have h := M.delete_rk_eq D S
  rwa [hSD.sdiff_eq_left] at h

end MinorRankGeneral

section MinorRankDecidable

variable {E : Type*} [DecidableEq E]

/-- Restricting `M` to `U : Finset E` satisfies `(M ↾ U).finsetRk S = M.finsetRk (S ∩ U)`. -/
@[simp, grind =] theorem finsetRk_restrict_coe (M : Matroid E) (U S : Finset E) :
    (M ↾ (U : Set E)).finsetRk S = M.finsetRk (S ∩ U) := by
  have h := M.restrict_rk_eq' (U : Set E) S
  rwa [← Finset.coe_inter] at h

/-- Deleting `D : Finset E` from `M` satisfies `(M ＼ D).finsetRk S = M.finsetRk (S \ D)`. -/
@[simp, grind =] theorem finsetRk_delete_coe (M : Matroid E) (D S : Finset E) :
    (M ＼ (D : Set E)).finsetRk S = M.finsetRk (S \ D) := by
  have h := M.delete_rk_eq (D : Set E) S
  rwa [← Finset.coe_sdiff] at h

/-- Contraction rank identity: `(M ／ C).finsetRk Y + M.finsetRk C = M.finsetRk (Y ∪ C)`. -/
theorem finsetRk_contract_add_finsetRk (M : Matroid E) (C Y : Finset E) :
    (M ／ (C : Set E)).finsetRk Y + M.finsetRk C = M.finsetRk (Y ∪ C) := by
  rw [← Nat.cast_inj (R := ℕ∞)]; push_cast; exact M.contract_eRk_add_eRk C Y

/-- Contraction rank formula: `(M ／ C).finsetRk Y = M.finsetRk (Y ∪ C) - M.finsetRk C`. -/
@[simp, grind =] theorem finsetRk_contract_coe (M : Matroid E) (C Y : Finset E) :
    (M ／ (C : Set E)).finsetRk Y = M.finsetRk (Y ∪ C) - M.finsetRk C :=
  eq_tsub_of_add_eq (finsetRk_contract_add_finsetRk M C Y)

/-- Casting `(M ／ C).finsetRk` into any ring `K` agrees with `contractSetFn` applied to
`S ↦ (M.finsetRk S : K)`. -/
theorem cast_finsetRk_contract_eq_contractSetFn {K : Type*} [Ring K] (M : Matroid E)
    (C Y : Finset E) :
    ((M ／ (C : Set E)).finsetRk Y : K) = contractSetFn (fun S ↦ (M.finsetRk S : K)) C Y := by
  rw [contractSetFn_def, eq_sub_iff_add_eq, ← Nat.cast_add, finsetRk_contract_add_finsetRk M]

/-- For disjoint finite sets `Y` and `C` and any basis `B` of `C` (`M.IsBasis' B C`), `Y ∪ B` is
independent in `M` if and only if `M.finsetRk (Y ∪ C) = Y.card + M.finsetRk C`. -/
theorem IsBasis'.indep_union_iff_finsetRk_eq {M : Matroid E} {C Y : Finset E} {B : Set E}
    (hBC : M.IsBasis' B (C : Set E)) (hdj : Disjoint Y C) :
    M.Indep ((Y : Set E) ∪ B) ↔ M.finsetRk (Y ∪ C) = Y.card + M.finsetRk C := by
  have hcon : (M ／ (C : Set E)).Indep (Y : Set E) ↔ M.Indep ((Y : Set E) ∪ B) := by
    rw [hBC.contract_indep_iff, and_iff_left (Finset.disjoint_coe.mpr hdj.symm)]
  rw [← hcon, indep_coe_finset_iff_finsetRk_eq_card, ← finsetRk_contract_add_finsetRk M C Y]; omega

/-- Contracting a nonloop `e` (`M.Indep {e}`) satisfies
`(M ／ {e}).finsetRk Y + 1 = M.finsetRk (insert e Y)` for every `Y : Finset E`. -/
theorem finsetRk_contractElem_add_one {M : Matroid E} {e : E} (he : M.Indep {e}) (Y : Finset E) :
    (M ／ ({e} : Set E)).finsetRk Y + 1 = M.finsetRk (insert e Y) := by
  have h := finsetRk_contract_add_finsetRk M {e} Y
  rwa [Finset.coe_singleton, (finsetRk_singleton_eq_one_iff M).mpr he, Finset.union_singleton] at h

/-- For a nonloop `e` (`M.Indep {e}`) and `J : Finset E` with `e ∉ J`, `J` is independent in
`M ／ {e}` if and only if `insert e J` is independent in `M`. -/
theorem Indep.contractElem_indep_coe_finset_iff {M : Matroid E} {e : E} (he : M.Indep {e})
    {J : Finset E} (heJ : e ∉ J) :
    (M ／ ({e} : Set E)).Indep (J : Set E) ↔ M.Indep ((insert e J : Finset E) : Set E) := by
  rw [(indep_singleton.mp he).contractElem_indep_iff, Finset.coe_insert,
    and_iff_right (by simpa using heJ)]

end MinorRankDecidable

/-! ### Common independent sets, weak duality, and Edmonds' matroid intersection theorem -/

section EdmondsIntersection

variable {E : Type*}

/-- The maximum cardinality of a common independent subset `I ⊆ U` of `M₁` and `M₂`. -/
@[expose] noncomputable def maxCommonIndepCard (M₁ M₂ : Matroid E) (U : Finset E) : ℕ :=
  sSup (Finset.card '' {I | I ⊆ U ∧ M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E)})

/-- Definitional formula for `PaperLib.Matroid.maxCommonIndepCard`. -/
theorem maxCommonIndepCard_def (M₁ M₂ : Matroid E) (U : Finset E) : maxCommonIndepCard M₁ M₂ U =
    sSup (Finset.card '' {I | I ⊆ U ∧ M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E)}) := rfl

private lemma commonIndepCardSet_nonempty (M₁ M₂ : Matroid E) (U : Finset E) :
    (Finset.card '' {I | I ⊆ U ∧ M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E)}).Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset U, by simp, by simp⟩, Finset.card_empty⟩

private lemma commonIndepCardSet_bddAbove (M₁ M₂ : Matroid E) (U : Finset E) :
    BddAbove (Finset.card '' {I | I ⊆ U ∧ M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E)}) :=
  ⟨U.card, by rintro _ ⟨I, ⟨hIU, _, _⟩, rfl⟩; exact Finset.card_le_card hIU⟩

/-- Every common independent subset `I ⊆ U` has `I.card ≤ maxCommonIndepCard M₁ M₂ U`. -/
theorem card_le_maxCommonIndepCard {M₁ M₂ : Matroid E} {I U : Finset E} (hIU : I ⊆ U)
    (hI₁ : M₁.Indep (I : Set E)) (hI₂ : M₂.Indep (I : Set E)) :
    I.card ≤ maxCommonIndepCard M₁ M₂ U :=
  le_csSup (commonIndepCardSet_bddAbove M₁ M₂ U) ⟨I, ⟨hIU, hI₁, hI₂⟩, rfl⟩

/-- Some common independent subset `I ⊆ U` attains `maxCommonIndepCard M₁ M₂ U`. -/
theorem exists_common_indep_card_eq_maxCommonIndepCard (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ I ⊆ U, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ I.card = maxCommonIndepCard M₁ M₂ U := by
  obtain ⟨I, ⟨hIU, hI₁, hI₂⟩, hcard⟩ :=
    Nat.sSup_mem (commonIndepCardSet_nonempty M₁ M₂ U) (commonIndepCardSet_bddAbove M₁ M₂ U)
  exact ⟨I, hIU, hI₁, hI₂, hcard⟩

/-- Upper-bound characterization of `maxCommonIndepCard M₁ M₂ U`. -/
theorem maxCommonIndepCard_le_iff {M₁ M₂ : Matroid E} {U : Finset E} {k : ℕ} :
    maxCommonIndepCard M₁ M₂ U ≤ k ↔
      ∀ I ⊆ U, M₁.Indep (I : Set E) → M₂.Indep (I : Set E) → I.card ≤ k :=
  ⟨fun hk _ hIU hI₁ hI₂ ↦ (card_le_maxCommonIndepCard hIU hI₁ hI₂).trans hk, fun h ↦
    csSup_le (commonIndepCardSet_nonempty M₁ M₂ U)
      (by rintro _ ⟨I, ⟨hIU, hI₁, hI₂⟩, rfl⟩; exact h I hIU hI₁ hI₂)⟩

/-- Lower-bound characterization of `maxCommonIndepCard M₁ M₂ U`. -/
theorem le_maxCommonIndepCard_iff {M₁ M₂ : Matroid E} {U : Finset E} {k : ℕ} :
    k ≤ maxCommonIndepCard M₁ M₂ U ↔
      ∃ I ⊆ U, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ k ≤ I.card := by
  refine ⟨fun hk ↦ ?_, fun ⟨I, hIU, hI₁, hI₂, hkI⟩ ↦
    hkI.trans (card_le_maxCommonIndepCard hIU hI₁ hI₂)⟩
  obtain ⟨I, hIU, hI₁, hI₂, hcard⟩ := exists_common_indep_card_eq_maxCommonIndepCard M₁ M₂ U
  exact ⟨I, hIU, hI₁, hI₂, hcard.symm ▸ hk⟩

/-- `maxCommonIndepCard M₁ M₂ U` never exceeds `U.card`. -/
theorem maxCommonIndepCard_le_card (M₁ M₂ : Matroid E) (U : Finset E) :
    maxCommonIndepCard M₁ M₂ U ≤ U.card :=
  maxCommonIndepCard_le_iff.mpr fun _ hIU _ _ ↦ Finset.card_le_card hIU

/-- On the empty ground subset, `maxCommonIndepCard M₁ M₂ ∅ = 0`. -/
@[simp, grind =]
theorem maxCommonIndepCard_empty (M₁ M₂ : Matroid E) : maxCommonIndepCard M₁ M₂ ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using maxCommonIndepCard_le_card M₁ M₂ ∅)

/-- Symmetry of `maxCommonIndepCard` in `(M₁, M₂)`. -/
theorem maxCommonIndepCard_comm (M₁ M₂ : Matroid E) (U : Finset E) :
    maxCommonIndepCard M₁ M₂ U = maxCommonIndepCard M₂ M₁ U := by
  apply le_antisymm <;> exact maxCommonIndepCard_le_iff.mpr
    fun _ hIU h₁ h₂ ↦ card_le_maxCommonIndepCard hIU h₂ h₁

/-- Monotonicity of `maxCommonIndepCard` with respect to `U ⊆ V`. -/
@[gcongr] theorem maxCommonIndepCard_mono (M₁ M₂ : Matroid E) {U V : Finset E} (hUV : U ⊆ V) :
    maxCommonIndepCard M₁ M₂ U ≤ maxCommonIndepCard M₁ M₂ V :=
  maxCommonIndepCard_le_iff.mpr fun _ hIU h₁ h₂ ↦ card_le_maxCommonIndepCard (hIU.trans hUV) h₁ h₂

/-- The minimum rank-cut value `min_{X ⊆ U} (M₁.finsetRk X + M₂.finsetRk (U \ X))` across all
bipartitions `(X, U \ X)` of `U : Finset E`. -/
@[expose] noncomputable def minRankCut (M₁ M₂ : Matroid E) (U : Finset E) : ℕ := by
  classical
  exact U.powerset.inf' U.powerset_nonempty fun X ↦ M₁.finsetRk X + M₂.finsetRk (U \ X)

/-- Definitional formula for `PaperLib.Matroid.minRankCut` under `[DecidableEq E]`. -/
theorem minRankCut_def [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) : minRankCut M₁ M₂ U =
    U.powerset.inf' U.powerset_nonempty fun X ↦ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  dsimp only [minRankCut]; congr 1; ext X; congr 2; ext x; simp

/-- `minRankCut M₁ M₂ U` bounds `M₁.finsetRk X + M₂.finsetRk (U \ X)` below for every `X ⊆ U`. -/
theorem minRankCut_le [DecidableEq E] (M₁ M₂ : Matroid E) {X U : Finset E} (hXU : X ⊆ U) :
    minRankCut M₁ M₂ U ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  rw [minRankCut_def]; exact Finset.inf'_le _ (Finset.mem_powerset.mpr hXU)

/-- Lower-bound characterization of `minRankCut M₁ M₂ U`. -/
theorem le_minRankCut_iff [DecidableEq E] {M₁ M₂ : Matroid E} {U : Finset E} {k : ℕ} :
    k ≤ minRankCut M₁ M₂ U ↔ ∀ X ⊆ U, k ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  rw [minRankCut_def, Finset.le_inf'_iff]; simp only [Finset.mem_powerset]

/-- Some subset `X ⊆ U` attains `minRankCut M₁ M₂ U`. -/
theorem exists_subset_eq_minRankCut [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ X ⊆ U, M₁.finsetRk X + M₂.finsetRk (U \ X) = minRankCut M₁ M₂ U := by
  rw [minRankCut_def]
  obtain ⟨X, hX, heq⟩ :=
    Finset.exists_mem_eq_inf' U.powerset_nonempty (fun X ↦ M₁.finsetRk X + M₂.finsetRk (U \ X))
  exact ⟨X, Finset.mem_powerset.mp hX, heq.symm⟩

/-- On the empty ground subset, `minRankCut M₁ M₂ ∅ = 0`. -/
@[simp, grind =] theorem minRankCut_empty (M₁ M₂ : Matroid E) : minRankCut M₁ M₂ ∅ = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (by simpa using minRankCut_le M₁ M₂ (Finset.Subset.refl ∅))

/-- Symmetry of `minRankCut` in `(M₁, M₂)` via `X ↦ U \ X`. -/
theorem minRankCut_comm (M₁ M₂ : Matroid E) (U : Finset E) :
    minRankCut M₁ M₂ U = minRankCut M₂ M₁ U := by
  classical
  apply le_antisymm <;> refine le_minRankCut_iff.mpr fun X hXU ↦ ?_
  · have h := minRankCut_le M₁ M₂ (Finset.sdiff_subset (s := U) (t := X))
    rwa [sdiff_sdiff_eq_self hXU, add_comm] at h
  · have h := minRankCut_le M₂ M₁ (Finset.sdiff_subset (s := U) (t := X))
    rwa [sdiff_sdiff_eq_self hXU, add_comm] at h

/-- **Matroid Intersection Weak Duality**: for every common independent subset `I ⊆ U` of `(M₁, M₂)`
and every `X : Finset E`, `I.card ≤ M₁.finsetRk X + M₂.finsetRk (U \ X)`. -/
theorem card_le_finsetRk_add_finsetRk_sdiff [DecidableEq E] {M₁ M₂ : Matroid E} {I U : Finset E}
    (hIU : I ⊆ U) (hI₁ : M₁.Indep (I : Set E)) (hI₂ : M₂.Indep (I : Set E)) (X : Finset E) :
    I.card ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  have h1 : M₁.Indep ((I ∩ X : Finset E) : Set E) := hI₁.subset (by simp)
  have h2 : M₂.Indep ((I \ X : Finset E) : Set E) := hI₂.subset (by simp)
  have hr1 := h1.card_le_finsetRk_of_subset Finset.inter_subset_right
  have hr2 := h2.card_le_finsetRk_of_subset (Finset.sdiff_subset_sdiff hIU (Finset.Subset.refl X))
  have hsplit := Finset.card_inter_add_card_sdiff I X; omega

/-- **Weak Duality**: `maxCommonIndepCard M₁ M₂ U ≤ minRankCut M₁ M₂ U`. -/
theorem maxCommonIndepCard_le_minRankCut (M₁ M₂ : Matroid E) (U : Finset E) :
    maxCommonIndepCard M₁ M₂ U ≤ minRankCut M₁ M₂ U := by
  classical
  exact le_minRankCut_iff.mpr fun X _ ↦
    maxCommonIndepCard_le_iff.mpr fun _ hIU hI₁ hI₂ ↦
      card_le_finsetRk_add_finsetRk_sdiff hIU hI₁ hI₂ X

/-- **Edmonds' Matroid Intersection Min-Max Theorem**: for any two matroids `M₁, M₂ : Matroid E` on
an arbitrary ground type `E` and any finite subset `U : Finset E`, the maximum cardinality of a
common independent subset `I ⊆ U` equals `minRankCut M₁ M₂ U`. -/
theorem maxCommonIndepCard_eq_minRankCut (M₁ M₂ : Matroid E) (U : Finset E) :
    maxCommonIndepCard M₁ M₂ U = minRankCut M₁ M₂ U := by
  classical
  apply le_antisymm (maxCommonIndepCard_le_minRankCut M₁ M₂ U)
  let N₁ := M₁ ↾ (U : Set E)
  let N₂ := M₂ ↾ (U : Set E)
  have : N₁.Finite := ⟨U.finite_toSet⟩
  obtain ⟨I, X, hI₁, hI₂, hXU, hcard⟩ := exists_common_indep_ncard_eq_rk_add_rk_compl N₁ N₂
  obtain ⟨hI₁_ind, hIU⟩ := restrict_indep_iff.mp hI₁
  obtain ⟨hI₂_ind, _⟩ := restrict_indep_iff.mp hI₂
  let I_fin : Finset E := (U.finite_toSet.subset hIU).toFinset
  have hI_coe : (I_fin : Set E) = I := Set.Finite.coe_toFinset _
  have hI_le : I.ncard ≤ maxCommonIndepCard M₁ M₂ U := by
    rw [← hI_coe, Set.ncard_coe_finset]
    exact card_le_maxCommonIndepCard (Finset.coe_subset.mp (hI_coe.symm ▸ hIU))
      (hI_coe.symm ▸ hI₁_ind) (hI_coe.symm ▸ hI₂_ind)
  have hXU' : X ⊆ (U : Set E) := hXU
  let X_fin : Finset E := (U.finite_toSet.subset hXU').toFinset
  have hX_coe : (X_fin : Set E) = X := Set.Finite.coe_toFinset _
  have hXU_fin : X_fin ⊆ U := Finset.coe_subset.mp (hX_coe.symm ▸ hXU')
  have hrk₁ : N₁.rk X = M₁.finsetRk X_fin := by
    rw [← hX_coe]; exact M₁.restrict_rk_eq (Finset.coe_subset.mpr hXU_fin)
  have hrk₂ : N₂.rk (N₁.E \ X) = M₂.finsetRk (U \ X_fin) := by
    have hsdiff : N₁.E \ X = ((U \ X_fin : Finset E) : Set E) := by
      rw [Finset.coe_sdiff, hX_coe]; rfl
    rw [hsdiff]; exact M₂.restrict_rk_eq (Finset.coe_subset.mpr Finset.sdiff_subset)
  exact (minRankCut_le M₁ M₂ hXU_fin).trans (by rw [← hrk₁, ← hrk₂, ← hcard]; exact hI_le)

/-- Primal-dual attainment form of **Edmonds' Matroid Intersection Theorem**: there exist a common
independent subset `I ⊆ U` and `X ⊆ U` with `I.card = M₁.finsetRk X + M₂.finsetRk (U \ X)`. -/
theorem exists_common_indep_and_cut_eq [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ I ⊆ U, ∃ X ⊆ U, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧
      I.card = M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  obtain ⟨I, hIU, hI₁, hI₂, hI⟩ := exists_common_indep_card_eq_maxCommonIndepCard M₁ M₂ U
  obtain ⟨X, hXU, hX⟩ := exists_subset_eq_minRankCut M₁ M₂ U
  exact ⟨I, hIU, X, hXU, hI₁, hI₂, by rw [hI, maxCommonIndepCard_eq_minRankCut, hX]⟩

/-- Global specialization of **Edmonds' Matroid Intersection Theorem** on `[Fintype E]`: there exist
`I, X : Finset E` with `M₁.Indep I`, `M₂.Indep I`, and `I.card = M₁.finsetRk X + M₂.finsetRk Xᶜ`. -/
theorem exists_common_indep_card_eq_finsetRk_add_compl [Fintype E] [DecidableEq E]
    (M₁ M₂ : Matroid E) : ∃ I X : Finset E, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧
      I.card = M₁.finsetRk X + M₂.finsetRk Xᶜ := by
  obtain ⟨I, _, X, _, hI₁, hI₂, heq⟩ := exists_common_indep_and_cut_eq M₁ M₂ Finset.univ
  exact ⟨I, X, hI₁, hI₂, by rwa [← Finset.compl_eq_univ_sdiff] at heq⟩

/-! ### Common independent sets of size `k` and common basis criteria -/

/-- `U` contains a common independent subset `I ⊆ U` with `k ≤ I.card` if and only if
`k ≤ M₁.finsetRk X + M₂.finsetRk (U \ X)` for every `X ⊆ U`. -/
theorem exists_common_indep_le_card_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) (k : ℕ) :
    (∃ I ⊆ U, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ k ≤ I.card) ↔
      ∀ X ⊆ U, k ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  rw [← le_maxCommonIndepCard_iff, maxCommonIndepCard_eq_minRankCut, le_minRankCut_iff]

/-- `U` contains a common independent subset `I ⊆ U` with `I.card = k` if and only if
`k ≤ M₁.finsetRk X + M₂.finsetRk (U \ X)` for every `X ⊆ U`. -/
theorem exists_common_indep_card_eq_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) (k : ℕ) :
    (∃ I ⊆ U, M₁.Indep (I : Set E) ∧ M₂.Indep (I : Set E) ∧ I.card = k) ↔
      ∀ X ⊆ U, k ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  rw [← exists_common_indep_le_card_iff]
  refine ⟨fun ⟨I, hIU, hI₁, hI₂, hk⟩ ↦ ⟨I, hIU, hI₁, hI₂, hk.symm.le⟩,
    fun ⟨I, hIU, hI₁, hI₂, hk⟩ ↦ ?_⟩
  obtain ⟨I', hI'I, hcard⟩ := Finset.exists_subset_card_eq hk
  exact ⟨I', hI'I.trans hIU, hI₁.subset (Finset.coe_subset.mpr hI'I),
    hI₂.subset (Finset.coe_subset.mpr hI'I), hcard⟩

/-- **Common Basis Criterion** on `U : Finset E`: `M₁` and `M₂` share a common basis `B : Finset E`
of `U` (`Matroid.IsBasis'`) if and only if `M₁.finsetRk U = M₂.finsetRk U` and
`M₁.finsetRk U ≤ M₁.finsetRk X + M₂.finsetRk (U \ X)` for every `X ⊆ U`. -/
theorem exists_common_isBasis'_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    (∃ B : Finset E, M₁.IsBasis' (B : Set E) (U : Set E) ∧ M₂.IsBasis' (B : Set E) (U : Set E)) ↔
      M₁.finsetRk U = M₂.finsetRk U ∧
        ∀ X ⊆ U, M₁.finsetRk U ≤ M₁.finsetRk X + M₂.finsetRk (U \ X) := by
  refine ⟨fun ⟨B, hB₁, hB₂⟩ ↦ ?_, fun ⟨hrk, hcut⟩ ↦ ?_⟩
  · obtain ⟨hBU, hI₁, hc₁⟩ := M₁.isBasis'_coe_finset_iff.mp hB₁
    obtain ⟨_, hI₂, hc₂⟩ := M₂.isBasis'_coe_finset_iff.mp hB₂
    exact ⟨hc₁.symm.trans hc₂,
      (exists_common_indep_card_eq_iff M₁ M₂ U (M₁.finsetRk U)).mp ⟨B, hBU, hI₁, hI₂, hc₁⟩⟩
  · obtain ⟨B, hBU, hI₁, hI₂, hc₁⟩ :=
      (exists_common_indep_card_eq_iff M₁ M₂ U (M₁.finsetRk U)).mpr hcut
    exact ⟨B, M₁.isBasis'_coe_finset_iff.mpr ⟨hBU, hI₁, hc₁⟩,
      M₂.isBasis'_coe_finset_iff.mpr ⟨hBU, hI₂, hc₁.trans hrk⟩⟩

/-- **Global Common Base Criterion**: on `[Fintype E]`, `M₁` and `M₂` possess a common base
`B : Finset E` if and only if `M₁.finsetRk Finset.univ = M₂.finsetRk Finset.univ` and
`M₁.finsetRk Finset.univ ≤ M₁.finsetRk X + M₂.finsetRk Xᶜ` for all `X : Finset E`. -/
theorem exists_common_isBase_iff [Fintype E] [DecidableEq E] (M₁ M₂ : Matroid E) :
    (∃ B : Finset E, M₁.IsBase (B : Set E) ∧ M₂.IsBase (B : Set E)) ↔
      M₁.finsetRk Finset.univ = M₂.finsetRk Finset.univ ∧
        ∀ X : Finset E, M₁.finsetRk Finset.univ ≤ M₁.finsetRk X + M₂.finsetRk Xᶜ := by
  simpa only [Finset.coe_univ, isBasis'_univ_iff_isBase, Finset.subset_univ, true_implies,
    ← Finset.compl_eq_univ_sdiff] using exists_common_isBasis'_iff M₁ M₂ Finset.univ

end EdmondsIntersection

/-! ### Nash-Williams' matroid union formula and disjoint base packing -/

section MatroidUnion

variable {E : Type*}

/-- Maximum cardinality of `I₁ ∪ I₂` over `I₁ ⊆ U` independent in `M₁` and `I₂ ⊆ U` independent in
`M₂`. -/
@[expose] noncomputable def maxUnionIndepCard (M₁ M₂ : Matroid E) (U : Finset E) : ℕ := by
  classical
  exact sSup ((fun p : Finset E × Finset E ↦ (p.1 ∪ p.2).card) ''
    {p | p.1 ⊆ U ∧ p.2 ⊆ U ∧ M₁.Indep (p.1 : Set E) ∧ M₂.Indep (p.2 : Set E)})

/-- Definitional formula for `PaperLib.Matroid.maxUnionIndepCard` under `[DecidableEq E]`. -/
theorem maxUnionIndepCard_def [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    maxUnionIndepCard M₁ M₂ U = sSup ((fun p : Finset E × Finset E ↦ (p.1 ∪ p.2).card) ''
      {p | p.1 ⊆ U ∧ p.2 ⊆ U ∧ M₁.Indep (p.1 : Set E) ∧ M₂.Indep (p.2 : Set E)}) := by
  dsimp only [maxUnionIndepCard]; refine congrArg sSup (Set.image_congr fun p _ ↦ ?_)
  congr 1; ext x; simp

private lemma unionIndepCardSet_nonempty [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    ((fun p : Finset E × Finset E ↦ (p.1 ∪ p.2).card) ''
      {p | p.1 ⊆ U ∧ p.2 ⊆ U ∧ M₁.Indep (p.1 : Set E) ∧ M₂.Indep (p.2 : Set E)}).Nonempty :=
  ⟨0, (∅, ∅), ⟨Finset.empty_subset U, Finset.empty_subset U, by simp, by simp⟩, by simp⟩

private lemma unionIndepCardSet_bddAbove [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    BddAbove ((fun p : Finset E × Finset E ↦ (p.1 ∪ p.2).card) ''
      {p | p.1 ⊆ U ∧ p.2 ⊆ U ∧ M₁.Indep (p.1 : Set E) ∧ M₂.Indep (p.2 : Set E)}) :=
  ⟨U.card, by
    rintro _ ⟨⟨I₁, I₂⟩, ⟨h₁, h₂, _, _⟩, rfl⟩; exact Finset.card_le_card (Finset.union_subset h₁ h₂)⟩

/-- Any `I₁ ⊆ U` independent in `M₁` and `I₂ ⊆ U` independent in `M₂` satisfy
`(I₁ ∪ I₂).card ≤ maxUnionIndepCard M₁ M₂ U`. -/
theorem card_union_le_maxUnionIndepCard [DecidableEq E] {M₁ M₂ : Matroid E} {I₁ I₂ U : Finset E}
    (hI₁U : I₁ ⊆ U) (hI₂U : I₂ ⊆ U) (hI₁ : M₁.Indep (I₁ : Set E)) (hI₂ : M₂.Indep (I₂ : Set E)) :
    (I₁ ∪ I₂).card ≤ maxUnionIndepCard M₁ M₂ U := by
  rw [maxUnionIndepCard_def]
  exact le_csSup (unionIndepCardSet_bddAbove M₁ M₂ U) ⟨(I₁, I₂), ⟨hI₁U, hI₂U, hI₁, hI₂⟩, rfl⟩

/-- `maxUnionIndepCard M₁ M₂ U` is attained by a **disjoint** pair `I₁, I₂ ⊆ U` of independent sets
with `I₁.card + I₂.card = maxUnionIndepCard M₁ M₂ U`. -/
theorem exists_disjoint_indep_card_eq_maxUnionIndepCard (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ I₁ ⊆ U, ∃ I₂ ⊆ U, Disjoint I₁ I₂ ∧ M₁.Indep (I₁ : Set E) ∧ M₂.Indep (I₂ : Set E) ∧
      I₁.card + I₂.card = maxUnionIndepCard M₁ M₂ U := by
  classical
  obtain ⟨⟨I₁, I₂⟩, ⟨hI₁U, hI₂U, hI₁, hI₂⟩, hcard⟩ :=
    Nat.sSup_mem (unionIndepCardSet_nonempty M₁ M₂ U) (unionIndepCardSet_bddAbove M₁ M₂ U)
  rw [← maxUnionIndepCard_def] at hcard
  have hcard' : (I₁ ∪ I₂).card = maxUnionIndepCard M₁ M₂ U := hcard
  refine ⟨I₁, hI₁U, I₂ \ I₁, Finset.sdiff_subset.trans hI₂U, Finset.disjoint_sdiff, hI₁,
    hI₂.subset (by simp), ?_⟩
  rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
    hcard']

/-- Upper-bound characterization of `maxUnionIndepCard M₁ M₂ U`. -/
theorem maxUnionIndepCard_le_iff [DecidableEq E] {M₁ M₂ : Matroid E} {U : Finset E}
    {k : ℕ} : maxUnionIndepCard M₁ M₂ U ≤ k ↔
      ∀ I₁ ⊆ U, ∀ I₂ ⊆ U, M₁.Indep (I₁ : Set E) → M₂.Indep (I₂ : Set E) → (I₁ ∪ I₂).card ≤ k :=
  ⟨fun hk _ hI₁U _ hI₂U hI₁ hI₂ ↦ (card_union_le_maxUnionIndepCard hI₁U hI₂U hI₁ hI₂).trans hk,
    fun h ↦ maxUnionIndepCard_def M₁ M₂ U ▸ csSup_le (unionIndepCardSet_nonempty M₁ M₂ U)
      (by rintro _ ⟨⟨I₁, I₂⟩, ⟨hI₁U, hI₂U, hI₁, hI₂⟩, rfl⟩; exact h I₁ hI₁U I₂ hI₂U hI₁ hI₂)⟩

/-- Lower-bound characterization of `maxUnionIndepCard M₁ M₂ U`. -/
theorem le_maxUnionIndepCard_iff [DecidableEq E] {M₁ M₂ : Matroid E} {U : Finset E}
    {k : ℕ} : k ≤ maxUnionIndepCard M₁ M₂ U ↔
      ∃ I₁ ⊆ U, ∃ I₂ ⊆ U, M₁.Indep (I₁ : Set E) ∧ M₂.Indep (I₂ : Set E) ∧ k ≤ (I₁ ∪ I₂).card := by
  refine ⟨fun hk ↦ ?_, fun ⟨I₁, hI₁U, I₂, hI₂U, hI₁, hI₂, hkU⟩ ↦
    hkU.trans (card_union_le_maxUnionIndepCard hI₁U hI₂U hI₁ hI₂)⟩
  obtain ⟨I₁, hI₁U, I₂, hI₂U, hdj, hI₁, hI₂, hcard⟩ :=
    exists_disjoint_indep_card_eq_maxUnionIndepCard M₁ M₂ U
  exact ⟨I₁, hI₁U, I₂, hI₂U, hI₁, hI₂, by rw [Finset.card_union_of_disjoint hdj, hcard]; exact hk⟩

/-- On the empty ground subset, `maxUnionIndepCard M₁ M₂ ∅ = 0`. -/
@[simp, grind =] theorem maxUnionIndepCard_empty (M₁ M₂ : Matroid E) :
    maxUnionIndepCard M₁ M₂ ∅ = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero <| maxUnionIndepCard_le_iff.mpr fun _ h₁ _ h₂ _ _ ↦ by
    simp [Finset.subset_empty.mp h₁, Finset.subset_empty.mp h₂]

/-- Symmetry of `maxUnionIndepCard` in `(M₁, M₂)`. -/
theorem maxUnionIndepCard_comm (M₁ M₂ : Matroid E) (U : Finset E) :
    maxUnionIndepCard M₁ M₂ U = maxUnionIndepCard M₂ M₁ U := by
  classical
  apply le_antisymm <;> refine maxUnionIndepCard_le_iff.mpr fun I₁ hI₁U I₂ hI₂U h₁ h₂ ↦
    Finset.union_comm I₁ I₂ ▸ card_union_le_maxUnionIndepCard hI₂U hI₁U h₂ h₁

/-- The Nash-Williams rank-bound minimum
`min_{X ⊆ U} (M₁.finsetRk X + M₂.finsetRk X + (U \ X).card)`. -/
@[expose] noncomputable def minUnionRankBound (M₁ M₂ : Matroid E) (U : Finset E) : ℕ := by
  classical
  exact U.powerset.inf' U.powerset_nonempty fun X ↦ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card

/-- Definitional formula for `PaperLib.Matroid.minUnionRankBound` under `[DecidableEq E]`. -/
theorem minUnionRankBound_def [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    minUnionRankBound M₁ M₂ U = U.powerset.inf' U.powerset_nonempty
      fun X ↦ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  dsimp only [minUnionRankBound]; congr 1; ext X; congr 2; ext x; simp

/-- `minUnionRankBound M₁ M₂ U` bounds `M₁.finsetRk X + M₂.finsetRk X + (U \ X).card` below for
every `X ⊆ U`. -/
theorem minUnionRankBound_le [DecidableEq E] (M₁ M₂ : Matroid E) {X U : Finset E} (hXU : X ⊆ U) :
    minUnionRankBound M₁ M₂ U ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  rw [minUnionRankBound_def]; exact Finset.inf'_le _ (Finset.mem_powerset.mpr hXU)

/-- Lower-bound characterization of `minUnionRankBound M₁ M₂ U`. -/
theorem le_minUnionRankBound_iff [DecidableEq E] {M₁ M₂ : Matroid E} {U : Finset E}
    {k : ℕ} : k ≤ minUnionRankBound M₁ M₂ U ↔
      ∀ X ⊆ U, k ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  rw [minUnionRankBound_def, Finset.le_inf'_iff]; simp only [Finset.mem_powerset]

/-- Some `X ⊆ U` attains `minUnionRankBound M₁ M₂ U`. -/
theorem exists_subset_eq_minUnionRankBound [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ X ⊆ U, M₁.finsetRk X + M₂.finsetRk X + (U \ X).card = minUnionRankBound M₁ M₂ U := by
  rw [minUnionRankBound_def]
  obtain ⟨X, hX, heq⟩ := Finset.exists_mem_eq_inf' U.powerset_nonempty
    (fun X ↦ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card)
  exact ⟨X, Finset.mem_powerset.mp hX, heq.symm⟩

/-- On the empty ground subset, `minUnionRankBound M₁ M₂ ∅ = 0`. -/
@[simp, grind =]
theorem minUnionRankBound_empty (M₁ M₂ : Matroid E) : minUnionRankBound M₁ M₂ ∅ = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (by simpa using minUnionRankBound_le M₁ M₂ (Finset.Subset.refl ∅))

/-- Symmetry of `minUnionRankBound` in `(M₁, M₂)`. -/
theorem minUnionRankBound_comm (M₁ M₂ : Matroid E) (U : Finset E) :
    minUnionRankBound M₁ M₂ U = minUnionRankBound M₂ M₁ U := by
  classical
  apply le_antisymm <;> refine le_minUnionRankBound_iff.mpr fun X hXU ↦ ?_
  · have h := minUnionRankBound_le M₁ M₂ hXU; omega
  · have h := minUnionRankBound_le M₂ M₁ hXU; omega

/-- **Matroid Union Weak Duality**: for any `I₁ ⊆ U` independent in `M₁`, `I₂ ⊆ U` independent in
`M₂`, and `X : Finset E`, `(I₁ ∪ I₂).card ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card`. -/
theorem card_union_le_finsetRk_add_finsetRk_add_card_sdiff [DecidableEq E] {M₁ M₂ : Matroid E}
    {I₁ I₂ U : Finset E} (hI₁U : I₁ ⊆ U) (hI₂U : I₂ ⊆ U) (hI₁ : M₁.Indep (I₁ : Set E))
    (hI₂ : M₂.Indep (I₂ : Set E)) (X : Finset E) :
    (I₁ ∪ I₂).card ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  have hsplit := Finset.card_inter_add_card_sdiff (I₁ ∪ I₂) X
  have hinter : ((I₁ ∪ I₂) ∩ X).card ≤ (I₁ ∩ X).card + (I₂ ∩ X).card := by
    rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le (I₁ ∩ X) (I₂ ∩ X)
  have h₁ : M₁.Indep ((I₁ ∩ X : Finset E) : Set E) := hI₁.subset (by simp)
  have h₂ : M₂.Indep ((I₂ ∩ X : Finset E) : Set E) := hI₂.subset (by simp)
  have hr₁ := h₁.card_le_finsetRk_of_subset Finset.inter_subset_right
  have hr₂ := h₂.card_le_finsetRk_of_subset Finset.inter_subset_right
  have hsdiff := Finset.card_le_card
    (Finset.sdiff_subset_sdiff (Finset.union_subset hI₁U hI₂U) (Finset.Subset.refl X))
  omega

/-- Weak duality for matroid union: `maxUnionIndepCard M₁ M₂ U ≤ minUnionRankBound M₁ M₂ U`. -/
theorem maxUnionIndepCard_le_minUnionRankBound (M₁ M₂ : Matroid E) (U : Finset E) :
    maxUnionIndepCard M₁ M₂ U ≤ minUnionRankBound M₁ M₂ U := by
  classical
  exact le_minUnionRankBound_iff.mpr fun X _ ↦
    maxUnionIndepCard_le_iff.mpr fun _ hI₁U _ hI₂U hI₁ hI₂ ↦
      card_union_le_finsetRk_add_finsetRk_add_card_sdiff hI₁U hI₂U hI₁ hI₂ X

/-- **Nash-Williams' Matroid Union Min-Max Formula**: for any two matroids `M₁, M₂ : Matroid E` and
any finite subset `U : Finset E`, the maximum cardinality of `I₁ ∪ I₂` over `I₁ ⊆ U` independent in
`M₁` and `I₂ ⊆ U` independent in `M₂` equals `minUnionRankBound M₁ M₂ U`. -/
theorem maxUnionIndepCard_eq_minUnionRankBound (M₁ M₂ : Matroid E) (U : Finset E) :
    maxUnionIndepCard M₁ M₂ U = minUnionRankBound M₁ M₂ U := by
  classical
  apply le_antisymm (maxUnionIndepCard_le_minUnionRankBound M₁ M₂ U)
  let N₁ := M₁ ↾ (U : Set E)
  let N₂ := M₂ ↾ (U : Set E)
  have : N₁.Finite := ⟨U.finite_toSet⟩
  have : N₂.Finite := ⟨U.finite_toSet⟩
  let N := N₁.matroidUnion N₂
  obtain ⟨I, hI⟩ := N.exists_isBasis' (U : Set E)
  obtain ⟨I₁, I₂, hI₁, hI₂, _, rfl⟩ := (matroidUnion_indep_iff_disjoint N₁ N₂).mp hI.indep
  obtain ⟨hI₁_ind, hI₁U⟩ := restrict_indep_iff.mp hI₁
  obtain ⟨hI₂_ind, hI₂U⟩ := restrict_indep_iff.mp hI₂
  let J₁ : Finset E := (U.finite_toSet.subset hI₁U).toFinset
  let J₂ : Finset E := (U.finite_toSet.subset hI₂U).toFinset
  have hJ₁_coe : (J₁ : Set E) = I₁ := Set.Finite.coe_toFinset _
  have hJ₂_coe : (J₂ : Set E) = I₂ := Set.Finite.coe_toFinset _
  have hJ₁U : J₁ ⊆ U := Finset.coe_subset.mp (hJ₁_coe.symm ▸ hI₁U)
  have hJ₂U : J₂ ⊆ U := Finset.coe_subset.mp (hJ₂_coe.symm ▸ hI₂U)
  have hN_le : N.rk (U : Set E) ≤ maxUnionIndepCard M₁ M₂ U := by
    rw [hI.rk_eq_ncard, ← hJ₁_coe, ← hJ₂_coe, ← Finset.coe_union, Set.ncard_coe_finset]
    exact card_union_le_maxUnionIndepCard hJ₁U hJ₂U (hJ₁_coe.symm ▸ hI₁_ind)
      (hJ₂_coe.symm ▸ hI₂_ind)
  obtain ⟨A, hAU, hArk⟩ := exists_matroidUnion_rk_eq N₁ N₂ (U : Set E)
  have hNE : N₁.E ∪ N₂.E = (U : Set E) := by simp [N₁, N₂]
  rw [hNE, Set.inter_self] at hAU hArk
  let X : Finset E := (U.finite_toSet.subset hAU).toFinset
  have hX_coe : (X : Set E) = A := Set.Finite.coe_toFinset _
  have hXU : X ⊆ U := Finset.coe_subset.mp (hX_coe.symm ▸ hAU)
  have hrk₁ : N₁.rk A = M₁.finsetRk X := by
    rw [← hX_coe]; exact M₁.restrict_rk_eq (Finset.coe_subset.mpr hXU)
  have hrk₂ : N₂.rk A = M₂.finsetRk X := by
    rw [← hX_coe]; exact M₂.restrict_rk_eq (Finset.coe_subset.mpr hXU)
  have hsdiff : ((U : Set E) \ A).ncard = (U \ X).card := by
    rw [← hX_coe, ← Finset.coe_sdiff, Set.ncard_coe_finset]
  calc
    minUnionRankBound M₁ M₂ U ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card :=
      minUnionRankBound_le M₁ M₂ hXU
    _ = N.rk (U : Set E) := by rw [← hrk₁, ← hrk₂, ← hsdiff, ← hArk]
    _ ≤ maxUnionIndepCard M₁ M₂ U := hN_le

/-- Primal-dual disjoint-attainment form of **Nash-Williams' Matroid Union Theorem**: there exist
disjoint subsets `I₁, I₂ ⊆ U` independent in `M₁, M₂` and `X ⊆ U` such that
`I₁.card + I₂.card = M₁.finsetRk X + M₂.finsetRk X + (U \ X).card`. -/
theorem exists_disjoint_indep_and_union_cut_eq [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    ∃ I₁ ⊆ U, ∃ I₂ ⊆ U, ∃ X ⊆ U, Disjoint I₁ I₂ ∧ M₁.Indep (I₁ : Set E) ∧ M₂.Indep (I₂ : Set E) ∧
      I₁.card + I₂.card = M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  obtain ⟨I₁, hI₁U, I₂, hI₂U, hdj, hI₁, hI₂, hI⟩ :=
    exists_disjoint_indep_card_eq_maxUnionIndepCard M₁ M₂ U
  obtain ⟨X, hXU, hX⟩ := exists_subset_eq_minUnionRankBound M₁ M₂ U
  exact ⟨I₁, hI₁U, I₂, hI₂U, X, hXU, hdj, hI₁, hI₂,
    by rw [hI, maxUnionIndepCard_eq_minUnionRankBound, hX]⟩

/-! ### Edmonds' disjoint bases and covering criteria -/

/-- **Edmonds' Disjoint Bases Criterion** on `U : Finset E`: there exist disjoint subsets
`B₁, B₂ : Finset E` that are bases (`Matroid.IsBasis'`) of `U` in `M₁, M₂` if and only if
`M₁.finsetRk U + M₂.finsetRk U ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card` for all `X ⊆ U`. -/
theorem exists_disjoint_isBasis'_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M₁.IsBasis' (B₁ : Set E) (U : Set E) ∧
      M₂.IsBasis' (B₂ : Set E) (U : Set E)) ↔
      ∀ X ⊆ U, M₁.finsetRk U + M₂.finsetRk U ≤ M₁.finsetRk X + M₂.finsetRk X + (U \ X).card := by
  refine ⟨fun ⟨B₁, B₂, hdj, hB₁, hB₂⟩ X _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hB₁U, hI₁, hc₁⟩ := M₁.isBasis'_coe_finset_iff.mp hB₁
    obtain ⟨hB₂U, hI₂, hc₂⟩ := M₂.isBasis'_coe_finset_iff.mp hB₂
    have hcard : (B₁ ∪ B₂).card = M₁.finsetRk U + M₂.finsetRk U := by
      rw [Finset.card_union_of_disjoint hdj, hc₁, hc₂]
    rw [← hcard]; exact card_union_le_finsetRk_add_finsetRk_add_card_sdiff hB₁U hB₂U hI₁ hI₂ X
  · have hle : M₁.finsetRk U + M₂.finsetRk U ≤ maxUnionIndepCard M₁ M₂ U := by
      rw [maxUnionIndepCard_eq_minUnionRankBound, le_minUnionRankBound_iff]; exact h
    obtain ⟨B₁, hB₁U, B₂, hB₂U, hdj, hI₁, hI₂, hcard⟩ :=
      exists_disjoint_indep_card_eq_maxUnionIndepCard M₁ M₂ U
    have hc₁_le := hI₁.card_le_finsetRk_of_subset hB₁U
    have hc₂_le := hI₂.card_le_finsetRk_of_subset hB₂U
    exact ⟨B₁, B₂, hdj, M₁.isBasis'_coe_finset_iff.mpr ⟨hB₁U, hI₁, by omega⟩,
      M₂.isBasis'_coe_finset_iff.mpr ⟨hB₂U, hI₂, by omega⟩⟩

/-- **Edmonds' Disjoint Bases Criterion** on `U : Finset E` (rank-defect subtraction form):
`(M₁.finsetRk U - M₁.finsetRk X) + (M₂.finsetRk U - M₂.finsetRk X) ≤ (U \ X).card` for all
`X ⊆ U`. -/
theorem exists_disjoint_isBasis'_iff_sub_le [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M₁.IsBasis' (B₁ : Set E) (U : Set E) ∧
      M₂.IsBasis' (B₂ : Set E) (U : Set E)) ↔
      ∀ X ⊆ U,
        (M₁.finsetRk U - M₁.finsetRk X) + (M₂.finsetRk U - M₂.finsetRk X) ≤ (U \ X).card := by
  rw [exists_disjoint_isBasis'_iff]; refine forall₂_congr fun X hXU ↦ ?_
  have hr₁ := M₁.finsetRk_mono hXU; have hr₂ := M₂.finsetRk_mono hXU; omega

/-- **Global Disjoint Bases Criterion** on `[Fintype E]`: `M₁` and `M₂` admit disjoint bases iff
`M₁.finsetRk Finset.univ + M₂.finsetRk Finset.univ ≤ M₁.finsetRk X + M₂.finsetRk X + Xᶜ.card`
for all `X : Finset E`. -/
theorem exists_disjoint_isBase_iff [Fintype E] [DecidableEq E] (M₁ M₂ : Matroid E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M₁.IsBase (B₁ : Set E) ∧ M₂.IsBase (B₂ : Set E)) ↔
      ∀ X, M₁.finsetRk Finset.univ + M₂.finsetRk Finset.univ ≤
        M₁.finsetRk X + M₂.finsetRk X + Xᶜ.card := by
  simpa only [Finset.coe_univ, isBasis'_univ_iff_isBase, Finset.subset_univ, true_implies,
    ← Finset.compl_eq_univ_sdiff] using exists_disjoint_isBasis'_iff M₁ M₂ Finset.univ

/-- Single-matroid **Disjoint Bases Criterion** on `U : Finset E`: `M` admits two disjoint bases
(`Matroid.IsBasis'`) of `U` iff `2 * M.finsetRk U ≤ 2 * M.finsetRk X + (U \ X).card` for `X ⊆ U`. -/
theorem exists_disjoint_pair_isBasis'_iff [DecidableEq E] (M : Matroid E) (U : Finset E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M.IsBasis' (B₁ : Set E) (U : Set E) ∧
      M.IsBasis' (B₂ : Set E) (U : Set E)) ↔
      ∀ X ⊆ U, 2 * M.finsetRk U ≤ 2 * M.finsetRk X + (U \ X).card := by
  rw [exists_disjoint_isBasis'_iff]; exact forall₂_congr fun _ _ ↦ by omega

/-- Single-matroid **Disjoint Bases Criterion** on `U : Finset E` in rank-defect form:
`2 * (M.finsetRk U - M.finsetRk X) ≤ (U \ X).card` for every `X ⊆ U`. -/
theorem exists_disjoint_pair_isBasis'_iff_sub_le [DecidableEq E] (M : Matroid E) (U : Finset E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M.IsBasis' (B₁ : Set E) (U : Set E) ∧
      M.IsBasis' (B₂ : Set E) (U : Set E)) ↔
      ∀ X ⊆ U, 2 * (M.finsetRk U - M.finsetRk X) ≤ (U \ X).card := by
  rw [exists_disjoint_isBasis'_iff_sub_le]; exact forall₂_congr fun _ _ ↦ by omega

/-- Global single-matroid **Disjoint Bases Criterion** on `[Fintype E]`: `M` possesses two disjoint
bases if and only if `2 * M.finsetRk Finset.univ ≤ 2 * M.finsetRk X + Xᶜ.card` for all
`X : Finset E`. -/
theorem exists_disjoint_pair_isBase_iff [Fintype E] [DecidableEq E] (M : Matroid E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M.IsBase (B₁ : Set E) ∧ M.IsBase (B₂ : Set E)) ↔
      ∀ X : Finset E, 2 * M.finsetRk Finset.univ ≤ 2 * M.finsetRk X + Xᶜ.card := by
  simpa only [Finset.coe_univ, isBasis'_univ_iff_isBase, Finset.subset_univ, true_implies,
    ← Finset.compl_eq_univ_sdiff] using exists_disjoint_pair_isBasis'_iff M Finset.univ

/-- Global single-matroid **Disjoint Bases Criterion** on `[Fintype E]` in rank-defect form:
`2 * (M.finsetRk Finset.univ - M.finsetRk X) ≤ Xᶜ.card` for all `X : Finset E`. -/
theorem exists_disjoint_pair_isBase_iff_sub_le [Fintype E] [DecidableEq E] (M : Matroid E) :
    (∃ B₁ B₂ : Finset E, Disjoint B₁ B₂ ∧ M.IsBase (B₁ : Set E) ∧ M.IsBase (B₂ : Set E)) ↔
      ∀ X : Finset E, 2 * (M.finsetRk Finset.univ - M.finsetRk X) ≤ Xᶜ.card := by
  simpa only [Finset.coe_univ, isBasis'_univ_iff_isBase, Finset.subset_univ, true_implies,
    ← Finset.compl_eq_univ_sdiff] using exists_disjoint_pair_isBasis'_iff_sub_le M Finset.univ

/-- **Matroid Union Covering Criterion**: `U : Finset E` is covered by `I₁ ∪ I₂ = U` with
`I₁, I₂ ⊆ U` independent in `M₁, M₂` iff `∀ X ⊆ U, X.card ≤ M₁.finsetRk X + M₂.finsetRk X`. -/
theorem exists_indep_union_eq_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    (∃ I₁ I₂ : Finset E, I₁ ⊆ U ∧ I₂ ⊆ U ∧ M₁.Indep (I₁ : Set E) ∧ M₂.Indep (I₂ : Set E) ∧
      I₁ ∪ I₂ = U) ↔ ∀ X ⊆ U, X.card ≤ M₁.finsetRk X + M₂.finsetRk X := by
  refine ⟨fun ⟨I₁, I₂, hI₁U, hI₂U, hI₁, hI₂, hunion⟩ X hXU ↦ ?_, fun h ↦ ?_⟩
  · have hcard := card_union_le_finsetRk_add_finsetRk_add_card_sdiff hI₁U hI₂U hI₁ hI₂ X
    have hU := Finset.card_sdiff_add_card_eq_card hXU
    rw [hunion] at hcard; omega
  · have hUle : U.card ≤ maxUnionIndepCard M₁ M₂ U := by
      rw [maxUnionIndepCard_eq_minUnionRankBound, le_minUnionRankBound_iff]
      intro X hXU; have hX := h X hXU; have hU := Finset.card_sdiff_add_card_eq_card hXU; omega
    obtain ⟨I₁, hI₁U, I₂, hI₂U, hI₁, hI₂, hcard⟩ := le_maxUnionIndepCard_iff.mp hUle
    exact ⟨I₁, I₂, hI₁U, hI₂U, hI₁, hI₂,
      Finset.eq_of_subset_of_card_le (Finset.union_subset hI₁U hI₂U) hcard⟩

/-- Disjoint-partition refinement of `exists_indep_union_eq_iff`. -/
theorem exists_disjoint_indep_union_eq_iff [DecidableEq E] (M₁ M₂ : Matroid E) (U : Finset E) :
    (∃ I₁ I₂ : Finset E, Disjoint I₁ I₂ ∧ M₁.Indep (I₁ : Set E) ∧ M₂.Indep (I₂ : Set E) ∧
      I₁ ∪ I₂ = U) ↔ ∀ X ⊆ U, X.card ≤ M₁.finsetRk X + M₂.finsetRk X := by
  rw [← exists_indep_union_eq_iff]
  exact ⟨fun ⟨I₁, I₂, _, hI₁, hI₂, hunion⟩ ↦
      ⟨I₁, I₂, hunion ▸ Finset.subset_union_left, hunion ▸ Finset.subset_union_right, hI₁, hI₂,
        hunion⟩,
    fun ⟨I₁, I₂, _, _, hI₁, hI₂, hunion⟩ ↦
      ⟨I₁, I₂ \ I₁, Finset.disjoint_sdiff, hI₁, hI₂.subset (by simp),
        by rw [Finset.union_sdiff_self_eq_union, hunion]⟩⟩

end MatroidUnion

/-! ### Non-vacuity and nontrivial separation witnesses on `Fin 2` -/

section Witnesses

/-- The uniform rank-one matroid `U_{1, 2}` on `Fin 2`, realized as the pullback of the free
matroid on `Unit` along `Fin 2 → Unit`. -/
@[expose] def uniformRankOneFinTwo : Matroid (Fin 2) :=
  (Matroid.freeOn (Set.univ : Set Unit)).comap fun _ ↦ ()

/-- Definitional formula for `PaperLib.Matroid.uniformRankOneFinTwo`. -/
theorem uniformRankOneFinTwo_def :
    uniformRankOneFinTwo = (Matroid.freeOn (Set.univ : Set Unit)).comap fun _ ↦ () := rfl

/-- The ground set of `uniformRankOneFinTwo` is `Set.univ`. -/
@[simp, grind =] theorem uniformRankOneFinTwo_ground : uniformRankOneFinTwo.E = Set.univ := rfl

/-- A subset `I` of `Fin 2` is independent in `uniformRankOneFinTwo` iff it is subsingleton. -/
@[simp, grind =] theorem uniformRankOneFinTwo_indep_iff {I : Set (Fin 2)} :
    uniformRankOneFinTwo.Indep I ↔ I.Subsingleton := by
  simp only [uniformRankOneFinTwo_def, comap_indep_iff, freeOn_indep_iff, Set.subset_univ, true_and]
  exact ⟨fun h x hx y hy ↦ h hx hy rfl, fun h x hx y hy _ ↦ h hx hy⟩

/-- Finite-subset rank of `S` in `uniformRankOneFinTwo` is `1` if `S` is nonempty and `0`
otherwise. -/
@[simp, grind =] theorem finsetRk_uniformRankOneFinTwo (S : Finset (Fin 2)) :
    uniformRankOneFinTwo.finsetRk S = if S.Nonempty then 1 else 0 := by
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]; obtain ⟨e, heS⟩ := hS; apply le_antisymm
    · rw [← Nat.cast_le (α := ℕ∞), coe_finsetRk, uniformRankOneFinTwo_def, eRk_comap,
        eRk_freeOn (Set.subset_univ _)]
      exact (Set.encard_le_encard (Set.subset_univ _)).trans (by simp)
    · have hind : uniformRankOneFinTwo.Indep (({e} : Finset (Fin 2)) : Set (Fin 2)) := by simp
      simpa using hind.card_le_finsetRk_of_subset (Finset.singleton_subset_iff.mpr heS)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

private lemma finsetRk_uniqueBaseOn_singleton (a : Fin 2) (S : Finset (Fin 2)) :
    (Matroid.uniqueBaseOn {a} Set.univ).finsetRk S = if a ∈ S then 1 else 0 := by
  have hB := uniqueBaseOn_inter_isBasis (I := {a}) (Set.subset_univ (S : Set (Fin 2)))
  rw [← Nat.cast_inj (R := ℕ∞), coe_finsetRk, hB.eRk_eq_encard]
  by_cases ha : a ∈ S
  · rw [show (S : Set (Fin 2)) ∩ {a} = {a} by
      ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff]; grind]; simp [ha]
  · rw [show (S : Set (Fin 2)) ∩ {a} = ∅ by
      ext x; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]; grind]; simp [ha]

/-- Rank-one matroid on `Fin 2` with unique base `{0}` (`{1}` is a loop). -/
@[expose] def uniqueBaseZeroFinTwo : Matroid (Fin 2) := Matroid.uniqueBaseOn {0} Set.univ

/-- Definitional formula for `PaperLib.Matroid.uniqueBaseZeroFinTwo`. -/
theorem uniqueBaseZeroFinTwo_def : uniqueBaseZeroFinTwo = Matroid.uniqueBaseOn {0} Set.univ := rfl

/-- The ground set of `uniqueBaseZeroFinTwo` is `Set.univ`. -/
@[simp, grind =] theorem uniqueBaseZeroFinTwo_ground : uniqueBaseZeroFinTwo.E = Set.univ := rfl

/-- The unique base of `uniqueBaseZeroFinTwo` is `{0}`. -/
@[simp, grind =] theorem uniqueBaseZeroFinTwo_isBase_iff {B : Set (Fin 2)} :
    uniqueBaseZeroFinTwo.IsBase B ↔ B = {0} := uniqueBaseOn_isBase_iff (Set.subset_univ _)

/-- A subset `I` of `Fin 2` is independent in `uniqueBaseZeroFinTwo` iff `I ⊆ {0}`. -/
@[simp, grind =] theorem uniqueBaseZeroFinTwo_indep_iff {I : Set (Fin 2)} :
    uniqueBaseZeroFinTwo.Indep I ↔ I ⊆ {0} := uniqueBaseOn_indep_iff (Set.subset_univ _)

/-- Finite-subset rank of `S` in `uniqueBaseZeroFinTwo` is `1` if `0 ∈ S` and `0` otherwise. -/
@[simp, grind =] theorem finsetRk_uniqueBaseZeroFinTwo (S : Finset (Fin 2)) :
    uniqueBaseZeroFinTwo.finsetRk S = if (0 : Fin 2) ∈ S then 1 else 0 :=
  finsetRk_uniqueBaseOn_singleton 0 S

/-- Rank-one matroid on `Fin 2` with unique base `{1}` (`{0}` is a loop). -/
@[expose] def uniqueBaseOneFinTwo : Matroid (Fin 2) := Matroid.uniqueBaseOn {1} Set.univ

/-- Definitional formula for `PaperLib.Matroid.uniqueBaseOneFinTwo`. -/
theorem uniqueBaseOneFinTwo_def : uniqueBaseOneFinTwo = Matroid.uniqueBaseOn {1} Set.univ := rfl

/-- The ground set of `uniqueBaseOneFinTwo` is `Set.univ`. -/
@[simp, grind =] theorem uniqueBaseOneFinTwo_ground : uniqueBaseOneFinTwo.E = Set.univ := rfl

/-- The unique base of `uniqueBaseOneFinTwo` is `{1}`. -/
@[simp, grind =] theorem uniqueBaseOneFinTwo_isBase_iff {B : Set (Fin 2)} :
    uniqueBaseOneFinTwo.IsBase B ↔ B = {1} := uniqueBaseOn_isBase_iff (Set.subset_univ _)

/-- A subset `I` of `Fin 2` is independent in `uniqueBaseOneFinTwo` iff `I ⊆ {1}`. -/
@[simp, grind =] theorem uniqueBaseOneFinTwo_indep_iff {I : Set (Fin 2)} :
    uniqueBaseOneFinTwo.Indep I ↔ I ⊆ {1} := uniqueBaseOn_indep_iff (Set.subset_univ _)

/-- Finite-subset rank of `S` in `uniqueBaseOneFinTwo` is `1` if `1 ∈ S` and `0` otherwise. -/
@[simp, grind =] theorem finsetRk_uniqueBaseOneFinTwo (S : Finset (Fin 2)) :
    uniqueBaseOneFinTwo.finsetRk S = if (1 : Fin 2) ∈ S then 1 else 0 :=
  finsetRk_uniqueBaseOn_singleton 1 S

/-- Positive witness on `Fin 2`: two distinct rank-`1` matroids sharing a common base (`{0}`). -/
theorem exists_distinct_matroids_common_isBase_fin_two :
    ∃ M₁ M₂ : Matroid (Fin 2), M₁ ≠ M₂ ∧ 0 < M₁.finsetRk Finset.univ ∧
      ∃ B : Finset (Fin 2), M₁.IsBase (B : Set (Fin 2)) ∧ M₂.IsBase (B : Set (Fin 2)) := by
  refine ⟨uniformRankOneFinTwo, uniqueBaseZeroFinTwo, fun heq ↦ ?_, by simp, {0}, ?_, by simp⟩
  · have h1 : uniformRankOneFinTwo.Indep ({1} : Set (Fin 2)) := by simp
    rw [heq, uniqueBaseZeroFinTwo_indep_iff, Set.singleton_subset_iff, Set.mem_singleton_iff] at h1
    exact absurd h1 (by decide)
  · rw [uniformRankOneFinTwo.isBase_coe_finset_iff]; simp

/-- `uniqueBaseZeroFinTwo` and `uniqueBaseOneFinTwo` have no common base on `Fin 2`. -/
theorem not_exists_common_isBase_uniqueBaseZero_uniqueBaseOne :
    ¬ ∃ B : Finset (Fin 2), uniqueBaseZeroFinTwo.IsBase (B : Set (Fin 2)) ∧
        uniqueBaseOneFinTwo.IsBase (B : Set (Fin 2)) := by
  rintro ⟨B, hB₀, hB₁⟩
  rw [uniqueBaseZeroFinTwo_isBase_iff] at hB₀; rw [uniqueBaseOneFinTwo_isBase_iff, hB₀] at hB₁
  exact absurd (Set.mem_singleton_iff.mp (hB₁ ▸ Set.mem_singleton 0)) (by decide)

/-- Separation witness on `Fin 2`: two matroids of equal positive rank `1` on `Set.univ` with
disjoint bases covering `Fin 2` yet no common base. -/
theorem exists_equal_rank_no_common_isBase_fin_two :
    ∃ M₁ M₂ : Matroid (Fin 2), M₁.E = Set.univ ∧ M₂.E = Set.univ ∧
      M₁.finsetRk Finset.univ = M₂.finsetRk Finset.univ ∧ 0 < M₁.finsetRk Finset.univ ∧
      (∃ B₁ B₂ : Finset (Fin 2), Disjoint B₁ B₂ ∧
        M₁.IsBase (B₁ : Set (Fin 2)) ∧ M₂.IsBase (B₂ : Set (Fin 2))) ∧
      ¬ ∃ B : Finset (Fin 2), M₁.IsBase (B : Set (Fin 2)) ∧ M₂.IsBase (B : Set (Fin 2)) :=
  ⟨uniqueBaseZeroFinTwo, uniqueBaseOneFinTwo, rfl, rfl, by simp, by simp,
    ⟨{0}, {1}, by decide, by simp, by simp⟩, not_exists_common_isBase_uniqueBaseZero_uniqueBaseOne⟩

/-- Positive packing witness on `Fin 2`: `uniformRankOneFinTwo` admits two disjoint bases. -/
theorem exists_disjoint_pair_isBase_uniformRankOneFinTwo :
    ∃ B₁ B₂ : Finset (Fin 2), Disjoint B₁ B₂ ∧ uniformRankOneFinTwo.IsBase (B₁ : Set (Fin 2)) ∧
      uniformRankOneFinTwo.IsBase (B₂ : Set (Fin 2)) :=
  ⟨{0}, {1}, by decide, by rw [uniformRankOneFinTwo.isBase_coe_finset_iff]; simp,
    by rw [uniformRankOneFinTwo.isBase_coe_finset_iff]; simp⟩

/-- Negative packing witness on `Fin 2`: `uniqueBaseZeroFinTwo` admits no two disjoint bases. -/
theorem not_exists_disjoint_pair_isBase_uniqueBaseZeroFinTwo :
    ¬ ∃ B₁ B₂ : Finset (Fin 2), Disjoint B₁ B₂ ∧ uniqueBaseZeroFinTwo.IsBase (B₁ : Set (Fin 2)) ∧
      uniqueBaseZeroFinTwo.IsBase (B₂ : Set (Fin 2)) := by
  rintro ⟨B₁, B₂, hdj, hB₁, hB₂⟩
  rw [uniqueBaseZeroFinTwo_isBase_iff] at hB₁ hB₂
  have hdj' : Disjoint (B₁ : Set (Fin 2)) (B₂ : Set (Fin 2)) := Finset.disjoint_coe.mpr hdj
  rw [hB₁, hB₂, Set.disjoint_singleton] at hdj'; exact hdj' rfl

end Witnesses

end PaperLib.Matroid

end
