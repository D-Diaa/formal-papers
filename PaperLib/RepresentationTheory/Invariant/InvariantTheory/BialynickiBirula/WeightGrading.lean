/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.InvariantTheory.BialynickiBirula.OrderMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import TauCeti.LinearAlgebra.Pi

/-!
# Białynicki-Birula Weight Submodules, Ranks, and Adjoint Weight Gradings

This module develops Białynicki-Birula coordinate weight decompositions over general semirings:
coordinate weight submodules built from `Submodule.pi`, weight index partitions, complementary
attracting/repelling direct-sum splittings, `Module.finrank` identities under
`StrongRankCondition`, and adjoint matrix-index weight gradings induced by cocharacter pairs.

## Main definitions

* `PaperLib.Submodule.weightSubspace`: the `R`-submodule of `ι → R` consisting of coordinate
  functions vanishing outside a finite subset `s : Finset ι`.
* `PaperLib.Submodule.weightSubspaceLinearEquiv`: canonical `R`-linear equivalence
  `weightSubspace R s ≃ₗ[R] (s → R)`.
* `PaperLib.Submodule.posWeights`, `PaperLib.Submodule.zeroWeights`,
  `PaperLib.Submodule.negWeights`, `PaperLib.Submodule.nonnegWeights`,
  `PaperLib.Submodule.nonposWeights`: positive, zero, negative, nonnegative, and nonpositive
  weight index subsets of a finite index type `ι` under `w : ι → ℤ`.
* `PaperLib.Submodule.dimC`, `PaperLib.Submodule.dimPos`, `PaperLib.Submodule.dimNeg`,
  `PaperLib.Submodule.dimCPlus`, `PaperLib.Submodule.dimNonPos`, `PaperLib.Submodule.dimX`:
  cardinalities of the Białynicki-Birula weight index subsets and ambient index type.
* `PaperLib.Submodule.zeroSubspace`, `PaperLib.Submodule.posSubspace`,
  `PaperLib.Submodule.negSubspace`, `PaperLib.Submodule.nonnegSubspace`,
  `PaperLib.Submodule.nonposSubspace`: coordinate weight submodules associated with a weight
  function `w : ι → ℤ`.
* `PaperLib.Submodule.flagTangentWeight`: adjoint matrix-pair integer weight grading on
  `((Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) ⊕ (Fin (n₁ * n₂) × Fin (n₁ * n₂))` (including
  diagonal Cartan pairs) induced by a cocharacter pair `τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)`.

## Main results

* `PaperLib.Submodule.weightSubspace_empty`, `PaperLib.Submodule.weightSubspace_univ`,
  `PaperLib.Submodule.disjoint_weightSubspace`, `PaperLib.Submodule.weightSubspace_union`,
  `PaperLib.Submodule.weightSubspace_mono`, `PaperLib.Submodule.single_mem_weightSubspace`:
  empty/universe characterizations, disjointness, finite-union suprema, inclusion monotonicity,
  and standard basis vector membership for `weightSubspace`.
* `PaperLib.Submodule.dimCPlus_eq`, `PaperLib.Submodule.dimNonPos_eq`,
  `PaperLib.Submodule.dimX_eq`, `PaperLib.Submodule.dim_add_eq`: combinatorial dimension
  identities for Białynicki-Birula weight partitions.
* `PaperLib.Submodule.disjoint_zeroSubspace_posSubspace`,
  `PaperLib.Submodule.nonnegSubspace_eq_sup`,
  `PaperLib.Submodule.disjoint_zeroSubspace_negSubspace`,
  `PaperLib.Submodule.nonposSubspace_eq_sup`,
  `PaperLib.Submodule.isCompl_nonnegSubspace_negSubspace`,
  `PaperLib.Submodule.isCompl_nonposSubspace_posSubspace`: internal direct-sum and complementary
  decompositions of `ι → R`.
* `PaperLib.Submodule.finrank_weightSubspace`, `PaperLib.Submodule.finrank_zeroSubspace`,
  `PaperLib.Submodule.finrank_posSubspace`, `PaperLib.Submodule.finrank_negSubspace`,
  `PaperLib.Submodule.finrank_nonnegSubspace`, `PaperLib.Submodule.finrank_nonposSubspace`:
  `Module.finrank` identities over semirings satisfying `StrongRankCondition`.
* `PaperLib.Submodule.inr_mem_negWeights_flagTangentWeight_iff`,
  `PaperLib.Submodule.dimC_flagTangentWeight_pos`,
  `PaperLib.Submodule.dimPos_flagTangentWeight_pos`,
  `PaperLib.Submodule.dimNeg_flagTangentWeight_pos`: ambient negative-weight correspondence and
  positivity of weight-space dimensions for `flagTangentWeight`.

## References

* A. Białynicki-Birula, *Some theorems on actions of algebraic groups* (1973), Annals of Mathematics
  98(3), 480-497, Section 4.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §§1, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. III,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Springer,
  Lectures 14-15.

## Tags

bialynicki-birula, weight grading, submodule, direct sum, finrank, flag variety, cocharacter
-/

public section

open Submodule

namespace PaperLib.Submodule

section WeightSubspace

variable {ι R : Type*} [Semiring R]

variable (R) in
/-- Let `R` be a semiring and `s` a finite subset of `ι`. Then `weightSubspace R s` is the
`R`-submodule of `ι → R` consisting of coordinate functions vanishing outside `s`, realized via
`Submodule.pi`. -/
def weightSubspace (s : Finset ι) : Submodule R (ι → R) :=
  _root_.Submodule.pi (s : Set ι)ᶜ fun _ ↦ ⊥

variable (R) in
/-- Carrier unfolding of `PaperLib.Submodule.weightSubspace`. -/
theorem weightSubspace_def (s : Finset ι) :
    (weightSubspace R s : Set (ι → R)) = {v | ∀ i ∉ s, v i = 0} := by
  rfl

/-- Membership characterization for `PaperLib.Submodule.weightSubspace`. -/
theorem mem_weightSubspace_iff (s : Finset ι) (v : ι → R) :
    v ∈ weightSubspace R s ↔ ∀ i ∉ s, v i = 0 := by
  rfl

variable (R) in
/-- The coordinate weight submodule supported on the empty finset is `⊥`. -/
@[simp]
theorem weightSubspace_empty : weightSubspace R (∅ : Finset ι) = ⊥ := by
  ext v
  simp [mem_weightSubspace_iff, funext_iff]

variable (R) in
/-- The coordinate weight submodule supported on `Finset.univ` is `⊤`. -/
@[simp]
theorem weightSubspace_univ [Fintype ι] : weightSubspace R (Finset.univ : Finset ι) = ⊤ := by
  ext v
  simp [mem_weightSubspace_iff]

variable (R) in
/-- Coordinate weight submodules are monotone under inclusion of supporting finite index sets. -/
@[gcongr]
theorem weightSubspace_mono {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) :
    weightSubspace R s₁ ≤ weightSubspace R s₂ :=
  fun _ hv i hi ↦ hv i fun h₁ ↦ hi (h h₁)

/-- A single-coordinate vector `Pi.single i r` belongs to `weightSubspace R s` whenever `i ∈ s`. -/
theorem single_mem_weightSubspace [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (r : R) :
    Pi.single i r ∈ weightSubspace R s := by
  rw [mem_weightSubspace_iff]
  intro j hj
  exact Pi.single_eq_of_ne (M := fun _ ↦ R) (show j ≠ i from fun h ↦ hj (h ▸ hi)) r

variable (R) in
/-- Canonical `R`-linear equivalence between `PaperLib.Submodule.weightSubspace R s` and `s → R`
given by coordinate restriction and extension by zero. -/
def weightSubspaceLinearEquiv [DecidableEq ι] (s : Finset ι) :
    weightSubspace R s ≃ₗ[R] (s → R) where
  toFun v j := v.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i ↦ if hi : i ∈ s then f ⟨i, hi⟩ else 0, fun _ hi ↦ dite_eq_right hi⟩
  left_inv v := Subtype.ext (funext fun i ↦ by
    by_cases hi : i ∈ s
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (v.2 i hi).symm)
  right_inv f := funext fun j ↦ dite_eq_left j.2

/-- Forward evaluation of `PaperLib.Submodule.weightSubspaceLinearEquiv`. -/
@[simp, grind =]
theorem weightSubspaceLinearEquiv_apply [DecidableEq ι] (s : Finset ι)
    (v : weightSubspace R s) (j : s) :
    weightSubspaceLinearEquiv R s v j = v.1 j.1 := by
  rfl

/-- Inverse evaluation of `PaperLib.Submodule.weightSubspaceLinearEquiv` by zero-extension outside
`s`. -/
@[simp, grind =]
theorem weightSubspaceLinearEquiv_symm_apply [DecidableEq ι] (s : Finset ι) (f : s → R) (i : ι) :
    ((weightSubspaceLinearEquiv R s).symm f).1 i = if hi : i ∈ s then f ⟨i, hi⟩ else 0 := by
  rfl

variable (R) in
/-- Over any semiring `R` satisfying `StrongRankCondition`, the rank `Module.finrank` of
`PaperLib.Submodule.weightSubspace R s` equals `s.card`. -/
@[simp]
theorem finrank_weightSubspace [StrongRankCondition R] (s : Finset ι) :
    Module.finrank R (weightSubspace R s) = s.card := by
  classical
  rw [(weightSubspaceLinearEquiv R s).finrank_eq, Module.finrank_pi, Fintype.card_coe]

variable (R) in
/-- Disjoint supporting finsets induce disjoint coordinate weight submodules. -/
theorem disjoint_weightSubspace {s₁ s₂ : Finset ι} (h : Disjoint s₁ s₂) :
    Disjoint (weightSubspace R s₁) (weightSubspace R s₂) :=
  _root_.Submodule.disjoint_pi_compl_bot_of_disjoint (Finset.disjoint_coe.mpr h)

variable (R) in
/-- The coordinate weight submodule of a union `s₁ ∪ s₂` equals the supremum
`weightSubspace R s₁ ⊔ weightSubspace R s₂`. -/
theorem weightSubspace_union [DecidableEq ι] (s₁ s₂ : Finset ι) :
    weightSubspace R (s₁ ∪ s₂) = weightSubspace R s₁ ⊔ weightSubspace R s₂ := by
  apply le_antisymm
  · intro v hv
    rw [mem_sup]
    refine ⟨fun i ↦ if i ∈ s₁ then v i else 0, fun i hi ↦ ite_eq_right hi,
      fun i ↦ if i ∈ s₁ then 0 else v i, fun i hi ↦ ?_, funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs with h₁
      · rfl
      · exact hv i (Finset.notMem_union.mpr ⟨h₁, hi⟩)
    · dsimp only [Pi.add_apply]
      split_ifs <;> simp
  · exact sup_le (weightSubspace_mono R Finset.subset_union_left)
      (weightSubspace_mono R Finset.subset_union_right)

end WeightSubspace

section WeightIndices

variable {ι : Type*} [Fintype ι] (w : ι → ℤ)

/-- Finite subset of coordinate directions in `ι` of strictly positive weight (`w i > 0`). -/
def posWeights : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 < w i)

/-- Finite subset of coordinate directions in `ι` of zero weight (`w i = 0`). -/
def zeroWeights : Finset ι :=
  Finset.univ.filter (fun i ↦ w i = 0)

/-- Finite subset of coordinate directions in `ι` of strictly negative weight (`w i < 0`). -/
def negWeights : Finset ι :=
  Finset.univ.filter (fun i ↦ w i < 0)

/-- Finite subset of coordinate directions in `ι` of nonnegative weight (`w i ≥ 0`). -/
def nonnegWeights : Finset ι :=
  Finset.univ.filter (fun i ↦ 0 ≤ w i)

/-- Finite subset of coordinate directions in `ι` of nonpositive weight (`w i ≤ 0`). -/
def nonposWeights : Finset ι :=
  Finset.univ.filter (fun i ↦ w i ≤ 0)

/-- Definitional unfolding of `PaperLib.Submodule.posWeights`. -/
theorem posWeights_def : posWeights w = Finset.univ.filter (fun i ↦ 0 < w i) := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.zeroWeights`. -/
theorem zeroWeights_def : zeroWeights w = Finset.univ.filter (fun i ↦ w i = 0) := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.negWeights`. -/
theorem negWeights_def : negWeights w = Finset.univ.filter (fun i ↦ w i < 0) := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.nonnegWeights`. -/
theorem nonnegWeights_def : nonnegWeights w = Finset.univ.filter (fun i ↦ 0 ≤ w i) := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.nonposWeights`. -/
theorem nonposWeights_def : nonposWeights w = Finset.univ.filter (fun i ↦ w i ≤ 0) := by rfl

/-- Membership characterization for `PaperLib.Submodule.posWeights`. -/
@[simp, grind =]
theorem mem_posWeights_iff (i : ι) : i ∈ posWeights w ↔ 0 < w i := by
  simp [posWeights_def]

/-- Membership characterization for `PaperLib.Submodule.zeroWeights`. -/
@[simp, grind =]
theorem mem_zeroWeights_iff (i : ι) : i ∈ zeroWeights w ↔ w i = 0 := by
  simp [zeroWeights_def]

/-- Membership characterization for `PaperLib.Submodule.negWeights`. -/
@[simp, grind =]
theorem mem_negWeights_iff (i : ι) : i ∈ negWeights w ↔ w i < 0 := by
  simp [negWeights_def]

/-- Membership characterization for `PaperLib.Submodule.nonnegWeights`. -/
@[simp, grind =]
theorem mem_nonnegWeights_iff (i : ι) : i ∈ nonnegWeights w ↔ 0 ≤ w i := by
  simp [nonnegWeights_def]

/-- Membership characterization for `PaperLib.Submodule.nonposWeights`. -/
@[simp, grind =]
theorem mem_nonposWeights_iff (i : ι) : i ∈ nonposWeights w ↔ w i ≤ 0 := by
  simp [nonposWeights_def]

/-- Cardinality of the zero-weight index set `zeroWeights w`. -/
def dimC : ℕ := (zeroWeights w).card

/-- Cardinality of the positive-weight index set `posWeights w`. -/
def dimPos : ℕ := (posWeights w).card

/-- Cardinality of the negative-weight index set `negWeights w`. -/
def dimNeg : ℕ := (negWeights w).card

/-- Cardinality of the nonnegative-weight index set `nonnegWeights w`. -/
def dimCPlus : ℕ := (nonnegWeights w).card

/-- Cardinality of the nonpositive-weight index set `nonposWeights w`. -/
def dimNonPos : ℕ := (nonposWeights w).card

variable (ι) in
/-- Total cardinality `Fintype.card ι` of a finite ambient coordinate index type `ι`. -/
def dimX : ℕ := Fintype.card ι

/-- Definitional unfolding of `PaperLib.Submodule.dimC`. -/
theorem dimC_def : dimC w = (zeroWeights w).card := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.dimPos`. -/
theorem dimPos_def : dimPos w = (posWeights w).card := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.dimNeg`. -/
theorem dimNeg_def : dimNeg w = (negWeights w).card := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.dimCPlus`. -/
theorem dimCPlus_def : dimCPlus w = (nonnegWeights w).card := by rfl

/-- Definitional unfolding of `PaperLib.Submodule.dimNonPos`. -/
theorem dimNonPos_def : dimNonPos w = (nonposWeights w).card := by rfl

variable (ι) in
/-- Definitional unfolding of `PaperLib.Submodule.dimX`. -/
theorem dimX_def : dimX ι = Fintype.card ι := by rfl

/-- The nonnegative-weight index set splits as the union `zeroWeights w ∪ posWeights w`. -/
theorem nonnegWeights_eq_zeroWeights_union_posWeights [DecidableEq ι] :
    nonnegWeights w = zeroWeights w ∪ posWeights w := by
  ext i
  simp only [mem_nonnegWeights_iff, Finset.mem_union, mem_zeroWeights_iff, mem_posWeights_iff]
  omega

/-- The zero-weight and strictly positive-weight index sets are disjoint. -/
theorem disjoint_zeroWeights_posWeights : Disjoint (zeroWeights w) (posWeights w) :=
  Finset.disjoint_filter.mpr fun _ _ h₀ hpos ↦ by omega

/-- The nonpositive-weight index set splits as the union `zeroWeights w ∪ negWeights w`. -/
theorem nonposWeights_eq_zeroWeights_union_negWeights [DecidableEq ι] :
    nonposWeights w = zeroWeights w ∪ negWeights w := by
  ext i
  simp only [mem_nonposWeights_iff, Finset.mem_union, mem_zeroWeights_iff, mem_negWeights_iff]
  omega

/-- The zero-weight and strictly negative-weight index sets are disjoint. -/
theorem disjoint_zeroWeights_negWeights : Disjoint (zeroWeights w) (negWeights w) :=
  Finset.disjoint_filter.mpr fun _ _ h₀ hneg ↦ by omega

/-- The nonnegative-weight and strictly negative-weight index sets are disjoint. -/
theorem disjoint_nonnegWeights_negWeights : Disjoint (nonnegWeights w) (negWeights w) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega

/-- The nonpositive-weight and strictly positive-weight index sets are disjoint. -/
theorem disjoint_nonposWeights_posWeights : Disjoint (nonposWeights w) (posWeights w) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega

private theorem univ_eq_nonnegWeights_union_negWeights [DecidableEq ι] :
    (Finset.univ : Finset ι) = nonnegWeights w ∪ negWeights w := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, mem_nonnegWeights_iff, mem_negWeights_iff,
    true_iff]
  omega

/-- The nonnegative-weight cardinality equals `dimC w + dimPos w`. -/
theorem dimCPlus_eq : dimCPlus w = dimC w + dimPos w := by
  classical
  rw [dimCPlus_def, dimC_def, dimPos_def, nonnegWeights_eq_zeroWeights_union_posWeights,
    Finset.card_union_of_disjoint (disjoint_zeroWeights_posWeights w)]

/-- The nonpositive-weight cardinality equals `dimC w + dimNeg w`. -/
theorem dimNonPos_eq : dimNonPos w = dimC w + dimNeg w := by
  classical
  rw [dimNonPos_def, dimC_def, dimNeg_def, nonposWeights_eq_zeroWeights_union_negWeights,
    Finset.card_union_of_disjoint (disjoint_zeroWeights_negWeights w)]

/-- The ambient index cardinality splits as `dimCPlus w + dimNeg w`. -/
theorem dimX_eq : dimX ι = dimCPlus w + dimNeg w := by
  classical
  rw [dimX_def, dimCPlus_def, dimNeg_def, ← Finset.card_univ,
    univ_eq_nonnegWeights_union_negWeights w,
    Finset.card_union_of_disjoint (disjoint_nonnegWeights_negWeights w)]

/-- The sum `dimCPlus w + dimNonPos w` equals `dimX ι + dimC w`. -/
theorem dim_add_eq : dimCPlus w + dimNonPos w = dimX ι + dimC w := by
  rw [dimX_eq w, dimNonPos_eq w]
  omega

end WeightIndices

section WeightSubmodules

variable {ι R : Type*} [Fintype ι] [Semiring R] (w : ι → ℤ)

variable (R) in
/-- The zero-weight coordinate submodule `weightSubspace R (zeroWeights w)` inside `ι → R`. -/
def zeroSubspace : Submodule R (ι → R) := weightSubspace R (zeroWeights w)

variable (R) in
/-- The positive-weight coordinate submodule `weightSubspace R (posWeights w)` inside `ι → R`. -/
def posSubspace : Submodule R (ι → R) := weightSubspace R (posWeights w)

variable (R) in
/-- The negative-weight coordinate submodule `weightSubspace R (negWeights w)` inside `ι → R`. -/
def negSubspace : Submodule R (ι → R) := weightSubspace R (negWeights w)

variable (R) in
/-- The nonnegative-weight (attracting) coordinate submodule `weightSubspace R (nonnegWeights w)`
inside `ι → R`. -/
def nonnegSubspace : Submodule R (ι → R) := weightSubspace R (nonnegWeights w)

variable (R) in
/-- The nonpositive-weight (repelling) coordinate submodule `weightSubspace R (nonposWeights w)`
inside `ι → R`. -/
def nonposSubspace : Submodule R (ι → R) := weightSubspace R (nonposWeights w)

variable (R) in
/-- Definitional unfolding of `PaperLib.Submodule.zeroSubspace`. -/
theorem zeroSubspace_def : zeroSubspace R w = weightSubspace R (zeroWeights w) := by rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.Submodule.posSubspace`. -/
theorem posSubspace_def : posSubspace R w = weightSubspace R (posWeights w) := by rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.Submodule.negSubspace`. -/
theorem negSubspace_def : negSubspace R w = weightSubspace R (negWeights w) := by rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.Submodule.nonnegSubspace`. -/
theorem nonnegSubspace_def : nonnegSubspace R w = weightSubspace R (nonnegWeights w) := by rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.Submodule.nonposSubspace`. -/
theorem nonposSubspace_def : nonposSubspace R w = weightSubspace R (nonposWeights w) := by rfl

/-- Membership characterization for `PaperLib.Submodule.zeroSubspace`. -/
theorem mem_zeroSubspace_iff (v : ι → R) :
    v ∈ zeroSubspace R w ↔ ∀ i, w i ≠ 0 → v i = 0 := by
  simp [zeroSubspace_def, mem_weightSubspace_iff]

/-- Membership characterization for `PaperLib.Submodule.posSubspace`. -/
theorem mem_posSubspace_iff (v : ι → R) :
    v ∈ posSubspace R w ↔ ∀ i, w i ≤ 0 → v i = 0 := by
  simp [posSubspace_def, mem_weightSubspace_iff]

/-- Membership characterization for `PaperLib.Submodule.negSubspace`. -/
theorem mem_negSubspace_iff (v : ι → R) :
    v ∈ negSubspace R w ↔ ∀ i, 0 ≤ w i → v i = 0 := by
  simp [negSubspace_def, mem_weightSubspace_iff]

/-- Membership characterization for `PaperLib.Submodule.nonnegSubspace`. -/
theorem mem_nonnegSubspace_iff (v : ι → R) :
    v ∈ nonnegSubspace R w ↔ ∀ i, w i < 0 → v i = 0 := by
  simp [nonnegSubspace_def, mem_weightSubspace_iff]

/-- Membership characterization for `PaperLib.Submodule.nonposSubspace`. -/
theorem mem_nonposSubspace_iff (v : ι → R) :
    v ∈ nonposSubspace R w ↔ ∀ i, 0 < w i → v i = 0 := by
  simp [nonposSubspace_def, mem_weightSubspace_iff]

variable (R) in
/-- The zero-weight and positive-weight coordinate submodules of `ι → R` have trivial
intersection. -/
theorem disjoint_zeroSubspace_posSubspace : Disjoint (zeroSubspace R w) (posSubspace R w) :=
  disjoint_weightSubspace R (disjoint_zeroWeights_posWeights w)

variable (R) in
/-- The nonnegative-weight coordinate submodule of `ι → R` is the supremum
`zeroSubspace R w ⊔ posSubspace R w`. -/
theorem nonnegSubspace_eq_sup : nonnegSubspace R w = zeroSubspace R w ⊔ posSubspace R w := by
  classical
  rw [nonnegSubspace_def, zeroSubspace_def, posSubspace_def,
    nonnegWeights_eq_zeroWeights_union_posWeights, weightSubspace_union]

variable (R) in
/-- The zero-weight and negative-weight coordinate submodules of `ι → R` have trivial
intersection. -/
theorem disjoint_zeroSubspace_negSubspace : Disjoint (zeroSubspace R w) (negSubspace R w) :=
  disjoint_weightSubspace R (disjoint_zeroWeights_negWeights w)

variable (R) in
/-- The nonpositive-weight coordinate submodule of `ι → R` is the supremum
`zeroSubspace R w ⊔ negSubspace R w`. -/
theorem nonposSubspace_eq_sup : nonposSubspace R w = zeroSubspace R w ⊔ negSubspace R w := by
  classical
  rw [nonposSubspace_def, zeroSubspace_def, negSubspace_def,
    nonposWeights_eq_zeroWeights_union_negWeights, weightSubspace_union]

variable (R) in
/-- The nonnegative-weight and negative-weight coordinate submodules of `ι → R` have trivial
intersection. -/
theorem disjoint_nonnegSubspace_negSubspace : Disjoint (nonnegSubspace R w) (negSubspace R w) :=
  disjoint_weightSubspace R (disjoint_nonnegWeights_negWeights w)

variable (R) in
/-- The full coordinate module `ι → R` decomposes as the supremum
`nonnegSubspace R w ⊔ negSubspace R w`. -/
theorem top_eq_nonnegSubspace_sup_negSubspace :
    (⊤ : Submodule R (ι → R)) = nonnegSubspace R w ⊔ negSubspace R w := by
  classical
  rw [← weightSubspace_univ R, univ_eq_nonnegWeights_union_negWeights w, weightSubspace_union,
    ← nonnegSubspace_def, ← negSubspace_def]

variable (R) in
/-- The nonnegative-weight and negative-weight coordinate submodules are complementary in
`ι → R`. -/
theorem isCompl_nonnegSubspace_negSubspace : IsCompl (nonnegSubspace R w) (negSubspace R w) :=
  ⟨disjoint_nonnegSubspace_negSubspace R w,
    codisjoint_iff.mpr (top_eq_nonnegSubspace_sup_negSubspace R w).symm⟩

variable (R) in
/-- The nonpositive-weight and positive-weight coordinate submodules are complementary in
`ι → R`. -/
theorem isCompl_nonposSubspace_posSubspace : IsCompl (nonposSubspace R w) (posSubspace R w) := by
  classical
  refine ⟨disjoint_weightSubspace R (disjoint_nonposWeights_posWeights w), codisjoint_iff.mpr ?_⟩
  have huniv : (Finset.univ : Finset ι) = nonposWeights w ∪ posWeights w := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, mem_nonposWeights_iff, mem_posWeights_iff,
      true_iff]
    omega
  rw [← weightSubspace_univ R, huniv, weightSubspace_union, ← nonposSubspace_def,
    ← posSubspace_def]

end WeightSubmodules

section WeightSubmoduleRank

variable {ι : Type*} [Fintype ι] (w : ι → ℤ)
variable (R : Type*) [Semiring R] [StrongRankCondition R]

/-- Over a semiring `R` satisfying `StrongRankCondition`, the rank of `zeroSubspace R w` equals
`dimC w`. -/
@[simp]
theorem finrank_zeroSubspace : Module.finrank R (zeroSubspace R w) = dimC w :=
  finrank_weightSubspace R (zeroWeights w)

/-- Over a semiring `R` satisfying `StrongRankCondition`, the rank of `posSubspace R w` equals
`dimPos w`. -/
@[simp]
theorem finrank_posSubspace : Module.finrank R (posSubspace R w) = dimPos w :=
  finrank_weightSubspace R (posWeights w)

/-- Over a semiring `R` satisfying `StrongRankCondition`, the rank of `negSubspace R w` equals
`dimNeg w`. -/
@[simp]
theorem finrank_negSubspace : Module.finrank R (negSubspace R w) = dimNeg w :=
  finrank_weightSubspace R (negWeights w)

/-- Over a semiring `R` satisfying `StrongRankCondition`, the rank of `nonnegSubspace R w` equals
`dimCPlus w`. -/
@[simp]
theorem finrank_nonnegSubspace : Module.finrank R (nonnegSubspace R w) = dimCPlus w :=
  finrank_weightSubspace R (nonnegWeights w)

/-- Over a semiring `R` satisfying `StrongRankCondition`, the rank of `nonposSubspace R w` equals
`dimNonPos w`. -/
@[simp]
theorem finrank_nonposSubspace : Module.finrank R (nonposSubspace R w) = dimNonPos w :=
  finrank_weightSubspace R (nonposWeights w)

end WeightSubmoduleRank

section FlagRootWeightGrading

/-- The adjoint matrix-index integer weight function on
`((Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) ⊕ (Fin (n₁ * n₂) × Fin (n₁ * n₂))` induced by a
cocharacter pair `τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)`, assigning weight differences
`τ.1 r₁.1 - τ.1 r₁.2`, `τ.2 r₂.1 - τ.2 r₂.2`, and
`LieAlgebra.opsFlattenedWeight τ rHat.1 - LieAlgebra.opsFlattenedWeight τ rHat.2`. All matrix
index pairs are included (including diagonal Cartan pairs `(i, i)` of weight `0`), rather than
only strict off-diagonal flag-variety roots. -/
def flagTangentWeight {n₁ n₂ : ℕ} (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ)) :
    (((Fin n₁ × Fin n₁) ⊕ (Fin n₂ × Fin n₂)) ⊕ (Fin (n₁ * n₂) × Fin (n₁ * n₂))) → ℤ
  | Sum.inl (Sum.inl r₁) => τ.1 r₁.1 - τ.1 r₁.2
  | Sum.inl (Sum.inr r₂) => τ.2 r₂.1 - τ.2 r₂.2
  | Sum.inr rHat =>
      LieAlgebra.opsFlattenedWeight τ rHat.1 - LieAlgebra.opsFlattenedWeight τ rHat.2

/-- Evaluation of `PaperLib.Submodule.flagTangentWeight` on a first-factor root pair. -/
@[simp, grind =]
theorem flagTangentWeight_inl_inl {n₁ n₂ : ℕ} (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (r₁ : Fin n₁ × Fin n₁) :
    flagTangentWeight τ (Sum.inl (Sum.inl r₁)) = τ.1 r₁.1 - τ.1 r₁.2 := by
  rfl

/-- Evaluation of `PaperLib.Submodule.flagTangentWeight` on a second-factor root pair. -/
@[simp, grind =]
theorem flagTangentWeight_inl_inr {n₁ n₂ : ℕ} (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (r₂ : Fin n₂ × Fin n₂) :
    flagTangentWeight τ (Sum.inl (Sum.inr r₂)) = τ.2 r₂.1 - τ.2 r₂.2 := by
  rfl

/-- Evaluation of `PaperLib.Submodule.flagTangentWeight` on an ambient root pair. -/
@[simp, grind =]
theorem flagTangentWeight_inr {n₁ n₂ : ℕ} (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (rHat : Fin (n₁ * n₂) × Fin (n₁ * n₂)) :
    flagTangentWeight τ (Sum.inr rHat) =
      LieAlgebra.opsFlattenedWeight τ rHat.1 - LieAlgebra.opsFlattenedWeight τ rHat.2 := by
  rfl

/-- An ambient root pair `rHat : Fin (n₁ * n₂) × Fin (n₁ * n₂)` lies in
`negWeights (flagTangentWeight τ)` if and only if it belongs to `LieAlgebra.negRootsOfOPS τ`. -/
@[grind =]
theorem inr_mem_negWeights_flagTangentWeight_iff {n₁ n₂ : ℕ} (τ : (Fin n₁ → ℤ) × (Fin n₂ → ℤ))
    (rHat : Fin (n₁ * n₂) × Fin (n₁ * n₂)) :
    Sum.inr rHat ∈ negWeights (flagTangentWeight τ) ↔ rHat ∈ LieAlgebra.negRootsOfOPS τ := by
  simp [sub_neg]

/-- Non-vacuity witness: in rank `n₁ = n₂ = 2`, `dimPos` of `flagTangentWeight` at
`(![3, 0], ![1, 0])` is strictly positive. -/
theorem dimPos_flagTangentWeight_two_two_pos :
    0 < dimPos (flagTangentWeight ((![3, 0], ![1, 0]) : (Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
  refine Finset.card_pos.mpr ⟨Sum.inl (Sum.inl (0, 1)), ?_⟩
  rw [mem_posWeights_iff, flagTangentWeight_inl_inl]
  decide

/-- Non-vacuity witness: in rank `n₁ = n₂ = 2`, `dimC` of `flagTangentWeight` at
`(![3, 0], ![1, 0])` is strictly positive. -/
theorem dimC_flagTangentWeight_two_two_pos :
    0 < dimC (flagTangentWeight ((![3, 0], ![1, 0]) : (Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
  refine Finset.card_pos.mpr ⟨Sum.inl (Sum.inl (0, 0)), ?_⟩
  rw [mem_zeroWeights_iff, flagTangentWeight_inl_inl]
  decide

/-- Non-vacuity witness: in rank `n₁ = n₂ = 2`, `dimNeg` of `flagTangentWeight` at
`(![3, 0], ![1, 0])` is strictly positive. -/
theorem dimNeg_flagTangentWeight_two_two_pos :
    0 < dimNeg (flagTangentWeight ((![3, 0], ![1, 0]) : (Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
  refine Finset.card_pos.mpr ⟨Sum.inl (Sum.inl (1, 0)), ?_⟩
  rw [mem_negWeights_iff, flagTangentWeight_inl_inl]
  decide

end FlagRootWeightGrading

section Witnesses

-- Non-vacuity witness over `ℤ`: for `w = flagTangentWeight (![3, 0], ![1, 0])`, the attracting
-- and repelling submodules `nonnegSubspace ℤ w` and `negSubspace ℤ w` are complementary and both
-- nontrivial (`≠ ⊥`).
private theorem isCompl_nonnegSubspace_negSubspace_flagTangentWeight_int_witness :
    let w := flagTangentWeight ((![3, 0], ![1, 0]) : (Fin 2 → ℤ) × (Fin 2 → ℤ))
    Nontrivial ℤ ∧ IsCompl (nonnegSubspace ℤ w) (negSubspace ℤ w) ∧
      nonnegSubspace ℤ w ≠ ⊥ ∧ negSubspace ℤ w ≠ ⊥ := by
  intro w
  refine ⟨inferInstance, isCompl_nonnegSubspace_negSubspace ℤ w, ?_, ?_⟩
  · rw [_root_.Submodule.ne_bot_iff]
    refine ⟨Pi.single (Sum.inl (Sum.inl ((0 : Fin 2), (0 : Fin 2)))) (1 : ℤ),
      single_mem_weightSubspace ?_ 1, fun h0 ↦ ?_⟩
    · dsimp only [w]
      rw [mem_nonnegWeights_iff, flagTangentWeight_inl_inl]
      decide
    · have h1 := congr_fun h0 (Sum.inl (Sum.inl ((0 : Fin 2), (0 : Fin 2))))
      simp at h1
  · rw [_root_.Submodule.ne_bot_iff]
    refine ⟨Pi.single (Sum.inl (Sum.inl ((1 : Fin 2), (0 : Fin 2)))) (1 : ℤ),
      single_mem_weightSubspace ?_ 1, fun h0 ↦ ?_⟩
    · dsimp only [w]
      rw [mem_negWeights_iff, flagTangentWeight_inl_inl]
      decide
    · have h1 := congr_fun h0 (Sum.inl (Sum.inl ((1 : Fin 2), (0 : Fin 2))))
      simp at h1

end Witnesses

end PaperLib.Submodule
