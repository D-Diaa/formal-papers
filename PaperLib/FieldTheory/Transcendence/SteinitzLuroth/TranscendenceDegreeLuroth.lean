/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.RatFunc.Luroth

/-!
# Transcendence Degree, Steinitz Exchange, and Lüroth's Theorem

This module develops algebraic-dependence matroid closure, the Steinitz exchange lemma,
`IntermediateField`-based transcendence-basis and transcendence-degree bounds (including
rational function field bases and compositum subadditivity), and Lüroth's theorem with the exact
degree formula for intermediate subfields of `RatFunc K`, building directly on Mathlib's
`IsTranscendenceBasis`, `Algebra.trdeg`, `FinTrdeg`, and `RatFunc.Luroth`.

## Main definitions

- `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure`: the set of elements in a field
  extension `L / K` that are algebraic over `IntermediateField.adjoin K S`.

## Main results

- **Algebraic-dependence matroid closure and Steinitz exchange**:
  - `PaperLib.FieldTheory.Transcendence.mem_algebraicDependenceClosure_iff`,
    `PaperLib.FieldTheory.Transcendence.mem_algebraicDependenceClosure_iff_algebraAdjoin`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_eq_algebraicClosure_adjoin`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_eq_matroid_closure`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_empty`,
    `PaperLib.FieldTheory.Transcendence.mem_algebraicDependenceClosure_empty_iff`,
    `PaperLib.FieldTheory.Transcendence.subset_algebraicDependenceClosure`,
    `PaperLib.FieldTheory.Transcendence.mem_algebraicDependenceClosure_of_mem`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_mono`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_idem`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_subset_iff`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_insert_eq_of_mem`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_finitary`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_eq_univ_iff`,
    `PaperLib.FieldTheory.Transcendence.algebraicDependenceClosure_eq_univ_iff_algebraAdjoin`:
    matroid closure axioms, empty-set specialization, and finite character.
  - `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz_intermediateField`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz_algebraAdjoin`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz_not_mem`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz_closure_eq`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_steinitz_iff`: Steinitz exchange lemmas
    for algebraic dependence.
- **Transcendence bases and transcendence-degree bounds**:
  - `PaperLib.FieldTheory.Transcendence.isTranscendenceBasis_iff`,
    `PaperLib.FieldTheory.Transcendence.isTranscendenceBasis_iff_closure_eq_univ`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_transcendenceBasis`,
    `PaperLib.FieldTheory.Transcendence.algebraicExchange_transcendenceBasis_set`,
    `PaperLib.FieldTheory.Transcendence.exists_isTranscendenceBasis_between`,
    `PaperLib.FieldTheory.Transcendence.exists_isTranscendenceBasis_subset`:
    `IntermediateField`-level characterizations, basis exchange, and basis selection.
  - `PaperLib.FieldTheory.Transcendence.trdeg_pos_iff_transcendental`,
    `PaperLib.FieldTheory.Transcendence.trdeg_self`,
    `PaperLib.FieldTheory.Transcendence.lift_trdeg_eq_of_isAlgebraic_top`,
    `PaperLib.FieldTheory.Transcendence.trdeg_eq_of_isAlgebraic_top`,
    `PaperLib.FieldTheory.Transcendence.trdeg_le_card_of_isAlgebraic_adjoin`,
    `PaperLib.FieldTheory.Transcendence.trdeg_adjoin_le_card`,
    `PaperLib.FieldTheory.Transcendence.trdeg_lt_aleph0_of_fg`,
    `PaperLib.FieldTheory.Transcendence.trdeg_lt_aleph0_of_fg_top`,
    `PaperLib.FieldTheory.Transcendence.isTranscendenceBasis_ratFunc_X`,
    `PaperLib.FieldTheory.Transcendence.isTranscendenceBasis_ratFunc_singleton_X`,
    `PaperLib.FieldTheory.Transcendence.trdeg_ratFunc`,
    `PaperLib.FieldTheory.Transcendence.trdeg_intermediateField_le`,
    `PaperLib.FieldTheory.Transcendence.trdeg_intermediateField_mono`,
    `PaperLib.FieldTheory.Transcendence.trdeg_sup_le`: tower invariants, Noether bounds,
    rational function field bases, and compositum subadditivity.
- **Lüroth's theorem and degree formula**:
  - `PaperLib.FieldTheory.Transcendence.luroth_isAlgebraic_top`,
    `PaperLib.FieldTheory.Transcendence.luroth_finiteDimensional_top`,
    `PaperLib.FieldTheory.Transcendence.luroth_finrank_eq_max_natDegree`,
    `PaperLib.FieldTheory.Transcendence.luroth_trdeg_eq_one`,
    `PaperLib.FieldTheory.Transcendence.luroth_unirational_intermediateField`,
    `PaperLib.FieldTheory.Transcendence.luroth_intermediateField_dichotomy`: algebraicity,
    finiteness, degree formula, unirationality package, and subfield dichotomy for `RatFunc K`.

## References

* [N. Jacobson, *Basic algebra. II*][jacobson1989] (1989), W. H. Freeman and Company, New York, Ch.
  8, Theorem 8.38, ISBN 0-7167-1933-9, MR1009787.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VIII, Sections 1--2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Theorem 11.3.4, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

transcendence degree, transcendence basis, Steinitz exchange, Luroth theorem,
rational function field
-/

public section

noncomputable section

namespace PaperLib.FieldTheory.Transcendence

open Cardinal Set

universe u v

/-! ### Section 1: Algebraic-Dependence Matroid Closure and Steinitz Exchange -/

/-- The algebraic-dependence closure of a subset `S` of a field extension `L / K`: the set of
elements of `L` that are algebraic over the subfield `K(S) = IntermediateField.adjoin K S`. -/
def algebraicDependenceClosure (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) : Set L :=
  {x : L | IsAlgebraic (IntermediateField.adjoin K S) x}

/-- Membership in `algebraicDependenceClosure K S` is algebraicity over
`IntermediateField.adjoin K S`. -/
@[simp]
theorem mem_algebraicDependenceClosure_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x : L} :
    x ∈ algebraicDependenceClosure K S ↔ IsAlgebraic (IntermediateField.adjoin K S) x :=
  Iff.rfl

/-- Membership in `algebraicDependenceClosure K S` is equivalent to algebraicity over the
subalgebra `Algebra.adjoin K S`. -/
theorem mem_algebraicDependenceClosure_iff_algebraAdjoin {K L : Type*} [Field K] [Field L]
    [Algebra K L] {S : Set L} {x : L} :
    x ∈ algebraicDependenceClosure K S ↔ IsAlgebraic (Algebra.adjoin K S) x := by
  rw [mem_algebraicDependenceClosure_iff, IntermediateField.isAlgebraic_adjoin_iff]

/-- The algebraic-dependence closure agrees with the relative algebraic closure of
`Algebra.adjoin K S` inside `L`. -/
theorem algebraicDependenceClosure_eq_algebraicClosure_adjoin (K : Type*) {L : Type*} [Field K]
    [Field L] [Algebra K L] (S : Set L) :
    algebraicDependenceClosure K S =
      (Subalgebra.algebraicClosure (Algebra.adjoin K S) L : Set L) := by
  ext x
  rw [mem_algebraicDependenceClosure_iff_algebraAdjoin, SetLike.mem_coe,
    Subalgebra.mem_algebraicClosure]

/-- The algebraic-dependence closure coincides with the matroid closure operator of the
algebraic-independence matroid `AlgebraicIndependent.matroid K L`. -/
theorem algebraicDependenceClosure_eq_matroid_closure (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (S : Set L) :
    algebraicDependenceClosure K S = (AlgebraicIndependent.matroid K L).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq,
    algebraicDependenceClosure_eq_algebraicClosure_adjoin]

/-- The algebraic-dependence closure of the empty set is the set of `K`-algebraic elements of `L`.
-/
theorem algebraicDependenceClosure_empty (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] :
    algebraicDependenceClosure K (∅ : Set L) = {x : L | IsAlgebraic K x} := by
  ext x
  rw [mem_algebraicDependenceClosure_iff_algebraAdjoin, Algebra.adjoin_empty, Set.mem_ofPred_eq]
  exact Subalgebra.isAlgebraic_bot_iff (FaithfulSMul.algebraMap_injective K L)

/-- An element lies in `algebraicDependenceClosure K ∅` if and only if it is algebraic over `K`. -/
theorem mem_algebraicDependenceClosure_empty_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} :
    x ∈ algebraicDependenceClosure K (∅ : Set L) ↔ IsAlgebraic K x := by
  rw [algebraicDependenceClosure_empty, Set.mem_ofPred_eq]

/-- Extensivity of the algebraic-dependence closure: every subset is contained in its closure. -/
theorem subset_algebraicDependenceClosure (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) :
    S ⊆ algebraicDependenceClosure K S := by
  rw [algebraicDependenceClosure_eq_matroid_closure]
  exact (AlgebraicIndependent.matroid K L).subset_closure S (Set.subset_univ S)

/-- Every element of `S` belongs to `algebraicDependenceClosure K S`. -/
theorem mem_algebraicDependenceClosure_of_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x : L} (hx : x ∈ S) :
    x ∈ algebraicDependenceClosure K S :=
  subset_algebraicDependenceClosure K S hx

/-- Monotonicity of the algebraic-dependence closure. -/
@[gcongr]
theorem algebraicDependenceClosure_mono {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S T : Set L} (hST : S ⊆ T) :
    algebraicDependenceClosure K S ⊆ algebraicDependenceClosure K T := by
  rw [algebraicDependenceClosure_eq_matroid_closure, algebraicDependenceClosure_eq_matroid_closure]
  exact (AlgebraicIndependent.matroid K L).closure_subset_closure hST

/-- Idempotence of the algebraic-dependence closure: elements algebraic over `cl(S)` are already
algebraic over `S`. -/
@[simp]
theorem algebraicDependenceClosure_idem (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) :
    algebraicDependenceClosure K (algebraicDependenceClosure K S) =
      algebraicDependenceClosure K S := by
  rw [algebraicDependenceClosure_eq_matroid_closure, algebraicDependenceClosure_eq_matroid_closure]
  exact (AlgebraicIndependent.matroid K L).closure_closure S

/-- Closure-subset adjunction: `cl(S) ⊆ cl(T)` if and only if `S ⊆ cl(T)`. -/
theorem algebraicDependenceClosure_subset_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S T : Set L} :
    algebraicDependenceClosure K S ⊆ algebraicDependenceClosure K T ↔
      S ⊆ algebraicDependenceClosure K T := by
  constructor
  · exact (subset_algebraicDependenceClosure K S).trans
  · intro h
    calc algebraicDependenceClosure K S
        ⊆ algebraicDependenceClosure K (algebraicDependenceClosure K T) :=
          algebraicDependenceClosure_mono h
      _ = algebraicDependenceClosure K T := algebraicDependenceClosure_idem K T

/-- Adjoining an element already in `cl(S)` does not enlarge `cl(S)`. -/
theorem algebraicDependenceClosure_insert_eq_of_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x : L} (hx : x ∈ algebraicDependenceClosure K S) :
    algebraicDependenceClosure K (insert x S) = algebraicDependenceClosure K S := by
  rw [algebraicDependenceClosure_eq_matroid_closure, algebraicDependenceClosure_eq_matroid_closure]
  rw [algebraicDependenceClosure_eq_matroid_closure] at hx
  exact (AlgebraicIndependent.matroid K L).closure_insert_eq_of_mem_closure hx

/-- Finite character of algebraic dependence: `x ∈ cl(S)` if and only if `x ∈ cl(T)` for some
finite subset `T ⊆ S`. -/
theorem algebraicDependenceClosure_finitary {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x : L} :
    x ∈ algebraicDependenceClosure K S ↔
      ∃ T : Finset L, (T : Set L) ⊆ S ∧ x ∈ algebraicDependenceClosure K (T : Set L) := by
  constructor
  · intro hx
    rw [algebraicDependenceClosure_eq_matroid_closure] at hx
    obtain ⟨F, hFS, hFfin, hxF⟩ := Matroid.exists_mem_finite_closure_of_mem_closure hx
    refine ⟨hFfin.toFinset, ?_, ?_⟩
    · simpa [Set.Finite.coe_toFinset] using hFS
    · rw [algebraicDependenceClosure_eq_matroid_closure]
      simpa [Set.Finite.coe_toFinset] using hxF.2
  · rintro ⟨T, hTS, hxT⟩
    exact algebraicDependenceClosure_mono hTS hxT

/-- The closure `cl(S)` equals `Set.univ` if and only if `L` is algebraic over `K(S)`. -/
theorem algebraicDependenceClosure_eq_univ_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} :
    algebraicDependenceClosure K S = Set.univ ↔
      Algebra.IsAlgebraic (IntermediateField.adjoin K S) L := by
  rw [Set.eq_univ_iff_forall, Algebra.isAlgebraic_def]
  simp only [mem_algebraicDependenceClosure_iff]

/-- The closure `cl(S)` equals `Set.univ` if and only if `L` is algebraic over `K[S]`. -/
theorem algebraicDependenceClosure_eq_univ_iff_algebraAdjoin {K L : Type*} [Field K] [Field L]
    [Algebra K L] {S : Set L} :
    algebraicDependenceClosure K S = Set.univ ↔ Algebra.IsAlgebraic (Algebra.adjoin K S) L := by
  rw [algebraicDependenceClosure_eq_univ_iff, IntermediateField.isAlgebraic_adjoin_iff_top]

/-- **Steinitz Exchange Lemma** for algebraic dependence: if `y` is algebraically dependent on
`insert x S` over `K` but not on `S`, then `x` is algebraically dependent on `insert y S` over `K`.
-/
theorem algebraicExchange_steinitz {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x y : L}
    (hy : y ∈ algebraicDependenceClosure K (insert x S))
    (hny : y ∉ algebraicDependenceClosure K S) :
    x ∈ algebraicDependenceClosure K (insert y S) := by
  rw [algebraicDependenceClosure_eq_matroid_closure] at hy hny ⊢
  exact (AlgebraicIndependent.matroid K L).mem_closure_insert hny hy

/-- Steinitz exchange lemma formulated directly in terms of `IntermediateField.adjoin`. -/
theorem algebraicExchange_steinitz_intermediateField {K L : Type*} [Field K] [Field L]
    [Algebra K L] {S : Set L} {x y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin K (insert x S)) y)
    (hny : ¬ IsAlgebraic (IntermediateField.adjoin K S) y) :
    IsAlgebraic (IntermediateField.adjoin K (insert y S)) x :=
  algebraicExchange_steinitz hy hny

/-- Steinitz exchange lemma formulated directly in terms of `Algebra.adjoin`. -/
theorem algebraicExchange_steinitz_algebraAdjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x y : L}
    (hy : IsAlgebraic (Algebra.adjoin K (insert x S)) y)
    (hny : ¬ IsAlgebraic (Algebra.adjoin K S) y) :
    IsAlgebraic (Algebra.adjoin K (insert y S)) x := by
  rw [← mem_algebraicDependenceClosure_iff_algebraAdjoin] at hy hny ⊢
  exact algebraicExchange_steinitz hy hny

/-- Under the Steinitz exchange hypotheses, `x` is also transcendental over `K(S)`. -/
theorem algebraicExchange_steinitz_not_mem {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x y : L}
    (hy : y ∈ algebraicDependenceClosure K (insert x S))
    (hny : y ∉ algebraicDependenceClosure K S) :
    x ∉ algebraicDependenceClosure K S := by
  intro hx
  rw [algebraicDependenceClosure_insert_eq_of_mem hx] at hy
  exact hny hy

/-- Under the Steinitz exchange hypotheses, `insert y S` and `insert x S` have the same
algebraic-dependence closure. -/
theorem algebraicExchange_steinitz_closure_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x y : L}
    (hy : y ∈ algebraicDependenceClosure K (insert x S))
    (hny : y ∉ algebraicDependenceClosure K S) :
    algebraicDependenceClosure K (insert y S) = algebraicDependenceClosure K (insert x S) := by
  have hx := algebraicExchange_steinitz hy hny
  apply Set.Subset.antisymm
  · rw [algebraicDependenceClosure_subset_iff]
    exact Set.insert_subset hy
      ((subset_algebraicDependenceClosure K S).trans
        (algebraicDependenceClosure_mono (Set.subset_insert x S)))
  · rw [algebraicDependenceClosure_subset_iff]
    exact Set.insert_subset hx
      ((subset_algebraicDependenceClosure K S).trans
        (algebraicDependenceClosure_mono (Set.subset_insert y S)))

/-- Symmetric form of the Steinitz exchange lemma for two elements transcendental over `K(S)`. -/
theorem algebraicExchange_steinitz_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} {x y : L}
    (hny : y ∉ algebraicDependenceClosure K S)
    (hnx : x ∉ algebraicDependenceClosure K S) :
    y ∈ algebraicDependenceClosure K (insert x S) ↔
      x ∈ algebraicDependenceClosure K (insert y S) :=
  ⟨fun hy ↦ algebraicExchange_steinitz hy hny, fun hx ↦ algebraicExchange_steinitz hx hnx⟩

/-! ### Section 2: Transcendence Bases via `IntermediateField` and Closure -/

/-- A family `x : ι → L` is a transcendence basis of `L / K` if and only if it is algebraically
independent over `K` and `L` is algebraic over the subfield `K(range x)`. -/
theorem isTranscendenceBasis_iff {K L ι : Type*} [Field K] [Field L] [Algebra K L] {x : ι → L} :
    IsTranscendenceBasis K x ↔
      AlgebraicIndependent K x ∧ Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range x)) L :=
  by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    IntermediateField.isAlgebraic_adjoin_iff_top]

/-- A family `x : ι → L` is a transcendence basis of `L / K` if and only if it is algebraically
independent over `K` and its algebraic-dependence closure is all of `L`. -/
theorem isTranscendenceBasis_iff_closure_eq_univ {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    {x : ι → L} :
    IsTranscendenceBasis K x ↔
      AlgebraicIndependent K x ∧ algebraicDependenceClosure K (Set.range x) = Set.univ := by
  rw [isTranscendenceBasis_iff, algebraicDependenceClosure_eq_univ_iff]

/-- Basis exchange for indexed transcendence bases: if `s` gives a transcendence basis of `L / K`
and `v j` lies in the algebraic-dependence closure of `v '' (insert i s \ {j})`, then
`insert i s \ {j}` also gives a transcendence basis. -/
theorem algebraicExchange_transcendenceBasis {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (s : Set ι) (i j : ι) (v : ι → L) (hj : j ∈ insert i s)
    (hB : IsTranscendenceBasis K fun x : s ↦ v x)
    (hdep : v j ∈ algebraicDependenceClosure K (v '' (insert i s \ {j}))) :
    IsTranscendenceBasis K fun x : ↥(insert i s \ {j}) ↦ v x := by
  rw [mem_algebraicDependenceClosure_iff_algebraAdjoin] at hdep
  exact hB.of_isAlgebraic_adjoin_insert_sdiff s i j v hj hdep

/-- Set-level Steinitz basis exchange: if `B` is a transcendence basis of `L / K`, `b ∈ B`, and
`a ∉ cl(B \ {b})`, then `insert a (B \ {b})` is again a transcendence basis of `L / K`. -/
theorem algebraicExchange_transcendenceBasis_set {K L : Type*} [Field K] [Field L] [Algebra K L]
    {B : Set L} {a b : L}
    (hB : IsTranscendenceBasis K ((↑) : B → L))
    (hb : b ∈ B)
    (ha : a ∉ algebraicDependenceClosure K (B \ {b})) :
    IsTranscendenceBasis K ((↑) : ↥(insert a (B \ {b})) → L) := by
  rw [← AlgebraicIndependent.matroid_isBase_iff] at hB ⊢
  rw [algebraicDependenceClosure_eq_matroid_closure] at ha
  exact hB.exchange_base_of_notMem_closure hb ha (Set.mem_univ a)

/-- Any algebraically independent subset `S` of a spanning set `T` (meaning `L` is algebraic over
`K(T)`) extends to a transcendence basis `B` with `S ⊆ B ⊆ T`. -/
theorem exists_isTranscendenceBasis_between {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S T : Set L} (hST : S ⊆ T) (hS : AlgebraicIndepOn K id S)
    (hT : Algebra.IsAlgebraic (IntermediateField.adjoin K T) L) :
    ∃ B : Set L, S ⊆ B ∧ B ⊆ T ∧ IsTranscendenceBasis K ((↑) : B → L) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K T) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hT
  exact _root_.exists_isTranscendenceBasis_between S T hST hS

/-- Any spanning set `S` (meaning `L` is algebraic over `K(S)`) contains a transcendence basis of
`L / K`. -/
theorem exists_isTranscendenceBasis_subset {K L : Type*} [Field K] [Field L] [Algebra K L]
    {S : Set L} (hS : Algebra.IsAlgebraic (IntermediateField.adjoin K S) L) :
    ∃ B : Set L, B ⊆ S ∧ IsTranscendenceBasis K ((↑) : B → L) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K S) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hS
  exact _root_.exists_isTranscendenceBasis_subset S

/-! ### Section 3: Transcendence Degree Bounds, Rational Functions, and Compositum Subadditivity -/

/-- An algebra `A / R` has positive transcendence degree if and only if it is transcendental. -/
theorem trdeg_pos_iff_transcendental (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    0 < Algebra.trdeg R A ↔ Algebra.Transcendental R A := by
  rw [pos_iff_ne_zero, trdeg_ne_zero_iff]

/-- Every nontrivial commutative ring has transcendence degree `0` over itself. -/
theorem trdeg_self (R : Type*) [CommRing R] [Nontrivial R] :
    Algebra.trdeg R R = 0 :=
  trdeg_eq_zero_iff.mpr (Algebra.IsAlgebraic.of_finite R R)

/-- Extending an algebra `L / K` by an algebraic extension `M / L` preserves transcendence degree
(universe-polymorphic). -/
theorem lift_trdeg_eq_of_isAlgebraic_top (K : Type*) (L : Type u) (M : Type v)
    [CommRing K] [CommRing L] [CommRing M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Nontrivial K] [NoZeroDivisors M] [FaithfulSMul K L] [FaithfulSMul L M]
    [Algebra.IsAlgebraic L M] :
    Cardinal.lift.{v} (Algebra.trdeg K L) = Cardinal.lift.{u} (Algebra.trdeg K M) := by
  have hzero : Algebra.trdeg L M = 0 := trdeg_eq_zero_iff.mpr ‹_›
  rw [← lift_trdeg_add_eq K L M, hzero, Cardinal.lift_zero, add_zero]

/-- Extending an algebra `L / K` by an algebraic extension `M / L` in the same universe preserves
transcendence degree. -/
theorem trdeg_eq_of_isAlgebraic_top (K : Type*) (L M : Type u)
    [CommRing K] [CommRing L] [CommRing M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [Nontrivial K] [NoZeroDivisors M] [FaithfulSMul K L] [FaithfulSMul L M]
    [Algebra.IsAlgebraic L M] :
    Algebra.trdeg K L = Algebra.trdeg K M := by
  have hzero : Algebra.trdeg L M = 0 := trdeg_eq_zero_iff.mpr ‹_›
  rw [← trdeg_add_eq K L (A := M), hzero, add_zero]

/-- **Noether cardinality bound**: if `L` is algebraic over `K(S)`, then
`Algebra.trdeg K L ≤ #S`. -/
theorem trdeg_le_card_of_isAlgebraic_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (S : Set L) (hS : Algebra.IsAlgebraic (IntermediateField.adjoin K S) L) :
    Algebra.trdeg K L ≤ #S := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K S) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hS
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk K S

/-- The transcendence degree of `IntermediateField.adjoin K S` over `K` is at most `#S`. -/
theorem trdeg_adjoin_le_card {K L : Type*} [Field K] [Field L] [Algebra K L] (S : Set L) :
    Algebra.trdeg K (IntermediateField.adjoin K S) ≤ #S := by
  set E := IntermediateField.adjoin K S
  let T : Set E := {x : E | (x : L) ∈ S}
  -- Step 1: Identify `K(T)` with `⊤` inside `E` via the subfield inclusion `E.val`.
  have hT_eq : IntermediateField.adjoin K T = (⊤ : IntermediateField K E) := by
    have himg : E.val '' T = S := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, T]
      exact ⟨fun ⟨_, hz, hzy⟩ ↦ hzy ▸ hz,
        fun hy ↦ ⟨⟨y, IntermediateField.subset_adjoin K S hy⟩, hy, rfl⟩⟩
    have hmap : (IntermediateField.adjoin K T).map E.val = E := by
      rw [IntermediateField.adjoin_map, himg]
    rw [eq_top_iff]
    intro x _
    have hx' : (x : L) ∈ (IntermediateField.adjoin K T).map E.val := hmap.symm ▸ x.2
    rcases hx' with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy
  -- Step 2: Apply the Noether cardinality bound to `E / K(T)` and compare `#T ≤ #S`.
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin K T) E := by
    rw [hT_eq]
    exact ⟨fun x ↦ isAlgebraic_algebraMap (R := (⊤ : IntermediateField K E)) (A := E) ⟨x, trivial⟩⟩
  have hcard : #T ≤ #S := by
    refine Cardinal.mk_le_of_injective (f := fun x : T ↦ (⟨(x.1 : L), x.2⟩ : S)) ?_
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ (z : L)) hab))
  exact (trdeg_le_card_of_isAlgebraic_adjoin T halg).trans hcard

/-- Every finitely generated intermediate field `E` of `L / K` has finite transcendence degree
(`Algebra.trdeg K E < ℵ₀`). -/
theorem trdeg_lt_aleph0_of_fg {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) (hE : E.FG) :
    Algebra.trdeg K E < Cardinal.aleph0 := by
  have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
  exact trdeg_lt_aleph0 K E

/-- If `L` is finitely generated as a field extension of `K`, then `Algebra.trdeg K L < ℵ₀`. -/
theorem trdeg_lt_aleph0_of_fg_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    (h : (⊤ : IntermediateField K L).FG) :
    Algebra.trdeg K L < Cardinal.aleph0 := by
  rw [← IntermediateField.topEquiv.trdeg_eq]
  exact trdeg_lt_aleph0_of_fg ⊤ h

/-- Any constant family indexed by a nonempty subsingleton type with value `RatFunc.X` is a
transcendence basis of `RatFunc K` over `K`. -/
theorem isTranscendenceBasis_ratFunc_X (K : Type*) {ι : Type*} [Field K]
    [Nonempty ι] [Subsingleton ι] :
    IsTranscendenceBasis K (fun _ : ι ↦ (RatFunc.X : RatFunc K)) := by
  have : Unique ι := nonempty_unique ι |>.some
  rw [isTranscendenceBasis_iff]
  refine ⟨algebraicIndependent_unique_type_iff.mpr RatFunc.transcendental_X, ?_⟩
  rw [Set.range_const, RatFunc.adjoin_X]
  exact ⟨fun f ↦
    isAlgebraic_algebraMap (R := (⊤ : IntermediateField K (RatFunc K))) (A := RatFunc K)
      ⟨f, trivial⟩⟩

/-- Singleton-set form of `isTranscendenceBasis_ratFunc_X`. -/
theorem isTranscendenceBasis_ratFunc_singleton_X (K : Type*) [Field K] :
    IsTranscendenceBasis K ((↑) : ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) → RatFunc K) := by
  let e : ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨RatFunc.X, Set.mem_singleton _⟩
      left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
      right_inv := fun _ ↦ rfl }
  have hcomp : ((fun _ : Unit ↦ (RatFunc.X : RatFunc K)) ∘ e) =
      ((↑) : ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) → RatFunc K) := by
    ext ⟨_, hx⟩
    simp only [Function.comp_apply, Set.mem_singleton_iff.mp hx]
  rw [isTranscendenceBasis_equiv' e hcomp]
  exact isTranscendenceBasis_ratFunc_X K

/-- The rational function field `RatFunc K` has transcendence degree `1` over `K`. -/
theorem trdeg_ratFunc (K : Type u) [Field K] :
    Algebra.trdeg K (RatFunc K) = 1 := by
  rw [← (isTranscendenceBasis_ratFunc_singleton_X K).cardinalMk_eq_trdeg, Cardinal.mk_singleton]

/-- An intermediate field `E` of `L / K` has transcendence degree at most `Algebra.trdeg K L`. -/
theorem trdeg_intermediateField_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) :
    Algebra.trdeg K E ≤ Algebra.trdeg K L :=
  trdeg_le_of_injective E.val E.val.injective

/-- Monotonicity of transcendence degree under inclusion of intermediate fields. -/
theorem trdeg_intermediateField_mono {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ ≤ E₂) :
    Algebra.trdeg K E₁ ≤ Algebra.trdeg K E₂ :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

/-- Helper: transferring algebraicity over a subalgebra along an injective `K`-algebra
homomorphism. -/
private theorem isAlgebraic_map_subalgebra_iff {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] (S : Subalgebra K E) (f : E →ₐ[K] L) (hf : Function.Injective f)
    {x : E} :
    IsAlgebraic (S.map f) (f x) ↔ IsAlgebraic S x := by
  let e : S ≃ₐ[K] S.map f := S.equivMapOfInjective f hf
  exact isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv f.toRingHom hf
    (RingHom.ext fun ⟨y, _⟩ ↦ rfl)

/-- Helper: an intermediate field `F` whose transcendence basis `B` embeds into `T ⊆ L` lies
inside the relative algebraic closure of `K(T)` in `L`. -/
private theorem intermediateField_le_restrictScalars_algebraicClosure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) {B : Set F} (hB : IsTranscendenceBasis K ((↑) : B → F))
    {T : Set L} (hsub : F.val '' B ⊆ T) :
    F ≤ (algebraicClosure (IntermediateField.adjoin K T) L).restrictScalars K := by
  intro x hx
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff,
    IntermediateField.isAlgebraic_adjoin_iff]
  have hx_alg : IsAlgebraic (Algebra.adjoin K B) (⟨x, hx⟩ : F) := by
    have h := (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp hB).2.1 ⟨x, hx⟩
    rwa [Subtype.range_val] at h
  have hx_L : IsAlgebraic (Algebra.adjoin K (F.val '' B)) x := by
    rw [← AlgHom.map_adjoin]
    exact (isAlgebraic_map_subalgebra_iff (Algebra.adjoin K B) F.val F.val.injective).mpr hx_alg
  exact hx_L.tower_top_of_subalgebra_le (Algebra.adjoin_mono hsub)

/-- Subadditivity of transcendence degree for the compositum `E₁ ⊔ E₂` of two intermediate fields:
`Algebra.trdeg K (E₁ ⊔ E₂) ≤ Algebra.trdeg K E₁ + Algebra.trdeg K E₂`. -/
theorem trdeg_sup_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    (E₁ E₂ : IntermediateField K L) :
    Algebra.trdeg K ↥(E₁ ⊔ E₂) ≤ Algebra.trdeg K E₁ + Algebra.trdeg K E₂ := by
  -- Step 1: Choose transcendence bases `B₁` of `E₁ / K` and `B₂` of `E₂ / K` inside `E := E₁ ⊔ E₂`.
  obtain ⟨B₁, hB₁⟩ := exists_isTranscendenceBasis K E₁
  obtain ⟨B₂, hB₂⟩ := exists_isTranscendenceBasis K E₂
  set E := E₁ ⊔ E₂
  let i₁ : E₁ →ₐ[K] E := IntermediateField.inclusion le_sup_left
  let i₂ : E₂ →ₐ[K] E := IntermediateField.inclusion le_sup_right
  let S₁ : Set E := i₁ '' B₁
  let S₂ : Set E := i₂ '' B₂
  let S : Set E := S₁ ∪ S₂
  -- Step 2: Embed both `E₁` and `E₂` into the relative algebraic closure of `K(S)` in `L`.
  have hE₁_le : E₁ ≤ (algebraicClosure (IntermediateField.adjoin K (E.val '' S)) L).restrictScalars
      K := by
    refine intermediateField_le_restrictScalars_algebraicClosure E₁ hB₁ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨i₁ y, Or.inl ⟨y, hy, rfl⟩, rfl⟩
  have hE₂_le : E₂ ≤ (algebraicClosure (IntermediateField.adjoin K (E.val '' S)) L).restrictScalars
      K := by
    refine intermediateField_le_restrictScalars_algebraicClosure E₂ hB₂ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨i₂ y, Or.inr ⟨y, hy, rfl⟩, rfl⟩
  have hE_le : E ≤ (algebraicClosure (IntermediateField.adjoin K (E.val '' S)) L).restrictScalars
      K :=
    sup_le hE₁_le hE₂_le
  -- Step 3: Deduce `E` is algebraic over `K(S)` and apply the Noether cardinality bound.
  have hAlgE : Algebra.IsAlgebraic (IntermediateField.adjoin K S) E := by
    rw [IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun x ↦ ?_⟩
    have hxL : IsAlgebraic (Algebra.adjoin K (E.val '' S)) (E.val x) := by
      have hmem := hE_le x.2
      rwa [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff,
        IntermediateField.isAlgebraic_adjoin_iff] at hmem
    rw [← AlgHom.map_adjoin] at hxL
    exact (isAlgebraic_map_subalgebra_iff (Algebra.adjoin K S) E.val E.val.injective).mp hxL
  calc Algebra.trdeg K ↥E
      ≤ #S := trdeg_le_card_of_isAlgebraic_adjoin S hAlgE
    _ ≤ #S₁ + #S₂ := Cardinal.mk_union_le S₁ S₂
    _ ≤ #B₁ + #B₂ := add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
    _ = Algebra.trdeg K E₁ + Algebra.trdeg K E₂ := by
      rw [hB₁.cardinalMk_eq_trdeg, hB₂.cardinalMk_eq_trdeg]

/-! ### Section 4: Lüroth's Theorem and Degree Formula -/

/-- For any nontrivial intermediate field `E ≠ ⊥` of `RatFunc K`, `RatFunc K` is algebraic over `E`.
-/
theorem luroth_isAlgebraic_top {K : Type*} [Field K] {E : IntermediateField K (RatFunc K)}
    (hE : E ≠ ⊥) :
    Algebra.IsAlgebraic E (RatFunc K) := by
  have hX : IsAlgebraic E (RatFunc.X : RatFunc K) := RatFunc.IntermediateField.isAlgebraic_X hE
  have : Algebra.IsAlgebraic E (IntermediateField.adjoin E {(RatFunc.X : RatFunc K)}) :=
    IntermediateField.isAlgebraic_adjoin_simple hX.isIntegral
  exact (RatFunc.IntermediateField.adjoinXEquiv E).isAlgebraic

/-- For any nontrivial intermediate field `E ≠ ⊥` of `RatFunc K`, the extension `RatFunc K / E` is
finite-dimensional. -/
theorem luroth_finiteDimensional_top {K : Type*} [Field K] {E : IntermediateField K (RatFunc K)}
    (hE : E ≠ ⊥) :
    Module.Finite E (RatFunc K) := by
  have hX : IsAlgebraic E (RatFunc.X : RatFunc K) := RatFunc.IntermediateField.isAlgebraic_X hE
  have : Module.Finite E (IntermediateField.adjoin E {(RatFunc.X : RatFunc K)}) :=
    IntermediateField.adjoin.finiteDimensional hX.isIntegral
  exact Module.Finite.equiv (RatFunc.IntermediateField.adjoinXEquiv E).toLinearEquiv

/-- Degree formula for simple rational function subfields: for every transcendental
`u : RatFunc K`, the extension `K(X) / K(u)` is finite-dimensional and
`[K(X) : K(u)] = max (deg u.num) (deg u.denom)`. -/
theorem luroth_finrank_eq_max_natDegree (K : Type*) [Field K] {u : RatFunc K}
    (hu : Transcendental K u) :
    Module.Finite (IntermediateField.adjoin K {u}) (RatFunc K) ∧
      Module.finrank (IntermediateField.adjoin K {u}) (RatFunc K) =
        max u.num.natDegree u.denom.natDegree := by
  have hne : IntermediateField.adjoin K {u} ≠ ⊥ := by
    intro hbot
    have hmem : u ∈ (⊥ : IntermediateField K (RatFunc K)) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self K u
    rcases IntermediateField.mem_bot.mp hmem with ⟨c, hc⟩
    exact hu (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨luroth_finiteDimensional_top hne, RatFunc.finrank_eq_max_natDegree u⟩

/-- Every nontrivial intermediate field `E ≠ ⊥` of `RatFunc K` has transcendence degree `1` over
`K`. -/
theorem luroth_trdeg_eq_one {K : Type*} [Field K] {E : IntermediateField K (RatFunc K)}
    (hE : E ≠ ⊥) :
    Algebra.trdeg K E = 1 := by
  rw [← (RatFunc.Luroth.algEquiv hE).trdeg_eq, trdeg_ratFunc]

/-- **Lüroth's Theorem (complete unirationality and degree package)**: for any field `K` and any
nontrivial intermediate field `E ≠ ⊥` of `RatFunc K`, there exists a transcendental generator
`u : RatFunc K` such that `E = K(u)`, `RatFunc K ≃ₐ[K] E`, and
`[K(X) : E] = [K(X) : K(u)] = max (deg u.num) (deg u.denom)`. -/
theorem luroth_unirational_intermediateField {K : Type*} [Field K]
    (E : IntermediateField K (RatFunc K)) (hE : E ≠ ⊥) :
    ∃ u : RatFunc K,
      Transcendental K u ∧
      E = IntermediateField.adjoin K {u} ∧
      Nonempty (RatFunc K ≃ₐ[K] E) ∧
      Module.finrank E (RatFunc K) = max u.num.natDegree u.denom.natDegree ∧
      Module.finrank (IntermediateField.adjoin K {u}) (RatFunc K) =
        max u.num.natDegree u.denom.natDegree := by
  refine ⟨RatFunc.Luroth.generator E, RatFunc.Luroth.transcendental_generator hE,
    RatFunc.Luroth.eq_adjoin_generator, ⟨RatFunc.Luroth.algEquiv hE⟩, ?_,
    RatFunc.finrank_eq_max_natDegree (RatFunc.Luroth.generator E)⟩
  have hfin : Module.finrank E (RatFunc K) =
      Module.finrank (IntermediateField.adjoin K {RatFunc.Luroth.generator E}) (RatFunc K) :=
    congrArg (fun F : IntermediateField K (RatFunc K) ↦ Module.finrank F (RatFunc K))
      (RatFunc.Luroth.eq_adjoin_generator (E := E))
  rw [hfin, RatFunc.finrank_eq_max_natDegree]

/-- Dichotomy for intermediate fields of `RatFunc K`: every intermediate field is either `⊥`
(transcendence degree `0`) or isomorphic to `RatFunc K` (transcendence degree `1`). -/
theorem luroth_intermediateField_dichotomy {K : Type*} [Field K]
    (E : IntermediateField K (RatFunc K)) :
    (E = ⊥ ∧ Algebra.trdeg K E = 0) ∨
      (Nonempty (RatFunc K ≃ₐ[K] E) ∧ Algebra.trdeg K E = 1) := by
  by_cases hE : E = ⊥
  · left
    refine ⟨hE, ?_⟩
    subst hE
    rw [(IntermediateField.botEquiv (F := K) (E := RatFunc K)).trdeg_eq, trdeg_self]
  · right
    exact ⟨⟨RatFunc.Luroth.algEquiv hE⟩, luroth_trdeg_eq_one hE⟩

/-! ### Section 5: Non-Vacuity and Sharpness Examples -/

private theorem ratFunc_X_sq_eq_algebraMap (K : Type*) [Field K] :
    (RatFunc.X : RatFunc K) ^ 2 = algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ 2) := by
  rw [map_pow, RatFunc.algebraMap_X]

private theorem ratFunc_X_sq_ne_C (K : Type*) [Field K] :
    ¬ ∃ c : K, (RatFunc.X : RatFunc K) ^ 2 = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hpoly : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ 2) =
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := by
    rw [← ratFunc_X_sq_eq_algebraMap, hc, RatFunc.algebraMap_C]
  have hdeg := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective K hpoly)
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
  exact absurd hdeg (by decide)

private theorem ratFunc_X_sq_transcendental (K : Type*) [Field K] :
    Transcendental K ((RatFunc.X : RatFunc K) ^ 2) :=
  RatFunc.transcendental_of_ne_C _ (ratFunc_X_sq_ne_C K)

private theorem finrank_top_self (K L : Type*) [Field K] [Field L] [Algebra K L] :
    Module.finrank (⊤ : IntermediateField K L) L = 1 := by
  let e : (⊤ : IntermediateField K L) ≃ₗ[(⊤ : IntermediateField K L)] L :=
    LinearEquiv.ofBijective (Algebra.linearMap (⊤ : IntermediateField K L) L)
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

-- Non-vacuity and sharpness examples on `K ⊆ K(X ^ 2) ⊆ RatFunc K`:
-- Steinitz exchange `X ∈ cl({X ^ 2})`, strict containment `⊥ < K(X ^ 2) < ⊤` of degree `2`,
-- and nontrivial tower additivity `1 + 0 = 1`.
example (K : Type*) [Field K] :
    (RatFunc.X : RatFunc K) ^ 2 ∈
      algebraicDependenceClosure K ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) ∧
    (RatFunc.X : RatFunc K) ^ 2 ∉ algebraicDependenceClosure K (∅ : Set (RatFunc K)) ∧
    (RatFunc.X : RatFunc K) ∈
      algebraicDependenceClosure K ({(RatFunc.X : RatFunc K) ^ 2} : Set (RatFunc K)) := by
  have hmem : (RatFunc.X : RatFunc K) ^ 2 ∈
      algebraicDependenceClosure K ({(RatFunc.X : RatFunc K)} : Set (RatFunc K)) := by
    rw [mem_algebraicDependenceClosure_iff, RatFunc.adjoin_X]
    exact isAlgebraic_algebraMap (R := (⊤ : IntermediateField K (RatFunc K))) (A := RatFunc K)
      ⟨(RatFunc.X : RatFunc K) ^ 2, trivial⟩
  have hnot : (RatFunc.X : RatFunc K) ^ 2 ∉
      algebraicDependenceClosure K (∅ : Set (RatFunc K)) := by
    rw [mem_algebraicDependenceClosure_empty_iff]
    exact ratFunc_X_sq_transcendental K
  have hsteinitz : (RatFunc.X : RatFunc K) ∈
      algebraicDependenceClosure K ({(RatFunc.X : RatFunc K) ^ 2} : Set (RatFunc K)) := by
    have hins (a : RatFunc K) : insert a (∅ : Set (RatFunc K)) = {a} := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_singleton_iff]
    rw [← hins] at hmem ⊢
    exact algebraicExchange_steinitz hmem hnot
  exact ⟨hmem, hnot, hsteinitz⟩

example (K : Type*) [Field K] :
    let E : IntermediateField K (RatFunc K) :=
      IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ 2}
    E ≠ ⊥ ∧
    E ≠ ⊤ ∧
    Module.finrank E (RatFunc K) = 2 ∧
    max ((RatFunc.X : RatFunc K) ^ 2).num.natDegree
      ((RatFunc.X : RatFunc K) ^ 2).denom.natDegree = 2 ∧
    Algebra.trdeg K E = 1 ∧
    Algebra.trdeg E (RatFunc K) = 0 ∧
    Algebra.trdeg K (RatFunc K) = 1 ∧
    Algebra.trdeg K E + Algebra.trdeg E (RatFunc K) = Algebra.trdeg K (RatFunc K) := by
  intro E
  have hnum : ((RatFunc.X : RatFunc K) ^ 2).num = Polynomial.X ^ 2 := by
    rw [ratFunc_X_sq_eq_algebraMap, RatFunc.num_algebraMap]
  have hden : ((RatFunc.X : RatFunc K) ^ 2).denom = 1 := by
    rw [ratFunc_X_sq_eq_algebraMap, RatFunc.denom_algebraMap]
  have hmax : max ((RatFunc.X : RatFunc K) ^ 2).num.natDegree
      ((RatFunc.X : RatFunc K) ^ 2).denom.natDegree = 2 := by
    rw [hnum, hden, Polynomial.natDegree_X_pow, Polynomial.natDegree_one]
    decide
  have hfin : Module.finrank E (RatFunc K) = 2 := by
    rw [(luroth_finrank_eq_max_natDegree K (ratFunc_X_sq_transcendental K)).2, hmax]
  have hne_bot : E ≠ ⊥ := by
    intro hbot
    have hmem : (RatFunc.X : RatFunc K) ^ 2 ∈ (⊥ : IntermediateField K (RatFunc K)) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self K ((RatFunc.X : RatFunc K) ^ 2)
    rcases IntermediateField.mem_bot.mp hmem with ⟨c, hc⟩
    exact ratFunc_X_sq_ne_C K ⟨c, hc.symm⟩
  have hne_top : E ≠ ⊤ := by
    intro htop
    have hfin1 : Module.finrank E (RatFunc K) = 1 := by
      have hc := congrArg (fun F : IntermediateField K (RatFunc K) ↦ Module.finrank F (RatFunc K))
        htop
      rw [hc, finrank_top_self]
    omega
  refine ⟨hne_bot, hne_top, hfin, hmax, luroth_trdeg_eq_one hne_bot, ?_, trdeg_ratFunc K,
    trdeg_add_eq K E⟩
  exact trdeg_eq_zero_iff.mpr (luroth_isAlgebraic_top hne_bot)

end PaperLib.FieldTheory.Transcendence

end
