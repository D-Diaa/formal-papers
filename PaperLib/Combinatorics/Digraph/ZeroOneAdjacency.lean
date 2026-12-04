/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import PaperLib.LinearAlgebra.Matrix.TournamentMatrix

import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# Zero-One Adjacency Matrices and Digraph Correspondences

This module develops the canonical correspondence between directed graphs (`Digraph V`, permitting
self-loops) and square `{0, 1}`-valued matrices (`Matrix.IsZeroOne`) over arbitrary and
characteristic-zero unital semirings, together with `1`-entry counting and walk-pair matrix-power
equivalences. All public declarations live in `namespace PaperLib` (`PaperLib.Digraph.*` and
`PaperLib.Matrix.*`) and are proved unconditionally under standard Lean axioms:

1. **Matrix-to-digraph realization (`Matrix.toDigraph`) and equivalence**:
   extending `Matrix.toDigraph` (which associates to `A : Matrix V V R` the digraph
   `⟨fun u v ↦ A u v = 1⟩`) with inverse laws `PaperLib.Matrix.adjMatrix_toDigraph_eq` and
   `PaperLib.Matrix.toDigraph_adjMatrix_eq`, the equivalence
   `PaperLib.Matrix.digraphEquivZeroOneMatrix` over any `R` with `0 ≠ 1`, agreement with
   `Matrix.supportDigraph` for `{0, 1}`-matrices over `ℕ`, zero/transpose/map compatibility, and
   the `{0, 1}` property of `D.adjMatrix R`.
2. **Entry counting (`PaperLib.Matrix.unitEntryCount`)**:
   counting `1`-entries via `Set.ncard` and decidable `Finset.filter`, upper bound
   `PaperLib.Matrix.unitEntryCount_le_mul`, zero/transpose invariance, exact equality with
   `arcCount` (`PaperLib.Matrix.arcCount_toDigraph_eq_unitEntryCount`,
   `PaperLib.Matrix.unitEntryCount_adjMatrix`), `(0, 1)`-map preservation, and sum formulas over any
   `AddCommMonoidWithOne` and over `ℕ`.
3. **Adjacency-matrix power walk-uniqueness bridge**:
   proving over any `Semiring R` with `CharZero R` that `(D.adjMatrix R ^ k).IsZeroOne` holds if
   and only if between any two vertices `u, v : V` there is at most one directed walk of length `k`
   (`PaperLib.Digraph.isZeroOne_adjMatrix_pow_iff_forall_unique`), and identically
   `(A ^ k).IsZeroOne` for a `{0, 1}`-matrix `A`
   (`PaperLib.Matrix.isZeroOne_pow_iff_forall_unique`), together with concrete `Fin 2` non-vacuity
   and `ZMod 2` characteristic-zero sharpness witnesses.

## Main definitions

- `PaperLib.Matrix.digraphEquivZeroOneMatrix`: canonical equivalence between `Digraph V` and
  square `{0, 1}`-matrices over any type `R` with `0 ≠ 1`.
- `PaperLib.Matrix.unitEntryCount`: number of `1`-entries of a matrix on finite index types.

## Main results

- `PaperLib.Digraph.isZeroOne_adjMatrix`, `PaperLib.Matrix.IsZeroOne.map_zeroOne`: `{0, 1}`
  property of adjacency matrices and preservation under `(0, 1)`-maps.
- `PaperLib.Matrix.toDigraph_zero`, `PaperLib.Matrix.toDigraph_transpose`,
  `PaperLib.Matrix.IsZeroOne.toDigraph_map`, `PaperLib.Matrix.toDigraph_eq_supportDigraph`,
  `PaperLib.Matrix.adjMatrix_toDigraph_eq`, `PaperLib.Matrix.toDigraph_adjMatrix_eq`: algebraic and
  inverse identities for `Matrix.toDigraph`.
- `PaperLib.Matrix.unitEntryCount_def`, `PaperLib.Matrix.unitEntryCount_eq_card_filter`,
  `PaperLib.Matrix.unitEntryCount_le_mul`, `PaperLib.Matrix.unitEntryCount_zero`,
  `PaperLib.Matrix.unitEntryCount_transpose`,
  `PaperLib.Matrix.arcCount_toDigraph_eq_unitEntryCount`,
  `PaperLib.Matrix.unitEntryCount_adjMatrix`, `PaperLib.Matrix.IsZeroOne.unitEntryCount_map`,
  `PaperLib.Matrix.IsZeroOne.unitEntryCount_eq_sum`,
  `PaperLib.Matrix.IsZeroOne.unitEntryCount_eq_sum_nat`: cardinality, invariance, arc-count, and sum
  identities for `PaperLib.Matrix.unitEntryCount`.
- `PaperLib.Digraph.isZeroOne_adjMatrix_pow_iff_forall_unique`,
  `PaperLib.Matrix.isZeroOne_pow_iff_forall_unique`: walk-uniqueness characterization of `{0, 1}`
  powers over characteristic-zero semirings.
- `PaperLib.Matrix.exists_isZeroOne_sq_isZeroOne_and_not_sq_isZeroOne`,
  `PaperLib.Matrix.exists_isZeroOne_sq_isZeroOne_zmod_two_not_forall_unique`: `Fin 2` non-vacuity
  and `ZMod 2` characteristic-zero sharpness witnesses.

## References

* [R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*][brualdi_ryser1991] (1991),
  Cambridge University Press, doi:10.1017/cbo9781107325708.
* [C. Godsil and G. Royle, *Algebraic Graph Theory*][godsil_royle2001] (2001), Springer,
  doi:10.1007/978-1-4613-0163-9.
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn_johnson2013] (2013), 2nd ed., Cambridge
  University Press, doi:10.1017/cbo9781139020411.
* [R. A. Brualdi, *Spectra of digraphs*][brualdi2010], Linear Algebra and its Applications (2010),
  doi:10.1016/j.laa.2009.02.033.
* [D. E. Knuth, *Notes on central groupoids*][knuth1970], Journal of Combinatorial Theory (1970),
  doi:10.1016/s0021-9800(70)80032-1.

## Tags

digraph, adjacency matrix, zero-one matrix, walk counting
-/

public section

open Finset

namespace PaperLib

namespace Digraph

/-- The adjacency matrix `D.adjMatrix R` of any digraph `D` is a `{0, 1}`-matrix. -/
theorem isZeroOne_adjMatrix {V : Type*} (D : _root_.Digraph V) (R : Type*) [Zero R] [One R] :
    (D.adjMatrix R).IsZeroOne := fun u v ↦ by
  classical
  rw [D.adjMatrix_apply]
  split_ifs <;> simp

end Digraph

namespace Matrix

open _root_.Matrix

section ZeroOneMap
variable {m n R S : Type*}

/-- Mapping a `{0, 1}`-matrix by a `(0, 1)`-preserving function yields a `{0, 1}`-matrix. -/
theorem IsZeroOne.map_zeroOne [Zero R] [One R] [Zero S] [One S] {A : Matrix m n R}
    (hA : A.IsZeroOne) (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1) : (A.map f).IsZeroOne :=
  fun i j ↦ by
    rcases hA i j with h | h
    · exact Or.inl (by simp [h, h0])
    · exact Or.inr (by simp [h, h1])

private lemma IsZeroOne.map_apply_eq_one_iff [Zero R] [One R] [Zero S] [One S] [NeZero (1 : S)]
    {A : Matrix m n R} (hA : A.IsZeroOne) {f : R → S} (h0 : f 0 = 0) (h1 : f 1 = 1)
    (i : m) (j : n) : f (A i j) = 1 ↔ A i j = 1 := by
  rcases hA i j with h | h
  · rw [h, h0]
    refine iff_of_false (NeZero.ne (1 : S)).symm ?_
    intro h01
    have hf : f 0 = f 1 := congrArg f h01
    rw [h0, h1] at hf
    exact (NeZero.ne (1 : S)).symm hf
  · simp [h, h1]

end ZeroOneMap

section ToDigraph
variable {V R S : Type*}

/-- The digraph associated to the zero matrix over a type with `0 ≠ 1` is `⊥`. -/
@[simp]
theorem toDigraph_zero [Zero R] [One R] [NeZero (1 : R)] :
    toDigraph (0 : Matrix V V R) = ⊥ := by
  ext u v
  simp

/-- Taking `Matrix.toDigraph` of a transpose reverses all arcs. -/
@[simp]
theorem toDigraph_transpose [One R] (A : Matrix V V R) :
    toDigraph Aᵀ = (toDigraph A).reverse := by
  ext u v
  simp

/-- Mapping a `(0, 1)`-preserving function over a `{0, 1}`-matrix `A` into a type with `0 ≠ 1`
preserves `A.toDigraph`. -/
theorem IsZeroOne.toDigraph_map [Zero R] [One R] [Zero S] [One S] [NeZero (1 : S)]
    {A : Matrix V V R} (hA : A.IsZeroOne) (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    toDigraph (A.map f) = toDigraph A := by
  ext u v
  simpa only [toDigraph_adj, _root_.Matrix.map_apply] using
    IsZeroOne.map_apply_eq_one_iff hA h0 h1 u v

/-- For a `{0, 1}`-matrix `A` over `ℕ`, `A.toDigraph` coincides with `A.supportDigraph`. -/
theorem toDigraph_eq_supportDigraph {A : Matrix V V ℕ} (hA : A.IsZeroOne) :
    toDigraph A = A.supportDigraph := by
  ext u v
  rw [toDigraph_adj, supportDigraph_adj]
  rcases hA u v with h | h <;> omega

/-- For a `{0, 1}`-matrix `A` over a type with `0 ≠ 1`, the adjacency matrix of `A.toDigraph`
recovers `A`. -/
theorem adjMatrix_toDigraph_eq [Zero R] [One R] [NeZero (1 : R)] {A : Matrix V V R}
    (hA : A.IsZeroOne) : (toDigraph A).adjMatrix R = A := by
  classical
  ext u v
  rw [_root_.Digraph.adjMatrix_apply]
  rcases hA u v with h | h <;> simp [h]

/-- Taking `Matrix.toDigraph` of `D.adjMatrix R` recovers `D` whenever `0 ≠ 1` in `R`. -/
@[simp]
theorem toDigraph_adjMatrix_eq [Zero R] [One R] [NeZero (1 : R)] (D : _root_.Digraph V) :
    toDigraph (D.adjMatrix R) = D := by
  classical
  ext u v
  simp only [toDigraph_adj, _root_.Digraph.adjMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (NeZero.ne (1 : R)).symm h

/-- Canonical equivalence between digraphs on `V` and `{0, 1}`-matrices on `V` over any type
`R` with `0 ≠ 1`. -/
@[expose] noncomputable def digraphEquivZeroOneMatrix (V R : Type*) [Zero R] [One R]
    [NeZero (1 : R)] : _root_.Digraph V ≃ {A : Matrix V V R // A.IsZeroOne} where
  toFun D := ⟨D.adjMatrix R, Digraph.isZeroOne_adjMatrix D R⟩
  invFun A := toDigraph A.1
  left_inv D := toDigraph_adjMatrix_eq D
  right_inv A := Subtype.ext (adjMatrix_toDigraph_eq A.2)

/-- The forward map of `PaperLib.Matrix.digraphEquivZeroOneMatrix` sends `D` to
`D.adjMatrix R`. -/
@[simp]
theorem digraphEquivZeroOneMatrix_apply_coe [Zero R] [One R] [NeZero (1 : R)]
    (D : _root_.Digraph V) :
    ((digraphEquivZeroOneMatrix V R D : {A : Matrix V V R // A.IsZeroOne}) : Matrix V V R) =
      D.adjMatrix R := rfl

/-- The inverse map of `PaperLib.Matrix.digraphEquivZeroOneMatrix` sends `A` to
`toDigraph A.1`. -/
@[simp]
theorem digraphEquivZeroOneMatrix_symm_apply [Zero R] [One R] [NeZero (1 : R)]
    (A : {A : Matrix V V R // A.IsZeroOne}) :
    (digraphEquivZeroOneMatrix V R).symm A = toDigraph A.1 := rfl

end ToDigraph

section UnitEntryCount
variable {m n V R S : Type*}

/-- The number of `1`-entries of a matrix `A` on finite index types. -/
noncomputable def unitEntryCount [Fintype m] [Fintype n] [One R] (A : Matrix m n R) :
    ℕ := by
  classical exact #{p : m × n | A p.1 p.2 = 1}

/-- `Set.ncard` characterization of `PaperLib.Matrix.unitEntryCount`. -/
theorem unitEntryCount_def [Fintype m] [Fintype n] [One R] (A : Matrix m n R) :
    unitEntryCount A = ({p : m × n | A p.1 p.2 = 1} : Set (m × n)).ncard := by
  classical
  rw [unitEntryCount, ← Set.ncard_coe_finset]
  congr 1
  ext
  simp

/-- Decidable `Finset.filter` formula for `PaperLib.Matrix.unitEntryCount`. -/
theorem unitEntryCount_eq_card_filter [Fintype m] [Fintype n] [One R] [DecidableEq R]
    (A : Matrix m n R) : unitEntryCount A = #{p : m × n | A p.1 p.2 = 1} := by
  rw [unitEntryCount]
  congr

/-- The number of `1`-entries of a matrix is at most `Fintype.card m * Fintype.card n`. -/
theorem unitEntryCount_le_mul [Fintype m] [Fintype n] [One R] (A : Matrix m n R) :
    unitEntryCount A ≤ Fintype.card m * Fintype.card n := by
  classical
  rw [unitEntryCount]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_prod m n)

/-- The zero matrix over a type with `0 ≠ 1` has zero `1`-entries. -/
@[simp]
theorem unitEntryCount_zero [Fintype m] [Fintype n] [Zero R] [One R] [NeZero (1 : R)] :
    unitEntryCount (0 : Matrix m n R) = 0 := by
  classical
  rw [unitEntryCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  simp

/-- Transposition preserves `PaperLib.Matrix.unitEntryCount`. -/
@[simp]
theorem unitEntryCount_transpose [Fintype m] [Fintype n] [One R] (A : Matrix m n R) :
    unitEntryCount Aᵀ = unitEntryCount A := by
  rw [unitEntryCount_def, unitEntryCount_def,
    ← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨i, j⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    _root_.Matrix.transpose_apply]
  exact ⟨fun ⟨_, _, hab, rfl, rfl⟩ ↦ hab, fun hij ↦ ⟨j, i, hij, rfl, rfl⟩⟩

/-- The arc count of `A.toDigraph` equals `unitEntryCount A`. -/
@[simp]
theorem arcCount_toDigraph_eq_unitEntryCount [Fintype V] [One R] (A : Matrix V V R) :
    (toDigraph A).arcCount = unitEntryCount A := by
  classical
  rw [_root_.Digraph.arcCount_eq_card_filter, unitEntryCount_eq_card_filter]
  simp only [toDigraph_adj]

/-- The number of `1`-entries of `D.adjMatrix R` equals `D.arcCount` whenever `0 ≠ 1` in `R`. -/
@[simp]
theorem unitEntryCount_adjMatrix [Fintype V] [Zero R] [One R] [NeZero (1 : R)]
    (D : _root_.Digraph V) : unitEntryCount (D.adjMatrix R) = D.arcCount := by
  rw [← arcCount_toDigraph_eq_unitEntryCount, toDigraph_adjMatrix_eq]

/-- Mapping a `(0, 1)`-preserving function into a type with `0 ≠ 1` preserves `unitEntryCount` on
`{0, 1}`-matrices. -/
theorem IsZeroOne.unitEntryCount_map [Fintype m] [Fintype n] [Zero R] [One R] [Zero S] [One S]
    [NeZero (1 : S)] {A : Matrix m n R} (hA : A.IsZeroOne) (f : R → S) (h0 : f 0 = 0)
    (h1 : f 1 = 1) : unitEntryCount (A.map f) = unitEntryCount A := by
  rw [unitEntryCount_def, unitEntryCount_def]
  congr 1
  ext ⟨i, j⟩
  simpa only [Set.mem_ofPred_eq, _root_.Matrix.map_apply] using
    IsZeroOne.map_apply_eq_one_iff hA h0 h1 i j

/-- For a `{0, 1}`-matrix over `R`, `(unitEntryCount A : R)` equals the sum of all entries
of `A`. -/
theorem IsZeroOne.unitEntryCount_eq_sum [Fintype m] [Fintype n] [AddCommMonoidWithOne R]
    {A : Matrix m n R} (hA : A.IsZeroOne) :
    (unitEntryCount A : R) = ∑ u : m, ∑ v : n, A u v := by
  classical
  have hcast : ∀ u v, A u v = ((if A u v = 1 then 1 else 0 : ℕ) : R) := fun u v ↦ by
    by_cases h : A u v = 1
    · simp [h]
    · simp [(hA u v).resolve_right h]
  have hsum : ∑ u : m, ∑ v : n, (if A u v = 1 then (1 : ℕ) else 0) = unitEntryCount A := by
    rw [unitEntryCount, ← Fintype.sum_prod_type', Finset.card_filter]
  calc
    (unitEntryCount A : R) = ((∑ u : m, ∑ v : n, if A u v = 1 then (1 : ℕ) else 0 : ℕ) : R) := by
      rw [hsum]
    _ = ∑ u : m, ∑ v : n, A u v := by
      simp_rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ (hcast u v).symm

/-- For a `{0, 1}`-matrix over `ℕ`, `unitEntryCount A` equals the sum of all entries of `A`. -/
theorem IsZeroOne.unitEntryCount_eq_sum_nat [Fintype m] [Fintype n] {A : Matrix m n ℕ}
    (hA : A.IsZeroOne) : unitEntryCount A = ∑ u : m, ∑ v : n, A u v := by
  simpa using IsZeroOne.unitEntryCount_eq_sum hA

end UnitEntryCount

end Matrix

namespace Digraph

/-- Over any characteristic-zero semiring `R`, `(D.adjMatrix R) ^ k` is a `{0, 1}`-matrix if and
only if between any two vertices `u, v : V`, there is at most one directed walk of length `k`. -/
theorem isZeroOne_adjMatrix_pow_iff_forall_unique {V : Type*} [Fintype V] [DecidableEq V]
    (D : _root_.Digraph V) (R : Type*) [Semiring R] [CharZero R] (k : ℕ) :
    (D.adjMatrix R ^ k).IsZeroOne ↔
      ∀ ⦃u v : V⦄ (p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v),
        p₁.length = k → p₂.length = k → p₁ = p₂ := by
  rw [_root_.Matrix.isZeroOne_iff]
  have hcast : ∀ u v : V,
      ((D.adjMatrix R ^ k) u v = 0 ∨ (D.adjMatrix R ^ k) u v = 1) ↔
        Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} ≤ 1 := fun u v ↦ by
    rw [D.adjMatrix_pow_apply_eq_card_walk R k u v,
      show (0 : R) = ((0 : ℕ) : R) from Nat.cast_zero.symm,
      show (1 : R) = ((1 : ℕ) : R) from Nat.cast_one.symm, Nat.cast_inj, Nat.cast_inj]
    omega
  have hsub : ∀ u v : V,
      Fintype.card {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} ≤ 1 ↔
        ∀ p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v, p₁.length = k → p₂.length = k → p₁ = p₂ :=
    fun u v ↦ by
      rw [Fintype.card_le_one_iff_subsingleton, subsingleton_iff]
      exact ⟨fun h p₁ p₂ hp₁ hp₂ ↦ congrArg Subtype.val (h ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩),
        fun h ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ Subtype.ext (h p₁ p₂ hp₁ hp₂)⟩
  simp_rw [hcast, hsub]

end Digraph

namespace Matrix

open _root_.Matrix

/-- For a `{0, 1}`-matrix `A` over a characteristic-zero semiring `R`, `A ^ k` is `{0, 1}`
if and only if `A.toDigraph` has at most one directed walk of length `k` between any two
vertices. -/
theorem isZeroOne_pow_iff_forall_unique {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    [CharZero R] {A : Matrix V V R} (hA : A.IsZeroOne) (k : ℕ) :
    (A ^ k).IsZeroOne ↔
      ∀ ⦃u v : V⦄ (p₁ p₂ : TauCeti.ArrowWalk (toDigraph A).AdjHom u v),
        p₁.length = k → p₂.length = k → p₁ = p₂ := by
  rw [← Digraph.isZeroOne_adjMatrix_pow_iff_forall_unique (toDigraph A) R k,
    adjMatrix_toDigraph_eq hA]

section Witnesses

private def witnessSqZero : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def witnessSqTwo : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

private def witnessZModTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1

/-- Non-vacuity witness on `Fin 2`: there exist nontrivial `{0, 1}`-matrices whose square is
`{0, 1}` and whose square fails to be `{0, 1}`. -/
theorem exists_isZeroOne_sq_isZeroOne_and_not_sq_isZeroOne :
    (∃ A : Matrix (Fin 2) (Fin 2) ℕ, A ≠ 0 ∧ A.IsZeroOne ∧ (A ^ 2).IsZeroOne) ∧
      ∃ B : Matrix (Fin 2) (Fin 2) ℕ, B.IsZeroOne ∧ ¬ (B ^ 2).IsZeroOne := by
  refine ⟨⟨witnessSqZero, ?_, ?_, ?_⟩, ⟨witnessSqTwo, ?_, ?_⟩⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [witnessSqZero] at h01
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessSqZero]
  · intro i j
    rw [sq, _root_.Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [witnessSqZero]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessSqTwo]
  · intro h
    have h00 := (isZeroOne_iff.mp h) 0 0
    rw [sq, _root_.Matrix.mul_apply] at h00
    simp [witnessSqTwo] at h00

/-- Characteristic-zero sharpness witness over `ZMod 2`: `witnessZModTwo` is a `{0, 1}`-matrix
over `ZMod 2` whose square is `{0, 1}` in `ZMod 2`, yet `witnessZModTwo.toDigraph` admits two
distinct walks of length `2` from `0` to `0`. -/
theorem exists_isZeroOne_sq_isZeroOne_zmod_two_not_forall_unique :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A.IsZeroOne ∧ (A ^ 2).IsZeroOne ∧
        ¬ ∀ ⦃u v : Fin 2⦄ (p₁ p₂ : TauCeti.ArrowWalk (toDigraph A).AdjHom u v),
          p₁.length = 2 → p₂.length = 2 → p₁ = p₂ := by
  refine ⟨witnessZModTwo, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessZModTwo]
  · intro i j
    rw [sq, _root_.Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> decide
  · intro huniq
    have h00 : (toDigraph witnessZModTwo).Adj 0 0 := by simp [witnessZModTwo]
    have h01 : (toDigraph witnessZModTwo).Adj 0 1 := by simp [witnessZModTwo]
    have h10 : (toDigraph witnessZModTwo).Adj 1 0 := by simp [witnessZModTwo]
    let p₁ : TauCeti.ArrowWalk (toDigraph witnessZModTwo).AdjHom 0 0 :=
      ((TauCeti.ArrowWalk.nil 0).cons ⟨h00⟩).cons ⟨h00⟩
    let p₂ : TauCeti.ArrowWalk (toDigraph witnessZModTwo).AdjHom 0 0 :=
      ((TauCeti.ArrowWalk.nil 0).cons ⟨h01⟩).cons ⟨h10⟩
    have hv := congrArg TauCeti.ArrowWalk.vertices (huniq p₁ p₂ rfl rfl)
    simp only [p₁, p₂, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.nil_append, List.cons_append, List.cons.injEq] at hv
    exact absurd hv.2.1 (by decide)

end Witnesses

end Matrix

end PaperLib
