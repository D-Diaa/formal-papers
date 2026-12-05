/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Combinatorics.SimpleGraph.Dart

/-!
# The Ihara–Bass Determinant Formula and Spectral Containment

Develops the Hashimoto non-backtracking matrix `SimpleGraph.nonBacktrackingMatrix` (`B`),
Bass companion matrix `SimpleGraph.bassMatrix` (`B^*`), dart reversal matrix
`SimpleGraph.dartRevMatrix` (`J`), and incidence matrices `SimpleGraph.dartSrcIncidence` (`S`)
and `SimpleGraph.dartTgtIncidence` (`T`) on finite simple graphs `G : SimpleGraph V`. Proves
`B = Tᵀ * S - J`, `(X • 1 + J.map C).det = (X^2 - 1)^|E|`,
`SimpleGraph.charpoly_bassMatrix_eq_det_quadratic`, Bass's formula
`(X^2 - 1)^|V| * B.charpoly = (X^2 - 1)^|E| * (B^*).charpoly`, spectral containment for
`μ ≠ ±1`, and witnesses on `K₃`, `C₄`, and `K₂`. Blueprint:.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

section DartMatrices

variable {V : Type*} (G : SimpleGraph V) (R : Type*) [DecidableEq V] [Zero R] [One R]

/-- The Hashimoto non-backtracking matrix `B` of `G` over `R` on `G.Dart`. -/
def nonBacktrackingMatrix : Matrix G.Dart G.Dart R :=
  Matrix.of fun d d' ↦ if d.snd = d'.fst ∧ d.fst ≠ d'.snd then 1 else 0

/-- Definitional expansion of `SimpleGraph.nonBacktrackingMatrix`. -/
theorem nonBacktrackingMatrix_def : G.nonBacktrackingMatrix R =
    Matrix.of fun d d' ↦ if d.snd = d'.fst ∧ d.fst ≠ d'.snd then 1 else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.nonBacktrackingMatrix`. -/
@[simp] theorem nonBacktrackingMatrix_apply (d d' : G.Dart) :
    G.nonBacktrackingMatrix R d d' = if d.snd = d'.fst ∧ d.fst ≠ d'.snd then 1 else 0 := by rfl

/-- The dart reversal matrix `J` of `G` over `R`, with `(d, d')`-entry `1` iff `d' = d.symm`. -/
def dartRevMatrix : Matrix G.Dart G.Dart R :=
  Matrix.of fun d d' ↦ if d' = d.symm then 1 else 0

/-- Definitional expansion of `SimpleGraph.dartRevMatrix`. -/
theorem dartRevMatrix_def :
    G.dartRevMatrix R = Matrix.of fun d d' ↦ if d' = d.symm then 1 else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.dartRevMatrix`. -/
@[simp] theorem dartRevMatrix_apply (d d' : G.Dart) :
    G.dartRevMatrix R d d' = if d' = d.symm then 1 else 0 := by rfl

/-- `SimpleGraph.dartRevMatrix` is symmetric. -/
@[simp] theorem transpose_dartRevMatrix : (G.dartRevMatrix R)ᵀ = G.dartRevMatrix R := by
  ext d d'; simp only [Matrix.transpose_apply, dartRevMatrix_apply]
  by_cases h : d = d'.symm <;> first
    | (subst h; simp)
    | (have h' : d' ≠ d.symm := fun hd ↦ h (by subst hd; simp); simp [h, h'])

/-- Symmetry predicate for `SimpleGraph.dartRevMatrix`. -/
theorem isSymm_dartRevMatrix : (G.dartRevMatrix R).IsSymm := transpose_dartRevMatrix G R

/-- The dart source incidence matrix `S : Matrix V G.Dart R` (`1` iff `d.fst = v`). -/
def dartSrcIncidence : Matrix V G.Dart R := Matrix.of fun v d ↦ if d.fst = v then 1 else 0

/-- Definitional expansion of `SimpleGraph.dartSrcIncidence`. -/
theorem dartSrcIncidence_def :
    G.dartSrcIncidence R = Matrix.of fun v d ↦ if d.fst = v then 1 else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.dartSrcIncidence`. -/
@[simp] theorem dartSrcIncidence_apply (v : V) (d : G.Dart) :
    G.dartSrcIncidence R v d = if d.fst = v then 1 else 0 := by rfl

/-- The dart target incidence matrix `T : Matrix V G.Dart R` (`1` iff `d.snd = v`). -/
def dartTgtIncidence : Matrix V G.Dart R := Matrix.of fun v d ↦ if d.snd = v then 1 else 0

/-- Definitional expansion of `SimpleGraph.dartTgtIncidence`. -/
theorem dartTgtIncidence_def :
    G.dartTgtIncidence R = Matrix.of fun v d ↦ if d.snd = v then 1 else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.dartTgtIncidence`. -/
@[simp] theorem dartTgtIncidence_apply (v : V) (d : G.Dart) :
    G.dartTgtIncidence R v d = if d.snd = v then 1 else 0 := by rfl

end DartMatrices

section BassMatrixDef

variable {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] [AddGroupWithOne R]

/-- The `2 |V| × 2 |V|` Bass companion matrix `B^* = fromBlocks A (1 - D) 1 0`. -/
def bassMatrix : Matrix (V ⊕ V) (V ⊕ V) R :=
  Matrix.fromBlocks (G.adjMatrix R) (1 - G.degMatrix R) 1 0

/-- Definitional expansion of `SimpleGraph.bassMatrix`. -/
theorem bassMatrix_def :
    G.bassMatrix R = Matrix.fromBlocks (G.adjMatrix R) (1 - G.degMatrix R) 1 0 := by rfl

/-- Top-left block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₁₁ : (G.bassMatrix R).toBlocks₁₁ = G.adjMatrix R := by rfl

/-- Top-right block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₁₂ : (G.bassMatrix R).toBlocks₁₂ = 1 - G.degMatrix R := by rfl

/-- Bottom-left block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₂₁ : (G.bassMatrix R).toBlocks₂₁ = 1 := by rfl

/-- Bottom-right block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₂₂ : (G.bassMatrix R).toBlocks₂₂ = 0 := by rfl

/-- Top-left entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inl_inl (u v : V) :
    G.bassMatrix R (Sum.inl u) (Sum.inl v) = if G.Adj u v then 1 else 0 := by rfl

/-- Top-right entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inl_inr (u v : V) :
    G.bassMatrix R (Sum.inl u) (Sum.inr v) = if u = v then 1 - (G.degree u : R) else 0 := by
  by_cases huv : u = v <;> simp [bassMatrix, degMatrix, huv]; subst huv; rfl

/-- Bottom-left entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inr_inl (u v : V) :
    G.bassMatrix R (Sum.inr u) (Sum.inl v) = if u = v then 1 else 0 := by
  simp [bassMatrix, Matrix.one_apply]

/-- Bottom-right entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inr_inr (u v : V) :
    G.bassMatrix R (Sum.inr u) (Sum.inr v) = 0 := by rfl

end BassMatrixDef

section AlgebraicIdentities

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*)

/-- The dart reversal matrix is an involution: `J * J = 1`. -/
theorem dartRevMatrix_sq [DecidableRel G.Adj] [Semiring R] :
    G.dartRevMatrix R * G.dartRevMatrix R = 1 := by
  ext d d''; simp only [Matrix.mul_apply, dartRevMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single d.symm]
  · by_cases h : d = d'' <;> first | (subst h; simp) | simp [h, Ne.symm h]
  · exact fun d' _ hd' ↦ by simp [hd']
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Source incidence times its transpose equals the degree matrix: `S * Sᵀ = D`. -/
theorem dartSrcIncidence_mul_transpose [DecidableRel G.Adj] [NonAssocSemiring R] :
    G.dartSrcIncidence R * (G.dartSrcIncidence R)ᵀ = G.degMatrix R := by
  ext u v; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartSrcIncidence_apply,
    degMatrix, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    have h1 : ∀ d : G.Dart, (if d.fst = u then (1 : R) else 0) *
        (if d.fst = u then 1 else 0) = if d.fst = u then 1 else 0 :=
      fun d ↦ by by_cases hd : d.fst = u <;> simp [hd]
    simp_rw [h1, Finset.sum_boole]; simp only [↓reduceIte, ← Fintype.card_subtype,
      Fintype.card_congr (G.dartFstEquivNeighborSet u), G.card_neighborSet_eq_degree]
  · simp only [huv, ↓reduceIte]
    exact Finset.sum_eq_zero fun d _ ↦ by by_cases hdu : d.fst = u <;> simp [hdu, huv]

/-- Source incidence times dart reversal equals target incidence: `S * J = T`. -/
theorem dartSrcIncidence_mul_dartRevMatrix [DecidableRel G.Adj] [Semiring R] :
    G.dartSrcIncidence R * G.dartRevMatrix R = G.dartTgtIncidence R := by
  ext v d'; simp only [Matrix.mul_apply, dartSrcIncidence_apply, dartRevMatrix_apply,
    dartTgtIncidence_apply]
  rw [Finset.sum_eq_single d'.symm]
  · simp
  · exact fun d _ hd ↦ by have hd' : d' ≠ d.symm := fun h ↦ hd (by subst h; simp); simp [hd']
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Target incidence times dart reversal equals source incidence: `T * J = S`. -/
theorem dartTgtIncidence_mul_dartRevMatrix [DecidableRel G.Adj] [Semiring R] :
    G.dartTgtIncidence R * G.dartRevMatrix R = G.dartSrcIncidence R := by
  rw [← dartSrcIncidence_mul_dartRevMatrix, Matrix.mul_assoc, dartRevMatrix_sq, Matrix.mul_one]

/-- Target incidence times its transpose equals the degree matrix: `T * Tᵀ = D`. -/
theorem dartTgtIncidence_mul_transpose [DecidableRel G.Adj] [NonAssocSemiring R] :
    G.dartTgtIncidence R * (G.dartTgtIncidence R)ᵀ = G.degMatrix R := by
  rw [show G.dartTgtIncidence R * (G.dartTgtIncidence R)ᵀ =
      G.dartSrcIncidence R * (G.dartSrcIncidence R)ᵀ by
    ext u v; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartTgtIncidence_apply,
      dartSrcIncidence_apply]
    exact Fintype.sum_equiv ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩ _ _
      fun d ↦ by simp, dartSrcIncidence_mul_transpose]

/-- Source incidence times target incidence transpose equals `A`: `S * Tᵀ = A`. -/
theorem dartSrcIncidence_mul_transpose_dartTgtIncidence [DecidableRel G.Adj]
    [NonAssocSemiring R] : G.dartSrcIncidence R * (G.dartTgtIncidence R)ᵀ = G.adjMatrix R := by
  ext u v; simp only [Matrix.mul_apply, Matrix.transpose_apply, dartSrcIncidence_apply,
    dartTgtIncidence_apply, adjMatrix_apply]
  split_ifs with huv
  · rw [Finset.sum_eq_single ⟨(u, v), huv⟩]
    · simp
    · intro d _ hd; by_cases hfst : d.fst = u
      · have hsnd : d.snd ≠ v := fun h ↦ hd (Dart.ext _ _ (Prod.ext hfst h)); simp [hfst, hsnd]
      · simp [hfst]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun d _ ↦ by
      by_cases hfst : d.fst = u
      · have hsnd : d.snd ≠ v := fun h ↦ huv (hfst ▸ h ▸ d.adj); simp [hfst, hsnd]
      · simp [hfst]

/-- Hashimoto factorization of the non-backtracking matrix: `B = Tᵀ * S - J`. -/
theorem nonBacktrackingMatrix_eq_transpose_mul_sub_dartRevMatrix [Ring R] :
    G.nonBacktrackingMatrix R =
      (G.dartTgtIncidence R)ᵀ * G.dartSrcIncidence R - G.dartRevMatrix R := by
  ext d d'; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    nonBacktrackingMatrix_apply, dartTgtIncidence_apply, dartSrcIncidence_apply,
    dartRevMatrix_apply]
  have hsum : (∑ v : V, (if d.snd = v then (1 : R) else 0) *
      (if d'.fst = v then 1 else 0)) = if d.snd = d'.fst then 1 else 0 := by
    split_ifs with h1
    · rw [Finset.sum_eq_single d.snd]
      · simp [h1]
      · exact fun v _ hv ↦ by simp [Ne.symm hv]
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    · exact Finset.sum_eq_zero fun v _ ↦ by
        by_cases hv : d.snd = v
        · have hv' : d'.fst ≠ v := fun h ↦ h1 (hv.trans h.symm); simp [hv, hv']
        · simp [hv]
  rw [hsum]; by_cases h1 : d.snd = d'.fst
  · by_cases h2 : d.fst = d'.snd
    · have hsym : d' = d.symm := Dart.ext _ _ (Prod.ext h1.symm h2.symm); subst hsym; simp
    · simp [h1, h2, show d' ≠ d.symm from fun h ↦ h2 (by subst h; rfl)]
  · simp [h1, show d' ≠ d.symm from fun h ↦ h1 (by subst h; rfl)]

end AlgebraicIdentities

section ReversalDeterminant

variable {V : Type*} (G : SimpleGraph V)

private lemma sym2_out_mk_eq {α : Type*} (x : Sym2 α) : s(x.out.1, x.out.2) = x := Quot.out_eq x

private noncomputable def edgeDart₀ (e : G.edgeSet) : G.Dart :=
  ⟨e.1.out, G.mem_edgeSet.mp (by rw [sym2_out_mk_eq]; exact e.2)⟩

private lemma edgeDart₀_edge (e : G.edgeSet) : (edgeDart₀ G e).edge = e.1 := sym2_out_mk_eq e.1

private noncomputable def finTwoProdEdgeSetEquivDart [DecidableEq V] :
    Fin 2 × G.edgeSet ≃ G.Dart where
  toFun p := if p.1 = 0 then edgeDart₀ G p.2 else (edgeDart₀ G p.2).symm
  invFun d := (if d = edgeDart₀ G ⟨d.edge, d.edge_mem⟩ then 0 else 1, ⟨d.edge, d.edge_mem⟩)
  left_inv p := by
    rcases p with ⟨i, e⟩
    have hsub : ∀ d : G.Dart, d.edge = e.1 → (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e :=
      fun _ hd ↦ Subtype.ext hd
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> dsimp only
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsub _ (edgeDart₀_edge G e),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (1 : Fin 2) ≠ 0)),
        hsub _ (by rw [Dart.edge_symm, edgeDart₀_edge]),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Dart.symm_ne _))]
  right_inv d := by
    dsimp only; by_cases h : d = edgeDart₀ G ⟨d.edge, d.edge_mem⟩
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]; exact h.symm
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
        ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by decide : (1 : Fin 2) ≠ 0))]
      rcases (SimpleGraph.dart_edge_eq_iff d (edgeDart₀ G ⟨d.edge, d.edge_mem⟩)).mp
          (edgeDart₀_edge G ⟨d.edge, d.edge_mem⟩).symm with hd | hd
      · exact False.elim (h hd)
      · exact hd.symm

private lemma finTwoProdEdgeSetEquivDart_symm_fst [DecidableEq V] (i : Fin 2) (e : G.edgeSet) :
    (finTwoProdEdgeSetEquivDart G (i, e)).symm = finTwoProdEdgeSetEquivDart G (i + 1, e) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> simp [finTwoProdEdgeSetEquivDart]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private lemma det_X_smul_add_smul_dartRevMatrix {R : Type*} [CommRing R] (c : R[X]) :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) +
        c • (G.dartRevMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - c ^ 2) ^ Fintype.card G.edgeSet := by
  let M₂ : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then (Polynomial.X : R[X]) else c
  have hreindex : ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) +
        c • (G.dartRevMatrix R).map Polynomial.C).reindex
        (finTwoProdEdgeSetEquivDart G).symm (finTwoProdEdgeSetEquivDart G).symm =
      Matrix.blockDiagonal (fun _ : G.edgeSet ↦ M₂) := by
    ext ⟨i, e₁⟩ ⟨j, e₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      dartRevMatrix_apply, smul_eq_mul, Matrix.blockDiagonal_apply, M₂, Matrix.of_apply]
    by_cases he : e₁ = e₂
    · subst he; rw [finTwoProdEdgeSetEquivDart_symm_fst]
      simp only [↓reduceIte, (finTwoProdEdgeSetEquivDart G).injective.eq_iff,
        Prod.mk.injEq, and_true]; fin_cases i <;> fin_cases j <;> simp
    · have h1 : finTwoProdEdgeSetEquivDart G (i, e₁) ≠ finTwoProdEdgeSetEquivDart G (j, e₂) :=
        fun h ↦ he (congrArg Prod.snd ((finTwoProdEdgeSetEquivDart G).injective h))
      have h2 : finTwoProdEdgeSetEquivDart G (j, e₂) ≠
          (finTwoProdEdgeSetEquivDart G (i, e₁)).symm := by
        rw [finTwoProdEdgeSetEquivDart_symm_fst]
        exact fun h ↦ he (congrArg Prod.snd ((finTwoProdEdgeSetEquivDart G).injective h)).symm
      simp [he, h1, h2]
  have hdet2 : M₂.det = Polynomial.X ^ 2 - c ^ 2 := by rw [Matrix.det_fin_two]; simp [M₂, sq]
  rw [← Matrix.det_reindex_self (finTwoProdEdgeSetEquivDart G).symm, hreindex,
    Matrix.det_blockDiagonal, hdet2, Finset.prod_const, Finset.card_univ]

/-- Determinant of `X • 1 + J.map C` is `(X ^ 2 - 1) ^ |E|`. -/
theorem det_X_smul_add_dartRevMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) +
        (G.dartRevMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  simpa using det_X_smul_add_smul_dartRevMatrix G (1 : R[X])

/-- Determinant of `X • 1 - J.map C` is `(X ^ 2 - 1) ^ |E|`. -/
theorem det_X_smul_sub_dartRevMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
        (G.dartRevMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  simpa [sub_eq_add_neg, neg_smul] using det_X_smul_add_smul_dartRevMatrix G (-1 : R[X])

/-- Characteristic polynomial of the dart reversal matrix `J`. -/
theorem charpoly_dartRevMatrix (R : Type*) [CommRing R] :
    (G.dartRevMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  have hcm : (G.dartRevMatrix R).charmatrix = (Polynomial.X : R[X]) •
      (1 : Matrix G.Dart G.Dart R[X]) - (G.dartRevMatrix R).map Polynomial.C := by
    ext d d'; by_cases h : d = d' <;> simp [h]
  rw [Matrix.charpoly, hcm, det_X_smul_sub_dartRevMatrix]

end ReversalDeterminant

section BassFormula

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma scalar_eq_smul_one {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (a : α) : Matrix.scalar n a = a • (1 : Matrix n n α) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma charmatrix_eq_smul_one_sub {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (M : Matrix n n α) : M.charmatrix =
      (Polynomial.X : α[X]) • (1 : Matrix n n α[X]) - M.map Polynomial.C := by
  ext i j; by_cases h : i = j <;> simp [h]

private lemma transpose_map_eq {m n α β : Type*} (M : Matrix m n α) (f : α → β) :
    (M.map f)ᵀ = Mᵀ.map f := rfl

/-- The characteristic polynomial of `B^*` equals `(X ^ 2 • 1 - X • A + (D - 1)).det`. -/
theorem charpoly_bassMatrix_eq_det_quadratic (R : Type*) [CommRing R] :
    (G.bassMatrix R).charpoly =
      ((Polynomial.X : R[X]) ^ 2 • (1 : Matrix V V R[X]) -
        (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C +
        ((G.degMatrix R).map Polynomial.C - 1)).det := by
  let A : Matrix V V R[X] := (G.adjMatrix R).map Polynomial.C
  let D : Matrix V V R[X] := (G.degMatrix R).map Polynomial.C
  let E : Matrix (V ⊕ V) (V ⊕ V) R[X] := Matrix.fromBlocks 0 (-1) 1 0
  have hE_det : E.det = 1 := by
    rw [show E = Matrix.fromBlocks (1 : Matrix V V R[X]) (-1) 0 1 *
      Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 (-1) 0 1 by
        simp [E, Matrix.fromBlocks_multiply]]; simp [Matrix.det_mul]
  have hcm : (G.bassMatrix R).charmatrix = Matrix.fromBlocks
      ((Polynomial.X : R[X]) • 1 - A) (D - 1) (-1) ((Polynomial.X : R[X]) • 1) := by
    rw [bassMatrix_def, Matrix.charmatrix_fromBlocks, charmatrix_eq_smul_one_sub,
      Matrix.charmatrix_zero, scalar_eq_smul_one]; simp [A, D, Matrix.map_sub, Matrix.map_one]
  have hprod : E * (G.bassMatrix R).charmatrix = Matrix.fromBlocks
      1 (-((Polynomial.X : R[X]) • 1)) ((Polynomial.X : R[X]) • 1 - A) (D - 1) := by
    rw [hcm]; simp [E, Matrix.fromBlocks_multiply]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hE_det, one_mul, Matrix.det_fromBlocks_one₁₁] at hdet
  have halg : D - 1 - ((Polynomial.X : R[X]) • 1 - A) * (-((Polynomial.X : R[X]) • 1)) =
      (Polynomial.X : R[X]) ^ 2 • 1 - (Polynomial.X : R[X]) • A + (D - 1) := by
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, ← sq]; abel
  rw [Matrix.charpoly, hdet, halg]

/-- **Bass's determinant formula**:
`(X ^ 2 - 1) ^ |V| * B.charpoly = (X ^ 2 - 1) ^ |E| * (B^*).charpoly`. -/
theorem charpoly_nonBacktrackingMatrix_eq (R : Type*) [CommRing R] :
    (Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card V * (G.nonBacktrackingMatrix R).charpoly =
      (Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card G.edgeSet * (G.bassMatrix R).charpoly := by
  let J : Matrix G.Dart G.Dart R[X] := (G.dartRevMatrix R).map Polynomial.C
  let S : Matrix V G.Dart R[X] := (G.dartSrcIncidence R).map Polynomial.C
  let T : Matrix V G.Dart R[X] := (G.dartTgtIncidence R).map Polynomial.C
  let A : Matrix V V R[X] := (G.adjMatrix R).map Polynomial.C
  let D : Matrix V V R[X] := (G.degMatrix R).map Polynomial.C
  let u : R[X] := Polynomial.X ^ 2 - 1
  have hJJ : J * J = 1 := by
    simpa [J, Matrix.map_one] using congrArg (Matrix.map · Polynomial.C) (G.dartRevMatrix_sq R)
  have hJT : Jᵀ = J := by rw [transpose_map_eq, G.transpose_dartRevMatrix R]
  have hSS : S * Sᵀ = D := by
    rw [transpose_map_eq, ← Matrix.map_mul]
    exact congrArg (Matrix.map · Polynomial.C) (G.dartSrcIncidence_mul_transpose R)
  have hST : S * Tᵀ = A := by
    rw [transpose_map_eq, ← Matrix.map_mul]
    exact congrArg (Matrix.map · Polynomial.C)
      (G.dartSrcIncidence_mul_transpose_dartTgtIncidence R)
  have hTJ : T * J = S := by
    rw [← Matrix.map_mul]
    exact congrArg (Matrix.map · Polynomial.C) (G.dartTgtIncidence_mul_dartRevMatrix R)
  have hJTt : J * Tᵀ = Sᵀ := by rw [← hTJ, Matrix.transpose_mul, hJT]
  have hB : (G.nonBacktrackingMatrix R).map Polynomial.C = Tᵀ * S - J := by
    refine Matrix.ext fun d d' ↦ ?_; simpa [T, S, J, Matrix.mul_apply, map_sum, map_mul, map_sub]
      using congrArg (fun M ↦ Polynomial.C (M d d'))
        (G.nonBacktrackingMatrix_eq_transpose_mul_sub_dartRevMatrix R)
  let U : Matrix G.Dart V R[X] := (Polynomial.X : R[X]) • Tᵀ - Sᵀ
  let W : Matrix V G.Dart R[X] := S
  have hprod : ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) - J) *
      (G.nonBacktrackingMatrix R).charmatrix = u • 1 - U * W := by
    rw [charmatrix_eq_smul_one_sub, hB,
      show (Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) - (Tᵀ * S - J) =
        ((Polynomial.X : R[X]) • 1 + J) - Tᵀ * S by abel, Matrix.mul_sub]
    have hleft : ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) - J) *
        ((Polynomial.X : R[X]) • 1 + J) = u • 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hJJ, u, sub_smul, one_smul, smul_sub, smul_smul]
      rw [← sq]; abel
    rw [hleft, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hJTt]
  have hdet1 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, G.det_X_smul_sub_dartRevMatrix R] at hdet1
  change u ^ Fintype.card G.edgeSet * (G.nonBacktrackingMatrix R).charpoly =
    (u • 1 - U * W).det at hdet1
  have hcomm := congrArg (Polynomial.eval u) (Matrix.charpoly_mul_comm' U W)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly, scalar_eq_smul_one] at hcomm
  have hWU : u • (1 : Matrix V V R[X]) - W * U =
      (Polynomial.X : R[X]) ^ 2 • 1 - (Polynomial.X : R[X]) • A + (D - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, hST, hSS,
      show u • (1 : Matrix V V R[X]) = (Polynomial.X : R[X]) ^ 2 • 1 - 1 by simp [u, sub_smul]]
    abel
  rw [hWU, ← G.charpoly_bassMatrix_eq_det_quadratic R] at hcomm
  have hcomb : u ^ Fintype.card G.edgeSet * (u ^ Fintype.card V *
      (G.nonBacktrackingMatrix R).charpoly) =
      u ^ Fintype.card G.edgeSet * (u ^ Fintype.card G.edgeSet * (G.bassMatrix R).charpoly) := by
    rw [mul_left_comm, hdet1, hcomm, G.dart_card_eq_twice_card_edges, G.card_edgeSet, two_mul,
      pow_add, mul_assoc]
  exact ((Polynomial.monic_X_pow_sub_one (R := R) two_ne_zero).pow _).isRegular.left hcomb

/-- When `|V| = |E|`, the characteristic polynomials of `B` and `B^*` coincide. -/
theorem charpoly_nonBacktrackingMatrix_eq_charpoly_bassMatrix_of_card_eq (R : Type*) [CommRing R]
    (hcard : Fintype.card V = Fintype.card G.edgeSet) :
    (G.nonBacktrackingMatrix R).charpoly = (G.bassMatrix R).charpoly := by
  have h := G.charpoly_nonBacktrackingMatrix_eq R; rw [← hcard] at h
  exact ((Polynomial.monic_X_pow_sub_one (R := R) two_ne_zero).pow _).isRegular.left h

end BassFormula

section SpectralContainment

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Over an integral domain `R`, for `μ ≠ ±1`, `B.charpoly.IsRoot μ ↔ (B^*).charpoly.IsRoot μ`. -/
theorem isRoot_charpoly_nonBacktrackingMatrix_iff_isRoot_charpoly_bassMatrix {R : Type*}
    [CommRing R] [IsDomain R] {μ : R} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    (G.nonBacktrackingMatrix R).charpoly.IsRoot μ ↔ (G.bassMatrix R).charpoly.IsRoot μ := by
  have hev := congrArg (Polynomial.eval μ) (G.charpoly_nonBacktrackingMatrix_eq R)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  have hsq : μ ^ 2 - 1 ≠ 0 := by
    rw [show μ ^ 2 - 1 = (μ - 1) * (μ + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (add_eq_zero_iff_eq_neg.not.mpr hneg1)
  constructor <;> intro hμ <;> rw [hμ.eq_zero, mul_zero] at hev
  · exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hsq)
  · exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hsq)

/-- Over an integral domain `R`, any root `μ ≠ ±1` of `B.charpoly` is one of `(B^*).charpoly`. -/
theorem isRoot_charpoly_bassMatrix_of_isRoot_charpoly_nonBacktrackingMatrix {R : Type*}
    [CommRing R] [IsDomain R] {μ : R}
    (hμ : (G.nonBacktrackingMatrix R).charpoly.IsRoot μ) (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    (G.bassMatrix R).charpoly.IsRoot μ :=
  (G.isRoot_charpoly_nonBacktrackingMatrix_iff_isRoot_charpoly_bassMatrix h1 hneg1).mp hμ

/-- **Angel–Friedman–Hoory**: over a field `K`, any eigenvalue `μ ≠ ±1` of `B` is in `B^*`'s
spectrum. -/
theorem mem_spectrum_bassMatrix_of_mem_spectrum_nonBacktrackingMatrix {K : Type*} [Field K]
    {μ : K} (hμ : μ ∈ spectrum K (G.nonBacktrackingMatrix K)) (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    μ ∈ spectrum K (G.bassMatrix K) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact G.isRoot_charpoly_bassMatrix_of_isRoot_charpoly_nonBacktrackingMatrix hμ h1 hneg1

/-- Over any field `K`, for `μ ≠ ±1`, `μ ∈ spectrum K B ↔ μ ∈ spectrum K B^*`. -/
theorem mem_spectrum_nonBacktrackingMatrix_iff_mem_spectrum_bassMatrix {K : Type*} [Field K]
    {μ : K} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    μ ∈ spectrum K (G.nonBacktrackingMatrix K) ↔ μ ∈ spectrum K (G.bassMatrix K) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact G.isRoot_charpoly_nonBacktrackingMatrix_iff_isRoot_charpoly_bassMatrix h1 hneg1

/-- `Module.End.HasEigenvalue` spectral containment for `B` and `B^*`. -/
theorem hasEigenvalue_toLin'_bassMatrix_of_hasEigenvalue_toLin'_nonBacktrackingMatrix
    {K : Type*} [Field K] {μ : K}
    (hμ : Module.End.HasEigenvalue (G.nonBacktrackingMatrix K).toLin' μ)
    (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    Module.End.HasEigenvalue (G.bassMatrix K).toLin' μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin'] at hμ ⊢
  exact G.mem_spectrum_bassMatrix_of_mem_spectrum_nonBacktrackingMatrix hμ h1 hneg1

end SpectralContainment

section Witnesses

private def cycleFourSplitEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Explicit Bass matrix characteristic polynomial on `completeGraph (Fin 3)`. -/
theorem charpoly_bassMatrix_completeGraph_fin_three (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).bassMatrix R).charpoly = (Polynomial.X ^ 3 - 1) ^ 2 := by
  rw [charpoly_bassMatrix_eq_det_quadratic, show (Polynomial.X : R[X]) ^ 2 •
      (1 : Matrix (Fin 3) (Fin 3) R[X]) -
      (Polynomial.X : R[X]) • ((completeGraph (Fin 3)).adjMatrix R).map Polynomial.C +
      (((completeGraph (Fin 3)).degMatrix R).map Polynomial.C - 1) =
      Matrix.of fun i j ↦ if i = j then (Polynomial.X : R[X]) ^ 2 + 1 else -Polynomial.X by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [degMatrix, hij, map_ofNat]
    norm_num, Matrix.det_fin_three]
  simp; ring

/-- Explicit non-backtracking characteristic polynomial on `completeGraph (Fin 3)`. -/
theorem charpoly_nonBacktrackingMatrix_completeGraph_fin_three (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).nonBacktrackingMatrix R).charpoly = (Polynomial.X ^ 3 - 1) ^ 2 := by
  have hcard : Fintype.card (Fin 3) = Fintype.card (completeGraph (Fin 3)).edgeSet := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  rw [charpoly_nonBacktrackingMatrix_eq_charpoly_bassMatrix_of_card_eq _ R hcard,
    charpoly_bassMatrix_completeGraph_fin_three]

/-- Explicit Bass matrix characteristic polynomial on `cycleGraph 4`. -/
theorem charpoly_bassMatrix_cycleGraph_four (R : Type*) [CommRing R] :
    ((cycleGraph 4).bassMatrix R).charpoly = (Polynomial.X ^ 4 - 1) ^ 2 := by
  rw [charpoly_bassMatrix_eq_det_quadratic]
  let Q : Matrix (Fin 4) (Fin 4) R[X] :=
    (Polynomial.X : R[X]) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) R[X]) -
      (Polynomial.X : R[X]) • ((cycleGraph 4).adjMatrix R).map Polynomial.C +
      (((cycleGraph 4).degMatrix R).map Polynomial.C - 1)
  change Q.det = (Polynomial.X ^ 4 - 1) ^ 2
  let P : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then Polynomial.X ^ 2 + 1 else 0
  let B : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun _ _ ↦ -Polynomial.X
  have hQ : Q.reindex cycleFourSplitEquiv.symm cycleFourSplitEquiv.symm =
      Matrix.fromBlocks P B B P := by
    have hdeg : ∀ i : Fin 4, (cycleGraph 4).degree i = 2 :=
      fun i ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
    have hadj : ∀ x y : Fin 2 ⊕ Fin 2, (cycleGraph 4).Adj
        (cycleFourSplitEquiv x) (cycleFourSplitEquiv y) ↔ x.isLeft ≠ y.isLeft := by
      intro x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        rw [SimpleGraph.cycleGraph_adj'] <;> decide
    refine Matrix.ext fun x y ↦ ?_; rcases x with i | i <;> rcases y with j | j <;>
      simp [Q, P, B, hadj, degMatrix, hdeg, map_ofNat] <;>
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply] <;> ring
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R[X] := Matrix.fromBlocks 1 1 0 1
  let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R[X] := Matrix.fromBlocks 1 (-1) 0 1
  have hLU : L * Matrix.fromBlocks P B B P * U = Matrix.fromBlocks (P + B) 0 B (P - B) := by
    simp only [L, U, Matrix.fromBlocks_multiply]; refine Matrix.ext fun x y ↦ ?_
    rcases x with i | i <;> rcases y with j | j <;> simp [sub_eq_add_neg] <;> ring
  have hdet := congrArg Matrix.det hLU
  simp only [Matrix.det_mul, L, U, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    mul_one, Matrix.det_fromBlocks_zero₁₂] at hdet
  rw [← Matrix.det_reindex_self cycleFourSplitEquiv.symm, hQ, hdet,
    Matrix.det_fin_two, Matrix.det_fin_two]; simp [P, B]; ring

/-- Explicit non-backtracking characteristic polynomial on `cycleGraph 4`. -/
theorem charpoly_nonBacktrackingMatrix_cycleGraph_four (R : Type*) [CommRing R] :
    ((cycleGraph 4).nonBacktrackingMatrix R).charpoly = (Polynomial.X ^ 4 - 1) ^ 2 := by
  have hcard : Fintype.card (Fin 4) = Fintype.card (cycleGraph 4).edgeSet := by
    have h2 : 2 * #(cycleGraph 4).edgeFinset = 8 := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      simp [fun i ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)]
    rw [SimpleGraph.card_edgeSet, Fintype.card_fin]; omega
  rw [charpoly_nonBacktrackingMatrix_eq_charpoly_bassMatrix_of_card_eq _ R hcard,
    charpoly_bassMatrix_cycleGraph_four]

/-- On `K₂ = completeGraph (Fin 2)`, the non-backtracking matrix vanishes identically. -/
theorem nonBacktrackingMatrix_completeGraph_fin_two (R : Type*) [Zero R] [One R] :
    (completeGraph (Fin 2)).nonBacktrackingMatrix R = 0 := by
  ext d d'; simp only [nonBacktrackingMatrix_apply, Matrix.zero_apply]
  split_ifs with h <;> first
    | (exfalso; have := d.fst_ne_snd; have := d'.fst_ne_snd; omega) | rfl

/-- Explicit non-backtracking characteristic polynomial on `completeGraph (Fin 2)`. -/
theorem charpoly_nonBacktrackingMatrix_completeGraph_fin_two (R : Type*) [CommRing R] :
    ((completeGraph (Fin 2)).nonBacktrackingMatrix R).charpoly = Polynomial.X ^ 2 := by
  rw [nonBacktrackingMatrix_completeGraph_fin_two, Matrix.charpoly_zero,
    SimpleGraph.dart_card_eq_twice_card_edges,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; norm_num

/-- Explicit Bass characteristic polynomial on `completeGraph (Fin 2)` (`|V| = 2 ≠ 1 = |E|`). -/
theorem charpoly_bassMatrix_completeGraph_fin_two (R : Type*) [CommRing R] :
    ((completeGraph (Fin 2)).bassMatrix R).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) := by
  rw [charpoly_bassMatrix_eq_det_quadratic, show (Polynomial.X : R[X]) ^ 2 •
      (1 : Matrix (Fin 2) (Fin 2) R[X]) -
      (Polynomial.X : R[X]) • ((completeGraph (Fin 2)).adjMatrix R).map Polynomial.C +
      (((completeGraph (Fin 2)).degMatrix R).map Polynomial.C - 1) =
      Matrix.of fun i j ↦ if i = j then (Polynomial.X : R[X]) ^ 2 else -Polynomial.X by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [degMatrix, hij, map_one],
    Matrix.det_fin_two]
  simp; ring

/-- Non-vacuous spectral witness: `Complex.I ∈ spectrum ℂ B` and `spectrum ℂ B^*` on `C₄`. -/
theorem complexI_mem_spectrum_bassMatrix_cycleGraph_four :
    Complex.I ∈ spectrum ℂ ((cycleGraph 4).nonBacktrackingMatrix ℂ) ∧
      Complex.I ∈ spectrum ℂ ((cycleGraph 4).bassMatrix ℂ) := by
  have hmem : Complex.I ∈ spectrum ℂ ((cycleGraph 4).nonBacktrackingMatrix ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_nonBacktrackingMatrix_cycleGraph_four]
    simp [Polynomial.IsRoot]
  exact ⟨hmem, (cycleGraph 4).mem_spectrum_bassMatrix_of_mem_spectrum_nonBacktrackingMatrix hmem
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)⟩

end Witnesses

end SimpleGraph
