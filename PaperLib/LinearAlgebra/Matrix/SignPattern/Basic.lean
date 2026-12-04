module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Sign Patterns, Qualitative Classes, Eigenvalue Frequency, and Inertia

This module develops the foundational API for square sign patterns over `SignType`, their
qualitative classes of real matrices, signature similarity and sign-pattern equivalence,
combinatorial and graph-theoretic structure (zero diagonal, combinatorial symmetry,
irreducibility, associated simple graph, edge signs, trees, and tridiagonal patterns),
sign-nonsingularity, and real-matrix spectral invariants (complex root multiset, real and
nonreal eigenvalue counts, inertia, eigenvalue-frequency consistency, unique inertia, repeated
real eigenvalues, and extremal real/nonreal eigenvalue counts).

## Main declarations

- `PaperLib.Matrix.SignPattern`: square matrices over `SignType` (`Matrix ι ι SignType`).
- `PaperLib.Matrix.SignPattern.qualitativeClass`, `PaperLib.Matrix.SignPattern.toRealMatrix`,
  `PaperLib.Matrix.SignPattern.convex_qualitativeClass`,
  `PaperLib.Matrix.SignPattern.isPreconnected_qualitativeClass`,
  `PaperLib.Matrix.SignPattern.isConnected_qualitativeClass`: qualitative class of a sign
  pattern, canonical realization, convexity, and connectedness.
- `PaperLib.Matrix.SignPattern.sigDiag`, `PaperLib.Matrix.SignPattern.sigSim`,
  `PaperLib.Matrix.sigSimReal`, `PaperLib.Matrix.SignPattern.EquivStep`,
  `PaperLib.Matrix.SignPattern.Equiv`: signature similarity and sign-pattern equivalence.
- `PaperLib.Matrix.SignPattern.IsZeroDiag`,
  `PaperLib.Matrix.SignPattern.IsCombinatoriallySymmetric`,
  `PaperLib.Matrix.SignPattern.IsIrreducible`, `PaperLib.Matrix.SignPattern.graph`,
  `PaperLib.Matrix.SignPattern.edgeSign`, `PaperLib.Matrix.SignPattern.IsTree`,
  `PaperLib.Matrix.SignPattern.IsTridiagonal`,
  `PaperLib.Matrix.SignPattern.isIrreducible_iff_graph_connected`,
  `PaperLib.Matrix.SignPattern.isTridiagonal_and_isIrreducible_iff_of_isZeroDiag`,
  `PaperLib.Matrix.SignPattern.isTree_of_isZeroDiag_isTridiagonal_isIrreducible`: combinatorial
  structure of sign patterns.
- `PaperLib.Matrix.SignPattern.IsSignNonsingular`, `PaperLib.Matrix.SignPattern.IsSignSingular`,
  `PaperLib.Matrix.SignPattern.AllowsSingularity`: qualitative singularity predicates.
- `PaperLib.Matrix.complexRoots`, `PaperLib.Matrix.realEigCount`,
  `PaperLib.Matrix.nonrealEigCount`, `PaperLib.Matrix.eigFreq`,
  `PaperLib.Matrix.posRealPartEigCount`, `PaperLib.Matrix.negRealPartEigCount`,
  `PaperLib.Matrix.zeroRealPartEigCount`, `PaperLib.Matrix.spectralInertia`: eigenvalue frequency
  and inertia of a real square matrix.
- `PaperLib.Matrix.SignPattern.IsKConsistent`, `PaperLib.Matrix.SignPattern.IsConsistent`,
  `PaperLib.Matrix.SignPattern.RequiresUniqueInertia`,
  `PaperLib.Matrix.SignPattern.AllowsRepeatedRealEig`, `PaperLib.Matrix.SignPattern.maxRealEig`,
  `PaperLib.Matrix.SignPattern.maxNonrealEig`: spectral consistency and inertia predicates for sign
  patterns.
- Concrete `Fin 2` witnesses `PaperLib.Matrix.SignPattern.pSym2`,
  `PaperLib.Matrix.SignPattern.pSkew2`, and `PaperLib.Matrix.SignPattern.pNoncons2`.

## References

- Richard A. Brualdi and Bryan L. Shader, *Matrices of Sign-Solvable Linear Systems*, Cambridge
  University Press, 1995, `doi:10.1017/cbo9780511574733`.
- Frank J. Hall and Zhongshan Li, *Sign Pattern Matrices*, in *Handbook of Linear Algebra*,
  Chapman & Hall/CRC, 2006, `doi:10.1201/9781420010572.ch33`.
- Carolyn A. Eschenbach, Frank J. Hall, and Zhongshan Li, *Eigenvalue frequency and consistent
  sign pattern matrices*, Czechoslovak Mathematical Journal (1994),
  `doi:10.21136/cmj.1994.128471`.
-/

public section

open Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-- A square sign pattern indexed by `ι`, represented as a matrix with entries in `SignType`. -/
abbrev SignPattern (ι : Type*) := Matrix ι ι SignType

/-! ### Qualitative classes and matrix closure operations -/

namespace SignPattern

section QualitativeClass

variable {ι : Type*}

/-- The qualitative class `Q(P)` of a sign pattern `P`, consisting of all real matrices whose
entries have the same signs as the corresponding entries of `P`. -/
@[expose]
def qualitativeClass (P : SignPattern ι) : Set (Matrix ι ι ℝ) :=
  {A | ∀ i j, SignType.sign (A i j) = P i j}

theorem qualitativeClass_def (P : SignPattern ι) :
    P.qualitativeClass = {A | ∀ i j, SignType.sign (A i j) = P i j} := rfl

@[grind =]
theorem mem_qualitativeClass_iff {P : SignPattern ι} {A : Matrix ι ι ℝ} :
    A ∈ P.qualitativeClass ↔ ∀ i j, SignType.sign (A i j) = P i j := Iff.rfl

/-- The canonical real matrix realization of a sign pattern `P`, mapping `0 ↦ 0`, `1 ↦ 1`, and
`-1 ↦ -1`. -/
def toRealMatrix (P : SignPattern ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (P i j : ℝ)

theorem toRealMatrix_def (P : SignPattern ι) :
    P.toRealMatrix = Matrix.of fun i j ↦ (P i j : ℝ) := by rfl

@[grind =]
theorem toRealMatrix_apply (P : SignPattern ι) (i j : ι) :
    P.toRealMatrix i j = (P i j : ℝ) := by rfl

/-- The canonical real realization `P.toRealMatrix` lies in the qualitative class `Q(P)`. -/
theorem toRealMatrix_mem_qualitativeClass (P : SignPattern ι) :
    P.toRealMatrix ∈ P.qualitativeClass := fun i j ↦ by
  rw [toRealMatrix_apply]; cases P i j <;> simp

/-- Every sign pattern has a nonempty qualitative class. -/
theorem qualitativeClass_nonempty (P : SignPattern ι) : P.qualitativeClass.Nonempty :=
  ⟨P.toRealMatrix, P.toRealMatrix_mem_qualitativeClass⟩

/-- Scaling by a positive real number preserves membership in a qualitative class. -/
theorem smul_mem_qualitativeClass {P : SignPattern ι} {A : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) (hA : A ∈ P.qualitativeClass) : c • A ∈ P.qualitativeClass := fun i j ↦ by
  rw [Matrix.smul_apply, smul_eq_mul, sign_mul, sign_pos hc, one_mul, hA i j]

/-- Negating a matrix in `Q(P)` yields a matrix in `Q(-P)`. -/
theorem neg_mem_qualitativeClass_neg {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (hA : A ∈ P.qualitativeClass) : -A ∈ SignPattern.qualitativeClass (-P) := fun i j ↦ by
  rw [Matrix.neg_apply, Matrix.neg_apply, Left.sign_neg, hA i j]

/-- Transposing a matrix in `Q(P)` yields a matrix in `Q(Pᵀ)`. -/
theorem transpose_mem_qualitativeClass_transpose {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (hA : A ∈ P.qualitativeClass) : Aᵀ ∈ SignPattern.qualitativeClass Pᵀ :=
  fun i j ↦ hA j i

/-- Taking a submatrix preserves qualitative-class membership. -/
theorem submatrix_mem_qualitativeClass {κ : Type*} {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (f g : κ → ι) (hA : A ∈ P.qualitativeClass) :
    A.submatrix f g ∈ SignPattern.qualitativeClass (P.submatrix f g) :=
  fun i j ↦ hA (f i) (g j)

/-- Taking a principal submatrix preserves qualitative-class membership. -/
theorem submatrix_self_mem_qualitativeClass {κ : Type*} {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (e : κ → ι) (hA : A ∈ P.qualitativeClass) :
    A.submatrix e e ∈ SignPattern.qualitativeClass (P.submatrix e e) :=
  submatrix_mem_qualitativeClass e e hA

/-- The qualitative class of any sign pattern is convex in `Matrix ι ι ℝ`. -/
theorem convex_qualitativeClass (P : SignPattern ι) : Convex ℝ P.qualitativeClass := by
  intro A hA B hB a b ha hb hab i j
  have hAi := hA i j
  have hBi := hB i j
  rcases SignType.trichotomy (P i j) with h | h | h
  · rw [h, sign_eq_neg_one_iff] at hAi hBi ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hBi
    · nlinarith
  · rw [h, sign_eq_zero_iff] at hAi hBi ⊢
    simp [hAi, hBi]
  · rw [h, sign_eq_one_iff] at hAi hBi ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hBi
    · nlinarith

/-- The qualitative class of any sign pattern is preconnected. -/
theorem isPreconnected_qualitativeClass (P : SignPattern ι) :
    IsPreconnected P.qualitativeClass :=
  P.convex_qualitativeClass.isPreconnected

/-- The qualitative class of any sign pattern is connected. -/
theorem isConnected_qualitativeClass (P : SignPattern ι) :
    IsConnected P.qualitativeClass :=
  P.convex_qualitativeClass.isConnected P.qualitativeClass_nonempty

end QualitativeClass

/-! ### Signature similarity and sign-pattern equivalence -/

section Signature

variable {ι : Type*}

/-- The diagonal signature entries `±1` in `SignType` associated with a Boolean assignment `s`. -/
def sigDiag (s : ι → Bool) (i : ι) : SignType := if s i then 1 else -1

theorem sigDiag_def (s : ι → Bool) (i : ι) : sigDiag s i = if s i then 1 else -1 := by rfl

@[grind =]
theorem sigDiag_apply (s : ι → Bool) (i : ι) : sigDiag s i = if s i then 1 else -1 := by rfl

/-- Each diagonal signature entry squares to `1`. -/
@[grind =]
theorem sigDiag_mul_self (s : ι → Bool) (i : ι) : sigDiag s i * sigDiag s i = 1 := by
  rw [sigDiag_apply]; cases s i <;> simp

/-- Every diagonal signature entry is nonzero. -/
theorem sigDiag_ne_zero (s : ι → Bool) (i : ι) : sigDiag s i ≠ 0 := by
  rw [sigDiag_apply]; cases s i <;> simp

/-- Signature similarity of a sign pattern `P` by a Boolean diagonal sign vector `s`. -/
def sigSim (s : ι → Bool) (P : SignPattern ι) : SignPattern ι :=
  Matrix.of fun i j ↦ sigDiag s i * P i j * sigDiag s j

theorem sigSim_def (s : ι → Bool) (P : SignPattern ι) :
    sigSim s P = Matrix.of fun i j ↦ sigDiag s i * P i j * sigDiag s j := by rfl

@[grind =]
theorem sigSim_apply (s : ι → Bool) (P : SignPattern ι) (i j : ι) :
    sigSim s P i j = sigDiag s i * P i j * sigDiag s j := by rfl

/-- Applying the same signature similarity twice recovers the original sign pattern. -/
@[simp]
theorem sigSim_sigSim (s : ι → Bool) (P : SignPattern ι) : sigSim s (sigSim s P) = P := by
  ext i j; simp only [sigSim_apply, sigDiag_apply]; cases s i <;> cases s j <;> simp

end Signature

end SignPattern

section SigSimReal

variable {ι : Type*}

/-- Signature similarity of a real matrix `A` by the diagonal matrix with entries `±1` given
by `s`. -/
def sigSimReal (s : ι → Bool) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (if s i then (1 : ℝ) else -1) * A i j * (if s j then (1 : ℝ) else -1)

theorem sigSimReal_def (s : ι → Bool) (A : Matrix ι ι ℝ) :
    sigSimReal s A = Matrix.of fun i j ↦
      (if s i then (1 : ℝ) else -1) * A i j * (if s j then (1 : ℝ) else -1) := by rfl

@[grind =]
theorem sigSimReal_apply (s : ι → Bool) (A : Matrix ι ι ℝ) (i j : ι) :
    sigSimReal s A i j =
      (if s i then (1 : ℝ) else -1) * A i j * (if s j then (1 : ℝ) else -1) := by rfl

/-- Applying the same real signature similarity twice recovers the original matrix. -/
@[simp]
theorem sigSimReal_sigSimReal (s : ι → Bool) (A : Matrix ι ι ℝ) :
    sigSimReal s (sigSimReal s A) = A := by
  ext i j; simp only [sigSimReal_apply]; cases s i <;> cases s j <;> simp

/-- Signature similarity on a real matrix matches signature similarity on its sign pattern. -/
theorem SignPattern.sigSimReal_mem_qualitativeClass {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (s : ι → Bool) (hA : A ∈ P.qualitativeClass) :
    sigSimReal s A ∈ (P.sigSim s).qualitativeClass := fun i j ↦ by
  rw [sigSimReal_apply, SignPattern.sigSim_apply, SignPattern.sigDiag_apply,
    SignPattern.sigDiag_apply, sign_mul, sign_mul, hA i j]
  cases s i <;> cases s j <;> simp

/-- On a finite index type, real signature similarity equals conjugation by the involutive
diagonal sign matrix `diagonal (fun i ↦ if s i then 1 else -1)`. -/
theorem sigSimReal_eq_diagonal_mul [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (A : Matrix ι ι ℝ) :
    sigSimReal s A =
      diagonal (fun i ↦ if s i then (1 : ℝ) else -1) * A *
        diagonal (fun i ↦ if s i then (1 : ℝ) else -1) := by
  ext i j; simp [sigSimReal_apply, diagonal_mul, mul_diagonal]

/-- The diagonal signature matrix is an involution (`D * D = 1`). -/
theorem diagonal_sig_mul_self [Fintype ι] [DecidableEq ι] (s : ι → Bool) :
    diagonal (fun i ↦ if s i then (1 : ℝ) else -1) *
      diagonal (fun i ↦ if s i then (1 : ℝ) else -1) = 1 := by
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq, one_apply_eq]; cases s i <;> simp
  · simp [hij]

/-- Signature similarity preserves the characteristic polynomial of a real square matrix. -/
@[simp]
theorem charpoly_sigSimReal [Fintype ι] [DecidableEq ι] (s : ι → Bool) (A : Matrix ι ι ℝ) :
    (sigSimReal s A).charpoly = A.charpoly := by
  rw [sigSimReal_eq_diagonal_mul, charpoly_mul_comm, ← mul_assoc, diagonal_sig_mul_self, one_mul]

/-- Permutation similarity preserves the characteristic polynomial of a square matrix. -/
theorem charpoly_submatrix_perm {R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (A : Matrix ι ι R) :
    (A.submatrix σ σ).charpoly = A.charpoly := by
  simpa [reindex_apply] using charpoly_reindex σ.symm A

end SigSimReal

namespace SignPattern

section Equiv

variable {ι : Type*}

/-- Elementary equivalence moves on sign patterns: permutation similarity, signature similarity,
negation, and transposition. -/
inductive EquivStep {ι : Type*} : SignPattern ι → SignPattern ι → Prop
  /-- Simultaneous row and column permutation. -/
  | perm (σ : Equiv.Perm ι) (P : SignPattern ι) : EquivStep P (P.submatrix σ σ)
  /-- Signature similarity by a diagonal `±1` matrix. -/
  | sig (s : ι → Bool) (P : SignPattern ι) : EquivStep P (P.sigSim s)
  /-- Entrywise negation. -/
  | neg (P : SignPattern ι) : EquivStep P (-P)
  /-- Matrix transposition. -/
  | transpose (P : SignPattern ι) : EquivStep P Pᵀ

/-- Equivalence of sign patterns generated by permutation similarity, signature similarity,
negation, and transposition. -/
def Equiv {ι : Type*} : SignPattern ι → SignPattern ι → Prop :=
  Relation.EqvGen EquivStep

theorem equiv_def {P Q : SignPattern ι} : Equiv P Q ↔ Relation.EqvGen EquivStep P Q := Iff.rfl

/-- Sign-pattern equivalence is reflexive. -/
theorem Equiv.refl (P : SignPattern ι) : Equiv P P := Relation.EqvGen.refl P

/-- Sign-pattern equivalence is symmetric. -/
theorem Equiv.symm {P Q : SignPattern ι} (h : Equiv P Q) : Equiv Q P :=
  Relation.EqvGen.symm P Q h

/-- Sign-pattern equivalence is transitive. -/
theorem Equiv.trans {P Q R : SignPattern ι} (h₁ : Equiv P Q) (h₂ : Equiv Q R) : Equiv P R :=
  Relation.EqvGen.trans P Q R h₁ h₂

/-- Permutation-similar sign patterns are equivalent. -/
theorem Equiv.of_perm (σ : Equiv.Perm ι) (P : SignPattern ι) : Equiv P (P.submatrix σ σ) :=
  Relation.EqvGen.rel _ _ (EquivStep.perm σ P)

/-- Signature-similar sign patterns are equivalent. -/
theorem Equiv.of_sig (s : ι → Bool) (P : SignPattern ι) : Equiv P (P.sigSim s) :=
  Relation.EqvGen.rel _ _ (EquivStep.sig s P)

/-- A sign pattern is equivalent to its negation. -/
theorem Equiv.of_neg (P : SignPattern ι) : Equiv P (-P) :=
  Relation.EqvGen.rel _ _ (EquivStep.neg P)

/-- A sign pattern is equivalent to its transpose. -/
theorem Equiv.of_transpose (P : SignPattern ι) : Equiv P Pᵀ :=
  Relation.EqvGen.rel _ _ (EquivStep.transpose P)

end Equiv

/-! ### Structural and combinatorial predicates -/

section Structure

variable {ι : Type*}

/-- A sign pattern has zero diagonal if every diagonal entry is `0`. -/
def IsZeroDiag (P : SignPattern ι) : Prop := ∀ i, P i i = 0

theorem isZeroDiag_def (P : SignPattern ι) : P.IsZeroDiag ↔ ∀ i, P i i = 0 := Iff.rfl

@[grind =]
theorem isZeroDiag_iff (P : SignPattern ι) : P.IsZeroDiag ↔ ∀ i, P i i = 0 := Iff.rfl

/-- A sign pattern is combinatorially symmetric if `P i j ≠ 0 ↔ P j i ≠ 0` for all `i, j`. -/
def IsCombinatoriallySymmetric (P : SignPattern ι) : Prop := ∀ i j, P i j ≠ 0 ↔ P j i ≠ 0

theorem isCombinatoriallySymmetric_def (P : SignPattern ι) :
    P.IsCombinatoriallySymmetric ↔ ∀ i j, P i j ≠ 0 ↔ P j i ≠ 0 := Iff.rfl

@[grind =]
theorem isCombinatoriallySymmetric_iff (P : SignPattern ι) :
    P.IsCombinatoriallySymmetric ↔ ∀ i j, P i j ≠ 0 ↔ P j i ≠ 0 := Iff.rfl

/-- A sign pattern is irreducible if its directed support graph is strongly connected, i.e.
every pair of indices is joined by a finite directed walk of nonzero entries. -/
def IsIrreducible (P : SignPattern ι) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun u v ↦ P u v ≠ 0) i j

theorem isIrreducible_def (P : SignPattern ι) :
    P.IsIrreducible ↔ ∀ i j, Relation.ReflTransGen (fun u v ↦ P u v ≠ 0) i j := Iff.rfl

@[grind =]
theorem isIrreducible_iff (P : SignPattern ι) :
    P.IsIrreducible ↔ ∀ i j, Relation.ReflTransGen (fun u v ↦ P u v ≠ 0) i j := Iff.rfl

/-- The undirected simple graph associated with a sign pattern `P`, with an edge between distinct
vertices `u` and `v` whenever both `P u v ≠ 0` and `P v u ≠ 0`. -/
def graph (P : SignPattern ι) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem graph_def (P : SignPattern ι) :
    P.graph = {
      Adj := fun u v ↦ u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩
    } := by rfl

@[simp, grind =]
theorem graph_adj (P : SignPattern ι) (u v : ι) :
    P.graph.Adj u v ↔ u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0 := Iff.rfl

/-- Adjacency in `P.graph` is decidable whenever vertex equality on `ι` is decidable. -/
instance instDecidableRelGraphAdj [DecidableEq ι] (P : SignPattern ι) :
    DecidableRel P.graph.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ P u v ≠ 0 ∧ P v u ≠ 0) (P.graph_adj u v).symm

/-- For a combinatorially symmetric sign pattern, adjacency in `P.graph` simplifies to
`u ≠ v ∧ P u v ≠ 0`. -/
theorem graph_adj_of_isCombinatoriallySymmetric {P : SignPattern ι}
    (hsym : P.IsCombinatoriallySymmetric) (u v : ι) :
    P.graph.Adj u v ↔ u ≠ v ∧ P u v ≠ 0 := by
  simp [graph_adj, hsym u v]

/-- The product `P u v * P v u` encoding the sign of a 2-cycle or undirected edge `{u, v}`. -/
def edgeSign (P : SignPattern ι) (u v : ι) : SignType := P u v * P v u

theorem edgeSign_def (P : SignPattern ι) (u v : ι) : P.edgeSign u v = P u v * P v u := by rfl

@[grind =]
theorem edgeSign_apply (P : SignPattern ι) (u v : ι) : P.edgeSign u v = P u v * P v u := by rfl

/-- `edgeSign` is symmetric in its two vertex arguments. -/
theorem edgeSign_comm (P : SignPattern ι) (u v : ι) : P.edgeSign u v = P.edgeSign v u :=
  mul_comm (P u v) (P v u)

/-- For a zero-diagonal sign pattern, `edgeSign P u v ≠ 0` holds if and only if `u` and `v` are
adjacent in `P.graph`. -/
theorem edgeSign_ne_zero_iff_graph_adj {P : SignPattern ι} (hzd : P.IsZeroDiag) (u v : ι) :
    P.edgeSign u v ≠ 0 ↔ P.graph.Adj u v := by
  rw [edgeSign_apply, mul_ne_zero_iff, graph_adj]
  exact ⟨fun ⟨huv, hvu⟩ ↦ ⟨fun h ↦ huv (h ▸ hzd u), huv, hvu⟩, fun ⟨_, huv, hvu⟩ ↦ ⟨huv, hvu⟩⟩

/-- A sign pattern is a tree sign pattern if it is combinatorially symmetric and its associated
simple graph `P.graph` is a tree. -/
def IsTree (P : SignPattern ι) : Prop := P.IsCombinatoriallySymmetric ∧ P.graph.IsTree

theorem isTree_def (P : SignPattern ι) :
    P.IsTree ↔ P.IsCombinatoriallySymmetric ∧ P.graph.IsTree := Iff.rfl

@[grind =]
theorem isTree_iff (P : SignPattern ι) :
    P.IsTree ↔ P.IsCombinatoriallySymmetric ∧ P.graph.IsTree := Iff.rfl

/-- A sign pattern on `Fin n` is tridiagonal if every nonzero entry lies on the main diagonal,
superdiagonal, or subdiagonal. -/
def IsTridiagonal {n : ℕ} (P : SignPattern (Fin n)) : Prop :=
  ∀ i j : Fin n, P i j ≠ 0 → i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i = j

theorem isTridiagonal_def {n : ℕ} (P : SignPattern (Fin n)) :
    P.IsTridiagonal ↔
      ∀ i j : Fin n, P i j ≠ 0 → i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i = j := Iff.rfl

@[grind =]
theorem isTridiagonal_iff {n : ℕ} (P : SignPattern (Fin n)) :
    P.IsTridiagonal ↔
      ∀ i j : Fin n, P i j ≠ 0 → i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ i = j := Iff.rfl

/-- On a nonempty index type, a combinatorially symmetric sign pattern is irreducible if and only
if its associated simple graph is connected. -/
theorem isIrreducible_iff_graph_connected [Nonempty ι] {P : SignPattern ι}
    (hsym : P.IsCombinatoriallySymmetric) :
    P.IsIrreducible ↔ P.graph.Connected := by
  rw [isIrreducible_iff, SimpleGraph.connected_iff]
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_, ‹Nonempty ι›⟩, fun h u v ↦ ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    induction h u v with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact Relation.ReflTransGen.tail ih
          ((graph_adj_of_isCombinatoriallySymmetric hsym b c).mpr ⟨hne, hbc⟩)
  · have hreach : P.graph.Reachable u v := h.1 u v
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    exact Relation.ReflTransGen.mono (fun a b hab ↦ (graph_adj P a b).mp hab |>.2.1) u v hreach

private lemma reflTransGen_tridiag_le_of_missing_step {n : ℕ} {P : SignPattern (Fin n)}
    (htri : P.IsTridiagonal) {i j : Fin n} (hij_step : i.val + 1 = j.val) (hzero : P i j = 0)
    (u v : Fin n) (h : Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) u v) (hu : u.val ≤ i.val) :
    v.val ≤ i.val := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    rcases htri b c hbc with hstep | hstep | rfl
    · by_cases hbi : b.val = i.val
      · obtain rfl : b = i := Fin.ext hbi
        obtain rfl : c = j := Fin.ext (by omega)
        exact (hbc hzero).elim
      · omega
    · omega
    · exact ih

private lemma reflTransGen_tridiag_ge_of_missing_step {n : ℕ} {P : SignPattern (Fin n)}
    (htri : P.IsTridiagonal) {i j : Fin n} (hij_step : j.val + 1 = i.val) (hzero : P i j = 0)
    (u v : Fin n) (h : Relation.ReflTransGen (fun a b ↦ P a b ≠ 0) u v) (hu : i.val ≤ u.val) :
    i.val ≤ v.val := by
  induction h with
  | refl => exact hu
  | @tail b c _ hbc ih =>
    rcases htri b c hbc with hstep | hstep | rfl
    · omega
    · by_cases hbi : b.val = i.val
      · obtain rfl : b = i := Fin.ext hbi
        obtain rfl : c = j := Fin.ext (by omega)
        exact (hbc hzero).elim
      · omega
    · exact ih

/-- A zero-diagonal sign pattern on `Fin n` is both tridiagonal and irreducible if and only if
its nonzero entries are precisely the superdiagonal and subdiagonal entries. -/
theorem isTridiagonal_and_isIrreducible_iff_of_isZeroDiag {n : ℕ} {P : SignPattern (Fin n)}
    (hzd : P.IsZeroDiag) :
    P.IsTridiagonal ∧ P.IsIrreducible ↔
      ∀ i j : Fin n, P i j ≠ 0 ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  constructor
  · rintro ⟨htri, hirr⟩ i j
    refine ⟨fun hij ↦ ?_, ?_⟩
    · rcases htri i j hij with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (hij (hzd i)).elim
    · rintro (h | h) hzero
      · have hle := reflTransGen_tridiag_le_of_missing_step htri h hzero i j (hirr i j) le_rfl
        omega
      · have hge := reflTransGen_tridiag_ge_of_missing_step htri h hzero i j (hirr i j) le_rfl
        omega
  · intro hiff
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · exact ((hiff i j).mp hij).elim Or.inl (Or.inr ∘ Or.inl)
    · have hpath : (SimpleGraph.pathGraph n).Reachable i j :=
        SimpleGraph.preconnected_pathGraph n i j
      rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
      exact Relation.ReflTransGen.mono
        (fun a b hab ↦ (hiff a b).mpr (SimpleGraph.pathGraph_adj.mp hab)) i j hpath

/-- Every zero-diagonal irreducible tridiagonal sign pattern on `Fin n` is combinatorially
symmetric. -/
theorem isCombinatoriallySymmetric_of_isZeroDiag_isTridiagonal_isIrreducible {n : ℕ}
    {P : SignPattern (Fin n)} (hzd : P.IsZeroDiag) (htri : P.IsTridiagonal)
    (hirr : P.IsIrreducible) : P.IsCombinatoriallySymmetric := by
  have hiff := (isTridiagonal_and_isIrreducible_iff_of_isZeroDiag hzd).mp ⟨htri, hirr⟩
  intro i j; rw [hiff i j, hiff j i, or_comm]

/-- The simple graph of a zero-diagonal irreducible tridiagonal sign pattern on `Fin n` is the
path graph `SimpleGraph.pathGraph n`. -/
theorem graph_eq_pathGraph_of_isZeroDiag_isTridiagonal_isIrreducible {n : ℕ}
    {P : SignPattern (Fin n)} (hzd : P.IsZeroDiag) (htri : P.IsTridiagonal)
    (hirr : P.IsIrreducible) : P.graph = SimpleGraph.pathGraph n := by
  have hiff := (isTridiagonal_and_isIrreducible_iff_of_isZeroDiag hzd).mp ⟨htri, hirr⟩
  ext u v
  rw [graph_adj, SimpleGraph.pathGraph_adj, hiff u v, hiff v u]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨fun heq ↦ by subst heq; omega, h, h.symm⟩⟩

/-- Every zero-diagonal irreducible tridiagonal sign pattern on `Fin n` with `0 < n` is a tree
sign pattern. -/
theorem isTree_of_isZeroDiag_isTridiagonal_isIrreducible {n : ℕ} (hn : 0 < n)
    {P : SignPattern (Fin n)} (hzd : P.IsZeroDiag) (htri : P.IsTridiagonal)
    (hirr : P.IsIrreducible) : P.IsTree := by
  refine ⟨isCombinatoriallySymmetric_of_isZeroDiag_isTridiagonal_isIrreducible hzd htri hirr, ?_⟩
  rw [graph_eq_pathGraph_of_isZeroDiag_isTridiagonal_isIrreducible hzd htri hirr]
  exact SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)

end Structure

/-! ### Qualitative singularity predicates -/

section Singularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign pattern `P` is sign-nonsingular if every real matrix in `Q(P)` has nonzero
determinant. -/
def IsSignNonsingular (P : SignPattern ι) : Prop := ∀ A ∈ P.qualitativeClass, A.det ≠ 0

theorem isSignNonsingular_def (P : SignPattern ι) :
    P.IsSignNonsingular ↔ ∀ A ∈ P.qualitativeClass, A.det ≠ 0 := Iff.rfl

@[grind =]
theorem isSignNonsingular_iff (P : SignPattern ι) :
    P.IsSignNonsingular ↔ ∀ A ∈ P.qualitativeClass, A.det ≠ 0 := Iff.rfl

/-- A sign pattern `P` is sign-singular if every real matrix in `Q(P)` has zero determinant. -/
def IsSignSingular (P : SignPattern ι) : Prop := ∀ A ∈ P.qualitativeClass, A.det = 0

theorem isSignSingular_def (P : SignPattern ι) :
    P.IsSignSingular ↔ ∀ A ∈ P.qualitativeClass, A.det = 0 := Iff.rfl

@[grind =]
theorem isSignSingular_iff (P : SignPattern ι) :
    P.IsSignSingular ↔ ∀ A ∈ P.qualitativeClass, A.det = 0 := Iff.rfl

/-- A sign pattern `P` allows singularity if some real matrix in `Q(P)` has zero determinant. -/
def AllowsSingularity (P : SignPattern ι) : Prop := ∃ A ∈ P.qualitativeClass, A.det = 0

theorem allowsSingularity_def (P : SignPattern ι) :
    P.AllowsSingularity ↔ ∃ A ∈ P.qualitativeClass, A.det = 0 := Iff.rfl

@[grind =]
theorem allowsSingularity_iff (P : SignPattern ι) :
    P.AllowsSingularity ↔ ∃ A ∈ P.qualitativeClass, A.det = 0 := Iff.rfl

/-- A sign pattern is sign-nonsingular if and only if it does not allow singularity. -/
theorem isSignNonsingular_iff_not_allowsSingularity (P : SignPattern ι) :
    P.IsSignNonsingular ↔ ¬ P.AllowsSingularity := by
  simp [IsSignNonsingular, AllowsSingularity]

/-- Every sign-singular sign pattern allows singularity. -/
theorem allowsSingularity_of_isSignSingular {P : SignPattern ι} (h : P.IsSignSingular) :
    P.AllowsSingularity :=
  ⟨P.toRealMatrix, P.toRealMatrix_mem_qualitativeClass, h _ P.toRealMatrix_mem_qualitativeClass⟩

end Singularity

end SignPattern

/-! ### Eigenvalue frequency and inertia of real square matrices -/

section SpectralInvariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiset of complex eigenvalues of a real square matrix `A`, defined as the roots of
`A.charpoly` mapped into `ℂ[X]`. -/
noncomputable def complexRoots (A : Matrix ι ι ℝ) : Multiset ℂ :=
  (A.charpoly.map (algebraMap ℝ ℂ)).roots

theorem complexRoots_def (A : Matrix ι ι ℝ) :
    complexRoots A = (A.charpoly.map (algebraMap ℝ ℂ)).roots := by rfl

/-- The number of real eigenvalues of `A` (counted with algebraic multiplicity). -/
noncomputable def realEigCount (A : Matrix ι ι ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _) (complexRoots A)

theorem realEigCount_def (A : Matrix ι ι ℝ) :
    realEigCount A =
      @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _) (complexRoots A) := by rfl

/-- The number of strictly nonreal complex eigenvalues of `A` (counted with algebraic
multiplicity). -/
noncomputable def nonrealEigCount (A : Matrix ι ι ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _) (complexRoots A)

theorem nonrealEigCount_def (A : Matrix ι ι ℝ) :
    nonrealEigCount A =
      @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _) (complexRoots A) := by rfl

/-- The eigenvalue frequency pair `(realEigCount A, nonrealEigCount A)` of a real square
matrix `A`. -/
noncomputable def eigFreq (A : Matrix ι ι ℝ) : ℕ × ℕ := (realEigCount A, nonrealEigCount A)

theorem eigFreq_def (A : Matrix ι ι ℝ) : eigFreq A = (realEigCount A, nonrealEigCount A) := by
  rfl

/-- The number of complex eigenvalues of `A` with strictly positive real part. -/
noncomputable def posRealPartEigCount (A : Matrix ι ι ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ 0 < z.re) (Classical.decPred _) (complexRoots A)

theorem posRealPartEigCount_def (A : Matrix ι ι ℝ) :
    posRealPartEigCount A =
      @Multiset.countP ℂ (fun z ↦ 0 < z.re) (Classical.decPred _) (complexRoots A) := by rfl

/-- The number of complex eigenvalues of `A` with strictly negative real part. -/
noncomputable def negRealPartEigCount (A : Matrix ι ι ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ z.re < 0) (Classical.decPred _) (complexRoots A)

theorem negRealPartEigCount_def (A : Matrix ι ι ℝ) :
    negRealPartEigCount A =
      @Multiset.countP ℂ (fun z ↦ z.re < 0) (Classical.decPred _) (complexRoots A) := by rfl

/-- The number of complex eigenvalues of `A` with zero real part (purely imaginary or zero). -/
noncomputable def zeroRealPartEigCount (A : Matrix ι ι ℝ) : ℕ :=
  @Multiset.countP ℂ (fun z ↦ z.re = 0) (Classical.decPred _) (complexRoots A)

theorem zeroRealPartEigCount_def (A : Matrix ι ι ℝ) :
    zeroRealPartEigCount A =
      @Multiset.countP ℂ (fun z ↦ z.re = 0) (Classical.decPred _) (complexRoots A) := by rfl

/-- The inertia triple `(i₊(A), i₋(A), i₀(A))` of a real square matrix `A`, counting eigenvalues
with positive, negative, and zero real parts respectively. -/
noncomputable def spectralInertia (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ :=
  (posRealPartEigCount A, negRealPartEigCount A, zeroRealPartEigCount A)

theorem spectralInertia_def (A : Matrix ι ι ℝ) :
    spectralInertia A =
      (posRealPartEigCount A, negRealPartEigCount A, zeroRealPartEigCount A) := by
  rfl

private lemma countP_eq_of_iff {α : Type*} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p x ↔ q x) :
    @Multiset.countP α p dp s = @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p a ↔ q a := h a (Multiset.mem_cons_self a s)
    rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]
    by_cases hqa : q a
    · rw [ite_eq_left (ha.mpr hqa), ite_eq_left hqa]
    · rw [ite_eq_right (mt ha.mp hqa), ite_eq_right hqa]

private lemma countP_map_eq_of_iff {α β : Type*} (f : α → β) {p : β → Prop} {q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p (f x) ↔ q x) :
    @Multiset.countP β p dp (s.map f) = @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : p (f a) ↔ q a := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, @Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq,
      ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]
    by_cases hqa : q a
    · rw [ite_eq_left (ha.mpr hqa), ite_eq_left hqa]
    · rw [ite_eq_right (mt ha.mp hqa), ite_eq_right hqa]

private lemma countP_pair {α : Type*} (p : α → Prop) (dp : DecidablePred p) (a b : α) :
    @Multiset.countP α p dp {a, b} = (if p a then 1 else 0) + (if p b then 1 else 0) := by
  change @Multiset.countP α p dp (a ::ₘ b ::ₘ 0) = _
  rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dp, Multiset.countP_zero, zero_add]
  ac_rfl

private lemma countP_le_of_imp {α : Type*} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (s : Multiset α)
    (h : ∀ x ∈ s, p x → q x) :
    @Multiset.countP α p dp s ≤ @Multiset.countP α q dq s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h' := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    have ha : p a → q a := h a (Multiset.mem_cons_self a s)
    rw [@Multiset.countP_cons _ _ dp, @Multiset.countP_cons _ _ dq]
    by_cases hp : p a
    · rw [ite_eq_left hp, ite_eq_left (ha hp)]; exact Nat.add_le_add_right h' 1
    · rw [ite_eq_right hp]
      by_cases hq : q a
      · rw [ite_eq_left hq]; exact h'.trans (Nat.le_succ _)
      · rw [ite_eq_right hq]; exact h'

/-- The complex root multiset of an `n × n` real matrix has cardinality `n`. -/
@[simp]
theorem card_complexRoots (A : Matrix ι ι ℝ) : (complexRoots A).card = Fintype.card ι := by
  rw [complexRoots_def, ← Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, charpoly_natDegree_eq_dim]

/-- The real and nonreal eigenvalue counts of a real matrix sum to its dimension. -/
theorem realEigCount_add_nonrealEigCount (A : Matrix ι ι ℝ) :
    realEigCount A + nonrealEigCount A = Fintype.card ι := by
  classical
  rw [realEigCount_def, nonrealEigCount_def]
  have h := Multiset.card_eq_countP_add_countP (p := fun z : ℂ ↦ z.im = 0) (complexRoots A)
  have h1 : @Multiset.countP ℂ (fun z ↦ z.im = 0) (Classical.decPred _) (complexRoots A) =
      Multiset.countP (fun z ↦ z.im = 0) (complexRoots A) :=
    countP_eq_of_iff _ _ _ fun _ _ ↦ Iff.rfl
  have h2 : @Multiset.countP ℂ (fun z ↦ z.im ≠ 0) (Classical.decPred _) (complexRoots A) =
      Multiset.countP (fun z ↦ ¬ z.im = 0) (complexRoots A) :=
    countP_eq_of_iff _ _ _ fun _ _ ↦ Iff.rfl
  rw [h1, h2, ← h, card_complexRoots]

private lemma filter_im_eq_zero_complexRoots (A : Matrix ι ι ℝ) :
    @Multiset.filter ℂ (fun z ↦ z.im = 0) (Classical.decPred _) (complexRoots A) =
      A.charpoly.roots.map (algebraMap ℝ ℂ) := by
  classical
  have hfinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  rw [Multiset.ext]; intro z
  have hfilt :
      Multiset.count z
          (@Multiset.filter ℂ (fun w ↦ w.im = 0) (Classical.decPred _) (complexRoots A))
        = if z.im = 0 then Multiset.count z (complexRoots A) else 0 := by
    convert Multiset.count_filter (p := fun w : ℂ ↦ w.im = 0) (s := complexRoots A) (a := z)
  rw [hfilt]
  by_cases hz : z.im = 0
  · rw [ite_eq_left hz]
    have hz_eq : (algebraMap ℝ ℂ) z.re = z := Complex.ext (by simp) (by simp [hz])
    rw [← hz_eq, complexRoots_def, Polynomial.count_roots,
      Multiset.count_map_eq_count' (algebraMap ℝ ℂ) A.charpoly.roots hfinj z.re,
      Polynomial.count_roots, Polynomial.eq_rootMultiplicity_map hfinj z.re]
  · rw [ite_eq_right hz]; symm
    rw [Multiset.count_eq_zero, Multiset.mem_map]
    rintro ⟨r, _, rfl⟩; exact hz (Complex.ofReal_im r)

/-- The count of real eigenvalues via `complexRoots A` equals the number of roots of `A.charpoly`
over `ℝ`. -/
theorem realEigCount_eq_card_roots (A : Matrix ι ι ℝ) :
    realEigCount A = A.charpoly.roots.card := by
  classical
  rw [realEigCount_def, Multiset.countP_eq_card_filter, filter_im_eq_zero_complexRoots,
    Multiset.card_map]

private lemma complexRoots_conj_eq (A : Matrix ι ι ℝ) :
    (complexRoots A).map (starRingEnd ℂ) = complexRoots A := by
  classical
  have hmap : (A.charpoly.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
      A.charpoly.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1; ext r; simp
  have hcard : (complexRoots A).card = (A.charpoly.map (algebraMap ℝ ℂ)).natDegree := by
    rw [card_complexRoots, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      charpoly_natDegree_eq_dim]
  have hroots := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := A.charpoly.map (algebraMap ℝ ℂ)) (f := starRingEnd ℂ) (starRingEnd ℂ).injective hcard
  rw [hmap] at hroots
  exact hroots

/-- The number of strictly nonreal eigenvalues of any real square matrix is even. -/
theorem even_nonrealEigCount (A : Matrix ι ι ℝ) : Even (nonrealEigCount A) := by
  have h1 : nonrealEigCount A =
      @Multiset.countP ℂ (fun z ↦ 0 < z.im) (Classical.decPred _) (complexRoots A) +
      @Multiset.countP ℂ (fun z ↦ z.im < 0) (Classical.decPred _) (complexRoots A) := by
    rw [nonrealEigCount_def]
    induction complexRoots A using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [@Multiset.countP_cons _ _ (Classical.decPred _),
        @Multiset.countP_cons _ _ (Classical.decPred _),
        @Multiset.countP_cons _ _ (Classical.decPred _)]
      rcases lt_trichotomy z.im 0 with h | h | h
      · rw [ite_eq_left (ne_of_lt h), ite_eq_right (not_lt_of_gt h), ite_eq_left h, ih]; omega
      · rw [ite_eq_right (not_not.mpr h), ite_eq_right (by linarith), ite_eq_right (by linarith),
          ih]; omega
      · rw [ite_eq_left (ne_of_gt h), ite_eq_left h, ite_eq_right (not_lt_of_gt h), ih]; omega
  have hsym :
      @Multiset.countP ℂ (fun z ↦ z.im < 0) (Classical.decPred _) (complexRoots A) =
      @Multiset.countP ℂ (fun z ↦ 0 < z.im) (Classical.decPred _) (complexRoots A) := by
    conv_lhs => rw [← complexRoots_conj_eq A]
    exact countP_map_eq_of_iff (starRingEnd ℂ) _ _ (complexRoots A) fun z _ ↦ by
      simp [Complex.conj_im]
  rw [h1, hsym]
  exact ⟨_, rfl⟩

/-- The three components of the inertia of a real square matrix sum to its dimension. -/
theorem posRealPartEigCount_add_negRealPartEigCount_add_zeroRealPartEigCount
    (A : Matrix ι ι ℝ) :
    posRealPartEigCount A + negRealPartEigCount A + zeroRealPartEigCount A =
      Fintype.card ι := by
  rw [posRealPartEigCount_def, negRealPartEigCount_def, zeroRealPartEigCount_def,
    ← card_complexRoots A]
  induction complexRoots A using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [@Multiset.countP_cons _ _ (Classical.decPred _),
      @Multiset.countP_cons _ _ (Classical.decPred _),
      @Multiset.countP_cons _ _ (Classical.decPred _), Multiset.card_cons]
    rcases lt_trichotomy z.re 0 with h | h | h
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, ite_eq_right (ne_of_lt h)]; omega
    · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left h]; omega
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), ite_eq_right (ne_of_gt h)]; omega

/-- Matrices with equal characteristic polynomials have the same real eigenvalue count. -/
theorem realEigCount_eq_of_charpoly_eq {A B : Matrix ι ι ℝ} (h : A.charpoly = B.charpoly) :
    realEigCount A = realEigCount B := by
  simp only [realEigCount_def, complexRoots_def, h]

/-- Matrices with equal characteristic polynomials have the same nonreal eigenvalue count. -/
theorem nonrealEigCount_eq_of_charpoly_eq {A B : Matrix ι ι ℝ} (h : A.charpoly = B.charpoly) :
    nonrealEigCount A = nonrealEigCount B := by
  simp only [nonrealEigCount_def, complexRoots_def, h]

/-- Matrices with equal characteristic polynomials have the same eigenvalue frequency. -/
theorem eigFreq_eq_of_charpoly_eq {A B : Matrix ι ι ℝ} (h : A.charpoly = B.charpoly) :
    eigFreq A = eigFreq B := by
  rw [eigFreq_def, eigFreq_def, realEigCount_eq_of_charpoly_eq h,
    nonrealEigCount_eq_of_charpoly_eq h]

/-- Matrices with equal characteristic polynomials have the same inertia. -/
theorem spectralInertia_eq_of_charpoly_eq {A B : Matrix ι ι ℝ} (h : A.charpoly = B.charpoly) :
    spectralInertia A = spectralInertia B := by
  simp only [spectralInertia_def, posRealPartEigCount_def, negRealPartEigCount_def,
    zeroRealPartEigCount_def, complexRoots_def, h]

/-- Transposition preserves eigenvalue frequency. -/
@[simp]
theorem eigFreq_transpose (A : Matrix ι ι ℝ) : eigFreq Aᵀ = eigFreq A :=
  eigFreq_eq_of_charpoly_eq A.charpoly_transpose

/-- Transposition preserves inertia. -/
@[simp]
theorem spectralInertia_transpose (A : Matrix ι ι ℝ) : spectralInertia Aᵀ = spectralInertia A :=
  spectralInertia_eq_of_charpoly_eq A.charpoly_transpose

private lemma complexRoots_neg (A : Matrix ι ι ℝ) :
    complexRoots (-A) = (complexRoots A).map (fun z ↦ -z) := by
  rw [complexRoots_def, complexRoots_def, Matrix.charpoly_neg, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one, Polynomial.map_comp,
    Polynomial.map_neg, Polynomial.map_X]
  have hunit : ((-1 : ℂ[X]) ^ Fintype.card ι) = C ((-1 : ℂ) ^ Fintype.card ι) := by simp
  rw [hunit, Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num)), Polynomial.roots_comp_neg_X]

/-- Negation preserves eigenvalue frequency. -/
@[simp]
theorem eigFreq_neg (A : Matrix ι ι ℝ) : eigFreq (-A) = eigFreq A := by
  rw [eigFreq_def, eigFreq_def]
  congr 1
  · rw [realEigCount_def, realEigCount_def, complexRoots_neg]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp
  · rw [nonrealEigCount_def, nonrealEigCount_def, complexRoots_neg]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp

/-- Negating a real square matrix swaps its positive and negative inertia counts and preserves
the zero real part count. -/
@[simp]
theorem spectralInertia_neg (A : Matrix ι ι ℝ) :
    spectralInertia (-A) =
      (negRealPartEigCount A, posRealPartEigCount A, zeroRealPartEigCount A) := by
  rw [spectralInertia_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [posRealPartEigCount_def, negRealPartEigCount_def, complexRoots_neg]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp
  · rw [negRealPartEigCount_def, posRealPartEigCount_def, complexRoots_neg]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp
  · rw [zeroRealPartEigCount_def, zeroRealPartEigCount_def, complexRoots_neg]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp

private lemma charpoly_smul_eq_scaleRoots (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).charpoly = A.charpoly.scaleRoots c := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, charpoly_zero, scaleRoots_zero, charpoly_natDegree_eq_dim]
    rw [A.charpoly_monic.leadingCoeff, one_smul]
  · have hcharmat : (c • A).charmatrix =
        (C c • (1 : Matrix ι ι ℝ[X])) * ((compRingHom (C c⁻¹ * X)).mapMatrix A.charmatrix) := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i
        (fun k _ hki ↦ by simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hki)])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        RingHom.mapMatrix_apply, Matrix.map_apply, coe_compRingHom_apply]
      by_cases hij : i = j
      · subst hij
        rw [charmatrix_apply_eq, charmatrix_apply_eq]
        have hcc : C c * C c⁻¹ = (1 : ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
        simp only [Matrix.smul_apply, smul_eq_mul, sub_comp, X_comp, C_comp, map_mul]
        calc
          X - C c * C (A i i) = (C c * C c⁻¹) * X - C c * C (A i i) := by rw [hcc, one_mul]
          _ = C c * (C c⁻¹ * X - C (A i i)) := by ring
      · rw [charmatrix_apply_ne _ _ _ hij, charmatrix_apply_ne _ _ _ hij]
        simp only [Matrix.smul_apply, smul_eq_mul, neg_comp, C_comp, map_mul]; ring
    have hdet : (c • A).charpoly = C (c ^ Fintype.card ι) * A.charpoly.comp (C c⁻¹ * X) := by
      have hmap_det : (((compRingHom (C c⁻¹ * X)).mapMatrix A.charmatrix).det) =
          A.charpoly.comp (C c⁻¹ * X) := by
        rw [← RingHom.map_det, charpoly, coe_compRingHom_apply]
      rw [charpoly, hcharmat, det_mul, det_smul, det_one, mul_one, hmap_det, map_pow]
    ext k
    rw [hdet, coeff_C_mul, Polynomial.coeff_scaleRoots, A.charpoly_natDegree_eq_dim]
    have hcomp_coeff : (A.charpoly.comp (C c⁻¹ * X)).coeff k = A.charpoly.coeff k * c⁻¹ ^ k := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum]
      simp only [Polynomial.coeff_C_mul, mul_pow, ← C_pow]
      rw [Polynomial.sum_def, Finset.sum_eq_single k
        (fun b _ hbk ↦ by simp [Polynomial.coeff_X_pow, hbk.symm])
        (fun hk' ↦ by simp [Polynomial.notMem_support_iff.mp hk'])]
      simp
    rw [hcomp_coeff]
    by_cases hk : k ≤ Fintype.card ι
    · have hpow : c ^ Fintype.card ι * c⁻¹ ^ k = c ^ (Fintype.card ι - k) := by
        rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ c hc hk, div_eq_mul_inv]
      rw [← mul_assoc, mul_comm (c ^ Fintype.card ι), mul_assoc, hpow]
    · have hcoeff0 : A.charpoly.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.charpoly_natDegree_eq_dim]; omega)
      simp [hcoeff0]

private lemma complexRoots_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix ι ι ℝ) :
    complexRoots (c • A) = (complexRoots A).map (fun z ↦ (c : ℂ) * z) := by
  rw [complexRoots_def, complexRoots_def, charpoly_smul_eq_scaleRoots,
    Polynomial.map_scaleRoots _ _ _ (by simp [A.charpoly_monic.leadingCoeff]),
    Polynomial.roots_scaleRoots _
      (isUnit_iff_ne_zero.mpr (by simpa using Complex.ofReal_ne_zero.mpr hc))]
  rfl

/-- Positive real scaling preserves eigenvalue frequency. -/
theorem eigFreq_smul_pos {c : ℝ} (hc : 0 < c) (A : Matrix ι ι ℝ) :
    eigFreq (c • A) = eigFreq A := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [eigFreq_def, eigFreq_def]
  congr 1
  · rw [realEigCount_def, realEigCount_def, complexRoots_smul_of_ne_zero hc0]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp [hc0]
  · rw [nonrealEigCount_def, nonrealEigCount_def, complexRoots_smul_of_ne_zero hc0]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp [hc0]

/-- Positive real scaling preserves inertia. -/
theorem spectralInertia_smul_pos {c : ℝ} (hc : 0 < c) (A : Matrix ι ι ℝ) :
    spectralInertia (c • A) = spectralInertia A := by
  have hc0 : c ≠ 0 := ne_of_gt hc
  rw [spectralInertia_def, spectralInertia_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [posRealPartEigCount_def, posRealPartEigCount_def, complexRoots_smul_of_ne_zero hc0]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp [mul_pos_iff_of_pos_left hc]
  · rw [negRealPartEigCount_def, negRealPartEigCount_def, complexRoots_smul_of_ne_zero hc0]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp [mul_neg_iff, hc, not_lt_of_gt hc]
  · rw [zeroRealPartEigCount_def, zeroRealPartEigCount_def, complexRoots_smul_of_ne_zero hc0]
    exact countP_map_eq_of_iff _ _ _ _ fun z _ ↦ by simp [hc0]

/-- The algebraic multiplicity of `0` as an eigenvalue is at most the real eigenvalue count. -/
theorem zero_rootMultiplicity_le_realEigCount (A : Matrix ι ι ℝ) :
    A.charpoly.rootMultiplicity 0 ≤ realEigCount A := by
  rw [realEigCount_eq_card_roots, ← Polynomial.count_roots]
  exact Multiset.count_le_card 0 A.charpoly.roots

/-- The algebraic multiplicity of `0` as an eigenvalue is at most the count of eigenvalues with
zero real part. -/
theorem zero_rootMultiplicity_le_zeroRealPartEigCount (A : Matrix ι ι ℝ) :
    A.charpoly.rootMultiplicity 0 ≤ zeroRealPartEigCount A := by
  classical
  rw [zeroRealPartEigCount_def, show A.charpoly.rootMultiplicity 0 =
    Multiset.count (0 : ℂ) (complexRoots A) by
      rw [complexRoots_def, Polynomial.count_roots,
        Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective 0, map_zero],
    Multiset.count]
  exact countP_le_of_imp _ _ (complexRoots A) fun z _ hz ↦ by simp [← hz]

end SpectralInvariants

/-! ### Spectral consistency, unique inertia, and extremal eigenvalue counts -/

namespace SignPattern

section Consistency

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign pattern `P` is `k`-consistent if every real matrix in `Q(P)` has exactly `k` real
eigenvalues (counted with multiplicity). -/
def IsKConsistent (P : SignPattern ι) (k : ℕ) : Prop :=
  ∀ A ∈ P.qualitativeClass, realEigCount A = k

theorem isKConsistent_def (P : SignPattern ι) (k : ℕ) :
    P.IsKConsistent k ↔ ∀ A ∈ P.qualitativeClass, realEigCount A = k := Iff.rfl

@[grind =]
theorem isKConsistent_iff (P : SignPattern ι) (k : ℕ) :
    P.IsKConsistent k ↔ ∀ A ∈ P.qualitativeClass, realEigCount A = k := Iff.rfl

/-- A sign pattern `P` is consistent if all matrices in `Q(P)` share the same number of real
eigenvalues (equivalently, the same eigenvalue frequency). -/
def IsConsistent (P : SignPattern ι) : Prop := ∃ k, P.IsKConsistent k

theorem isConsistent_def (P : SignPattern ι) : P.IsConsistent ↔ ∃ k, P.IsKConsistent k := Iff.rfl

@[grind =]
theorem isConsistent_iff (P : SignPattern ι) : P.IsConsistent ↔ ∃ k, P.IsKConsistent k := Iff.rfl

/-- A sign pattern `P` requires unique inertia if every matrix in `Q(P)` has the same inertia
triple `(i₊, i₋, i₀)`. -/
def RequiresUniqueInertia (P : SignPattern ι) : Prop :=
  ∃ t, ∀ A ∈ P.qualitativeClass, spectralInertia A = t

theorem requiresUniqueInertia_def (P : SignPattern ι) :
    P.RequiresUniqueInertia ↔ ∃ t, ∀ A ∈ P.qualitativeClass, spectralInertia A = t := Iff.rfl

@[grind =]
theorem requiresUniqueInertia_iff (P : SignPattern ι) :
    P.RequiresUniqueInertia ↔ ∃ t, ∀ A ∈ P.qualitativeClass, spectralInertia A = t := Iff.rfl

/-- A sign pattern `P` allows a repeated real eigenvalue if some matrix `A ∈ Q(P)` has a real
eigenvalue of algebraic multiplicity at least `2`. -/
def AllowsRepeatedRealEig (P : SignPattern ι) : Prop :=
  ∃ A ∈ P.qualitativeClass, ∃ r : ℝ, 2 ≤ A.charpoly.rootMultiplicity r

theorem allowsRepeatedRealEig_def (P : SignPattern ι) :
    P.AllowsRepeatedRealEig ↔
      ∃ A ∈ P.qualitativeClass, ∃ r : ℝ, 2 ≤ A.charpoly.rootMultiplicity r := Iff.rfl

@[grind =]
theorem allowsRepeatedRealEig_iff (P : SignPattern ι) :
    P.AllowsRepeatedRealEig ↔
      ∃ A ∈ P.qualitativeClass, ∃ r : ℝ, 2 ≤ A.charpoly.rootMultiplicity r := Iff.rfl

/-- The maximum number of real eigenvalues achieved by a real matrix in `Q(P)`. -/
noncomputable def maxRealEig (P : SignPattern ι) : ℕ :=
  sSup {k | ∃ A ∈ P.qualitativeClass, realEigCount A = k}

theorem maxRealEig_def (P : SignPattern ι) :
    P.maxRealEig = sSup {k | ∃ A ∈ P.qualitativeClass, realEigCount A = k} := by rfl

private lemma bddAbove_realEigCount_set (P : SignPattern ι) :
    BddAbove {k | ∃ A ∈ P.qualitativeClass, realEigCount A = k} :=
  ⟨Fintype.card ι, fun _ ⟨A, _, h⟩ ↦ by have := realEigCount_add_nonrealEigCount A; omega⟩

private lemma nonempty_realEigCount_set (P : SignPattern ι) :
    {k | ∃ A ∈ P.qualitativeClass, realEigCount A = k}.Nonempty :=
  ⟨realEigCount P.toRealMatrix, P.toRealMatrix, P.toRealMatrix_mem_qualitativeClass, rfl⟩

/-- The maximum real eigenvalue count `P.maxRealEig` is attained by some matrix in `Q(P)`. -/
theorem exists_realEigCount_eq_maxRealEig (P : SignPattern ι) :
    ∃ A ∈ P.qualitativeClass, realEigCount A = P.maxRealEig :=
  Nat.sSup_mem (nonempty_realEigCount_set P) (bddAbove_realEigCount_set P)

/-- Every real matrix in `Q(P)` has at most `P.maxRealEig` real eigenvalues. -/
theorem realEigCount_le_maxRealEig {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (hA : A ∈ P.qualitativeClass) : realEigCount A ≤ P.maxRealEig :=
  le_csSup (bddAbove_realEigCount_set P) ⟨A, hA, rfl⟩

/-- The maximum real eigenvalue count of a sign pattern is at most its dimension. -/
theorem maxRealEig_le_card (P : SignPattern ι) : P.maxRealEig ≤ Fintype.card ι := by
  obtain ⟨A, _, hA⟩ := P.exists_realEigCount_eq_maxRealEig
  have := realEigCount_add_nonrealEigCount A; omega

/-- The maximum number of nonreal eigenvalues achieved by a real matrix in `Q(P)`. -/
noncomputable def maxNonrealEig (P : SignPattern ι) : ℕ :=
  sSup {k | ∃ A ∈ P.qualitativeClass, nonrealEigCount A = k}

theorem maxNonrealEig_def (P : SignPattern ι) :
    P.maxNonrealEig = sSup {k | ∃ A ∈ P.qualitativeClass, nonrealEigCount A = k} := by rfl

private lemma bddAbove_nonrealEigCount_set (P : SignPattern ι) :
    BddAbove {k | ∃ A ∈ P.qualitativeClass, nonrealEigCount A = k} :=
  ⟨Fintype.card ι, fun _ ⟨A, _, h⟩ ↦ by have := realEigCount_add_nonrealEigCount A; omega⟩

private lemma nonempty_nonrealEigCount_set (P : SignPattern ι) :
    {k | ∃ A ∈ P.qualitativeClass, nonrealEigCount A = k}.Nonempty :=
  ⟨nonrealEigCount P.toRealMatrix, P.toRealMatrix, P.toRealMatrix_mem_qualitativeClass, rfl⟩

/-- The maximum nonreal eigenvalue count `P.maxNonrealEig` is attained by some matrix in
`Q(P)`. -/
theorem exists_nonrealEigCount_eq_maxNonrealEig (P : SignPattern ι) :
    ∃ A ∈ P.qualitativeClass, nonrealEigCount A = P.maxNonrealEig :=
  Nat.sSup_mem (nonempty_nonrealEigCount_set P) (bddAbove_nonrealEigCount_set P)

/-- Every real matrix in `Q(P)` has at most `P.maxNonrealEig` nonreal eigenvalues. -/
theorem nonrealEigCount_le_maxNonrealEig {P : SignPattern ι} {A : Matrix ι ι ℝ}
    (hA : A ∈ P.qualitativeClass) : nonrealEigCount A ≤ P.maxNonrealEig :=
  le_csSup (bddAbove_nonrealEigCount_set P) ⟨A, hA, rfl⟩

/-- The maximum nonreal eigenvalue count of a sign pattern is at most its dimension. -/
theorem maxNonrealEig_le_card (P : SignPattern ι) : P.maxNonrealEig ≤ Fintype.card ι := by
  obtain ⟨A, _, hA⟩ := P.exists_nonrealEigCount_eq_maxNonrealEig
  have := realEigCount_add_nonrealEigCount A; omega

end Consistency

/-! ### Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Examples

/-- The `2 × 2` zero-diagonal symmetric sign pattern `[[0, +], [+, 0]]`. -/
@[expose]
def pSym2 : SignPattern (Fin 2) := Matrix.of fun i j ↦ if i = j then 0 else 1

theorem pSym2_def : pSym2 = Matrix.of (fun i j : Fin 2 ↦ if i = j then (0 : SignType) else 1) :=
  rfl

@[grind =]
theorem pSym2_apply (i j : Fin 2) : pSym2 i j = if i = j then 0 else 1 := rfl

/-- The `2 × 2` zero-diagonal skew-symmetric sign pattern `[[0, -], [+, 0]]`. -/
@[expose]
def pSkew2 : SignPattern (Fin 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else if i.val < j.val then -1 else 1

theorem pSkew2_def : pSkew2 = Matrix.of (fun i j : Fin 2 ↦
    if i = j then (0 : SignType) else if i.val < j.val then -1 else 1) := rfl

@[grind =]
theorem pSkew2_apply (i j : Fin 2) :
    pSkew2 i j = if i = j then 0 else if i.val < j.val then -1 else 1 := rfl

/-- The `2 × 2` non-consistent sign pattern `[[+, -], [+, -]]`. -/
@[expose]
def pNoncons2 : SignPattern (Fin 2) :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : SignType) else -1

theorem pNoncons2_def :
    pNoncons2 = Matrix.of (fun _ j : Fin 2 ↦ if j = 0 then (1 : SignType) else -1) := rfl

@[grind =]
theorem pNoncons2_apply (i j : Fin 2) :
    pNoncons2 i j = if j = 0 then (1 : SignType) else -1 := rfl

private lemma complexRoots_X_sq_sub_C {a : ℝ} (ha : 0 < a) :
    ((X ^ 2 - C a : ℝ[X]).map (algebraMap ℝ ℂ)).roots =
      {((Real.sqrt a : ℝ) : ℂ), -((Real.sqrt a : ℝ) : ℂ)} := by
  have hsq : ((X ^ 2 - C a : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C ((Real.sqrt a : ℝ) : ℂ)) * (X - C (-((Real.sqrt a : ℝ) : ℂ))) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hs : (algebraMap ℝ ℂ) a = ((Real.sqrt a : ℝ) : ℂ) ^ 2 := by
      rw [← Real.sq_sqrt ha.le]; simp
    rw [hs, map_pow, map_neg]; ring
  rw [hsq, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma complexRoots_X_sq_add_C {a : ℝ} (ha : 0 < a) :
    ((X ^ 2 + C a : ℝ[X]).map (algebraMap ℝ ℂ)).roots =
      {((Real.sqrt a : ℝ) : ℂ) * Complex.I, -(((Real.sqrt a : ℝ) : ℂ) * Complex.I)} := by
  have hsq : ((X ^ 2 + C a : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (X - C (((Real.sqrt a : ℝ) : ℂ) * Complex.I)) *
        (X - C (-(((Real.sqrt a : ℝ) : ℂ) * Complex.I))) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hs : (algebraMap ℝ ℂ) a = -((((Real.sqrt a : ℝ) : ℂ) * Complex.I) ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      have hsq' : (algebraMap ℝ ℂ) a = ((Real.sqrt a : ℝ) : ℂ) ^ 2 := by
        rw [← Real.sq_sqrt ha.le]; simp
      rw [hsq']; ring
    rw [hs, map_neg, map_pow, map_neg]; ring
  rw [hsq, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma charpoly_of_mem_pSym2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ pSym2.qualitativeClass) :
    A.charpoly = X ^ 2 - C (A 0 1 * A 1 0) ∧ 0 < A 0 1 * A 1 0 := by
  have h00 : A 0 0 = 0 := sign_eq_zero_iff.mp (by simpa [pSym2_apply] using hA 0 0)
  have h11 : A 1 1 = 0 := sign_eq_zero_iff.mp (by simpa [pSym2_apply] using hA 1 1)
  have h01 : 0 < A 0 1 := sign_eq_one_iff.mp (by simpa [pSym2_apply] using hA 0 1)
  have h10 : 0 < A 1 0 := sign_eq_one_iff.mp (by simpa [pSym2_apply] using hA 1 0)
  refine ⟨?_, mul_pos h01 h10⟩
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h11]
  simp [sub_eq_add_neg]

private lemma charpoly_of_mem_pSkew2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ pSkew2.qualitativeClass) :
    A.charpoly = X ^ 2 + C (-(A 0 1) * A 1 0) ∧ 0 < -(A 0 1) * A 1 0 := by
  have h00 : A 0 0 = 0 := sign_eq_zero_iff.mp (by simpa [pSkew2_apply] using hA 0 0)
  have h11 : A 1 1 = 0 := sign_eq_zero_iff.mp (by simpa [pSkew2_apply] using hA 1 1)
  have h01 : A 0 1 < 0 := sign_eq_neg_one_iff.mp (by simpa [pSkew2_apply] using hA 0 1)
  have h10 : 0 < A 1 0 := sign_eq_one_iff.mp (by simpa [pSkew2_apply] using hA 1 0)
  refine ⟨?_, mul_pos (neg_pos.mpr h01) h10⟩
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h11]
  simp [neg_mul]

/-- `pSym2` is `2`-consistent: every realization has two real eigenvalues `±√(a₀₁ a₁₀)`. -/
theorem pSym2_isKConsistent : pSym2.IsKConsistent 2 := fun A hA ↦ by
  obtain ⟨hcp, hpos⟩ := charpoly_of_mem_pSym2 hA
  have hroots : complexRoots A =
      {((Real.sqrt (A 0 1 * A 1 0) : ℝ) : ℂ), -((Real.sqrt (A 0 1 * A 1 0) : ℝ) : ℂ)} := by
    rw [complexRoots_def, hcp, complexRoots_X_sq_sub_C hpos]
  rw [realEigCount_def, hroots, countP_pair]; simp

/-- `pSym2` is consistent. -/
theorem pSym2_isConsistent : pSym2.IsConsistent := ⟨2, pSym2_isKConsistent⟩

/-- `pSym2` requires unique inertia `(1, 1, 0)`. -/
theorem pSym2_requiresUniqueInertia : pSym2.RequiresUniqueInertia := by
  refine ⟨(1, 1, 0), fun A hA ↦ ?_⟩
  obtain ⟨hcp, hpos⟩ := charpoly_of_mem_pSym2 hA
  have hsqrt : 0 < Real.sqrt (A 0 1 * A 1 0) := Real.sqrt_pos.mpr hpos
  have hneg : -Real.sqrt (A 0 1 * A 1 0) < 0 := neg_lt_zero.mpr hsqrt
  have hroots : complexRoots A =
      {((Real.sqrt (A 0 1 * A 1 0) : ℝ) : ℂ), -((Real.sqrt (A 0 1 * A 1 0) : ℝ) : ℂ)} := by
    rw [complexRoots_def, hcp, complexRoots_X_sq_sub_C hpos]
  rw [spectralInertia_def, posRealPartEigCount_def, negRealPartEigCount_def,
    zeroRealPartEigCount_def, hroots, countP_pair, countP_pair, countP_pair]
  simp only [Complex.ofReal_re, Complex.neg_re, Prod.mk.injEq]
  exact ⟨by rw [ite_eq_left hsqrt, ite_eq_right (not_lt_of_gt hneg)],
    by rw [ite_eq_right (not_lt_of_gt hsqrt), ite_eq_left hneg],
    by rw [ite_eq_right (ne_of_gt hsqrt), ite_eq_right (ne_of_lt hneg)]⟩

/-- `pSym2` is sign-nonsingular. -/
theorem pSym2_isSignNonsingular : pSym2.IsSignNonsingular := fun A hA ↦ by
  have h00 : A 0 0 = 0 := sign_eq_zero_iff.mp (by simpa [pSym2_apply] using hA 0 0)
  have h11 : A 1 1 = 0 := sign_eq_zero_iff.mp (by simpa [pSym2_apply] using hA 1 1)
  have h01 : 0 < A 0 1 := sign_eq_one_iff.mp (by simpa [pSym2_apply] using hA 0 1)
  have h10 : 0 < A 1 0 := sign_eq_one_iff.mp (by simpa [pSym2_apply] using hA 1 0)
  rw [Matrix.det_fin_two, h00, h11]; nlinarith

/-- `pSym2` has zero diagonal. -/
theorem pSym2_isZeroDiag : pSym2.IsZeroDiag := fun i ↦ by simp [pSym2_apply]

/-- `pSym2` is tridiagonal. -/
theorem pSym2_isTridiagonal : pSym2.IsTridiagonal := fun i j _ ↦ by
  fin_cases i <;> fin_cases j <;> simp

/-- `pSym2` is irreducible. -/
theorem pSym2_isIrreducible : pSym2.IsIrreducible := fun i j ↦ by
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by simp [pSym2_apply])
  · exact Relation.ReflTransGen.single (by simp [pSym2_apply])
  · exact Relation.ReflTransGen.refl

/-- `pSym2` is a tree sign pattern. -/
theorem pSym2_isTree : pSym2.IsTree :=
  isTree_of_isZeroDiag_isTridiagonal_isIrreducible (by decide)
    pSym2_isZeroDiag pSym2_isTridiagonal pSym2_isIrreducible

/-- `pSkew2` is `0`-consistent: every realization has two purely imaginary nonreal
eigenvalues `±i√(-a₀₁ a₁₀)`. -/
theorem pSkew2_isKConsistent : pSkew2.IsKConsistent 0 := fun A hA ↦ by
  obtain ⟨hcp, hpos⟩ := charpoly_of_mem_pSkew2 hA
  have hsqrt : Real.sqrt (-(A 0 1 * A 1 0)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by simpa [neg_mul] using hpos))
  have hroots : complexRoots A =
      {((Real.sqrt (-(A 0 1) * A 1 0) : ℝ) : ℂ) * Complex.I,
        -(((Real.sqrt (-(A 0 1) * A 1 0) : ℝ) : ℂ) * Complex.I)} := by
    rw [complexRoots_def, hcp, complexRoots_X_sq_add_C hpos]
  rw [realEigCount_def, hroots, countP_pair]; simp [neg_mul, hsqrt]

/-- `pSkew2` is consistent. -/
theorem pSkew2_isConsistent : pSkew2.IsConsistent := ⟨0, pSkew2_isKConsistent⟩

/-- `pSkew2` requires unique inertia `(0, 0, 2)`. -/
theorem pSkew2_requiresUniqueInertia : pSkew2.RequiresUniqueInertia := by
  refine ⟨(0, 0, 2), fun A hA ↦ ?_⟩
  obtain ⟨hcp, hpos⟩ := charpoly_of_mem_pSkew2 hA
  have hroots : complexRoots A =
      {((Real.sqrt (-(A 0 1) * A 1 0) : ℝ) : ℂ) * Complex.I,
        -(((Real.sqrt (-(A 0 1) * A 1 0) : ℝ) : ℂ) * Complex.I)} := by
    rw [complexRoots_def, hcp, complexRoots_X_sq_add_C hpos]
  rw [spectralInertia_def, posRealPartEigCount_def, negRealPartEigCount_def,
    zeroRealPartEigCount_def, hroots, countP_pair, countP_pair, countP_pair]
  simp

/-- `pNoncons2` is not consistent: its qualitative class contains matrices with `2` real
eigenvalues and matrices with `0` real eigenvalues. -/
theorem pNoncons2_not_isConsistent : ¬ pNoncons2.IsConsistent := by
  rintro ⟨k, hk⟩
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else -1
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else -2) else (if j = 0 then (1 : ℝ) else -1)
  have hA₁ : A₁ ∈ pNoncons2.qualitativeClass := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₁, pNoncons2_apply]
  have hA₂ : A₂ ∈ pNoncons2.qualitativeClass := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A₂, pNoncons2_apply]
  have hcp₁ : A₁.charpoly = X ^ 2 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]; simp [A₁]
  have hcp₂ : A₂.charpoly = X ^ 2 + C (1 : ℝ) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [A₂, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]; norm_num
  have hreal₁ : realEigCount A₁ = 2 := by
    have hroots₁ : complexRoots A₁ = {(0 : ℂ), (0 : ℂ)} := by
      rw [complexRoots_def, hcp₁, sq, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero),
        Polynomial.roots_X]; rfl
    rw [realEigCount_def, hroots₁, countP_pair]; simp
  have hreal₂ : realEigCount A₂ = 0 := by
    have hroots₂ : complexRoots A₂ =
        {((Real.sqrt 1 : ℝ) : ℂ) * Complex.I, -(((Real.sqrt 1 : ℝ) : ℂ) * Complex.I)} := by
      rw [complexRoots_def, hcp₂, complexRoots_X_sq_add_C zero_lt_one]
    rw [realEigCount_def, hroots₂, countP_pair]; simp
  have hk₁ := hk A₁ hA₁
  have hk₂ := hk A₂ hA₂
  omega

end Examples

end SignPattern

end PaperLib.Matrix
