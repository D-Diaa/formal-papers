/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.CyclicGenerator
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Protograph Multigraphs, Copy-and-Permute Lifting, Rate Bounds, and ML Erasure Decoding

This module develops the mathematical theory of protograph-based low-density parity-check (LDPC)
codes on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Protograph multigraphs and base matrices**:
   `PaperLib.InformationTheory.protographGraph B` realizes an `nc × nv` nonnegative integer base
   matrix `B` as the canonical bipartite multigraph `Graph.ofBiadjMatrix B` with check vertices
   `Sum.inl i`, variable vertices `Sum.inr j`, and `B i j` parallel edges `(i, j, 0), ...,
   (i, j, B i j - 1)`. Check and variable node valencies `checkDegree` and `varDegree` agree with
   `Graph.degree` on `protographGraph B` and satisfy the handshaking identity
   `sum_checkDegree_eq_sum_varDegree`; `ProtographEdge B` indexes the `∑ i, ∑ j, B i j` base edges.
2. **Copy-and-permute lifting, lifted Tanner multigraph, and covering projection**:
   Given a lifting factor `N` and an edge-permutation assignment
   `π : ProtographEdge B → Equiv.Perm (Fin N)`, `PaperLib.InformationTheory.liftedParityCheckMatrix`
   builds the `(nc * N) × (nv * N)` binary parity-check matrix over `ZMod 2` and
   `PaperLib.InformationTheory.liftedLdpcCode` defines its checked linear code. The lifted Tanner
   multigraph `PaperLib.InformationTheory.liftedTannerGraph` admits a covering projection
   `PaperLib.InformationTheory.liftedTannerProj` onto `protographGraph B` that is locally
   edge-injective around every vertex (`liftedTannerProj_inj_of_inc`). Consequently, any induced
   subgraph of `protographGraph B` on all check nodes and a subset `S_V` of variable nodes that is
   a forest lifts to a forest on all lifted check nodes and `S_V ×ˢ Set.univ`
   (`isForest_induce_liftedTannerGraph`).
3. **Code rate bounds and maximum-likelihood (ML) erasure decoding**:
   Using canonical `Coding.linearCodeRate` and `PaperLib.InformationTheory.designRate`, this module
   proves the rank-nullity lower bound `linearCodeRate_checkedBy_ge`, exact equality under
   linearly independent parity-check rows (`linearCodeRate_checkedBy_eq_of_linearIndependent`), and
   specialization to lifted protograph codes (`finrank_liftedLdpcCode_ge`,
   `linearCodeRate_liftedLdpcCode_ge`). For an erasure coordinate set `E : Set ι`,
   `erasureSubmatrix H E` and canonical `TauCeti.shorten C E` (`shorten_eq_checkedBy`) characterize
   full ML erasure recoverability via triviality of the submatrix kernel
   (`mlErasureRecoverable_iff_ker_eq_bot`), full column rank
   (`mlErasureRecoverable_iff_rank_eq_card`), and coordinatewise erasure recoverability
   (`mlCoordRecoverable_iff`).

## Main definitions

* `PaperLib.InformationTheory.protographGraph`: bipartite protograph multigraph of a base matrix.
* `PaperLib.InformationTheory.checkDegree`, `PaperLib.InformationTheory.varDegree`: check-node and
  variable-node degrees of a protograph base matrix.
* `PaperLib.InformationTheory.ProtographEdge`: finite sigma type indexing base edges.
* `PaperLib.InformationTheory.liftedParityCheckMatrix`,
  `PaperLib.InformationTheory.liftedLdpcCode`: copy-and-permute binary parity-check matrix and
  protograph LDPC code.
* `PaperLib.InformationTheory.liftedTannerGraph`, `PaperLib.InformationTheory.liftedTannerProj`:
  lifted Tanner multigraph and covering homomorphism onto `protographGraph B`.
* `PaperLib.InformationTheory.designRate`: design rate `1 - redundancy / nv`.
* `PaperLib.InformationTheory.erasureSubmatrix`: column submatrix indexed by an erasure set `E`.

## Main results

* `PaperLib.InformationTheory.checkDegree_eq_degree`,
  `PaperLib.InformationTheory.varDegree_eq_degree`,
  `PaperLib.InformationTheory.sum_checkDegree_eq_sum_varDegree`,
  `PaperLib.InformationTheory.card_protographEdge`: degree and edge-count identities.
* `PaperLib.InformationTheory.isParityCheckMatrix_liftedLdpcCode`,
  `PaperLib.InformationTheory.mem_liftedLdpcCode_iff`: parity-check characterization of
  `liftedLdpcCode`.
* `PaperLib.InformationTheory.liftedTannerProj_inj_of_inc`,
  `PaperLib.InformationTheory.isForest_induce_liftedTannerGraph`: local edge-injectivity of the
  covering projection and lifting of induced forests.
* `PaperLib.InformationTheory.finrank_checkedBy_ge`,
  `PaperLib.InformationTheory.linearCodeRate_checkedBy_ge`,
  `PaperLib.InformationTheory.finrank_checkedBy_eq_of_linearIndependent`,
  `PaperLib.InformationTheory.linearCodeRate_checkedBy_eq_of_linearIndependent`,
  `PaperLib.InformationTheory.finrank_liftedLdpcCode_ge`,
  `PaperLib.InformationTheory.linearCodeRate_liftedLdpcCode_ge`: dimension and rate bounds.
* `PaperLib.InformationTheory.shorten_eq_checkedBy`,
  `PaperLib.InformationTheory.mlErasureRecoverable_iff_ker_eq_bot`,
  `PaperLib.InformationTheory.mlErasureRecoverable_iff_rank_eq_card`,
  `PaperLib.InformationTheory.mlCoordRecoverable_iff`: shortened-code characterization and ML
  erasure recoverability criteria.
* `PaperLib.InformationTheory.exists_liftedLdpcCode_fin_two_fin_three`,
  `PaperLib.InformationTheory.binaryHammingCode_three_rate_and_erasure`: concrete non-vacuity
  examples on a `2 × 3` protograph and the `[7, 4, 3]_2` binary Hamming code.

## References

* R. M. Tanner, *A recursive approach to low complexity codes*, IEEE Trans. Inform. Theory, 1981,
  `doi:10.1109/tit.1981.1056404`.
* C. Di, D. Proietti, I. E. Telatar, T. J. Richardson, and R. L. Urbanke, *Finite-length analysis
  of low-density parity-check codes on the binary erasure channel*, IEEE Trans. Inform. Theory,
  2002, `doi:10.1109/tit.2002.1003839`.
* R. Smarandache and P. O. Vontobel, *Quasi-cyclic LDPC codes: influence of proto- and
  Tanner-graph structure on minimum Hamming distance upper bounds*, IEEE Trans. Inform. Theory,
  2012, `doi:10.1109/tit.2011.2173244`.
* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008,
  `doi:10.1017/cbo9780511791338`, ISBN 978-0-521-85229-6.
* S. Lin and D. J. Costello, Jr., *Error Control Coding*, Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.

## Tags

protograph code, LDPC code, Tanner graph, graph covering, design rate, erasure decoding
-/

public section

namespace PaperLib.InformationTheory

open Finset Matrix Set TauCeti
open scoped Graph

/-! ### Protograph Multigraphs and Base Matrices -/

section ProtographBase

/-- The canonical bipartite protograph multigraph associated to an `nc × nv` nonnegative integer
base matrix `B`, having check vertices `Sum.inl i`, variable vertices `Sum.inr j`, and `B i j`
parallel edges `(i, j, 0), ..., (i, j, B i j - 1)` between `Sum.inl i` and `Sum.inr j`. -/
@[expose]
def protographGraph {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    Graph (Fin nc ⊕ Fin nv) (Fin nc × Fin nv × ℕ) :=
  Graph.ofBiadjMatrix B

/-- Unfolding characterization of `PaperLib.InformationTheory.protographGraph`. -/
theorem protographGraph_def {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    protographGraph B = Graph.ofBiadjMatrix B := rfl

/-- The vertex set of `protographGraph B` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_protographGraph {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    V(protographGraph B) = Set.univ :=
  Graph.vertexSet_ofBiadjMatrix B

/-- Edge-set membership characterization of `protographGraph B`. -/
@[simp, grind =]
theorem mem_edgeSet_protographGraph_iff {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ)
    (e : Fin nc × Fin nv × ℕ) :
    e ∈ E(protographGraph B) ↔ e.2.2 < B e.1 e.2.1 :=
  Graph.mem_edgeSet_ofBiadjMatrix_iff B e

/-- Link characterization of `protographGraph B`. -/
@[grind =]
theorem isLink_protographGraph_iff {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ)
    (e : Fin nc × Fin nv × ℕ) (u v : Fin nc ⊕ Fin nv) :
    (protographGraph B).IsLink e u v ↔
      e.2.2 < B e.1 e.2.1 ∧
        ((u = .inl e.1 ∧ v = .inr e.2.1) ∨ (u = .inr e.2.1 ∧ v = .inl e.1)) :=
  Graph.isLink_ofBiadjMatrix_iff B e u v

/-- Every protograph multigraph `protographGraph B` is loopless. -/
theorem protographGraph_loopless {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    (protographGraph B).Loopless :=
  Graph.ofBiadjMatrix_loopless B

/-- The degree of check node `i` in a protograph base matrix `B`, defined as the `i`-th row sum
`∑ j : Fin nv, B i j`. -/
@[expose]
def checkDegree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (i : Fin nc) : ℕ :=
  ∑ j : Fin nv, B i j

/-- Unfolding characterization of `PaperLib.InformationTheory.checkDegree`. -/
theorem checkDegree_def {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (i : Fin nc) :
    checkDegree B i = ∑ j : Fin nv, B i j := rfl

/-- The degree of variable node `j` in a protograph base matrix `B`, defined as the `j`-th column
sum `∑ i : Fin nc, B i j`. -/
@[expose]
def varDegree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (j : Fin nv) : ℕ :=
  ∑ i : Fin nc, B i j

/-- Unfolding characterization of `PaperLib.InformationTheory.varDegree`. -/
theorem varDegree_def {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (j : Fin nv) :
    varDegree B j = ∑ i : Fin nc, B i j := rfl

/-- Check-node degree agrees with multigraph valency in `protographGraph B`. -/
@[simp]
theorem checkDegree_eq_degree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (i : Fin nc) :
    checkDegree B i = (protographGraph B).degree (.inl i) :=
  (Graph.degree_ofBiadjMatrix_inl B i).symm

/-- Variable-node degree agrees with multigraph valency in `protographGraph B`. -/
@[simp]
theorem varDegree_eq_degree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (j : Fin nv) :
    varDegree B j = (protographGraph B).degree (.inr j) :=
  (Graph.degree_ofBiadjMatrix_inr B j).symm

/-- Bipartite handshaking identity for a protograph base matrix: the sum of check-node degrees
equals the sum of variable-node degrees. -/
theorem sum_checkDegree_eq_sum_varDegree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    ∑ i : Fin nc, checkDegree B i = ∑ j : Fin nv, varDegree B j := by
  simp only [checkDegree_def, varDegree_def]
  exact Finset.sum_comm

/-- The finite index type of edges of a protograph base matrix `B`, consisting of triples
`⟨(i, j), k⟩` with `i : Fin nc`, `j : Fin nv`, and `k : Fin (B i j)`. -/
@[expose]
def ProtographEdge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) : Type :=
  Σ p : Fin nc × Fin nv, Fin (B p.1 p.2)

/-- Decidable equality on `ProtographEdge B`. -/
instance instDecidableEqProtographEdge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    DecidableEq (ProtographEdge B) :=
  inferInstanceAs (DecidableEq (Σ p : Fin nc × Fin nv, Fin (B p.1 p.2)))

/-- Finite-type instance on `ProtographEdge B`. -/
instance instFintypeProtographEdge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    Fintype (ProtographEdge B) :=
  inferInstanceAs (Fintype (Σ p : Fin nc × Fin nv, Fin (B p.1 p.2)))

/-- The number of protograph edges equals `∑ i : Fin nc, ∑ j : Fin nv, B i j`. -/
@[simp]
theorem card_protographEdge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    Fintype.card (ProtographEdge B) = ∑ i : Fin nc, ∑ j : Fin nv, B i j := by
  change Fintype.card (Σ p : Fin nc × Fin nv, Fin (B p.1 p.2)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fintype.sum_prod_type fun p : Fin nc × Fin nv ↦ B p.1 p.2

/-- The number of protograph edges equals the sum of check-node degrees. -/
theorem card_protographEdge_eq_sum_checkDegree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    Fintype.card (ProtographEdge B) = ∑ i : Fin nc, checkDegree B i := by
  rw [card_protographEdge]
  rfl

/-- The number of protograph edges equals the sum of variable-node degrees. -/
theorem card_protographEdge_eq_sum_varDegree {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) :
    Fintype.card (ProtographEdge B) = ∑ j : Fin nv, varDegree B j := by
  rw [card_protographEdge_eq_sum_checkDegree, sum_checkDegree_eq_sum_varDegree]

end ProtographBase

/-! ### Copy-and-Permute Lifting, Lifted Tanner Multigraph, and Covering Projection -/

section ProtographLifting

/-- The `(nc * N) × (nv * N)` binary parity-check matrix obtained by copy-and-permute lifting of a
protograph base matrix `B` with lifting factor `N` and edge-permutation assignment
`π : ProtographEdge B → Equiv.Perm (Fin N)`. -/
@[expose]
def liftedParityCheckMatrix {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    Matrix (Fin nc × Fin N) (Fin nv × Fin N) (ZMod 2) :=
  Matrix.of fun (ir : Fin nc × Fin N) (jc : Fin nv × Fin N) ↦
    ∑ k : Fin (B ir.1 jc.1), if π ⟨(ir.1, jc.1), k⟩ ir.2 = jc.2 then 1 else 0

/-- Unfolding characterization of `PaperLib.InformationTheory.liftedParityCheckMatrix`. -/
theorem liftedParityCheckMatrix_def {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    liftedParityCheckMatrix B N π =
      Matrix.of fun (ir : Fin nc × Fin N) (jc : Fin nv × Fin N) ↦
        ∑ k : Fin (B ir.1 jc.1), if π ⟨(ir.1, jc.1), k⟩ ir.2 = jc.2 then 1 else 0 := rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.liftedParityCheckMatrix`. -/
@[grind =]
theorem liftedParityCheckMatrix_apply {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (i : Fin nc) (r : Fin N) (j : Fin nv) (c : Fin N) :
    liftedParityCheckMatrix B N π (i, r) (j, c) =
      ∑ k : Fin (B i j), if π ⟨(i, j), k⟩ r = c then 1 else 0 := rfl

/-- The binary protograph LDPC code checked by `liftedParityCheckMatrix B N π`. -/
@[expose]
def liftedLdpcCode {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) : LinearCode (ZMod 2) (Fin nv × Fin N) :=
  (liftedParityCheckMatrix B N π).checkedBy

/-- Unfolding characterization of `PaperLib.InformationTheory.liftedLdpcCode`. -/
theorem liftedLdpcCode_def {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    liftedLdpcCode B N π = (liftedParityCheckMatrix B N π).checkedBy := rfl

/-- `liftedParityCheckMatrix B N π` is a parity-check matrix for `liftedLdpcCode B N π`. -/
theorem isParityCheckMatrix_liftedLdpcCode {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    (liftedLdpcCode B N π).IsParityCheckMatrix (liftedParityCheckMatrix B N π) :=
  Matrix.isParityCheckMatrix_checkedBy _

/-- Parity-check equation characterization for membership in `liftedLdpcCode B N π`. -/
theorem mem_liftedLdpcCode_iff {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (w : Fin nv × Fin N → ZMod 2) :
    w ∈ liftedLdpcCode B N π ↔
      ∀ (i : Fin nc) (r : Fin N),
        ∑ j : Fin nv, ∑ k : Fin (B i j), w (j, π ⟨(i, j), k⟩ r) = 0 := by
  rw [liftedLdpcCode_def, Matrix.mem_checkedBy_iff, funext_iff, Prod.forall]
  refine forall₂_congr fun i r ↦ ?_
  simp only [Pi.zero_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    Fintype.sum_prod_type]
  refine Eq.congr_left (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp_rw [liftedParityCheckMatrix_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- The lifted Tanner multigraph obtained by copying each check node `i` and variable node `j` `N`
times and wiring copy `(e, r)` of each protograph edge `e = ⟨(i, j), k⟩` between `.inl (i, r)`
and `.inr (j, π e r)`. -/
@[expose]
def liftedTannerGraph {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    Graph ((Fin nc × Fin N) ⊕ (Fin nv × Fin N)) (ProtographEdge B × Fin N) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink er u v :=
    (u = .inl (er.1.1.1, er.2) ∧ v = .inr (er.1.1.2, π er.1 er.2)) ∨
      (u = .inr (er.1.1.2, π er.1 er.2) ∧ v = .inl (er.1.1.1, er.2))
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink er :=
    ⟨fun _ ↦ ⟨.inl (er.1.1.1, er.2), .inr (er.1.1.2, π er.1 er.2), .inl ⟨rfl, rfl⟩⟩,
      fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `liftedTannerGraph B N π` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_liftedTannerGraph {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    V(liftedTannerGraph B N π) = Set.univ := rfl

/-- The edge set of `liftedTannerGraph B N π` is `Set.univ`. -/
@[simp, grind =]
theorem edgeSet_liftedTannerGraph {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    E(liftedTannerGraph B N π) = Set.univ := rfl

/-- Link characterization of `liftedTannerGraph B N π`. -/
@[grind =]
theorem isLink_liftedTannerGraph_iff {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (er : ProtographEdge B × Fin N)
    (u v : (Fin nc × Fin N) ⊕ (Fin nv × Fin N)) :
    (liftedTannerGraph B N π).IsLink er u v ↔
      (u = .inl (er.1.1.1, er.2) ∧ v = .inr (er.1.1.2, π er.1 er.2)) ∨
        (u = .inr (er.1.1.2, π er.1 er.2) ∧ v = .inl (er.1.1.1, er.2)) := Iff.rfl

/-- Incidence characterization of `liftedTannerGraph B N π`. -/
@[simp, grind =]
theorem inc_liftedTannerGraph_iff {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (er : ProtographEdge B × Fin N)
    (u : (Fin nc × Fin N) ⊕ (Fin nv × Fin N)) :
    (liftedTannerGraph B N π).Inc er u ↔
      u = .inl (er.1.1.1, er.2) ∨ u = .inr (er.1.1.2, π er.1 er.2) := by
  simp only [Graph.Inc, isLink_liftedTannerGraph_iff]
  constructor
  · rintro ⟨v, ⟨hu, _⟩ | ⟨hu, _⟩⟩
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (hu | hu)
    · exact ⟨.inr (er.1.1.2, π er.1 er.2), Or.inl ⟨hu, rfl⟩⟩
    · exact ⟨.inl (er.1.1.1, er.2), Or.inr ⟨hu, rfl⟩⟩

/-- Every lifted Tanner multigraph `liftedTannerGraph B N π` is loopless. -/
theorem liftedTannerGraph_loopless {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    (liftedTannerGraph B N π).Loopless where
  not_isLoopAt er u hu := by
    rw [← Graph.isLink_self_iff, isLink_liftedTannerGraph_iff] at hu
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact Sum.inl_ne_inr (hu1.symm.trans hu2)
    · exact Sum.inr_ne_inl (hu1.symm.trans hu2)

/-- The canonical covering projection from `liftedTannerGraph B N π` onto `protographGraph B`,
forgetting the copy indices `r, c : Fin N`. -/
@[expose]
def liftedTannerProj {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    (liftedTannerGraph B N π).Hom (protographGraph B) where
  vertexFun v :=
    ⟨Sum.elim (fun p ↦ .inl p.1) (fun p ↦ .inr p.1) v.1,
      by rw [vertexSet_protographGraph]; exact Set.mem_univ _⟩
  edgeFun e :=
    ⟨(e.1.1.1.1, e.1.1.1.2, e.1.1.2.val), (mem_edgeSet_protographGraph_iff B _).mpr e.1.1.2.isLt⟩
  map_isLink := by
    rintro ⟨⟨⟨i, j⟩, k⟩, r⟩ u v h
    rw [isLink_liftedTannerGraph_iff] at h
    change (protographGraph B).IsLink (i, j, k.val)
      (Sum.elim (fun p ↦ .inl p.1) (fun p ↦ .inr p.1) u)
      (Sum.elim (fun p ↦ .inl p.1) (fun p ↦ .inr p.1) v)
    rw [isLink_protographGraph_iff]
    refine ⟨k.isLt, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Left vertex evaluation of `liftedTannerProj`. -/
@[simp, grind =]
theorem liftedTannerProj_vertexFun_inl {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (i : Fin nc) (r : Fin N)
    (hv : Sum.inl (i, r) ∈ V(liftedTannerGraph B N π)) :
    ((liftedTannerProj B N π).vertexFun ⟨.inl (i, r), hv⟩ : Fin nc ⊕ Fin nv) = .inl i := rfl

/-- Right vertex evaluation of `liftedTannerProj`. -/
@[simp, grind =]
theorem liftedTannerProj_vertexFun_inr {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (j : Fin nv) (c : Fin N)
    (hv : Sum.inr (j, c) ∈ V(liftedTannerGraph B N π)) :
    ((liftedTannerProj B N π).vertexFun ⟨.inr (j, c), hv⟩ : Fin nc ⊕ Fin nv) = .inr j := rfl

/-- Edge evaluation of `liftedTannerProj`. -/
@[simp, grind =]
theorem liftedTannerProj_edgeFun {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) (i : Fin nc) (j : Fin nv) (k : Fin (B i j))
    (r : Fin N) (he : (⟨(i, j), k⟩, r) ∈ E(liftedTannerGraph B N π)) :
    ((liftedTannerProj B N π).edgeFun ⟨(⟨(i, j), k⟩, r), he⟩ : Fin nc × Fin nv × ℕ) =
      (i, j, k.val) := rfl

/-- **Local edge-injectivity of the covering projection**: any two edges incident to the same vertex
`u` in `liftedTannerGraph B N π` that project to the same edge of `protographGraph B` must be
equal. -/
theorem liftedTannerProj_inj_of_inc {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) {e₁ e₂ : ProtographEdge B × Fin N}
    {u : (Fin nc × Fin N) ⊕ (Fin nv × Fin N)}
    (h₁ : (liftedTannerGraph B N π).Inc e₁ u) (h₂ : (liftedTannerGraph B N π).Inc e₂ u)
    (he : (liftedTannerProj B N π).edgeFun ⟨e₁, h₁.edge_mem⟩ =
      (liftedTannerProj B N π).edgeFun ⟨e₂, h₂.edge_mem⟩) :
    e₁ = e₂ := by
  rcases e₁ with ⟨⟨⟨i₁, j₁⟩, k₁⟩, r₁⟩
  rcases e₂ with ⟨⟨⟨i₂, j₂⟩, k₂⟩, r₂⟩
  have hval := congrArg Subtype.val he
  simp only [liftedTannerProj_edgeFun, Prod.mk.injEq] at hval
  rcases hval with ⟨rfl, rfl, hk⟩
  obtain rfl : k₁ = k₂ := Fin.ext hk
  rw [inc_liftedTannerGraph_iff] at h₁ h₂
  rcases u with ⟨i', r'⟩ | ⟨j', c'⟩
  · rcases h₁ with h₁ | h₁
    · obtain ⟨_, hr₁⟩ := Prod.mk.inj (Sum.inl.inj h₁)
      rcases h₂ with h₂ | h₂
      · obtain ⟨_, hr₂⟩ := Prod.mk.inj (Sum.inl.inj h₂)
        obtain rfl : r₁ = r₂ := hr₁.symm.trans hr₂
        rfl
      · exact absurd h₂ Sum.inl_ne_inr
    · exact absurd h₁ Sum.inl_ne_inr
  · rcases h₁ with h₁ | h₁
    · exact absurd h₁ Sum.inr_ne_inl
    · obtain ⟨_, hc₁⟩ := Prod.mk.inj (Sum.inr.inj h₁)
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ Sum.inr_ne_inl
      · obtain ⟨_, hc₂⟩ := Prod.mk.inj (Sum.inr.inj h₂)
        obtain rfl : r₁ = r₂ := (π ⟨(i₁, j₁), k₁⟩).injective (hc₁.symm.trans hc₂)
        rfl

/-- Subtype-indexed form of `liftedTannerProj_inj_of_inc`. -/
theorem liftedTannerProj_inj_of_inc_coe {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) {e₁ e₂ : E(liftedTannerGraph B N π)}
    {u : (Fin nc × Fin N) ⊕ (Fin nv × Fin N)}
    (h₁ : (liftedTannerGraph B N π).Inc e₁.1 u) (h₂ : (liftedTannerGraph B N π).Inc e₂.1 u)
    (he : (liftedTannerProj B N π).edgeFun e₁ = (liftedTannerProj B N π).edgeFun e₂) :
    e₁ = e₂ :=
  Subtype.ext (liftedTannerProj_inj_of_inc B N π h₁ h₂ he)

private theorem isPath_of_isChain_edges_of_isForest {α β : Type*} {H : Graph α β}
    (hH : H.IsForest) {x y : α} (q : H.Walk x y) (hq : q.edges.IsChain (· ≠ ·)) :
    q.IsPath := by
  induction q with
  | nil => simp
  | @cons x z y e h p ih =>
    rw [Graph.Walk.edges_cons] at hq
    have hp : p.IsPath := ih (List.IsChain.of_cons hq)
    rw [Graph.Walk.isPath_cons]
    refine ⟨hp, fun hx ↦ ?_⟩
    classical
    let r := p.takeUntil x hx
    have hr : r.IsPath := hp.takeUntil hx
    have hrev : r.reverse.IsPath := (Graph.Walk.isPath_reverse r).mpr hr
    have hne : x ≠ z := fun hxz ↦ hH.loopless.not_isLoopAt e x (hxz ▸ h)
    have hwalk : h.toWalk.IsPath := h.isPath_toWalk_iff.mpr hne
    have heq : r.reverse = h.toWalk := hH.eq_of_isPath hrev hwalk
    have hedges_rev : r.edges.reverse = [e] := by
      simpa [Graph.Walk.edges_reverse, Graph.IsLink.edges_toWalk] using
        congrArg Graph.Walk.edges heq
    have hedges : r.edges = [e] := by
      simpa using congrArg List.reverse hedges_rev
    have hpref : r.edges <+: p.edges := p.edges_takeUntil_prefix_edges hx
    rw [hedges] at hpref
    obtain ⟨t, ht⟩ := hpref
    rw [← ht] at hq
    exact (List.isChain_cons_cons.mp hq).1 rfl

private theorem isChain_edges_mapWalk_of_isTrail {α β α' β' : Type*}
    {G : Graph α β} {H : Graph α' β'} (φ : G.Hom H)
    (hinj : ∀ ⦃e₁ e₂ : E(G)⦄ ⦃v : V(G)⦄,
      G.Inc e₁.1 v.1 → G.Inc e₂.1 v.1 → φ.edgeFun e₁ = φ.edgeFun e₂ → e₁ = e₂)
    {x y : α} (p : G.Walk x y) (hp : p.IsTrail) (hx : x ∈ V(G)) :
    (φ.mapWalk p hx).edges.IsChain (· ≠ ·) := by
  induction p with
  | nil => simp
  | @cons x z y e₁ h₁ p' ih =>
    cases p' with
    | nil => simp
    | @cons _ w _ e₂ h₂ p'' =>
      rw [Graph.Hom.mapWalk_cons, Graph.Hom.mapWalk_cons, Graph.Walk.edges_cons,
        Graph.Walk.edges_cons, List.isChain_cons_cons]
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have he12 : (⟨e₁, h₁.edge_mem⟩ : E(G)) = ⟨e₂, h₂.edge_mem⟩ :=
          hinj (v := ⟨z, h₁.right_mem⟩) h₁.inc_right h₂.inc_left (Subtype.ext heq)
        have he12' : e₁ = e₂ := congrArg Subtype.val he12
        rw [Graph.Walk.isTrail_cons, Graph.Walk.edges_cons, List.mem_cons] at hp
        exact hp.2 (Or.inl he12')
      · have hp'' : (Graph.Walk.cons e₂ h₂ p'').IsTrail :=
          ((Graph.Walk.isTrail_cons e₁ h₁ _).mp hp).1
        simpa only [Graph.Hom.mapWalk_cons, Graph.Walk.edges_cons] using ih hp'' h₁.right_mem

private theorem isForest_of_locallyEdgeInjective {α β α' β' : Type*}
    {G : Graph α β} {H : Graph α' β'} (φ : G.Hom H)
    (hinj : ∀ ⦃e₁ e₂ : E(G)⦄ ⦃v : V(G)⦄,
      G.Inc e₁.1 v.1 → G.Inc e₂.1 v.1 → φ.edgeFun e₁ = φ.edgeFun e₂ → e₁ = e₂)
    (hH : H.IsForest) : G.IsForest := by
  rw [Graph.isForest_def]
  intro u p hp
  have hpos : 0 < p.length :=
    Nat.pos_of_ne_zero fun h ↦ hp.not_nil (Graph.Walk.length_eq_zero_iff.mp h)
  have hu : u ∈ V(G) := p.support_subset_vertexSet_of_pos hpos u p.start_mem_support
  have hchain : (φ.mapWalk p hu).edges.IsChain (· ≠ ·) :=
    isChain_edges_mapWalk_of_isTrail φ hinj p hp.isTrail hu
  have hpath : (φ.mapWalk p hu).IsPath := isPath_of_isChain_edges_of_isForest hH _ hchain
  have hnil : (φ.mapWalk p hu).Nil := Graph.Walk.isPath_iff_nil.mp hpath
  have hlen0 : (φ.mapWalk p hu).length = 0 := Graph.Walk.length_eq_zero_iff.mpr hnil
  rw [φ.length_mapWalk] at hlen0
  omega

private def induceHom {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'} (φ : G.Hom H)
    {S_G : Set α} {S_H : Set α'} (hVG : S_G ⊆ V(G))
    (hmap : ∀ x (hx : x ∈ S_G), (φ.vertexFun ⟨x, hVG hx⟩ : α') ∈ S_H) :
    (G.induce S_G).Hom (H.induce S_H) where
  vertexFun x := ⟨φ.vertexFun ⟨x.1, hVG x.2⟩, hmap x.1 x.2⟩
  edgeFun e := by
    have heG : e.1 ∈ E(G) := (Graph.induce_le hVG).edgeSet_mono e.2
    refine ⟨φ.edgeFun ⟨e.1, heG⟩, ?_⟩
    obtain ⟨x, y, hxy, hx, hy⟩ := show e.1 ∈ {e | ∃ x y, G.IsLink e x y ∧ x ∈ S_G ∧ y ∈ S_G} from
      Graph.edgeSet_induce G S_G ▸ e.2
    have hlink : H.IsLink (φ.edgeFun ⟨e.1, heG⟩)
        (φ.vertexFun ⟨x, hVG hx⟩) (φ.vertexFun ⟨y, hVG hy⟩) := by
      simpa only [Subtype.coe_eta] using φ.map_isLink hxy
    exact Graph.edgeSet_induce H S_H ▸ ⟨_, _, hlink, hmap x hx, hmap y hy⟩
  map_isLink := by
    rintro e x y ⟨hxy, hx, hy⟩
    rw [Graph.induce_isLink]
    refine ⟨?_, hmap x hx, hmap y hy⟩
    simpa only [Subtype.coe_eta] using φ.map_isLink hxy

/-- **Acyclic lifting theorem**: for any subset `S_V : Set (Fin nv)` of protograph variable nodes,
if the subgraph of `protographGraph B` induced by all check nodes together with `S_V` is a forest,
then the subgraph of `liftedTannerGraph B N π` induced by all lifted check nodes together with
`S_V ×ˢ Set.univ` is also a forest. -/
theorem isForest_induce_liftedTannerGraph {nc nv : ℕ} {B : Matrix (Fin nc) (Fin nv) ℕ}
    {S_V : Set (Fin nv)} (N : ℕ) (π : ProtographEdge B → Equiv.Perm (Fin N))
    (hF : ((protographGraph B).induce ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V))).IsForest) :
    ((liftedTannerGraph B N π).induce
      ((Sum.inl '' Set.univ) ∪ (Sum.inr '' (S_V ×ˢ Set.univ)))).IsForest := by
  let U_G : Set ((Fin nc × Fin N) ⊕ (Fin nv × Fin N)) :=
    (Sum.inl '' Set.univ) ∪ (Sum.inr '' (S_V ×ˢ Set.univ))
  let U_H : Set (Fin nc ⊕ Fin nv) := (Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V)
  have hVG : U_G ⊆ V(liftedTannerGraph B N π) := Set.subset_univ _
  have hmap : ∀ x (hx : x ∈ U_G),
      ((liftedTannerProj B N π).vertexFun ⟨x, hVG hx⟩ : Fin nc ⊕ Fin nv) ∈ U_H := by
    rintro x (⟨⟨i, r⟩, _, rfl⟩ | ⟨⟨j, c⟩, ⟨hj, _⟩, rfl⟩)
    · exact Or.inl ⟨i, Set.mem_univ i, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  let φ' := induceHom (liftedTannerProj B N π) hVG hmap
  refine isForest_of_locallyEdgeInjective φ' (fun e₁ e₂ v h₁ h₂ he ↦ ?_) hF
  have hle := Graph.induce_le hVG
  have he_val : (φ'.edgeFun e₁ : Fin nc × Fin nv × ℕ) = (φ'.edgeFun e₂ : Fin nc × Fin nv × ℕ) :=
    congrArg Subtype.val he
  exact Subtype.ext
    (liftedTannerProj_inj_of_inc B N π (h₁.mono hle) (h₂.mono hle) (Subtype.ext he_val))

end ProtographLifting

/-! ### Code Rate Bounds and Maximum-Likelihood Erasure Decoding -/

section CodeRateAndErasure

/-- The design rate `1 - redundancy / nv` of a parity-check presentation with `nv` variable nodes
and `redundancy` check constraints. -/
@[expose]
noncomputable def designRate (nv redundancy : ℕ) : ℝ :=
  1 - (redundancy : ℝ) / nv

/-- Unfolding characterization of `PaperLib.InformationTheory.designRate`. -/
theorem designRate_def (nv redundancy : ℕ) :
    designRate nv redundancy = 1 - (redundancy : ℝ) / nv := rfl

/-- Rank-nullity dimension lower bound for a parity-check matrix `H : Matrix ρ ι F`:
`Fintype.card ι - Fintype.card ρ ≤ Module.finrank F H.checkedBy`. -/
theorem finrank_checkedBy_ge {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι F) :
    Fintype.card ι - Fintype.card ρ ≤ Module.finrank F H.checkedBy := by
  rw [Matrix.finrank_checkedBy]
  have hrank : H.rank ≤ Fintype.card ρ := Matrix.rank_le_card_height H
  omega

/-- Rate lower bound for a parity-check matrix `H : Matrix ρ ι F` when `0 < Fintype.card ι`:
`1 - Fintype.card ρ / Fintype.card ι ≤ Coding.linearCodeRate H.checkedBy`. -/
theorem linearCodeRate_checkedBy_ge {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    (H : Matrix ρ ι F) (hι : 0 < Fintype.card ι) :
    1 - (Fintype.card ρ : ℝ) / Fintype.card ι ≤ Coding.linearCodeRate H.checkedBy := by
  rw [Coding.linearCodeRate_def, Matrix.finrank_checkedBy]
  have hle_width : H.rank ≤ Fintype.card ι := Matrix.rank_le_card_width H
  have hle_height : (H.rank : ℝ) ≤ Fintype.card ρ :=
    Nat.cast_le.mpr (Matrix.rank_le_card_height H)
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  rw [Nat.cast_sub hle_width, sub_div, div_self hpos.ne']
  exact sub_le_sub_left (div_le_div_of_nonneg_right hle_height hpos.le) 1

/-- Exact dimension formula for a parity-check matrix `H` with linearly independent rows. -/
theorem finrank_checkedBy_eq_of_linearIndependent {F ρ ι : Type*} [Field F] [Fintype ρ]
    [Fintype ι] {H : Matrix ρ ι F} (hli : LinearIndependent F H.row) :
    Module.finrank F H.checkedBy = Fintype.card ι - Fintype.card ρ := by
  rw [Matrix.finrank_checkedBy, hli.rank_matrix]

/-- Exact code rate formula for a parity-check matrix `H` with linearly independent rows when
`0 < Fintype.card ι`. -/
theorem linearCodeRate_checkedBy_eq_of_linearIndependent {F ρ ι : Type*} [Field F] [Fintype ρ]
    [Fintype ι] {H : Matrix ρ ι F} (hli : LinearIndependent F H.row)
    (hι : 0 < Fintype.card ι) :
    Coding.linearCodeRate H.checkedBy = 1 - (Fintype.card ρ : ℝ) / Fintype.card ι := by
  rw [Coding.linearCodeRate_def, finrank_checkedBy_eq_of_linearIndependent hli]
  have hle : Fintype.card ρ ≤ Fintype.card ι := by
    simpa [hli.rank_matrix] using Matrix.rank_le_card_width H
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  rw [Nat.cast_sub hle, sub_div, div_self hpos.ne']

/-- Dimension lower bound for a lifted protograph LDPC code:
`nv * N - nc * N ≤ Module.finrank (ZMod 2) (liftedLdpcCode B N π)`. -/
theorem finrank_liftedLdpcCode_ge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    nv * N - nc * N ≤ Module.finrank (ZMod 2) (liftedLdpcCode B N π) := by
  rw [liftedLdpcCode_def]
  simpa [Fintype.card_prod, Fintype.card_fin] using
    finrank_checkedBy_ge (liftedParityCheckMatrix B N π)

/-- Code rate lower bound for a lifted protograph LDPC code: when `0 < nv` and `0 < N`,
`designRate nv nc ≤ Coding.linearCodeRate (liftedLdpcCode B N π)`. -/
theorem linearCodeRate_liftedLdpcCode_ge {nc nv : ℕ} (B : Matrix (Fin nc) (Fin nv) ℕ) (N : ℕ)
    (hnv : 0 < nv) (hN : 0 < N) (π : ProtographEdge B → Equiv.Perm (Fin N)) :
    designRate nv nc ≤ Coding.linearCodeRate (liftedLdpcCode B N π) := by
  rw [liftedLdpcCode_def]
  have hcard : 0 < Fintype.card (Fin nv × Fin N) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Nat.mul_pos hnv hN
  have hge := linearCodeRate_checkedBy_ge (liftedParityCheckMatrix B N π) hcard
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrate :
      1 - (Fintype.card (Fin nc × Fin N) : ℝ) / Fintype.card (Fin nv × Fin N) =
        designRate nv nc := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, designRate_def]
    rw [mul_div_mul_right (nc : ℝ) (nv : ℝ) hN_ne]
  rwa [hrate] at hge

/-- The column submatrix `H.submatrix id Subtype.val` of a parity-check matrix `H` indexed by an
erasure coordinate set `E : Set ι`. -/
@[expose]
def erasureSubmatrix {F ρ ι : Type*} (H : Matrix ρ ι F) (E : Set ι) : Matrix ρ E F :=
  H.submatrix id Subtype.val

/-- Unfolding characterization of `PaperLib.InformationTheory.erasureSubmatrix`. -/
theorem erasureSubmatrix_def {F ρ ι : Type*} (H : Matrix ρ ι F) (E : Set ι) :
    erasureSubmatrix H E = H.submatrix id Subtype.val := rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.erasureSubmatrix`. -/
@[simp, grind =]
theorem erasureSubmatrix_apply {F ρ ι : Type*} (H : Matrix ρ ι F) (E : Set ι) (r : ρ) (j : E) :
    erasureSubmatrix H E r j = H r j.1 := rfl

private theorem sum_subtype_eq_sum_of_compl_eq_zero {F ι : Type*} [AddCommMonoid F] [Fintype ι]
    (E : Set ι) [Fintype E] (f : ι → F) (hf0 : ∀ j ∉ E, f j = 0) :
    ∑ j : E, f j.1 = ∑ j : ι, f j := by
  classical
  have hite : (∑ j : ι, f j) = ∑ j : ι, if j ∈ E then f j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · exact hf0 j hj
  have hfilt : (∑ j ∈ Finset.univ.filter (· ∈ E), f j) =
      ∑ j : ι, if j ∈ E then f j else 0 :=
    Finset.sum_filter (fun j ↦ j ∈ E) (s := Finset.univ) (f := f)
  rw [hite, ← hfilt, ← Finset.subtype_map, Finset.sum_map]
  have huniv : Finset.univ.subtype (· ∈ E) = (Finset.univ : Finset E) :=
    Finset.eq_univ_iff_forall.mpr fun j ↦ Finset.mem_subtype.mpr (Finset.mem_univ j.1)
  rw [huniv]
  rfl

/-- For any parity-check matrix `H` of `C`, the shortened code `TauCeti.shorten C E` coincides
with `(erasureSubmatrix H E).checkedBy`. -/
theorem shorten_eq_checkedBy {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (E : Set ι) [Fintype E] :
    TauCeti.shorten C E = (erasureSubmatrix H E).checkedBy := by
  classical
  ext y
  rw [TauCeti.mem_shorten, Matrix.mem_checkedBy_iff]
  constructor
  · rintro ⟨x, hxC, hx0, hy⟩
    have hxH : H *ᵥ x = 0 :=
      Matrix.mem_checkedBy_iff.mp ((LinearCode.isParityCheckMatrix_def C H).mp hH ▸ hxC)
    ext r
    simp only [Pi.zero_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    have hcongr : ∑ j : E, erasureSubmatrix H E r j * y j = ∑ j : E, H r j.1 * x j.1 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [erasureSubmatrix_apply, hy j]
    rw [hcongr, sum_subtype_eq_sum_of_compl_eq_zero E (fun j ↦ H r j * x j)
      fun j hj ↦ by simp only [hx0 j hj, mul_zero]]
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using congrFun hxH r
  · intro hy
    let x : ι → F := fun j ↦ if hj : j ∈ E then y ⟨j, hj⟩ else 0
    have hx0 : ∀ j ∉ E, x j = 0 := fun j hj ↦ by simp only [x, hj, ↓reduceDIte]
    have hxy : ∀ j : E, x j.1 = y j := fun j ↦ by simp only [x, j.2, ↓reduceDIte]
    refine ⟨x, ?_, hx0, hxy⟩
    rw [← (LinearCode.isParityCheckMatrix_def C H).mp hH, Matrix.mem_checkedBy_iff]
    ext r
    simp only [Pi.zero_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
    rw [← sum_subtype_eq_sum_of_compl_eq_zero E (fun j ↦ H r j * x j)
      fun j hj ↦ by simp only [hx0 j hj, mul_zero]]
    have hcongr : ∑ j : E, H r j.1 * x j.1 = ∑ j : E, erasureSubmatrix H E r j * y j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [erasureSubmatrix_apply, hxy j]
    rw [hcongr]
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply] using congrFun hy r

private theorem shorten_eq_bot_iff {F ι : Type*} [Field F] (C : LinearCode F ι)
    (E : Set ι) :
    TauCeti.shorten C E = ⊥ ↔ ∀ x ∈ C, (∀ j ∉ E, x j = 0) → x = 0 := by
  classical
  rw [Submodule.eq_bot_iff]
  constructor
  · intro hbot x hxC hx0
    have hy : (fun j : E ↦ x j.1) ∈ TauCeti.shorten C E :=
      TauCeti.mem_shorten.mpr ⟨x, hxC, hx0, fun _ ↦ rfl⟩
    have hy0 := hbot _ hy
    ext j
    by_cases hj : j ∈ E
    · exact congrFun hy0 ⟨j, hj⟩
    · exact hx0 j hj
  · intro hrec y hy
    obtain ⟨x, hxC, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
    have hx := hrec x hxC hx0
    ext j
    rw [← hxy j, hx, Pi.zero_apply, Pi.zero_apply]

private theorem coord_eq_zero_of_mem_shorten_iff {F ι : Type*} [Field F]
    (C : LinearCode F ι) {E : Set ι} {j : ι} (hj : j ∈ E) :
    (∀ y ∈ TauCeti.shorten C E, y ⟨j, hj⟩ = 0) ↔
      ∀ x ∈ C, (∀ i ∉ E, x i = 0) → x j = 0 := by
  constructor
  · intro h y hyC hy0
    exact h (fun i : E ↦ y i.1)
      (TauCeti.mem_shorten.mpr ⟨y, hyC, hy0, fun _ ↦ rfl⟩)
  · intro h y hy
    obtain ⟨x, hxC, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
    rw [← hxy ⟨j, hj⟩]
    exact h x hxC hx0

/-- **ML erasure recoverability (kernel criterion)**: an erasure pattern `E : Set ι` is uniquely
decodable under `C` (with parity-check matrix `H`) if and only if the column submatrix
`erasureSubmatrix H E` has trivial right kernel. -/
theorem mlErasureRecoverable_iff_ker_eq_bot {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (E : Set ι) [Fintype E] :
    (∀ x ∈ C, (∀ j ∉ E, x j = 0) → x = 0) ↔
      LinearMap.ker (erasureSubmatrix H E).mulVecLin = ⊥ := by
  rw [← shorten_eq_bot_iff, shorten_eq_checkedBy hH, Matrix.checkedBy_def]

/-- **ML erasure recoverability (rank criterion)**: an erasure pattern `E : Set ι` is uniquely
decodable under `C` (with parity-check matrix `H`) if and only if `erasureSubmatrix H E` has full
column rank `Fintype.card E`. -/
theorem mlErasureRecoverable_iff_rank_eq_card {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    (E : Set ι) [Fintype E] :
    (∀ x ∈ C, (∀ j ∉ E, x j = 0) → x = 0) ↔
      (erasureSubmatrix H E).rank = Fintype.card E := by
  rw [mlErasureRecoverable_iff_ker_eq_bot hH E, ← Matrix.checkedBy_def,
    ← Submodule.finrank_eq_zero, Matrix.finrank_checkedBy]
  have hle := Matrix.rank_le_card_width (erasureSubmatrix H E)
  omega

/-- **Coordinatewise ML erasure recoverability**: an erased coordinate `j ∈ E` is uniquely
determined by the unerased coordinates if and only if every vector in
`LinearMap.ker (erasureSubmatrix H E).mulVecLin` vanishes at `⟨j, hj⟩`. -/
theorem mlCoordRecoverable_iff {F ρ ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} {H : Matrix ρ ι F} (hH : C.IsParityCheckMatrix H)
    {E : Set ι} [Fintype E] {j : ι} (hj : j ∈ E) :
    (∀ x ∈ C, (∀ i ∉ E, x i = 0) → x j = 0) ↔
      ∀ y ∈ LinearMap.ker (erasureSubmatrix H E).mulVecLin, y ⟨j, hj⟩ = 0 := by
  rw [← coord_eq_zero_of_mem_shorten_iff C hj, shorten_eq_checkedBy hH, Matrix.checkedBy_def]

end CodeRateAndErasure

/-! ### Intended-Domain Witnesses -/

section Witnesses

private theorem notMem_edges_of_isCycle_of_unique_inc_right {α β : Type*} {G : Graph α β}
    [G.Loopless] {u : α} {p : G.Walk u u} (hp : p.IsCycle) {f : β} {w : α}
    (huniq : ∀ g, G.Inc g w → g = f) {a : α} (hab : G.IsLink f a w)
    (q : G.Walk u a) (r : G.Walk w u) (hp_eq : p = q.append (Graph.Walk.cons f hab r)) :
    False := by
  have hne_aw : a ≠ w := fun h ↦ G.not_isLoopAt f a (h ▸ hab)
  have htrail : (q.edges ++ f :: r.edges).Nodup := by
    simpa only [hp_eq, Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] using
      hp.isTrail
  cases r with
  | nil =>
    cases q with
    | nil => exact hne_aw rfl
    | @cons _ z _ f₀ h₀ q₀ =>
      have hf₀ : f₀ = f := huniq f₀ h₀.inc_left
      simp [hf₀] at htrail
  | @cons _ z _ f₁ h₁ r₁ =>
    have hf₁ : f₁ = f := huniq f₁ h₁.inc_left
    subst hf₁
    simp only [List.nodup_append, List.nodup_cons] at htrail
    exact htrail.2.1.1 (by simp)

private theorem notMem_edges_of_isCycle_of_unique_inc {α β : Type*} {G : Graph α β}
    [G.Loopless] {u : α} {p : G.Walk u u} (hp : p.IsCycle) {f : β} {w : α}
    (hinc : G.Inc f w) (huniq : ∀ g, G.Inc g w → g = f) : f ∉ p.edges := by
  intro hf
  obtain ⟨a, b, hab, q, r, hp_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
  rcases hinc.eq_or_eq_of_isLink hab with rfl | rfl
  · have hp_rev : p.reverse = r.reverse.append (Graph.Walk.cons f hab.symm q.reverse) := by
      rw [hp_eq, Graph.Walk.reverse_append, Graph.Walk.reverse_cons, ← Graph.Walk.append_assoc,
        Graph.IsLink.toWalk_eq_cons, Graph.Walk.cons_append, Graph.Walk.nil_append]
    exact notMem_edges_of_isCycle_of_unique_inc_right ((Graph.Walk.isCycle_reverse p).mpr hp)
      huniq hab.symm r.reverse q.reverse hp_rev
  · exact notMem_edges_of_isCycle_of_unique_inc_right hp huniq hab q r hp_eq

private theorem isForest_witnessProtograph :
    let B : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
    let S_V : Set (Fin 3) := {0, 1}
    ((protographGraph B).induce ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V))).IsForest := by
  intro B S_V
  let H' := (protographGraph B).induce ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V))
  have hsubH' : ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V)) ⊆ V(protographGraph B) := by
    rw [vertexSet_protographGraph]
    exact Set.subset_univ _
  have hloopH' : H'.Loopless :=
    ⟨fun e v hv ↦ (protographGraph_loopless B).not_isLoopAt e v
      (hv.mono (Graph.induce_le hsubH'))⟩
  -- Step 1: Show `(0, 1, 0)` and `(1, 0, 0)` are pendant edges in `H'`, hence not in any cycle.
  rw [Graph.isForest_def]
  intro u p hp
  have h01_inc : H'.Inc (0, 1, 0) (.inr 1) := by
    refine ⟨.inl 0, ?_, Or.inr ⟨1, by simp [S_V], rfl⟩, Or.inl ⟨0, Set.mem_univ 0, rfl⟩⟩
    rw [isLink_protographGraph_iff]
    exact ⟨by simp [B], Or.inr ⟨rfl, rfl⟩⟩
  have h01_uniq : ∀ g, H'.Inc g (.inr 1) → g = (0, 1, 0) := by
    rintro ⟨i, j, k⟩ ⟨w, hw⟩
    rw [Graph.induce_isLink, isLink_protographGraph_iff] at hw
    obtain ⟨⟨hk, ⟨h1, _⟩ | ⟨h1, _⟩⟩, _, _⟩ := hw
    · exact absurd h1 Sum.inr_ne_inl
    · obtain rfl : (1 : Fin 3) = j := Sum.inr.inj h1
      have hi0 : i = 0 := by fin_cases i <;> simp [B] at hk ⊢
      have hk0 : k = 0 := by simp [B, hi0] at hk; omega
      ext <;> simp [hi0, hk0]
  have h10_inc : H'.Inc (1, 0, 0) (.inl 1) := by
    refine ⟨.inr 0, ?_, Or.inl ⟨1, Set.mem_univ 1, rfl⟩, Or.inr ⟨0, by simp [S_V], rfl⟩⟩
    rw [isLink_protographGraph_iff]
    exact ⟨by simp [B], Or.inl ⟨rfl, rfl⟩⟩
  have h10_uniq : ∀ g, H'.Inc g (.inl 1) → g = (1, 0, 0) := by
    rintro ⟨i, j, k⟩ ⟨w, hw⟩
    rw [Graph.induce_isLink, isLink_protographGraph_iff] at hw
    obtain ⟨⟨hk, ⟨h1, h2⟩ | ⟨h1, _⟩⟩, _, hwV⟩ := hw
    · obtain rfl : (1 : Fin 2) = i := Sum.inl.inj h1
      subst h2
      have hjS : j ∈ S_V := by
        rcases hwV with ⟨_, _, h⟩ | ⟨j', hj', h⟩
        · exact absurd h Sum.inl_ne_inr
        · exact (Sum.inr.inj h : j' = j) ▸ hj'
      have hj0 : j = 0 := by
        rcases hjS with rfl | rfl
        · rfl
        · simp [B] at hk
      have hk0 : k = 0 := by simp [B, hj0] at hk; omega
      ext <;> simp [hj0, hk0]
    · exact absurd h1 Sum.inl_ne_inr
  have hnot01 : (0, 1, 0) ∉ p.edges :=
    notMem_edges_of_isCycle_of_unique_inc hp h01_inc h01_uniq
  have hnot10 : (1, 0, 0) ∉ p.edges :=
    notMem_edges_of_isCycle_of_unique_inc hp h10_inc h10_uniq
  -- Step 2: Every remaining edge on `p` must equal `(0, 0, 0)`, contradicting `p.IsCycle`.
  have hcase : ∀ (i : Fin 2) (j : Fin 3) (k : ℕ), k < B i j → j ∈ S_V →
      (i, j, k) ≠ (0, 1, 0) → (i, j, k) ≠ (1, 0, 0) → (i, j, k) = (0, 0, 0) := by
    intro i j k hk hjS hne01 hne10
    have hk0 : k = 0 := by fin_cases i <;> fin_cases j <;> simp [B] at hk <;> omega
    fin_cases i <;> fin_cases j
    · ext <;> simp [hk0]
    · exact absurd (by ext <;> simp [hk0]) hne01
    · exact absurd hjS (by simp [S_V])
    · exact absurd (by ext <;> simp [hk0]) hne10
    · simp [B] at hk
    · exact absurd hjS (by simp [S_V])
  have hsub : ∀ f ∈ p.edges, f = (0, 0, 0) := by
    intro ⟨i, j, k⟩ hf
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet (p.edges_subset_edgeSet hf)
    rw [Graph.induce_isLink, isLink_protographGraph_iff] at hab
    obtain ⟨⟨hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, ha, hb⟩ := hab
    · have hjS : j ∈ S_V := by
        rcases hb with ⟨_, _, h⟩ | ⟨j', hj', h⟩
        · exact absurd h Sum.inl_ne_inr
        · exact (Sum.inr.inj h : j' = j) ▸ hj'
      exact hcase i j k hk hjS (fun h ↦ hnot01 (h ▸ hf)) (fun h ↦ hnot10 (h ▸ hf))
    · have hjS : j ∈ S_V := by
        rcases ha with ⟨_, _, h⟩ | ⟨j', hj', h⟩
        · exact absurd h Sum.inl_ne_inr
        · exact (Sum.inr.inj h : j' = j) ▸ hj'
      exact hcase i j k hk hjS (fun h ↦ hnot01 (h ▸ hf)) (fun h ↦ hnot10 (h ▸ hf))
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ w _ f hf p' =>
    have hf0 : f = (0, 0, 0) := hsub f (by simp)
    cases p' with
    | nil => exact H'.not_isLoopAt f u (hf0 ▸ hf)
    | @cons _ z _ g hg p'' =>
      have hg0 : g = (0, 0, 0) := hsub g (by simp)
      have htrail := hp.isTrail
      rw [Graph.Walk.isTrail_cons, Graph.Walk.edges_cons, List.mem_cons] at htrail
      exact htrail.2 (Or.inl (hf0.trans hg0.symm))

/-- Non-vacuity witness on the `2 × 3` protograph base matrix `[1 1 1; 1 0 1]`: for `S_V = {0, 1}`
and lifting factor `N = 3`, the induced protograph subgraph is a forest, every `N = 3` lifting
induces a forest on `(Sum.inl '' Set.univ) ∪ (Sum.inr '' (S_V ×ˢ Set.univ))`, and the lifted code
has rate at least `designRate 3 2 = 1 / 3`. -/
theorem exists_liftedLdpcCode_fin_two_fin_three :
    ∃ (B : Matrix (Fin 2) (Fin 3) ℕ) (S_V : Set (Fin 3)),
      Fintype.card (ProtographEdge B) = 5 ∧
      varDegree B 1 = 1 ∧
      ((protographGraph B).induce ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V))).IsForest ∧
      (∀ π : ProtographEdge B → Equiv.Perm (Fin 3),
        ((liftedTannerGraph B 3 π).induce
          ((Sum.inl '' Set.univ) ∪ (Sum.inr '' (S_V ×ˢ Set.univ)))).IsForest ∧
        designRate 3 2 ≤ Coding.linearCodeRate (liftedLdpcCode B 3 π)) := by
  let B : Matrix (Fin 2) (Fin 3) ℕ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1
  let S_V : Set (Fin 3) := {0, 1}
  have hcard : Fintype.card (ProtographEdge B) = 5 := by
    rw [card_protographEdge]
    simp [B, Fin.sum_univ_two, Fin.sum_univ_three]
  have hdeg1 : varDegree B 1 = 1 := by
    rw [varDegree_def, Fin.sum_univ_two]
    simp [B]
  have hF : ((protographGraph B).induce ((Sum.inl '' Set.univ) ∪ (Sum.inr '' S_V))).IsForest :=
    isForest_witnessProtograph
  refine ⟨B, S_V, hcard, hdeg1, hF, fun π ↦ ⟨?_, ?_⟩⟩
  · exact isForest_induce_liftedTannerGraph 3 π hF
  · exact linearCodeRate_liftedLdpcCode_ge B 3 (by decide) (by decide) π

/-- Non-vacuity witness on the `[7, 4, 3]_2` binary Hamming code: `binaryHammingCode 3` has rate
`4 / 7`, and any single-coordinate erasure `{v}` is ML-recoverable (`rank = 1`). -/
theorem binaryHammingCode_three_rate_and_erasure (v : NonzeroBitVec 3) :
    Coding.linearCodeRate (binaryHammingCode 3) = 4 / 7 ∧
      (erasureSubmatrix (hammingParityCheckMatrix 3) {v}).rank = 1 := by
  have hrate : Coding.linearCodeRate (binaryHammingCode 3) = 4 / 7 := by
    rw [Coding.linearCodeRate_def, finrank_binaryHammingCode, card_nonzeroBitVec]
    norm_num
  refine ⟨hrate, ?_⟩
  have hrec : ∀ x ∈ binaryHammingCode 3, (∀ j ∉ ({v} : Set (NonzeroBitVec 3)), x j = 0) →
      x = 0 := by
    intro x hx hx0
    by_contra hxne
    have hw := three_le_hammingNorm_of_mem_binaryHammingCode hx hxne
    have hsub : (Finset.univ.filter fun j : NonzeroBitVec 3 ↦ x j ≠ 0) ⊆ {v} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hjv
      exact hj.2 (hx0 j (by simpa using hjv))
    have hcard : (Finset.univ.filter fun j : NonzeroBitVec 3 ↦ x j ≠ 0).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton v).le
    rw [hammingNorm] at hw
    omega
  have hrank := (mlErasureRecoverable_iff_rank_eq_card
    (isParityCheckMatrix_binaryHammingCode 3) {v}).mp hrec
  simpa using hrank

end Witnesses

end PaperLib.InformationTheory
