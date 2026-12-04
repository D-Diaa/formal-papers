/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.EdgeSigning
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Two-Lifts of Graphs, Spectral Factorization, and Signed Equitable Partitions

This module develops Bilu–Linial `2`-lifts of simple graphs along `±1` edge signings and signed
equitable partitions of signed adjacency matrices:

1. **Two-lifts and fiber-uniform lifted signings (`SimpleGraph.twoLift`,
   `SimpleGraph.twoLiftSigning`)**: the `2`-lift on `V × Fin 2` from a base signing `τ`,
   sign-product adjacency characterization, decidability, neighbor bijections, preservation of
   vertex degrees, maximum degree, and `d`-regularity, canonical bipartite double cover for
   `negOne`, and the fiber-uniform lifted signing `twoLiftSigning G τ σ'`.
2. **Bilu–Linial two-lift spectral factorization**: block decomposition under
   `prodFinTwoEquivSum V` into `Matrix.fromBlocks A⁺ A⁻ A⁻ A⁺` with `A⁺ + A⁻ = A(G^{σ'})` and
   `A⁺ - A⁻ = A(G^{τ · σ'})`, characteristic polynomial factorization over arbitrary commutative
   rings, unsigned specialization at `σ' = 1`, real eigenvalue multiset and eigenvector-spectrum
   union formulas, signed spectral radius `max` formula, and good-signing preservation on `2`-lifts.
3. **Trivial two-lifts and switching equivalence (`SimpleGraph.twoLiftOneIsoSum`,
   `SimpleGraph.ExistsFiberIsoTwoLiftOne`)**: canonical isomorphism `G.twoLift 1 ≃g G ⊕g G` and
   equivalence `G.ExistsFiberIsoTwoLiftOne τ ↔ G.AreSwitchingEquivalent τ 1` (hence
   `G.ExistsFiberIsoTwoLiftOne (σ * σ') ↔ G.AreSwitchingEquivalent σ σ'`).
4. **Signed neighborhoods and signed equitable partitions (`SimpleGraph.posNeighborFinset`,
   `SimpleGraph.negNeighborFinset`, `SimpleGraph.signedSetDegree`,
   `SimpleGraph.IsSignedEquitablePartition`, `SimpleGraph.partitionCharMatrix`)**: signed
   neighborhoods, signed subset degree and row-sum identity, cell-invariance characterization,
   direct equivalence and ring-cast bridges (`SimpleGraph.isSignedEquitablePartition_iff_matrix`,
   `SimpleGraph.IsSignedEquitablePartition.toMatrix`) to `Matrix.IsEquitablePartition`, quotient
   intertwining `A(G^σ) P = P B` and `(A(G^σ))^r P = P B^r`, right lifting, left projection to
   `Bᵀ`, and delegated characteristic polynomial divisibility, spectrum inclusion, and real
   splitting theorems.
5. **Concrete witnesses on `completeGraph (Fin 3)`**: disconnectedness of `(K₃).twoLift 1`,
   connectedness and non-triviality of `(K₃).twoLift (negOne K₃)` (`C₆`), and a non-degenerate
   `2`-cell signed equitable partition on `K₃`.

## Main declarations

- `SimpleGraph.twoLift`, `SimpleGraph.twoLift_adj`, `SimpleGraph.twoLift_adj_iff_sign`,
  `SimpleGraph.twoLiftNeighborSetEquiv`, `SimpleGraph.twoLiftNeighborFinsetEquiv`,
  `SimpleGraph.degree_twoLift`, `SimpleGraph.maxDegree_twoLift`,
  `SimpleGraph.IsRegularOfDegree.twoLift`, `SimpleGraph.twoLiftSigning`.
- `SimpleGraph.reindex_signingAdjMatrix_twoLiftSigning`,
  `SimpleGraph.charpoly_signingAdjMatrix_twoLiftSigning`, `SimpleGraph.charpoly_adjMatrix_twoLift`,
  `SimpleGraph.roots_charpoly_signingAdjMatrix_twoLiftSigning`,
  `SimpleGraph.roots_charpoly_adjMatrix_twoLift`, `SimpleGraph.setOf_exists_eigenvector_twoLift`,
  `SimpleGraph.signedSpectralRadius_twoLiftSigning`, `SimpleGraph.adjSpectralRadius_twoLift`,
  `SimpleGraph.IsGoodSigning.twoLiftSigning`.
- `SimpleGraph.twoLiftOneIsoSum`, `SimpleGraph.ExistsFiberIsoTwoLiftOne`,
  `SimpleGraph.existsFiberIsoTwoLiftOne_iff_areSwitchingEquivalent_one`,
  `SimpleGraph.existsFiberIsoTwoLiftOne_mul_iff_areSwitchingEquivalent`.
- `SimpleGraph.posNeighborFinset`, `SimpleGraph.negNeighborFinset`, `SimpleGraph.signedSetDegree`,
  `SimpleGraph.cast_signedSetDegree_eq_sum`, `SimpleGraph.IsSignedEquitablePartition`,
  `SimpleGraph.isSignedEquitablePartition_iff_matrix`,
  `SimpleGraph.IsSignedEquitablePartition.toMatrix_int`,
  `SimpleGraph.IsSignedEquitablePartition.toMatrix`, `SimpleGraph.partitionCharMatrix`,
  `SimpleGraph.partitionCharMatrix_mulVec`,
  `SimpleGraph.IsSignedEquitablePartition.signingAdjMatrix_mul_charMatrix`,
  `SimpleGraph.IsSignedEquitablePartition.signingAdjMatrix_pow_mul_charMatrix`,
  `SimpleGraph.IsSignedEquitablePartition.transpose_mulVec_charMatrix_transpose`,
  `SimpleGraph.IsSignedEquitablePartition.isRoot_charpoly_of_charMatrix_transpose_mulVec_ne_zero`,
  `SimpleGraph.IsSignedEquitablePartition.charpoly_dvd`,
  `SimpleGraph.IsSignedEquitablePartition.isRoot_charpoly`,
  `SimpleGraph.IsSignedEquitablePartition.setOf_isRoot_charpoly_subset`,
  `SimpleGraph.IsSignedEquitablePartition.roots_charpoly_le`,
  `SimpleGraph.IsSignedEquitablePartition.splits_charpoly`.
-/

@[expose] public section

open scoped ENNReal Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Two-Lifts and Fiber-Uniform Lifted Signings -/

section TwoLift

variable {V : Type*}

private lemma edgeSigning_eq_one_iff_adj {G : SimpleGraph V} (τ : EdgeSigning G) {u v : V} :
    τ s(u, v) = 1 ↔ G.Adj u v ∧ τ s(u, v) = 1 :=
  ⟨fun h ↦ ⟨by_contra fun hn ↦ by simp [τ.apply_of_not_adj hn] at h, h⟩, And.right⟩

private lemma edgeSigning_eq_neg_one_iff_adj {G : SimpleGraph V} (τ : EdgeSigning G) {u v : V} :
    τ s(u, v) = -1 ↔ G.Adj u v ∧ τ s(u, v) = -1 :=
  ⟨fun h ↦ ⟨by_contra fun hn ↦ by simp [τ.apply_of_not_adj hn] at h, h⟩, And.right⟩

/-- The `2`-lift of `G` with respect to an edge signing `τ` on `V × Fin 2`, joining `(u, a)` and
`(v, b)` in parallel (`a = b`) when `τ s(u, v) = 1` and across layers (`a ≠ b`) when
`τ s(u, v) = -1`. -/
def twoLift (G : SimpleGraph V) (τ : EdgeSigning G) : SimpleGraph (V × Fin 2) where
  Adj x y := G.Adj x.1 y.1 ∧
    ((τ s(x.1, y.1) = 1 ∧ x.2 = y.2) ∨ (τ s(x.1, y.1) = -1 ∧ x.2 ≠ y.2))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rw [Sym2.eq_swap]
    rcases h.2 with ⟨h1, heq⟩ | ⟨hm1, hne⟩
    · exact Or.inl ⟨h1, heq.symm⟩
    · exact Or.inr ⟨hm1, hne.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h.1⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.twoLift`. -/
theorem twoLift_def (G : SimpleGraph V) (τ : EdgeSigning G) (x y : V × Fin 2) :
    (G.twoLift τ).Adj x y = (G.Adj x.1 y.1 ∧
      ((τ s(x.1, y.1) = 1 ∧ x.2 = y.2) ∨ (τ s(x.1, y.1) = -1 ∧ x.2 ≠ y.2))) := rfl

/-- Adjacency characterization in `G.twoLift τ`. -/
@[simp, grind =]
theorem twoLift_adj (G : SimpleGraph V) (τ : EdgeSigning G) (x y : V × Fin 2) :
    (G.twoLift τ).Adj x y ↔ G.Adj x.1 y.1 ∧
      ((τ s(x.1, y.1) = 1 ∧ x.2 = y.2) ∨ (τ s(x.1, y.1) = -1 ∧ x.2 ≠ y.2)) := Iff.rfl

/-- Sign-product characterization of adjacency in `G.twoLift τ`. -/
theorem twoLift_adj_iff_sign (G : SimpleGraph V) (τ : EdgeSigning G) (x y : V × Fin 2) :
    (G.twoLift τ).Adj x y ↔
      G.Adj x.1 y.1 ∧ (-1 : ℤ) ^ (x.2 : ℕ) * (-1 : ℤ) ^ (y.2 : ℕ) = τ s(x.1, y.1) := by
  rw [twoLift_adj]
  refine and_congr_right fun _ ↦ ?_
  rcases x with ⟨u, a⟩; rcases y with ⟨v, b⟩
  fin_cases a <;> fin_cases b <;> simp [eq_comm]

/-- Decidability of adjacency in `G.twoLift τ` from decidability of `G.Adj`. -/
instance instDecidableRelTwoLiftAdj (G : SimpleGraph V) [DecidableRel G.Adj] (τ : EdgeSigning G) :
    DecidableRel (G.twoLift τ).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1 ∧ _))

/-- Functional characterization of the unique fiber neighbor above an adjacent base vertex. -/
theorem twoLift_adj_mk_iff_eq (G : SimpleGraph V) (τ : EdgeSigning G) (u v : V) (a b : Fin 2) :
    (G.twoLift τ).Adj (u, a) (v, b) ↔ G.Adj u v ∧ b = if τ s(u, v) = 1 then a else a + 1 := by
  rw [twoLift_adj]
  refine and_congr_right fun huv ↦ ?_
  rcases τ.apply_adj_pm_one huv with h1 | hm1
  · simp [h1, eq_comm]
  · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, false_and, true_and, false_or, ↓reduceIte]
    fin_cases a <;> fin_cases b <;> decide

/-- Canonical bijection between `(G.twoLift τ).neighborSet (u, a)` and `G.neighborSet u`. -/
def twoLiftNeighborSetEquiv (G : SimpleGraph V) (τ : EdgeSigning G) (u : V) (a : Fin 2) :
    (G.twoLift τ).neighborSet (u, a) ≃ G.neighborSet u where
  toFun y := ⟨y.1.1, y.2.1⟩
  invFun w := ⟨(w.1, if τ s(u, w.1) = 1 then a else a + 1),
    (twoLift_adj_mk_iff_eq G τ u w.1 a _).mpr ⟨w.2, rfl⟩⟩
  left_inv := fun ⟨⟨v, b⟩, hvb⟩ ↦
    Subtype.ext (Prod.ext rfl ((twoLift_adj_mk_iff_eq G τ u v a b).mp hvb).2.symm)
  right_inv := fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem twoLiftNeighborSetEquiv_apply_coe (G : SimpleGraph V) (τ : EdgeSigning G)
    (u : V) (a : Fin 2) (y : (G.twoLift τ).neighborSet (u, a)) :
    ((G.twoLiftNeighborSetEquiv τ u a y : G.neighborSet u) : V) = y.1.1 := rfl

@[simp]
theorem twoLiftNeighborSetEquiv_symm_apply_coe (G : SimpleGraph V) (τ : EdgeSigning G)
    (u : V) (a : Fin 2) (w : G.neighborSet u) :
    ((G.twoLiftNeighborSetEquiv τ u a).symm w : V × Fin 2) =
      (w.1, if τ s(u, w.1) = 1 then a else a + 1) := rfl

/-- Local finiteness at `x.1` in `G` transfers to `x` in `G.twoLift τ`. -/
instance (priority := 100) instFintypeNeighborSetTwoLift (G : SimpleGraph V)
    (τ : EdgeSigning G) (x : V × Fin 2) [Fintype (G.neighborSet x.1)] :
    Fintype ((G.twoLift τ).neighborSet x) :=
  Fintype.ofEquiv (G.neighborSet x.1) (G.twoLiftNeighborSetEquiv τ x.1 x.2).symm

/-- Explicit `Finset.map` formula for `(G.twoLift τ).neighborFinset (u, a)`. -/
theorem neighborFinset_twoLift (G : SimpleGraph V) (τ : EdgeSigning G) (u : V) (a : Fin 2)
    [Fintype (G.neighborSet u)] [Fintype ((G.twoLift τ).neighborSet (u, a))] :
    (G.twoLift τ).neighborFinset (u, a) = (G.neighborFinset u).map
      ⟨fun v ↦ (v, if τ s(u, v) = 1 then a else a + 1), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
  ext ⟨v, b⟩
  simp only [mem_neighborFinset, Finset.mem_map, twoLift_adj_mk_iff_eq]
  refine ⟨fun ⟨huv, hb⟩ ↦ ⟨v, huv, Prod.ext rfl hb.symm⟩, ?_⟩
  rintro ⟨w, huw, ⟨⟩⟩
  exact ⟨huw, rfl⟩

/-- Canonical bijection between `(G.twoLift τ).neighborFinset (u, a)` and `G.neighborFinset u`. -/
def twoLiftNeighborFinsetEquiv (G : SimpleGraph V) (τ : EdgeSigning G) (u : V) (a : Fin 2)
    [Fintype (G.neighborSet u)] [Fintype ((G.twoLift τ).neighborSet (u, a))] :
    (G.twoLift τ).neighborFinset (u, a) ≃ G.neighborFinset u where
  toFun y := ⟨y.1.1, (G.mem_neighborFinset u y.1.1).mpr
    (((G.twoLift τ).mem_neighborFinset (u, a) y.1).mp y.2).1⟩
  invFun w := ⟨(w.1, if τ s(u, w.1) = 1 then a else a + 1),
    ((G.twoLift τ).mem_neighborFinset (u, a) _).mpr <|
      (twoLift_adj_mk_iff_eq G τ u w.1 a _).mpr ⟨(G.mem_neighborFinset u w.1).mp w.2, rfl⟩⟩
  left_inv := fun ⟨⟨v, b⟩, hvb⟩ ↦ by
    have hadj := ((G.twoLift τ).mem_neighborFinset (u, a) (v, b)).mp hvb
    exact Subtype.ext (Prod.ext rfl ((twoLift_adj_mk_iff_eq G τ u v a b).mp hadj).2.symm)
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Every lifted vertex `(u, a)` in `G.twoLift τ` has the same degree as `u` in `G`. -/
@[simp]
theorem degree_twoLift (G : SimpleGraph V) (τ : EdgeSigning G) (u : V) (a : Fin 2)
    [Fintype (G.neighborSet u)] [Fintype ((G.twoLift τ).neighborSet (u, a))] :
    (G.twoLift τ).degree (u, a) = G.degree u := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr (G.twoLiftNeighborSetEquiv τ u a)

/-- Taking any `2`-lift preserves the maximum degree of a finite simple graph. -/
@[simp]
theorem maxDegree_twoLift [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : EdgeSigning G) : (G.twoLift τ).maxDegree = G.maxDegree := by
  refine le_antisymm
    ((G.twoLift τ).maxDegree_le_of_forall_degree_le G.maxDegree fun ⟨u, a⟩ ↦ ?_)
    (G.maxDegree_le_of_forall_degree_le (G.twoLift τ).maxDegree fun u ↦ ?_)
  · rw [degree_twoLift]; exact G.degree_le_maxDegree u
  · rw [← G.degree_twoLift τ u 0]; exact (G.twoLift τ).degree_le_maxDegree (u, 0)

/-- Any `2`-lift of a `d`-regular locally finite graph is again `d`-regular. -/
theorem IsRegularOfDegree.twoLift {G : SimpleGraph V} [LocallyFinite G] {d : ℕ}
    (h : G.IsRegularOfDegree d) (τ : EdgeSigning G) [LocallyFinite (G.twoLift τ)] :
    (G.twoLift τ).IsRegularOfDegree d := fun ⟨u, a⟩ ↦ by
  rw [G.degree_twoLift τ u a, h u]

/-- The `2`-lift of any simple graph `G` along `EdgeSigning.negOne G` is bipartite. -/
theorem isBipartite_twoLift_negOne (G : SimpleGraph V) :
    (G.twoLift (EdgeSigning.negOne G)).IsBipartite := by
  refine ⟨Coloring.mk Prod.snd fun {x y} hadj ↦ ?_⟩
  have hm1 : EdgeSigning.negOne G s(x.1, y.1) = -1 := EdgeSigning.negOne_apply_adj hadj.1
  rcases hadj.2 with ⟨h1, _⟩ | ⟨_, hne⟩
  · omega
  · exact hne

/-- The fiber-uniform lifted edge signing `φ(τ, σ')` on `G.twoLift τ`, assigning `σ' s(x.1, y.1)`
to every lifted edge `s(x, y) ∈ (G.twoLift τ).edgeSet` and `0` elsewhere. -/
noncomputable def twoLiftSigning (G : SimpleGraph V) (τ σ' : EdgeSigning G) :
    EdgeSigning (G.twoLift τ) where
  toFun e :=
    @ite _ (e ∈ (G.twoLift τ).edgeSet) (Classical.propDecidable _) (σ' (e.map Prod.fst)) 0
  mem_pm_one := Sym2.ind fun x y hxy ↦ by
    simp only [hxy, ↓reduceIte]
    exact σ'.apply_adj_pm_one ((G.twoLift τ).mem_edgeSet.mp hxy).1
  eq_zero_of_notMem e he := by simp [he]

/-- Definitional unfolding of `SimpleGraph.twoLiftSigning`. -/
theorem twoLiftSigning_def (G : SimpleGraph V) (τ σ' : EdgeSigning G) (e : Sym2 (V × Fin 2)) :
    G.twoLiftSigning τ σ' e =
      @ite _ (e ∈ (G.twoLift τ).edgeSet) (Classical.propDecidable _) (σ' (e.map Prod.fst)) 0 := rfl

/-- Evaluation of `G.twoLiftSigning τ σ'` on an edge `e ∈ (G.twoLift τ).edgeSet`. -/
@[simp]
theorem twoLiftSigning_apply_of_mem {G : SimpleGraph V} {τ σ' : EdgeSigning G}
    {e : Sym2 (V × Fin 2)} (he : e ∈ (G.twoLift τ).edgeSet) :
    G.twoLiftSigning τ σ' e = σ' (e.map Prod.fst) := by
  change @ite _ (e ∈ (G.twoLift τ).edgeSet) (Classical.propDecidable _) (σ' (e.map Prod.fst)) 0 = _
  simp [he]

/-- Evaluation of `G.twoLiftSigning τ σ'` on adjacent vertices `x, y` of `G.twoLift τ`. -/
theorem twoLiftSigning_apply_of_adj {G : SimpleGraph V} {τ σ' : EdgeSigning G}
    {x y : V × Fin 2} (h : (G.twoLift τ).Adj x y) :
    G.twoLiftSigning τ σ' s(x, y) = σ' s(x.1, y.1) := by
  rw [twoLiftSigning_apply_of_mem ((G.twoLift τ).mem_edgeSet.mpr h)]; rfl

/-- Lifting the trivial signing `1` yields `1` on `G.twoLift τ`. -/
@[simp]
theorem twoLiftSigning_one (G : SimpleGraph V) (τ : EdgeSigning G) : G.twoLiftSigning τ 1 = 1 :=
  EdgeSigning.ext_edgeSet <| Sym2.ind fun x y hxy ↦ by
    have hadj : (G.twoLift τ).Adj x y := (G.twoLift τ).mem_edgeSet.mp hxy
    rw [twoLiftSigning_apply_of_adj hadj, EdgeSigning.one_apply_adj hadj.1,
      EdgeSigning.one_apply_adj hadj]

/-- Multiplicativity of `G.twoLiftSigning τ` in the lifted signing argument. -/
theorem twoLiftSigning_mul (G : SimpleGraph V) (τ σ₁ σ₂ : EdgeSigning G) :
    G.twoLiftSigning τ (σ₁ * σ₂) = G.twoLiftSigning τ σ₁ * G.twoLiftSigning τ σ₂ :=
  EdgeSigning.ext_edgeSet <| Sym2.ind fun x y hxy ↦ by
    simp [twoLiftSigning_apply_of_adj ((G.twoLift τ).mem_edgeSet.mp hxy)]

end TwoLift

/-! ### 2. Bilu–Linial Two-Lift Spectral Factorization -/

section TwoLiftSpectrum

/-- Canonical equivalence `(V × Fin 2) ≃ (V ⊕ V)` sending `(u, 0) ↦ .inl u` and `(u, 1) ↦ .inr u`.
-/
def prodFinTwoEquivSum (V : Type*) : (V × Fin 2) ≃ (V ⊕ V) where
  toFun x := if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
  invFun := Sum.elim (fun u ↦ (u, 0)) (fun u ↦ (u, 1))
  left_inv := fun ⟨_, a⟩ ↦ by fin_cases a <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem prodFinTwoEquivSum_zero {V : Type*} (u : V) :
    prodFinTwoEquivSum V (u, 0) = Sum.inl u := rfl

@[simp] theorem prodFinTwoEquivSum_one {V : Type*} (u : V) :
    prodFinTwoEquivSum V (u, 1) = Sum.inr u := rfl

@[simp] theorem prodFinTwoEquivSum_symm_inl {V : Type*} (u : V) :
    (prodFinTwoEquivSum V).symm (Sum.inl u) = (u, 0) := rfl

@[simp] theorem prodFinTwoEquivSum_symm_inr {V : Type*} (u : V) :
    (prodFinTwoEquivSum V).symm (Sum.inr u) = (u, 1) := rfl

section Blocks

variable {V : Type*} (G : SimpleGraph V) (τ σ' : EdgeSigning G) (R : Type*)

/-- Positive-layer block `A⁺` of a signed `2`-lift (`σ'` where `τ = 1`, `0` elsewhere). -/
def twoLiftPosBlock [AddGroupWithOne R] : Matrix V V R :=
  Matrix.of fun u v ↦ if τ s(u, v) = 1 then (σ' s(u, v) : R) else 0

/-- Definitional unfolding of `SimpleGraph.twoLiftPosBlock`. -/
theorem twoLiftPosBlock_def [AddGroupWithOne R] :
    G.twoLiftPosBlock τ σ' R =
      Matrix.of fun u v ↦ if τ s(u, v) = 1 then (σ' s(u, v) : R) else 0 := rfl

@[simp, grind =]
theorem twoLiftPosBlock_apply [AddGroupWithOne R] (u v : V) :
    G.twoLiftPosBlock τ σ' R u v = if τ s(u, v) = 1 then (σ' s(u, v) : R) else 0 := rfl

/-- Negative-layer block `A⁻` of a signed `2`-lift (`σ'` where `τ = -1`, `0` elsewhere). -/
def twoLiftNegBlock [AddGroupWithOne R] : Matrix V V R :=
  Matrix.of fun u v ↦ if τ s(u, v) = -1 then (σ' s(u, v) : R) else 0

/-- Definitional unfolding of `SimpleGraph.twoLiftNegBlock`. -/
theorem twoLiftNegBlock_def [AddGroupWithOne R] :
    G.twoLiftNegBlock τ σ' R =
      Matrix.of fun u v ↦ if τ s(u, v) = -1 then (σ' s(u, v) : R) else 0 := rfl

@[simp, grind =]
theorem twoLiftNegBlock_apply [AddGroupWithOne R] (u v : V) :
    G.twoLiftNegBlock τ σ' R u v = if τ s(u, v) = -1 then (σ' s(u, v) : R) else 0 := rfl

/-- The sum `A⁺ + A⁻` equals `G.signingAdjMatrix σ' R`. -/
theorem twoLiftPosBlock_add_twoLiftNegBlock [AddGroupWithOne R] :
    G.twoLiftPosBlock τ σ' R + G.twoLiftNegBlock τ σ' R = G.signingAdjMatrix σ' R := by
  ext u v
  simp only [Matrix.add_apply, twoLiftPosBlock_apply, twoLiftNegBlock_apply, signingAdjMatrix_apply]
  by_cases huv : G.Adj u v
  · rcases τ.apply_adj_pm_one huv with h | h <;> simp [h]
  · simp [τ.apply_of_not_adj huv, σ'.apply_of_not_adj huv]

/-- The difference `A⁺ - A⁻` equals `G.signingAdjMatrix (τ * σ') R`. -/
theorem twoLiftPosBlock_sub_twoLiftNegBlock [Ring R] :
    G.twoLiftPosBlock τ σ' R - G.twoLiftNegBlock τ σ' R = G.signingAdjMatrix (τ * σ') R := by
  ext u v
  simp only [Matrix.sub_apply, twoLiftPosBlock_apply, twoLiftNegBlock_apply, signingAdjMatrix_apply,
    EdgeSigning.mul_apply]
  by_cases huv : G.Adj u v
  · rcases τ.apply_adj_pm_one huv with h | h <;> simp [h]
  · simp [τ.apply_of_not_adj huv]

private lemma twoLiftSigning_apply_mk (u v : V) (a b : Fin 2) :
    G.twoLiftSigning τ σ' s((u, a), (v, b)) =
      if τ s(u, v) = (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) then σ' s(u, v) else 0 := by
  by_cases hadj : (G.twoLift τ).Adj (u, a) (v, b)
  · have hs := ((G.twoLift_adj_iff_sign τ (u, a) (v, b)).mp hadj).2.symm
    simp [twoLiftSigning_apply_of_adj hadj, hs]
  · have hne : τ s(u, v) ≠ (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) := fun hs ↦ by
      have huv : G.Adj u v := by_contra fun hn ↦ by
        rw [τ.apply_of_not_adj hn] at hs; fin_cases a <;> fin_cases b <;> simp at hs
      exact hadj ((G.twoLift_adj_iff_sign τ (u, a) (v, b)).mpr ⟨huv, hs.symm⟩)
    simp [(G.twoLiftSigning τ σ').apply_of_not_adj hadj, hne]

/-- Reindexing `(G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') R` along
`prodFinTwoEquivSum V` decomposes it into `Matrix.fromBlocks A⁺ A⁻ A⁻ A⁺`. -/
theorem reindex_signingAdjMatrix_twoLiftSigning [AddGroupWithOne R] :
    Matrix.reindex (prodFinTwoEquivSum V) (prodFinTwoEquivSum V)
        ((G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') R) =
      Matrix.fromBlocks (G.twoLiftPosBlock τ σ' R) (G.twoLiftNegBlock τ σ' R)
        (G.twoLiftNegBlock τ σ' R) (G.twoLiftPosBlock τ σ' R) := by
  ext (u | u) (v | v) <;> simp [twoLiftSigning_apply_mk]

end Blocks

private lemma det_fromBlocks_symm {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (P Q : Matrix n n S) :
    (Matrix.fromBlocks P Q Q P).det = (P + Q).det * (P - Q).det := by
  let L : Matrix (n ⊕ n) (n ⊕ n) S := Matrix.fromBlocks 1 1 0 1
  let U : Matrix (n ⊕ n) (n ⊕ n) S := Matrix.fromBlocks 1 (-1) 0 1
  have hdetL : L.det = 1 := by simp [L]
  have hdetU : U.det = 1 := by simp [U]
  have hmul : L * Matrix.fromBlocks P Q Q P * U = Matrix.fromBlocks (P + Q) 0 Q (P - Q) := by
    simp only [L, U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_zero, zero_add, add_zero]
    congr 1
    · rw [add_comm Q P, neg_add_cancel]
    · rw [add_comm, ← sub_eq_add_neg]
  calc
    (Matrix.fromBlocks P Q Q P).det
      = (L * Matrix.fromBlocks P Q Q P * U).det := by
          rw [Matrix.det_mul, Matrix.det_mul, hdetL, hdetU, one_mul, mul_one]
    _ = (P + Q).det * (P - Q).det := by rw [hmul, Matrix.det_fromBlocks_zero₁₂]

private lemma charpoly_fromBlocks_symm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P Q : Matrix n n R) :
    (Matrix.fromBlocks P Q Q P).charpoly = (P + Q).charpoly * (P - Q).charpoly := by
  rw [Matrix.charpoly, Matrix.charmatrix_fromBlocks, det_fromBlocks_symm]
  have hadd : P.charmatrix + -Q.map Polynomial.C = (P + Q).charmatrix := by
    ext i j : 1
    simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.map_apply, map_add]
    abel
  have hsub : P.charmatrix - -Q.map Polynomial.C = (P - Q).charmatrix := by
    ext i j : 1
    simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.map_apply, map_sub]
    abel
  rw [hadd, hsub, ← Matrix.charpoly, ← Matrix.charpoly]

section Fintype

variable {V : Type*} [Fintype V]

/-- **Bilu–Linial signed two-lift characteristic polynomial factorization**: over any commutative
ring `R`, the characteristic polynomial of
`(G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') R`
factors as the product of those of `G.signingAdjMatrix σ' R` and `G.signingAdjMatrix (τ * σ') R`. -/
theorem charpoly_signingAdjMatrix_twoLiftSigning [DecidableEq V] (G : SimpleGraph V)
    (τ σ' : EdgeSigning G) (R : Type*) [CommRing R] :
    ((G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') R).charpoly =
      (G.signingAdjMatrix σ' R).charpoly * (G.signingAdjMatrix (τ * σ') R).charpoly := by
  rw [← Matrix.charpoly_reindex (prodFinTwoEquivSum V),
    G.reindex_signingAdjMatrix_twoLiftSigning τ σ' R, charpoly_fromBlocks_symm,
    G.twoLiftPosBlock_add_twoLiftNegBlock τ σ' R, G.twoLiftPosBlock_sub_twoLiftNegBlock τ σ' R]

/-- **Bilu–Linial unsigned two-lift characteristic polynomial factorization**: over any commutative
ring `R`, `((G.twoLift τ).adjMatrix R).charpoly = (G.adjMatrix R).charpoly *
(G.signingAdjMatrix τ R).charpoly`. -/
theorem charpoly_adjMatrix_twoLift [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : EdgeSigning G) (R : Type*) [CommRing R] :
    ((G.twoLift τ).adjMatrix R).charpoly =
      (G.adjMatrix R).charpoly * (G.signingAdjMatrix τ R).charpoly := by
  have h := G.charpoly_signingAdjMatrix_twoLiftSigning τ 1 R
  rwa [G.twoLiftSigning_one τ, (G.twoLift τ).signingAdjMatrix_one R, G.signingAdjMatrix_one R,
    mul_one] at h

/-- Over `ℝ`, the multiset of characteristic-polynomial roots of the signed `2`-lift
`(G.twoLift τ, G.twoLiftSigning τ σ')` is the multiset sum of the roots for `σ'` and `τ * σ'`. -/
theorem roots_charpoly_signingAdjMatrix_twoLiftSigning [DecidableEq V] (G : SimpleGraph V)
    (τ σ' : EdgeSigning G) :
    ((G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') ℝ).charpoly.roots =
      (G.signingAdjMatrix σ' ℝ).charpoly.roots +
        (G.signingAdjMatrix (τ * σ') ℝ).charpoly.roots := by
  rw [G.charpoly_signingAdjMatrix_twoLiftSigning τ σ' ℝ,
    Polynomial.roots_mul (((G.signingAdjMatrix σ' ℝ).charpoly_monic.mul
      (G.signingAdjMatrix (τ * σ') ℝ).charpoly_monic).ne_zero)]

/-- Over `ℝ`, the multiset of adjacency eigenvalues of `G.twoLift τ` is the multiset sum of the
adjacency eigenvalues of `G` and the signed adjacency eigenvalues of `(G, τ)`. -/
theorem roots_charpoly_adjMatrix_twoLift [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : EdgeSigning G) :
    ((G.twoLift τ).adjMatrix ℝ).charpoly.roots =
      (G.adjMatrix ℝ).charpoly.roots + (G.signingAdjMatrix τ ℝ).charpoly.roots := by
  rw [G.charpoly_adjMatrix_twoLift τ ℝ,
    Polynomial.roots_mul
      (((G.adjMatrix ℝ).charpoly_monic.mul (G.signingAdjMatrix τ ℝ).charpoly_monic).ne_zero)]

/-- Set-level real eigenvalue union for a fiber-uniform signed `2`-lift. -/
theorem setOf_exists_eigenvector_twoLiftSigning (G : SimpleGraph V) (τ σ' : EdgeSigning G) :
    {μ : ℝ | ∃ x : V × Fin 2 → ℝ, x ≠ 0 ∧
        (G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') ℝ *ᵥ x = μ • x} =
      {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ G.signingAdjMatrix σ' ℝ *ᵥ x = μ • x} ∪
        {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ G.signingAdjMatrix (τ * σ') ℝ *ᵥ x = μ • x} := by
  classical
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_union, ← Matrix.mem_spectrum_iff_exists_mulVec_eq_smul,
    Matrix.mem_spectrum_iff_isRoot_charpoly, G.charpoly_signingAdjMatrix_twoLiftSigning τ σ' ℝ,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero]

/-- Set-level real eigenvalue union for an unsigned `2`-lift. -/
theorem setOf_exists_eigenvector_twoLift (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : EdgeSigning G) :
    {μ : ℝ | ∃ x : V × Fin 2 → ℝ, x ≠ 0 ∧ (G.twoLift τ).adjMatrix ℝ *ᵥ x = μ • x} =
      {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ G.adjMatrix ℝ *ᵥ x = μ • x} ∪
        {μ : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ G.signingAdjMatrix τ ℝ *ᵥ x = μ • x} := by
  have h := G.setOf_exists_eigenvector_twoLiftSigning τ 1
  rwa [G.twoLiftSigning_one τ, (G.twoLift τ).signingAdjMatrix_one ℝ, G.signingAdjMatrix_one ℝ,
    mul_one] at h

/-- **Signed spectral radius of a fiber-uniform lifted signing**:
`ρ((G.twoLift τ)^{twoLiftSigning τ σ'}) = max ρ(G^{σ'}) ρ(G^{τ · σ'})`. -/
@[simp]
theorem signedSpectralRadius_twoLiftSigning (G : SimpleGraph V) (τ σ' : EdgeSigning G) :
    (G.twoLift τ).signedSpectralRadius (G.twoLiftSigning τ σ') =
      max (G.signedSpectralRadius σ') (G.signedSpectralRadius (τ * σ')) := by
  classical
  let M_lift : Matrix (V × Fin 2) (V × Fin 2) ℂ :=
    (G.twoLift τ).signingAdjMatrix (G.twoLiftSigning τ σ') ℂ
  let M₁ : Matrix V V ℂ := G.signingAdjMatrix σ' ℂ
  let M₂ : Matrix V V ℂ := G.signingAdjMatrix (τ * σ') ℂ
  have hspec : spectrum ℂ M_lift = spectrum ℂ M₁ ∪ spectrum ℂ M₂ := by
    ext z
    simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, M_lift, M₁, M₂,
      G.charpoly_signingAdjMatrix_twoLiftSigning τ σ' ℂ, Polynomial.IsRoot, Polynomial.eval_mul,
      mul_eq_zero]
  have hof : ENNReal.ofReal ((G.twoLift τ).signedSpectralRadius (G.twoLiftSigning τ σ')) =
      ENNReal.ofReal (max (G.signedSpectralRadius σ') (G.signedSpectralRadius (τ * σ'))) := by
    simp only [ENNReal.ofReal_max, signedSpectralRadius_def, Matrix.ofReal_realSpectralRadius_eq,
      SimpleGraph.map_signingAdjMatrix _ _ Complex.ofRealHom, spectralRadius_eq_of_unital]
    change (⨆ z ∈ spectrum ℂ M_lift, (‖z‖₊ : ℝ≥0∞)) =
      (⨆ z ∈ spectrum ℂ M₁, (‖z‖₊ : ℝ≥0∞)) ⊔ (⨆ z ∈ spectrum ℂ M₂, (‖z‖₊ : ℝ≥0∞))
    rw [hspec, iSup_union]
  exact (ENNReal.ofReal_eq_ofReal_iff ((G.twoLift τ).signedSpectralRadius_nonneg _)
    (le_max_of_le_left (G.signedSpectralRadius_nonneg σ'))).mp hof

/-- Adjacency spectral radius of an unsigned `2`-lift: `ρ(G.twoLift τ) = max ρ(G) ρ(G^τ)`. -/
@[simp]
theorem adjSpectralRadius_twoLift (G : SimpleGraph V) [DecidableRel G.Adj] (τ : EdgeSigning G) :
    (G.twoLift τ).adjSpectralRadius = max G.adjSpectralRadius (G.signedSpectralRadius τ) := by
  rw [← (G.twoLift τ).signedSpectralRadius_one, ← G.twoLiftSigning_one τ,
    G.signedSpectralRadius_twoLiftSigning τ 1, G.signedSpectralRadius_one, mul_one]

/-- **Good-signing preservation on two-lifts**: if `σ` and `σ'` are both good signings of `G`, then
`G.twoLiftSigning (σ * σ') σ'` is a good signing of `G.twoLift (σ * σ')`. -/
theorem IsGoodSigning.twoLiftSigning {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ σ' : EdgeSigning G} (hσ : G.IsGoodSigning σ) (hσ' : G.IsGoodSigning σ') :
    (G.twoLift (σ * σ')).IsGoodSigning (G.twoLiftSigning (σ * σ') σ') := by
  rw [isGoodSigning_iff, maxDegree_twoLift, signedSpectralRadius_twoLiftSigning,
    mul_assoc, EdgeSigning.mul_self_eq_one, mul_one]
  exact ⟨hσ.1, max_le hσ'.2 hσ.2⟩

end Fintype

end TwoLiftSpectrum

/-! ### 3. Trivial Two-Lifts and Switching Equivalence -/

section TrivialTwoLift

variable {V : Type*}

/-- Canonical graph isomorphism between `G.twoLift 1` and the disjoint sum `G ⊕g G`. -/
def twoLiftOneIsoSum (G : SimpleGraph V) : G.twoLift 1 ≃g G ⊕g G where
  toEquiv := prodFinTwoEquivSum V
  map_rel_iff' := by
    rintro ⟨u, a⟩ ⟨v, b⟩
    fin_cases a <;> fin_cases b
    · change (G ⊕g G).Adj (Sum.inl u) (Sum.inl v) ↔ (G.twoLift 1).Adj (u, 0) (v, 0)
      rw [sum_adj_inl, twoLift_adj_iff_sign]
      exact ⟨fun huv ↦ ⟨huv, by simp [EdgeSigning.one_apply_adj huv]⟩, And.left⟩
    · change (G ⊕g G).Adj (Sum.inl u) (Sum.inr v) ↔ (G.twoLift 1).Adj (u, 0) (v, 1)
      rw [twoLift_adj_iff_sign]
      exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr u v h),
        fun ⟨huv, hs⟩ ↦ by simp [EdgeSigning.one_apply_adj huv] at hs⟩
    · change (G ⊕g G).Adj (Sum.inr u) (Sum.inl v) ↔ (G.twoLift 1).Adj (u, 1) (v, 0)
      rw [twoLift_adj_iff_sign]
      exact ⟨fun h ↦ False.elim (not_adj_sum_inl_inr v u h.symm),
        fun ⟨huv, hs⟩ ↦ by simp [EdgeSigning.one_apply_adj huv] at hs⟩
    · change (G ⊕g G).Adj (Sum.inr u) (Sum.inr v) ↔ (G.twoLift 1).Adj (u, 1) (v, 1)
      rw [sum_adj_inr, twoLift_adj_iff_sign]
      exact ⟨fun huv ↦ ⟨huv, by simp [EdgeSigning.one_apply_adj huv]⟩, And.left⟩

@[simp] theorem twoLiftOneIsoSum_apply_zero (G : SimpleGraph V) (u : V) :
    G.twoLiftOneIsoSum (u, 0) = Sum.inl u := rfl

@[simp] theorem twoLiftOneIsoSum_apply_one (G : SimpleGraph V) (u : V) :
    G.twoLiftOneIsoSum (u, 1) = Sum.inr u := rfl

@[simp] theorem twoLiftOneIsoSum_symm_inl (G : SimpleGraph V) (u : V) :
    G.twoLiftOneIsoSum.symm (Sum.inl u) = (u, 0) := rfl

@[simp] theorem twoLiftOneIsoSum_symm_inr (G : SimpleGraph V) (u : V) :
    G.twoLiftOneIsoSum.symm (Sum.inr u) = (u, 1) := rfl

/-- Existence of a fiber-preserving graph isomorphism between `G.twoLift τ` and `G.twoLift 1`. -/
def ExistsFiberIsoTwoLiftOne (G : SimpleGraph V) (τ : EdgeSigning G) : Prop :=
  ∃ e : G.twoLift τ ≃g G.twoLift 1, ∀ (v : V) (a : Fin 2), (e (v, a)).1 = v

/-- Definitional unfolding of `SimpleGraph.ExistsFiberIsoTwoLiftOne`. -/
theorem existsFiberIsoTwoLiftOne_def (G : SimpleGraph V) (τ : EdgeSigning G) :
    G.ExistsFiberIsoTwoLiftOne τ =
      (∃ e : G.twoLift τ ≃g G.twoLift 1, ∀ (v : V) (a : Fin 2), (e (v, a)).1 = v) := rfl

/-- Characterization of `SimpleGraph.ExistsFiberIsoTwoLiftOne`. -/
@[simp, grind =]
theorem existsFiberIsoTwoLiftOne_iff {G : SimpleGraph V} {τ : EdgeSigning G} :
    G.ExistsFiberIsoTwoLiftOne τ ↔
      ∃ e : G.twoLift τ ≃g G.twoLift 1, ∀ (v : V) (a : Fin 2), (e (v, a)).1 = v := Iff.rfl

private lemma neg_one_pow_fin_two_add (a b : Fin 2) :
    (-1 : ℤ) ^ ((a + b : Fin 2) : ℕ) = (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin_two_add_cancel_right (a c : Fin 2) : a + c + c = a := by
  fin_cases a <;> fin_cases c <;> decide

private lemma fin_two_eq_one_add_of_ne {b c : Fin 2} (h : b ≠ c) : b = 1 + c := by
  fin_cases b <;> fin_cases c <;> simp_all

private lemma neg_one_pow_fin_two_pm_one (c : Fin 2) :
    (-1 : ℤ) ^ (c : ℕ) = 1 ∨ (-1 : ℤ) ^ (c : ℕ) = -1 := by fin_cases c <;> simp

/-- **Characterization of trivial two-lifts via switching equivalence**: `G.twoLift τ` admits a
fiber-preserving isomorphism to `G.twoLift 1` if and only if `τ` is switching-equivalent to `1`. -/
theorem existsFiberIsoTwoLiftOne_iff_areSwitchingEquivalent_one {G : SimpleGraph V}
    {τ : EdgeSigning G} :
    G.ExistsFiberIsoTwoLiftOne τ ↔ G.AreSwitchingEquivalent τ 1 := by
  refine ⟨fun ⟨e, hfib⟩ ↦ ?_, fun ⟨s, hs, heq⟩ ↦ ?_⟩
  · let f : V → Fin 2 := fun v ↦ (e (v, 0)).2
    have hsnd : ∀ (v : V) (a : Fin 2), (e (v, a)).2 = a + f v := fun v a ↦ by
      fin_cases a
      · simp [f]
      · have hne : e (v, 1) ≠ e (v, 0) := e.injective.ne fun h ↦ by cases h
        exact fin_two_eq_one_add_of_ne fun heq2 ↦
          hne (Prod.ext ((hfib v 1).trans (hfib v 0).symm) heq2)
    let s : V → ℤ := fun v ↦ (-1 : ℤ) ^ (f v : ℕ)
    refine ⟨s, fun v ↦ neg_one_pow_fin_two_pm_one (f v), fun u v huv ↦ ?_⟩
    let b : Fin 2 := if τ s(u, v) = 1 then 0 else 1
    have hadj_τ : (G.twoLift τ).Adj (u, 0) (v, b) := by
      rw [twoLift_adj_mk_iff_eq]; simp [huv, b]
    have hadj_1 : (G.twoLift 1).Adj (e (u, 0)) (e (v, b)) := e.map_adj_iff.mpr hadj_τ
    rw [twoLift_adj_iff_sign] at hadj_τ hadj_1
    have hsign1 := hadj_1.2
    rw [hfib u 0, hfib v b, hsnd u 0, hsnd v b, neg_one_pow_fin_two_add, neg_one_pow_fin_two_add,
      EdgeSigning.one_apply_adj huv] at hsign1
    rw [EdgeSigning.one_apply_adj huv, ← hadj_τ.2]; dsimp only [s]; linarith [hsign1]
  · let f : V → Fin 2 := fun v ↦ if s v = 1 then 0 else 1
    have hsf : ∀ v, (-1 : ℤ) ^ (f v : ℕ) = s v := fun v ↦ by
      rcases hs v with hv | hv <;> simp [f, hv]
    let eqv : V × Fin 2 ≃ V × Fin 2 :=
      { toFun := fun x ↦ (x.1, x.2 + f x.1)
        invFun := fun x ↦ (x.1, x.2 + f x.1)
        left_inv := fun ⟨v, a⟩ ↦ Prod.ext rfl (fin_two_add_cancel_right a (f v))
        right_inv := fun ⟨v, a⟩ ↦ Prod.ext rfl (fin_two_add_cancel_right a (f v)) }
    refine ⟨⟨eqv, ?_⟩, fun _ _ ↦ rfl⟩
    rintro ⟨u, a⟩ ⟨v, b⟩
    simp only [eqv, Equiv.coe_fn_mk, twoLift_adj_iff_sign]
    refine and_congr_right fun huv ↦ ?_
    rw [neg_one_pow_fin_two_add, neg_one_pow_fin_two_add, hsf u, hsf v,
      EdgeSigning.one_apply_adj huv]
    have hsu_sq : s u * s u = 1 := by rcases hs u with hu | hu <;> simp [hu]
    have hsv_sq : s v * s v = 1 := by rcases hs v with hv | hv <;> simp [hv]
    have hτ1 : 1 = s u * τ s(u, v) * s v := by simpa [EdgeSigning.one_apply_adj huv] using heq huv
    constructor <;> intro h
    · calc
        (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)
          = (s u * s u) * ((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) * (s v * s v) := by
              rw [hsu_sq, hsv_sq, one_mul, mul_one]
        _ = s u * ((-1 : ℤ) ^ (a : ℕ) * s u * ((-1 : ℤ) ^ (b : ℕ) * s v)) * s v := by ring
        _ = s u * (s u * τ s(u, v) * s v) * s v := by rw [h, ← hτ1]
        _ = (s u * s u) * τ s(u, v) * (s v * s v) := by ring
        _ = τ s(u, v) := by rw [hsu_sq, hsv_sq, one_mul, mul_one]
    · calc
        (-1 : ℤ) ^ (a : ℕ) * s u * ((-1 : ℤ) ^ (b : ℕ) * s v)
          = s u * ((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) * s v := by ring
        _ = s u * τ s(u, v) * s v := by rw [h]
        _ = 1 := hτ1.symm

/-- `σ * σ'` is switching-equivalent to `1` if and only if `σ` and `σ'` are switching-equivalent. -/
theorem areSwitchingEquivalent_mul_one_iff {G : SimpleGraph V} {σ σ' : EdgeSigning G} :
    G.AreSwitchingEquivalent (σ * σ') 1 ↔ G.AreSwitchingEquivalent σ σ' := by
  refine ⟨fun ⟨s, hs, heq⟩ ↦ ⟨s, hs, fun u v huv ↦ ?_⟩,
    fun ⟨s, hs, heq⟩ ↦ ⟨s, hs, fun u v huv ↦ ?_⟩⟩
  · have h1 : 1 = s u * (σ s(u, v) * σ' s(u, v)) * s v := by
      simpa [EdgeSigning.one_apply_adj huv] using heq huv
    have hsq : σ' s(u, v) * σ' s(u, v) = 1 := σ'.mul_self_of_mem_edgeSet (G.mem_edgeSet.mpr huv)
    calc
      σ' s(u, v) = (s u * (σ s(u, v) * σ' s(u, v)) * s v) * σ' s(u, v) := by rw [← h1, one_mul]
      _ = (s u * σ s(u, v) * s v) * (σ' s(u, v) * σ' s(u, v)) := by ring
      _ = s u * σ s(u, v) * s v := by rw [hsq, mul_one]
  · have hsu_sq : s u * s u = 1 := by rcases hs u with hu | hu <;> simp [hu]
    have hsv_sq : s v * s v = 1 := by rcases hs v with hv | hv <;> simp [hv]
    have hσ_sq : σ s(u, v) * σ s(u, v) = 1 := σ.mul_self_of_mem_edgeSet (G.mem_edgeSet.mpr huv)
    rw [EdgeSigning.one_apply_adj huv, EdgeSigning.mul_apply, heq huv]
    calc
      1 = (s u * s u) * (σ s(u, v) * σ s(u, v)) * (s v * s v) := by
            rw [hsu_sq, hσ_sq, hsv_sq, mul_one, mul_one]
      _ = s u * (σ s(u, v) * (s u * σ s(u, v) * s v)) * s v := by ring

/-- `G.twoLift (σ * σ')` admits a fiber-preserving isomorphism to `G.twoLift 1` if and only if `σ`
and `σ'` are switching-equivalent. -/
theorem existsFiberIsoTwoLiftOne_mul_iff_areSwitchingEquivalent {G : SimpleGraph V}
    {σ σ' : EdgeSigning G} :
    G.ExistsFiberIsoTwoLiftOne (σ * σ') ↔ G.AreSwitchingEquivalent σ σ' :=
  existsFiberIsoTwoLiftOne_iff_areSwitchingEquivalent_one.trans areSwitchingEquivalent_mul_one_iff

end TrivialTwoLift

/-! ### 4. Signed Neighborhoods and Signed Equitable Partitions -/

section SignedNeighborhoods

variable {V : Type*} [Fintype V]

/-- Positive neighborhood `N⁺(u) = {v ∈ V | σ s(u, v) = 1}` under an edge signing `σ`. -/
def posNeighborFinset (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ σ s(u, v) = 1

/-- Definitional unfolding of `SimpleGraph.posNeighborFinset`. -/
theorem posNeighborFinset_def (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) :
    G.posNeighborFinset σ u = Finset.univ.filter fun v ↦ σ s(u, v) = 1 := rfl

@[simp, grind =]
theorem mem_posNeighborFinset_iff {G : SimpleGraph V} {σ : EdgeSigning G} {u v : V} :
    v ∈ G.posNeighborFinset σ u ↔ σ s(u, v) = 1 := by simp [posNeighborFinset]

/-- Membership in `G.posNeighborFinset σ u` in terms of adjacency and positive sign. -/
theorem mem_posNeighborFinset_iff_adj {G : SimpleGraph V} {σ : EdgeSigning G} {u v : V} :
    v ∈ G.posNeighborFinset σ u ↔ G.Adj u v ∧ σ s(u, v) = 1 :=
  mem_posNeighborFinset_iff.trans (edgeSigning_eq_one_iff_adj σ)

/-- Negative neighborhood `N⁻(u) = {v ∈ V | σ s(u, v) = -1}` under an edge signing `σ`. -/
def negNeighborFinset (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ σ s(u, v) = -1

/-- Definitional unfolding of `SimpleGraph.negNeighborFinset`. -/
theorem negNeighborFinset_def (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) :
    G.negNeighborFinset σ u = Finset.univ.filter fun v ↦ σ s(u, v) = -1 := rfl

@[simp, grind =]
theorem mem_negNeighborFinset_iff {G : SimpleGraph V} {σ : EdgeSigning G} {u v : V} :
    v ∈ G.negNeighborFinset σ u ↔ σ s(u, v) = -1 := by simp [negNeighborFinset]

/-- Membership in `G.negNeighborFinset σ u` in terms of adjacency and negative sign. -/
theorem mem_negNeighborFinset_iff_adj {G : SimpleGraph V} {σ : EdgeSigning G} {u v : V} :
    v ∈ G.negNeighborFinset σ u ↔ G.Adj u v ∧ σ s(u, v) = -1 :=
  mem_negNeighborFinset_iff.trans (edgeSigning_eq_neg_one_iff_adj σ)

/-- For every vertex `u`, `N⁺(u)` and `N⁻(u)` are disjoint. -/
theorem disjoint_posNeighborFinset_negNeighborFinset (G : SimpleGraph V) (σ : EdgeSigning G)
    (u : V) : Disjoint (G.posNeighborFinset σ u) (G.negNeighborFinset σ u) := by
  rw [Finset.disjoint_left]
  intro v hpos hneg
  rw [mem_posNeighborFinset_iff] at hpos; rw [mem_negNeighborFinset_iff] at hneg; omega

section DecidableEq

variable [DecidableEq V]

/-- The union of the positive and negative neighborhoods of `u` equals `G.neighborFinset u`. -/
theorem posNeighborFinset_union_negNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : EdgeSigning G) (u : V) :
    G.posNeighborFinset σ u ∪ G.negNeighborFinset σ u = G.neighborFinset u := by
  ext v
  simp only [Finset.mem_union, mem_posNeighborFinset_iff, mem_negNeighborFinset_iff,
    mem_neighborFinset]
  refine ⟨fun h ↦ ?_, σ.apply_adj_pm_one⟩
  rcases h with h1 | hm1
  · exact ((edgeSigning_eq_one_iff_adj σ).mp h1).1
  · exact ((edgeSigning_eq_neg_one_iff_adj σ).mp hm1).1

/-- The negative neighborhood `N⁻(u)` equals `G.neighborFinset u \ G.posNeighborFinset σ u`. -/
theorem negNeighborFinset_eq_sdiff (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : EdgeSigning G) (u : V) :
    G.negNeighborFinset σ u = G.neighborFinset u \ G.posNeighborFinset σ u := by
  rw [← G.posNeighborFinset_union_negNeighborFinset σ u,
    Finset.union_sdiff_cancel_left (G.disjoint_posNeighborFinset_negNeighborFinset σ u)]

/-- The signed degree `d(u, S) = |N⁺(u) ∩ S| - |N⁻(u) ∩ S|` of a vertex `u` into `S : Finset V`. -/
def signedSetDegree (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) (S : Finset V) : ℤ :=
  ((G.posNeighborFinset σ u ∩ S).card : ℤ) - ((G.negNeighborFinset σ u ∩ S).card : ℤ)

/-- Definitional unfolding of `SimpleGraph.signedSetDegree`. -/
theorem signedSetDegree_def (G : SimpleGraph V) (σ : EdgeSigning G) (u : V) (S : Finset V) :
    G.signedSetDegree σ u S =
      ((G.posNeighborFinset σ u ∩ S).card : ℤ) - ((G.negNeighborFinset σ u ∩ S).card : ℤ) := rfl

/-- Over any ring `R`, `(G.signedSetDegree σ u S : R) = ∑ v ∈ S, G.signingAdjMatrix σ R u v`. -/
theorem cast_signedSetDegree_eq_sum (G : SimpleGraph V) (σ : EdgeSigning G) (R : Type*) [Ring R]
    (u : V) (S : Finset V) :
    (G.signedSetDegree σ u S : R) = ∑ v ∈ S, G.signingAdjMatrix σ R u v := by
  have hentry : ∀ v : V, G.signingAdjMatrix σ R u v =
      (if v ∈ G.posNeighborFinset σ u then (1 : R) else 0) -
        (if v ∈ G.negNeighborFinset σ u then (1 : R) else 0) := fun v ↦ by
    simp only [signingAdjMatrix_apply, mem_posNeighborFinset_iff, mem_negNeighborFinset_iff]
    by_cases huv : G.Adj u v
    · rcases σ.apply_adj_pm_one huv with h | h <;> simp [h]
    · simp [σ.apply_of_not_adj huv]
  calc
    (G.signedSetDegree σ u S : R)
      = ((G.posNeighborFinset σ u ∩ S).card : R) - ((G.negNeighborFinset σ u ∩ S).card : R) := by
          rw [signedSetDegree_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    _ = (∑ v ∈ S, if v ∈ G.posNeighborFinset σ u then (1 : R) else 0) -
          (∑ v ∈ S, if v ∈ G.negNeighborFinset σ u then (1 : R) else 0) := by
          rw [Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.filter_mem_eq_inter, Finset.inter_comm S, Finset.inter_comm S]
    _ = ∑ v ∈ S, G.signingAdjMatrix σ R u v := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ (hentry v).symm

end DecidableEq

end SignedNeighborhoods

section PartitionDefs

/-- Characteristic matrix `P ∈ M_{V, κ}(R)` of a cell map `π : V → κ` (`1` if `π u = j`, else `0`).
-/
def partitionCharMatrix {V κ : Type*} [DecidableEq κ] (π : V → κ) (R : Type*) [Zero R] [One R] :
    Matrix V κ R :=
  Matrix.of fun u j ↦ if π u = j then 1 else 0

/-- Definitional unfolding of `SimpleGraph.partitionCharMatrix`. -/
theorem partitionCharMatrix_def {V κ : Type*} [DecidableEq κ] (π : V → κ) (R : Type*)
    [Zero R] [One R] :
    partitionCharMatrix π R = Matrix.of fun u j ↦ if π u = j then 1 else 0 := rfl

@[simp, grind =]
theorem partitionCharMatrix_apply {V κ : Type*} [DecidableEq κ] (π : V → κ) (R : Type*)
    [Zero R] [One R] (u : V) (j : κ) :
    partitionCharMatrix π R u j = if π u = j then 1 else 0 := rfl

/-- Multiplying `partitionCharMatrix π R` on the right by `y : κ → R` produces `y ∘ π`. -/
@[simp]
theorem partitionCharMatrix_mulVec {V κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]
    (π : V → κ) (y : κ → R) :
    partitionCharMatrix π R *ᵥ y = y ∘ π := by
  ext u
  simp [Matrix.mulVec, dotProduct, partitionCharMatrix_apply]

variable {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]

/-- A cell map `π : V → κ` is a **signed equitable partition** of `(G, σ)` with integer quotient
matrix `B : Matrix κ κ ℤ` if `d(u, π⁻¹({j})) = B (π u) j` for all `u : V` and `j : κ`. -/
def IsSignedEquitablePartition (G : SimpleGraph V) (σ : EdgeSigning G) (π : V → κ)
    (B : Matrix κ κ ℤ) : Prop :=
  ∀ (u : V) (j : κ), G.signedSetDegree σ u (Finset.univ.filter fun v ↦ π v = j) = B (π u) j

/-- Definitional unfolding of `SimpleGraph.IsSignedEquitablePartition`. -/
theorem isSignedEquitablePartition_def (G : SimpleGraph V) (σ : EdgeSigning G) (π : V → κ)
    (B : Matrix κ κ ℤ) : G.IsSignedEquitablePartition σ π B =
      (∀ (u : V) (j : κ), G.signedSetDegree σ u (Finset.univ.filter fun v ↦ π v = j) =
        B (π u) j) := rfl

/-- Characterization of `SimpleGraph.IsSignedEquitablePartition`. -/
@[simp, grind =]
theorem isSignedEquitablePartition_iff {G : SimpleGraph V} {σ : EdgeSigning G} {π : V → κ}
    {B : Matrix κ κ ℤ} : G.IsSignedEquitablePartition σ π B ↔
      ∀ (u : V) (j : κ), G.signedSetDegree σ u (Finset.univ.filter fun v ↦ π v = j) =
        B (π u) j := Iff.rfl

/-- Cell-invariance characterization of existence of a quotient matrix `B` for `(G, σ, π)`. -/
theorem exists_isSignedEquitablePartition_iff (G : SimpleGraph V) (σ : EdgeSigning G)
    (π : V → κ) :
    (∃ B : Matrix κ κ ℤ, G.IsSignedEquitablePartition σ π B) ↔
      ∀ i j : κ, ∀ u₁ u₂ : V, π u₁ = i → π u₂ = i →
        G.signedSetDegree σ u₁ (Finset.univ.filter (π · = j)) =
          G.signedSetDegree σ u₂ (Finset.univ.filter (π · = j)) := by
  classical
  refine ⟨fun ⟨B, hB⟩ i j u₁ u₂ hu₁ hu₂ ↦ by rw [hB u₁ j, hB u₂ j, hu₁, hu₂], fun hinv ↦ ?_⟩
  refine ⟨Matrix.of fun i j ↦
    if h : ∃ u : V, π u = i then G.signedSetDegree σ h.choose (Finset.univ.filter (π · = j)) else 0,
    fun u j ↦ ?_⟩
  have hex : ∃ w : V, π w = π u := ⟨u, rfl⟩
  simp only [Matrix.of_apply, hex, ↓reduceDIte]
  exact hinv (π u) j u hex.choose rfl hex.choose_spec

/-- Uniqueness of the quotient matrix `B` when `π : V → κ` is surjective. -/
theorem IsSignedEquitablePartition.unique_of_surjective {G : SimpleGraph V} {σ : EdgeSigning G}
    {π : V → κ} {B₁ B₂ : Matrix κ κ ℤ} (hπ : Function.Surjective π)
    (h₁ : G.IsSignedEquitablePartition σ π B₁) (h₂ : G.IsSignedEquitablePartition σ π B₂) :
    B₁ = B₂ := by
  ext i j; obtain ⟨u, rfl⟩ := hπ i; rw [← h₁ u j, ← h₂ u j]

/-- Equivalence between `SimpleGraph.IsSignedEquitablePartition` and
`Matrix.IsEquitablePartition` for the integer signed adjacency matrix `G.signingAdjMatrix σ ℤ`. -/
theorem isSignedEquitablePartition_iff_matrix (G : SimpleGraph V) (σ : EdgeSigning G)
    (π : V → κ) (B : Matrix κ κ ℤ) :
    G.IsSignedEquitablePartition σ π B ↔
      Matrix.IsEquitablePartition π B (G.signingAdjMatrix σ ℤ) := by
  refine forall₂_congr fun u j ↦ ?_
  have hsum := G.cast_signedSetDegree_eq_sum σ ℤ u (Finset.univ.filter fun v ↦ π v = j)
  rw [Int.cast_id] at hsum
  rw [hsum]

/-- Forget a `SimpleGraph.IsSignedEquitablePartition` proof to `Matrix.IsEquitablePartition` on
`G.signingAdjMatrix σ ℤ`. -/
theorem IsSignedEquitablePartition.toMatrix_int {G : SimpleGraph V} {σ : EdgeSigning G}
    {π : V → κ} {B : Matrix κ κ ℤ} (h : G.IsSignedEquitablePartition σ π B) :
    Matrix.IsEquitablePartition π B (G.signingAdjMatrix σ ℤ) :=
  (isSignedEquitablePartition_iff_matrix G σ π B).mp h

/-- Cast a `SimpleGraph.IsSignedEquitablePartition` proof to `Matrix.IsEquitablePartition` over any
ring `R` with quotient matrix `B.map (Int.castRingHom R)`. -/
theorem IsSignedEquitablePartition.toMatrix {G : SimpleGraph V} {σ : EdgeSigning G}
    {π : V → κ} {B : Matrix κ κ ℤ} (h : G.IsSignedEquitablePartition σ π B)
    (R : Type*) [Ring R] :
    Matrix.IsEquitablePartition π (B.map (Int.castRingHom R)) (G.signingAdjMatrix σ R) := by
  intro u j
  have hsum := G.cast_signedSetDegree_eq_sum σ R u (Finset.univ.filter fun v ↦ π v = j)
  rw [← hsum, h u j, Matrix.map_apply, Int.coe_castRingHom]

end PartitionDefs

section QuotientIntertwining

private lemma injective_mulVec_partitionCharMatrix {V κ R : Type*} [Fintype κ] [DecidableEq κ]
    [Semiring R] {π : V → κ} (hπ : Function.Surjective π) :
    Function.Injective (fun y : κ → R ↦ partitionCharMatrix π R *ᵥ y) := by
  intro y₁ y₂ heq
  ext j
  obtain ⟨u, rfl⟩ := hπ j
  simpa using congrFun heq u

variable {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph V} {σ : EdgeSigning G} {π : V → κ} {B : Matrix κ κ ℤ}

/-- **Quotient intertwining for signed equitable partitions**: `A(G^σ) P = P B` over any ring `R`.
-/
theorem IsSignedEquitablePartition.signingAdjMatrix_mul_charMatrix
    (h : G.IsSignedEquitablePartition σ π B) (R : Type*) [Ring R] :
    G.signingAdjMatrix σ R * partitionCharMatrix π R =
      partitionCharMatrix π R * B.map (Int.castRingHom R) := by
  ext u j
  have lhs_eq : (G.signingAdjMatrix σ R * partitionCharMatrix π R) u j = (B (π u) j : R) := by
    rw [Matrix.mul_apply]
    simp only [partitionCharMatrix_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite,
      Finset.sum_const_zero, add_zero]
    rw [← G.cast_signedSetDegree_eq_sum σ R u, h u j]
  have rhs_eq :
      (partitionCharMatrix π R * B.map (Int.castRingHom R)) u j = (B (π u) j : R) := by
    rw [Matrix.mul_apply]; simp [partitionCharMatrix_apply]
  rw [lhs_eq, rhs_eq]

/-- **Power intertwining for signed equitable partitions**: `(A(G^σ))^r P = P B^r` over any ring
`R`. -/
theorem IsSignedEquitablePartition.signingAdjMatrix_pow_mul_charMatrix
    (h : G.IsSignedEquitablePartition σ π B) (R : Type*) [Ring R] (r : ℕ) :
    (G.signingAdjMatrix σ R) ^ r * partitionCharMatrix π R =
      partitionCharMatrix π R * (B.map (Int.castRingHom R)) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Matrix.mul_assoc, h.signingAdjMatrix_mul_charMatrix R, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← pow_succ]

/-- **Right lifting for signed equitable partitions**: `A(G^σ) (P y) = P (B y)`. -/
theorem IsSignedEquitablePartition.mulVec_charMatrix
    (h : G.IsSignedEquitablePartition σ π B) {R : Type*} [Ring R] (y : κ → R) :
    G.signingAdjMatrix σ R *ᵥ (partitionCharMatrix π R *ᵥ y) =
      partitionCharMatrix π R *ᵥ (B.map (Int.castRingHom R) *ᵥ y) := by
  rw [partitionCharMatrix_mulVec, partitionCharMatrix_mulVec, (h.toMatrix R).mulVec_comp y]

/-- **Left projection for signed equitable partitions**: if `A(G^σ) X = μ • X`, then
`Bᵀ (Pᵀ X) = μ • (Pᵀ X)`. -/
theorem IsSignedEquitablePartition.transpose_mulVec_charMatrix_transpose
    (h : G.IsSignedEquitablePartition σ π B) {R : Type*} [CommRing R]
    {X : V → R} {μ : R} (hX : G.signingAdjMatrix σ R *ᵥ X = μ • X) :
    (B.map (Int.castRingHom R))ᵀ *ᵥ ((partitionCharMatrix π R)ᵀ *ᵥ X) =
      μ • ((partitionCharMatrix π R)ᵀ *ᵥ X) := by
  calc
    (B.map (Int.castRingHom R))ᵀ *ᵥ ((partitionCharMatrix π R)ᵀ *ᵥ X)
      = (partitionCharMatrix π R * B.map (Int.castRingHom R))ᵀ *ᵥ X := by
          rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]
    _ = (G.signingAdjMatrix σ R * partitionCharMatrix π R)ᵀ *ᵥ X := by
          rw [h.signingAdjMatrix_mul_charMatrix R]
    _ = (partitionCharMatrix π R)ᵀ *ᵥ (G.signingAdjMatrix σ R *ᵥ X) := by
          rw [Matrix.transpose_mul, G.transpose_signingAdjMatrix σ R, Matrix.mulVec_mulVec]
    _ = μ • ((partitionCharMatrix π R)ᵀ *ᵥ X) := by rw [hX, Matrix.mulVec_smul]

/-- Over any field `K`, if `A(G^σ) X = μ • X` and `Pᵀ X ≠ 0`, then `μ` is a root of `B_K.charpoly`.
-/
theorem IsSignedEquitablePartition.isRoot_charpoly_of_charMatrix_transpose_mulVec_ne_zero
    (h : G.IsSignedEquitablePartition σ π B) {K : Type*} [Field K]
    {X : V → K} {μ : K} (hX : G.signingAdjMatrix σ K *ᵥ X = μ • X)
    (hne : (partitionCharMatrix π K)ᵀ *ᵥ X ≠ 0) :
    ((B.map (Int.castRingHom K)).charpoly).IsRoot μ := by
  have heig := h.transpose_mulVec_charMatrix_transpose hX
  have hmem : μ ∈ spectrum K ((B.map (Int.castRingHom K))ᵀ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨(partitionCharMatrix π K)ᵀ *ᵥ X, hne, heig⟩
  rw [← Matrix.charpoly_transpose]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem

/-- **Characteristic polynomial divisibility for surjective signed equitable partitions**: over any
field `K`, if `π` is surjective, `(B.map (Int.castRingHom K)).charpoly ∣
(G.signingAdjMatrix σ K).charpoly`. -/
theorem IsSignedEquitablePartition.charpoly_dvd
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π)
    (K : Type*) [Field K] :
    (B.map (Int.castRingHom K)).charpoly ∣ (G.signingAdjMatrix σ K).charpoly :=
  (h.toMatrix K).charpoly_dvd hπ

/-- Over any field `K`, if `π` is surjective, every characteristic root of the quotient matrix
`B.map (Int.castRingHom K)` is a characteristic root of `G.signingAdjMatrix σ K`. -/
theorem IsSignedEquitablePartition.isRoot_charpoly
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π)
    {K : Type*} [Field K] {μ : K}
    (hμ : ((B.map (Int.castRingHom K)).charpoly).IsRoot μ) :
    ((G.signingAdjMatrix σ K).charpoly).IsRoot μ :=
  (h.toMatrix K).isRoot_charpoly hπ hμ

/-- Set-level spectrum inclusion for a surjective signed equitable partition over any field `K`.
-/
theorem IsSignedEquitablePartition.setOf_isRoot_charpoly_subset
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π)
    (K : Type*) [Field K] :
    {μ : K | ((B.map (Int.castRingHom K)).charpoly).IsRoot μ} ⊆
      {μ : K | ((G.signingAdjMatrix σ K).charpoly).IsRoot μ} :=
  (h.toMatrix K).setOf_isRoot_charpoly_subset hπ

/-- Multiset-level root inclusion for a surjective signed equitable partition over any field `K`. -/
theorem IsSignedEquitablePartition.roots_charpoly_le
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π)
    (K : Type*) [Field K] :
    (B.map (Int.castRingHom K)).charpoly.roots ≤ (G.signingAdjMatrix σ K).charpoly.roots :=
  (h.toMatrix K).roots_charpoly_le hπ

/-- Over `ℝ`, if `π` is surjective, `(B.map (Int.castRingHom ℝ)).charpoly` splits completely over
`ℝ`. -/
theorem IsSignedEquitablePartition.splits_charpoly
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π) :
    (B.map (Int.castRingHom ℝ)).charpoly.Splits :=
  (h.toMatrix ℝ).splits_charpoly hπ (G.isHermitian_signingAdjMatrix_real σ)

/-- Over any field `K`, if `π` is surjective, every root `μ` of
`(B.map (Int.castRingHom K)).charpoly` admits a nonzero lifted eigenvector `X : V → K` for
`G.signingAdjMatrix σ K`. -/
theorem IsSignedEquitablePartition.exists_eigenvector_of_isRoot_charpoly
    (h : G.IsSignedEquitablePartition σ π B) (hπ : Function.Surjective π)
    {K : Type*} [Field K] {μ : K}
    (hμ : ((B.map (Int.castRingHom K)).charpoly).IsRoot μ) :
    ∃ X : V → K, X ≠ 0 ∧ G.signingAdjMatrix σ K *ᵥ X = μ • X := by
  obtain ⟨y, hy_ne, hy_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ)
  refine ⟨partitionCharMatrix π K *ᵥ y, fun h0 ↦ hy_ne (injective_mulVec_partitionCharMatrix hπ ?_),
    ?_⟩
  · exact h0.trans (Matrix.mulVec_zero _).symm
  · rw [h.mulVec_charMatrix y, hy_eig, Matrix.mulVec_smul]

end QuotientIntertwining

/-! ### 5. Concrete `[Nontrivial]` Witnesses on `completeGraph (Fin 3)` -/

section Witnesses

/-- The trivial `2`-lift `(completeGraph (Fin 3)).twoLift 1` is disconnected (`K₃ ⊕g K₃`). -/
theorem not_connected_twoLift_one_completeGraph_fin_three :
    ¬ ((completeGraph (Fin 3)).twoLift 1).Connected := fun hconn ↦
  not_reachable_sum_inl_inr (G := completeGraph (Fin 3)) (H := completeGraph (Fin 3)) 0 0
    ((hconn.preconnected (0, 0) (0, 1)).map (completeGraph (Fin 3)).twoLiftOneIsoSum.toHom)

/-- The all-`-1` `2`-lift `(completeGraph (Fin 3)).twoLift (negOne K₃)` is connected (`C₆`). -/
theorem connected_twoLift_negOne_completeGraph_fin_three :
    ((completeGraph (Fin 3)).twoLift
      (EdgeSigning.negOne (completeGraph (Fin 3)))).Connected := by
  let G := completeGraph (Fin 3)
  let τ := EdgeSigning.negOne G
  have hadj : ∀ (u v : Fin 3) (a b : Fin 2), u ≠ v → a ≠ b → (G.twoLift τ).Adj (u, a) (v, b) :=
    fun _ _ _ _ huv hab ↦ ⟨huv, Or.inr ⟨EdgeSigning.negOne_apply_adj huv, hab⟩⟩
  have hreach0 : ∀ x : Fin 3 × Fin 2, (G.twoLift τ).Reachable (0, 0) x := by
    rintro ⟨u, a⟩; fin_cases u <;> fin_cases a
    · exact Reachable.refl (0, 0)
    · exact ((hadj 0 1 0 1 (by decide) (by decide)).reachable.trans
        (hadj 1 2 1 0 (by decide) (by decide)).reachable).trans
        (hadj 2 0 0 1 (by decide) (by decide)).reachable
    · exact (hadj 0 2 0 1 (by decide) (by decide)).reachable.trans
        (hadj 2 1 1 0 (by decide) (by decide)).reachable
    · exact (hadj 0 1 0 1 (by decide) (by decide)).reachable
    · exact (hadj 0 1 0 1 (by decide) (by decide)).reachable.trans
        (hadj 1 2 1 0 (by decide) (by decide)).reachable
    · exact (hadj 0 2 0 1 (by decide) (by decide)).reachable
  exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩

/-- `(completeGraph (Fin 3)).twoLift (negOne K₃)` admits no fiber-preserving isomorphism to
`(completeGraph (Fin 3)).twoLift 1`. -/
theorem not_existsFiberIsoTwoLiftOne_negOne_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).ExistsFiberIsoTwoLiftOne
      (EdgeSigning.negOne (completeGraph (Fin 3))) := by
  rw [existsFiberIsoTwoLiftOne_iff_areSwitchingEquivalent_one]
  exact fun h ↦ not_areSwitchingEquivalent_one_negOne_completeGraph_fin_three h.symm

/-- Non-degenerate `2`-cell signed equitable partition witness on `K₃ = completeGraph (Fin 3)`. -/
theorem exists_nontrivial_signedEquitablePartition_completeGraph_fin_three :
    ∃ (σ : EdgeSigning (completeGraph (Fin 3))) (π : Fin 3 → Fin 2) (B : Matrix (Fin 2) (Fin 2) ℤ),
      Function.Surjective π ∧ σ ≠ 1 ∧ B 0 1 ≠ B 1 0 ∧
        (completeGraph (Fin 3)).IsSignedEquitablePartition σ π B := by
  let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  let σ : EdgeSigning G :=
    { toFun := fun e ↦ if e.IsDiag then 0 else if e = s(1, 2) then -1 else 1
      mem_pm_one := Sym2.ind fun u v huv ↦ by
        have hnd : ¬ (s(u, v)).IsDiag := (Sym2.mk_isDiag_iff.not).mpr (G.mem_edgeSet.mp huv)
        by_cases h12 : s(u, v) = s(1, 2) <;> simp [hnd, h12]
      eq_zero_of_notMem := Sym2.ind fun u v huv ↦ by
        have hd : (s(u, v)).IsDiag :=
          Sym2.mk_isDiag_iff.mpr (by_contra fun hne ↦ huv (G.mem_edgeSet.mpr hne))
        simp [hd] }
  let π : Fin 3 → Fin 2 := ![0, 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then 1 else -1)
  refine ⟨σ, π, B, fun j ↦ by fin_cases j; exacts [⟨0, rfl⟩, ⟨1, rfl⟩], ?_, by decide, fun u j ↦ ?_⟩
  · intro h1
    have h12 : σ s(1, 2) = (1 : EdgeSigning G) s(1, 2) := by rw [h1]
    rw [EdgeSigning.one_apply_adj (by decide : G.Adj 1 2)] at h12
    change (if (s((1 : Fin 3), 2)).IsDiag then (0 : ℤ) else if s(1, 2) = s(1, 2) then -1 else 1) =
      1 at h12
    have hnd : ¬ (s((1 : Fin 3), 2)).IsDiag := by simp [Sym2.mk_isDiag_iff]
    simp [hnd] at h12
  · have hσ_apply : ∀ e : Sym2 (Fin 3),
        σ e = if e.IsDiag then 0 else if e = s(1, 2) then -1 else 1 := fun _ ↦ rfl
    have hsum := G.cast_signedSetDegree_eq_sum σ ℤ u (Finset.univ.filter fun v ↦ π v = j)
    rw [Int.cast_id] at hsum; rw [hsum]
    fin_cases u <;> fin_cases j <;>
      simp [Finset.sum_filter, Fin.sum_univ_three, signingAdjMatrix_apply, hσ_apply, π, B,
        Sym2.mk_isDiag_iff]

end Witnesses

end SimpleGraph
