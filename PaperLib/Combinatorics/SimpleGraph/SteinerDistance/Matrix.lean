/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.SteinerDistance.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The $k$-Steiner Distance Matrix of a Simple Graph

This module introduces the *$k$-Steiner distance matrix*
`PaperLib.SimpleGraph.steinerDistMatrix G R k` of a simple graph `G : SimpleGraph V` with entries
in a type `R` equipped with `[NatCast R]`, indexed by the $k$-element vertex subsets
`{S : Finset V // S.card = k}`, and develops its algebraic, isomorphism-invariance, rank, and
specialization theory:

1. **Definition and matrix symmetries (`PaperLib.SimpleGraph.steinerDistMatrix`)**: the
   `(X₁, X₂)`-entry of `steinerDistMatrix G R k` is
   `(steinerDist G ((X₁.1 : Set V) ∪ (X₂.1 : Set V)) : R)`. We establish the finset-union
   evaluation formula under `[DecidableEq V]`, diagonal evaluation
   `(steinerDist G (X.1 : Set V) : R)` (vanishing for `k ≤ 1` and strictly positive over `ℝ` on
   connected graphs for `2 ≤ k`), symmetry, Hermiticity over star semirings, entrywise
   nonnegativity over `ℝ`, vanishing at `k = 0` and when `Fintype.card V < k`, and entrywise
   antitonicity under edge addition on connected graphs.
2. **Graph isomorphism reindexing and rank invariance
   (`PaperLib.SimpleGraph.Iso.powersetCardEquiv`,
   `PaperLib.SimpleGraph.Iso.reindex_steinerDistMatrix`,
   `PaperLib.SimpleGraph.Iso.rank_steinerDistMatrix_eq`)**: a graph isomorphism `e : G ≃g H`
   induces an equivalence `Iso.powersetCardEquiv e k` on $k$-subsets that conjugates
   `steinerDistMatrix G R k` to `steinerDistMatrix H R k` via `Matrix.reindex`, yielding equality of
   matrix ranks over any commutative semiring on finite graphs.
3. **Specializations at $k = 1$, complete and path graphs, and concrete witnesses
   (`PaperLib.SimpleGraph.singletonPowersetCardOneEquiv`,
   `PaperLib.SimpleGraph.Connected.submatrix_steinerDistMatrix_one`,
   `PaperLib.SimpleGraph.steinerDistMatrix_top_apply`)**: for connected graphs, reindexing
   `steinerDistMatrix G R 1` along singletons `v ↦ {v}` recovers the classical all-pairs distance
   matrix `G.distanceMatrix R` (hence preserving matrix rank); on complete graphs `⊤`, the
   `(X₁, X₂)`-entry is `(X₁.1 ∪ X₂.1).card - 1`; on path graphs `pathGraph m`, entries equal the
   index span of `X₁.1 ∪ X₂.1`; and concrete benchmarks establish `rank = 1` on `pathGraph 2` at
   `k = 2`, off-diagonal entry `2` on `pathGraph 3` at `k = 2`, and `rank = 0` on the disconnected
   graph `⊥ : SimpleGraph (Fin 2)`.

## Main definitions

- `PaperLib.SimpleGraph.steinerDistMatrix`: the $k$-Steiner distance matrix indexed by
  $k$-element vertex subsets.
- `PaperLib.SimpleGraph.Iso.powersetCardEquiv`: bijection on $k$-element vertex subsets induced by
  a graph isomorphism.
- `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv`: canonical equivalence between vertices and
  singleton subsets.
- `PaperLib.SimpleGraph.instUniquePowersetCardFin`: `Unique` instance on $n$-element subsets of
  `Fin n`.

## Main results

- `PaperLib.SimpleGraph.steinerDistMatrix_def`, `PaperLib.SimpleGraph.steinerDistMatrix_apply`,
  `PaperLib.SimpleGraph.steinerDistMatrix_apply_coe_union`,
  `PaperLib.SimpleGraph.steinerDistMatrix_self`,
  `PaperLib.SimpleGraph.steinerDistMatrix_self_of_le_one`,
  `PaperLib.SimpleGraph.Connected.steinerDistMatrix_self_pos`,
  `PaperLib.SimpleGraph.isSymm_steinerDistMatrix`,
  `PaperLib.SimpleGraph.isHermitian_steinerDistMatrix`,
  `PaperLib.SimpleGraph.steinerDistMatrix_nonneg`, `PaperLib.SimpleGraph.steinerDistMatrix_zero`,
  `PaperLib.SimpleGraph.steinerDistMatrix_eq_zero_of_card_lt`,
  `PaperLib.SimpleGraph.Connected.steinerDistMatrix_anti_real`
- `PaperLib.SimpleGraph.Iso.powersetCardEquiv_apply_val`,
  `PaperLib.SimpleGraph.Iso.powersetCardEquiv_apply_coe`,
  `PaperLib.SimpleGraph.Iso.powersetCardEquiv_symm`,
  `PaperLib.SimpleGraph.Iso.powersetCardEquiv_refl`,
  `PaperLib.SimpleGraph.Iso.powersetCardEquiv_comp`,
  `PaperLib.SimpleGraph.Iso.reindex_steinerDistMatrix`,
  `PaperLib.SimpleGraph.Iso.rank_steinerDistMatrix_eq`
- `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv_apply_val`,
  `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv_apply_coe`,
  `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv_symm_singleton`,
  `PaperLib.SimpleGraph.Connected.submatrix_steinerDistMatrix_one`,
  `PaperLib.SimpleGraph.Connected.rank_steinerDistMatrix_one_eq`,
  `PaperLib.SimpleGraph.steinerDistMatrix_top_apply`,
  `PaperLib.SimpleGraph.steinerDistMatrix_top_apply_ncard`,
  `PaperLib.SimpleGraph.steinerDistMatrix_top_self`,
  `PaperLib.SimpleGraph.steinerDistMatrix_pathGraph_apply`
- `PaperLib.SimpleGraph.steinerDistMatrix_pathGraph_two_eq_one`,
  `PaperLib.SimpleGraph.rank_steinerDistMatrix_pathGraph_two`,
  `PaperLib.SimpleGraph.steinerDistMatrix_pathGraph_three_offDiag`,
  `PaperLib.SimpleGraph.rank_steinerDistMatrix_bot_fin_two`

## References

- A. Azimi and S. Sivasubramanian, *The 2-Steiner distance matrix of a tree*, Linear Algebra and its
  Applications 655 (2022), 65–86. DOI: `10.1016/j.laa.2022.09.007`.
- M. Edelberg, M. R. Garey, and R. L. Graham, *On the distance matrix of a tree*, Discrete
  Mathematics 14 (1976), no. 1, 23–39. DOI: `10.1016/0012-365x(76)90003-0`.
- G. Chartrand, O. R. Oellermann, S. Tian, and H. B. Zou, *Steiner distance in graphs*,
  Časopis pro pěstování matematiky 114 (1989), 399–410. DOI: `10.21136/cpm.1989.118395`.
- R. L. Graham and H. O. Pollak, *On the addressing problem for loop switching*, Bell System
  Technical Journal 50 (1971), 2495–2519. DOI: `10.1002/j.1538-7305.1971.tb02618.x`.
- R. B. Bapat, *Graphs and Matrices*, Springer, 2010. DOI: `10.1007/978-1-4471-6569-9`.
-/

public section

open scoped Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Definition and Basic Matrix Properties -/

section Defs

variable {V : Type*}

/-- The *$k$-Steiner distance matrix* `steinerDistMatrix G R k` of a simple graph `G` with
entries in `R`, indexed by the $k$-element subsets `{S : Finset V // S.card = k}`, whose
`(X₁, X₂)`-entry is `(steinerDist G ((X₁.1 : Set V) ∪ (X₂.1 : Set V)) : R)`. -/
noncomputable def steinerDistMatrix (G : SimpleGraph V) (R : Type*) [NatCast R]
    (k : ℕ) : Matrix {S : Finset V // S.card = k} {S : Finset V // S.card = k} R :=
  Matrix.of fun X₁ X₂ ↦ (steinerDist G ((X₁.1 : Set V) ∪ (X₂.1 : Set V)) : R)

/-- Definitional unfolding of `PaperLib.SimpleGraph.steinerDistMatrix`. -/
theorem steinerDistMatrix_def (G : SimpleGraph V) (R : Type*) [NatCast R] (k : ℕ) :
    steinerDistMatrix G R k =
      Matrix.of fun X₁ X₂ : {S : Finset V // S.card = k} ↦
        (steinerDist G ((X₁.1 : Set V) ∪ (X₂.1 : Set V)) : R) := by
  rfl

/-- Entrywise evaluation of `PaperLib.SimpleGraph.steinerDistMatrix`. -/
@[simp, grind =]
theorem steinerDistMatrix_apply (G : SimpleGraph V) (R : Type*) [NatCast R] (k : ℕ)
    (X₁ X₂ : {S : Finset V // S.card = k}) :
    steinerDistMatrix G R k X₁ X₂ =
      (steinerDist G ((X₁.1 : Set V) ∪ (X₂.1 : Set V)) : R) := by
  rfl

/-- Under `[DecidableEq V]`, the `(X₁, X₂)`-entry of `steinerDistMatrix G R k` is the cast of the
Steiner distance of the finset union `X₁.1 ∪ X₂.1`. -/
theorem steinerDistMatrix_apply_coe_union [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [NatCast R] (k : ℕ) (X₁ X₂ : {S : Finset V // S.card = k}) :
    steinerDistMatrix G R k X₁ X₂ =
      (steinerDist G ((X₁.1 ∪ X₂.1 : Finset V) : Set V) : R) := by
  rw [steinerDistMatrix_apply, Finset.coe_union]

/-- Every diagonal entry of `steinerDistMatrix G R k` equals `(steinerDist G (X.1 : Set V) : R)`.
-/
theorem steinerDistMatrix_self (G : SimpleGraph V) (R : Type*) [NatCast R] (k : ℕ)
    (X : {S : Finset V // S.card = k}) :
    steinerDistMatrix G R k X X = (steinerDist G (X.1 : Set V) : R) := by
  rw [steinerDistMatrix_apply, Set.union_self]

/-- For `k ≤ 1`, every diagonal entry of `steinerDistMatrix G R k` is `0`. -/
theorem steinerDistMatrix_self_of_le_one (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R]
    {k : ℕ} (hk : k ≤ 1) (X : {S : Finset V // S.card = k}) :
    steinerDistMatrix G R k X X = 0 := by
  have hsub : (X.1 : Set V).Subsingleton := by
    intro a ha b hb
    exact Finset.card_le_one.mp (X.2.trans_le hk) a ha b hb
  rw [steinerDistMatrix_self, steinerDist_eq_zero_of_subsingleton hsub, Nat.cast_zero]

/-- In a connected graph `G`, for `2 ≤ k`, every diagonal entry of the real $k$-Steiner distance
matrix `steinerDistMatrix G ℝ k` is strictly positive. -/
theorem Connected.steinerDistMatrix_self_pos {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk : 2 ≤ k) (X : {S : Finset V // S.card = k}) :
    0 < steinerDistMatrix G ℝ k X X := by
  rw [steinerDistMatrix_self, Nat.cast_pos,
    Connected.steinerDist_pos_iff hG X.1.finite_toSet]
  have h1 : 1 < (X.1 : Set V).ncard := by
    rw [Set.ncard_coe_finset, X.2]
    omega
  exact (Set.one_lt_ncard_iff_nontrivial_and_finite.mp h1).1

/-- The $k$-Steiner distance matrix `steinerDistMatrix G R k` is symmetric. -/
theorem isSymm_steinerDistMatrix (G : SimpleGraph V) (R : Type*) [NatCast R] (k : ℕ) :
    (steinerDistMatrix G R k).IsSymm := by
  ext X₁ X₂
  simp only [Matrix.transpose_apply, steinerDistMatrix_apply, Set.union_comm]

/-- The $k$-Steiner distance matrix `steinerDistMatrix G R k` is Hermitian over any star semiring
`R`. -/
theorem isHermitian_steinerDistMatrix (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R]
    [StarRing R] (k : ℕ) : (steinerDistMatrix G R k).IsHermitian := by
  ext X₁ X₂
  simp only [Matrix.conjTranspose_apply, steinerDistMatrix_apply, star_natCast, Set.union_comm]

/-- Every entry of the real $k$-Steiner distance matrix `steinerDistMatrix G ℝ k` is
nonnegative. -/
theorem steinerDistMatrix_nonneg (G : SimpleGraph V) (k : ℕ)
    (X₁ X₂ : {S : Finset V // S.card = k}) :
    0 ≤ steinerDistMatrix G ℝ k X₁ X₂ :=
  Nat.cast_nonneg _

/-- For `k = 0`, the $0$-Steiner distance matrix `steinerDistMatrix G R 0` is the zero matrix. -/
@[simp]
theorem steinerDistMatrix_zero (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R] :
    steinerDistMatrix G R 0 = 0 := by
  ext X₁ X₂
  simp [Finset.card_eq_zero.mp X₁.2, Finset.card_eq_zero.mp X₂.2]

/-- When `k` exceeds `Fintype.card V`, the index type `{S : Finset V // S.card = k}` is empty and
`steinerDistMatrix G R k = 0`. -/
theorem steinerDistMatrix_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) (R : Type*)
    [AddMonoidWithOne R] {k : ℕ} (hk : Fintype.card V < k) :
    steinerDistMatrix G R k = 0 := by
  ext ⟨X₁, h₁⟩ _
  exact absurd (h₁ ▸ X₁.card_le_univ) (not_le_of_gt hk)

/-- Adding edges to a connected graph `G` decreases or preserves every entry of its real $k$-Steiner
distance matrix. -/
theorem Connected.steinerDistMatrix_anti_real {G G' : SimpleGraph V} (hle : G ≤ G')
    (hG : G.Connected) (k : ℕ) (X₁ X₂ : {S : Finset V // S.card = k}) :
    steinerDistMatrix G' ℝ k X₁ X₂ ≤ steinerDistMatrix G ℝ k X₁ X₂ := by
  rw [steinerDistMatrix_apply, steinerDistMatrix_apply, Nat.cast_le]
  exact Connected.steinerDist_anti hle hG (X₁.1.finite_toSet.union X₂.1.finite_toSet)

end Defs

/-! ### 2. Graph Isomorphism Reindexing and Rank Invariance -/

section Isomorphism

variable {V W : Type*}

/-- The equivalence `{S : Finset V // S.card = k} ≃ {S : Finset W // S.card = k}` on $k$-element
vertex subsets induced by a graph isomorphism `e : G ≃g H`. -/
def Iso.powersetCardEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    {S : Finset V // S.card = k} ≃ {S : Finset W // S.card = k} where
  toFun X := ⟨X.1.map e.toEquiv.toEmbedding, by rw [Finset.card_map, X.2]⟩
  invFun Y := ⟨Y.1.map e.symm.toEquiv.toEmbedding, by rw [Finset.card_map, Y.2]⟩
  left_inv X := by
    ext v
    simp only [Finset.mem_map_equiv]
    change e.symm (e v) ∈ X.1 ↔ v ∈ X.1
    rw [e.symm_apply_apply]
  right_inv Y := by
    ext w
    simp only [Finset.mem_map_equiv]
    change e (e.symm w) ∈ Y.1 ↔ w ∈ Y.1
    rw [e.apply_symm_apply]

/-- The underlying `Finset W` of `PaperLib.SimpleGraph.Iso.powersetCardEquiv e k X`. -/
@[simp]
theorem Iso.powersetCardEquiv_apply_val {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (X : {S : Finset V // S.card = k}) :
    (Iso.powersetCardEquiv e k X).1 = X.1.map e.toEquiv.toEmbedding := by
  rfl

/-- Coercing `(Iso.powersetCardEquiv e k X).1` to `Set W` equals the image `e '' (X.1 : Set V)`.
-/
theorem Iso.powersetCardEquiv_apply_coe {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (X : {S : Finset V // S.card = k}) :
    ((Iso.powersetCardEquiv e k X).1 : Set W) = e '' (X.1 : Set V) := by
  simp

/-- The inverse of `PaperLib.SimpleGraph.Iso.powersetCardEquiv e k` is induced by `e.symm`. -/
@[simp]
theorem Iso.powersetCardEquiv_symm {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    (Iso.powersetCardEquiv e k).symm = Iso.powersetCardEquiv e.symm k := by
  rfl

/-- The identity isomorphism induces the identity equivalence on $k$-element vertex subsets. -/
@[simp]
theorem Iso.powersetCardEquiv_refl {G : SimpleGraph V} (k : ℕ) :
    Iso.powersetCardEquiv (_root_.SimpleGraph.Iso.refl : G ≃g G) k = Equiv.refl _ := by
  ext X v
  simp only [powersetCardEquiv_apply_val, Finset.mem_map_equiv]
  rfl

/-- Compatibility of `PaperLib.SimpleGraph.Iso.powersetCardEquiv` with composition of graph
isomorphisms. -/
theorem Iso.powersetCardEquiv_comp {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} (e₁ : G ≃g H) (e₂ : H ≃g K) (k : ℕ) :
    Iso.powersetCardEquiv (e₂.comp e₁) k =
      (Iso.powersetCardEquiv e₁ k).trans (Iso.powersetCardEquiv e₂ k) := by
  ext X u
  simp only [Equiv.trans_apply, powersetCardEquiv_apply_val, Finset.mem_map_equiv]
  rfl

/-- A graph isomorphism `e : G ≃g H` conjugates `steinerDistMatrix G R k` to
`steinerDistMatrix H R k` via `PaperLib.SimpleGraph.Iso.powersetCardEquiv e k`. -/
theorem Iso.reindex_steinerDistMatrix {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (R : Type*) [NatCast R] (k : ℕ) :
    (steinerDistMatrix G R k).reindex (Iso.powersetCardEquiv e k)
        (Iso.powersetCardEquiv e k) =
      steinerDistMatrix H R k := by
  ext Y₁ Y₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, steinerDistMatrix_apply,
    steinerDistMatrix_apply]
  congr 1
  have h := Iso.steinerDist_image e.symm ((Y₁.1 : Set W) ∪ (Y₂.1 : Set W))
  simpa [Set.image_union] using h

/-- Isomorphic finite simple graphs have $k$-Steiner distance matrices of equal rank over any
commutative semiring `R`. -/
theorem Iso.rank_steinerDistMatrix_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (R : Type*) [CommSemiring R] (k : ℕ) :
    (steinerDistMatrix G R k).rank = (steinerDistMatrix H R k).rank := by
  rw [← Iso.reindex_steinerDistMatrix e R k, Matrix.rank_reindex]

end Isomorphism

/-! ### 3. Specializations at $k = 1$, Complete and Path Graphs, and Concrete Witnesses -/

section Specializations

/-- The canonical equivalence `V ≃ {S : Finset V // S.card = 1}` sending each vertex `v : V` to
the singleton finset `⟨{v}, Finset.card_singleton v⟩`. -/
noncomputable def singletonPowersetCardOneEquiv (V : Type*) :
    V ≃ {S : Finset V // S.card = 1} :=
  Equiv.ofBijective (fun v ↦ ⟨{v}, Finset.card_singleton v⟩)
    ⟨fun _ _ h ↦ Finset.singleton_injective (Subtype.mk.inj h),
      fun ⟨_, hS⟩ ↦
        let ⟨v, hv⟩ := Finset.card_eq_one.mp hS
        ⟨v, Subtype.ext hv.symm⟩⟩

/-- The underlying `Finset V` of `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv V v` is
`{v}`. -/
@[simp]
theorem singletonPowersetCardOneEquiv_apply_val (V : Type*) (v : V) :
    (singletonPowersetCardOneEquiv V v).1 = {v} := by
  rfl

/-- Coercing `(singletonPowersetCardOneEquiv V v).1` to `Set V` yields `{v}`. -/
theorem singletonPowersetCardOneEquiv_apply_coe (V : Type*) (v : V) :
    ((singletonPowersetCardOneEquiv V v).1 : Set V) = {v} := by
  simp

/-- Evaluating the inverse of `PaperLib.SimpleGraph.singletonPowersetCardOneEquiv` at `{v}`. -/
@[simp]
theorem singletonPowersetCardOneEquiv_symm_singleton (V : Type*) (v : V) :
    (singletonPowersetCardOneEquiv V).symm ⟨{v}, Finset.card_singleton v⟩ = v :=
  (singletonPowersetCardOneEquiv V).symm_apply_apply v

/-- In a connected graph `G`, reindexing the $1$-Steiner distance matrix `steinerDistMatrix G R 1`
along `(singletonPowersetCardOneEquiv V).symm` recovers the all-pairs distance matrix
`G.distanceMatrix R`. -/
theorem Connected.submatrix_steinerDistMatrix_one {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (R : Type*) [NatCast R] :
    (steinerDistMatrix G R 1).reindex (singletonPowersetCardOneEquiv V).symm
      (singletonPowersetCardOneEquiv V).symm = G.distanceMatrix R := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    steinerDistMatrix_apply, distanceMatrix_apply]
  simp only [singletonPowersetCardOneEquiv_apply_val, Finset.coe_singleton,
    Set.singleton_union, Connected.steinerDist_pair_eq_dist hG]

/-- In a finite connected graph `G`, the rank of the $1$-Steiner distance matrix equals the rank of
the all-pairs distance matrix `G.distanceMatrix R`. -/
theorem Connected.rank_steinerDistMatrix_one_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (R : Type*) [CommSemiring R] :
    (steinerDistMatrix G R 1).rank = (G.distanceMatrix R).rank := by
  rw [← Connected.submatrix_steinerDistMatrix_one hG R, Matrix.rank_reindex]

/-- On the complete graph `⊤ : SimpleGraph V` (with `[DecidableEq V]`), the `(X₁, X₂)`-entry of
the $k$-Steiner distance matrix equals `(((X₁.1 ∪ X₂.1).card - 1 : ℕ) : R)`. -/
theorem steinerDistMatrix_top_apply {V : Type*} [DecidableEq V] (R : Type*) [NatCast R]
    (k : ℕ) (X₁ X₂ : {S : Finset V // S.card = k}) :
    steinerDistMatrix (⊤ : SimpleGraph V) R k X₁ X₂ =
      (((X₁.1 ∪ X₂.1).card - 1 : ℕ) : R) := by
  rw [steinerDistMatrix_apply_coe_union, steinerDist_top_coe]

/-- Set-cardinality form of `PaperLib.SimpleGraph.steinerDistMatrix_top_apply` requiring no
`[DecidableEq V]` instance. -/
theorem steinerDistMatrix_top_apply_ncard {V : Type*} (R : Type*) [NatCast R] (k : ℕ)
    (X₁ X₂ : {S : Finset V // S.card = k}) :
    steinerDistMatrix (⊤ : SimpleGraph V) R k X₁ X₂ =
      ((((X₁.1 : Set V) ∪ (X₂.1 : Set V)).ncard - 1 : ℕ) : R) := by
  rw [steinerDistMatrix_apply, steinerDist_top (X₁.1.finite_toSet.union X₂.1.finite_toSet)]

/-- Every diagonal entry of `steinerDistMatrix (⊤ : SimpleGraph V) R k` equals
`((k - 1 : ℕ) : R)`. -/
theorem steinerDistMatrix_top_self {V : Type*} (R : Type*) [NatCast R] (k : ℕ)
    (X : {S : Finset V // S.card = k}) :
    steinerDistMatrix (⊤ : SimpleGraph V) R k X X = ((k - 1 : ℕ) : R) := by
  rw [steinerDistMatrix_self, steinerDist_top_coe, X.2]

/-- On `pathGraph m`, whenever `X₁.1 ∪ X₂.1` is nonempty, the `(X₁, X₂)`-entry of the $k$-Steiner
distance matrix equals the span `((X₁.1 ∪ X₂.1).max' hne : ℕ) - ((X₁.1 ∪ X₂.1).min' hne : ℕ)` cast
to `R`. -/
theorem steinerDistMatrix_pathGraph_apply {m : ℕ} (R : Type*) [NatCast R] {k : ℕ}
    (X₁ X₂ : {S : Finset (Fin m) // S.card = k}) (hne : (X₁.1 ∪ X₂.1).Nonempty) :
    steinerDistMatrix (pathGraph m) R k X₁ X₂ =
      ((((X₁.1 ∪ X₂.1).max' hne : ℕ) - ((X₁.1 ∪ X₂.1).min' hne : ℕ) : ℕ) : R) := by
  rw [steinerDistMatrix_apply_coe_union, steinerDist_pathGraph_coe _ hne]

/-! ### 4. Concrete Witnesses -/

/-- The type of $n$-element subsets of `Fin n` has `Finset.univ` as its unique element. -/
scoped instance instUniquePowersetCardFin (n : ℕ) :
    Unique {S : Finset (Fin n) // S.card = n} where
  default := ⟨Finset.univ, Fintype.card_fin n⟩
  uniq := fun ⟨S, hS⟩ ↦
    Subtype.ext <| Finset.eq_univ_of_card S (hS.trans (Fintype.card_fin n).symm)

/-- On `pathGraph 2`, the $2$-Steiner distance matrix over any semiring `R` is the `1 × 1` identity
matrix `1`. -/
theorem steinerDistMatrix_pathGraph_two_eq_one (R : Type*) [Semiring R] :
    steinerDistMatrix (pathGraph 2) R 2 = 1 := by
  ext X₁ X₂
  rw [Subsingleton.elim X₁ default, Subsingleton.elim X₂ default, Matrix.one_apply_eq,
    steinerDistMatrix_self]
  change (steinerDist (pathGraph 2) ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) : R) = 1
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hmax : (Finset.univ : Finset (Fin 2)).max' hne = 1 :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ 1 (Finset.mem_univ 1))
  have hmin : (Finset.univ : Finset (Fin 2)).min' hne = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_univ 0)) (Fin.zero_le _)
  rw [steinerDist_pathGraph_coe _ hne, hmax, hmin]
  simp

/-- Concrete rank witness: on `pathGraph 2`, the real $2$-Steiner distance matrix has rank `1`. -/
theorem rank_steinerDistMatrix_pathGraph_two :
    (steinerDistMatrix (pathGraph 2) ℝ 2).rank = 1 := by
  rw [steinerDistMatrix_pathGraph_two_eq_one ℝ]
  have hsurj : (1 : Matrix {S : Finset (Fin 2) // S.card = 2}
      {S : Finset (Fin 2) // S.card = 2} ℝ).mulVec.Surjective := by
    intro v
    exact ⟨v, Matrix.one_mulVec v⟩
  rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_unique]

/-- Concrete off-diagonal witness on `pathGraph 3`: for the distinct $2$-subsets `{0, 1}` and
`{1, 2}`, the $2$-Steiner distance matrix entry is `2`. -/
theorem steinerDistMatrix_pathGraph_three_offDiag :
    steinerDistMatrix (pathGraph 3) ℝ 2
      ⟨{0, 1}, by decide⟩ ⟨{1, 2}, by decide⟩ = 2 := by
  let X₁ : {S : Finset (Fin 3) // S.card = 2} := ⟨{0, 1}, by decide⟩
  let X₂ : {S : Finset (Fin 3) // S.card = 2} := ⟨{1, 2}, by decide⟩
  have hunion : X₁.1 ∪ X₂.1 = Finset.univ := by
    ext x
    fin_cases x <;> simp [X₁, X₂]
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have hmax : (Finset.univ : Finset (Fin 3)).max' hne = 2 :=
    le_antisymm (Fin.le_last _) (Finset.le_max' _ 2 (Finset.mem_univ 2))
  have hmin : (Finset.univ : Finset (Fin 3)).min' hne = 0 :=
    le_antisymm (Finset.min'_le _ 0 (Finset.mem_univ 0)) (Fin.zero_le _)
  change steinerDistMatrix (pathGraph 3) ℝ 2 X₁ X₂ = 2
  rw [steinerDistMatrix_apply_coe_union, hunion, steinerDist_pathGraph_coe _ hne, hmax, hmin]
  norm_num

/-- Disconnected sharpness witness: on `⊥ : SimpleGraph (Fin 2)`, the real $2$-Steiner distance
matrix is `0` and has rank `0`. -/
theorem rank_steinerDistMatrix_bot_fin_two :
    (steinerDistMatrix (⊥ : SimpleGraph (Fin 2)) ℝ 2).rank = 0 := by
  have hzero : steinerDistMatrix (⊥ : SimpleGraph (Fin 2)) ℝ 2 = 0 := by
    ext X₁ X₂
    rw [Subsingleton.elim X₁ default, Subsingleton.elim X₂ default, steinerDistMatrix_self]
    change (steinerDist (⊥ : SimpleGraph (Fin 2))
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) : ℝ) = 0
    rw [Finset.coe_univ, steinerDist_bot_fin_two_univ, Nat.cast_zero]
  rw [hzero]
  simp [Matrix.rank]

end Specializations

end PaperLib.SimpleGraph
