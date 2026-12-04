/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
public import TauCeti.RepresentationTheory.Quiver.Representation.Fitting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Regular Directed Graphs, Perron–Frobenius, and Indecomposability Criteria

Develops the adjacency matrix and Perron–Frobenius spectral simplicity of finite balanced and
`k`-regular weakly connected directed graphs (`Quiver`), together with endomorphism criteria for
decomposability and indecomposability of modules over `K`-algebras and quiver representations. All
results are proved under standard Lean axioms.

1. **Quiver adjacency matrices and strong connectivity of balanced digraphs**:
   `Quiver.adjMatrix` assigns to any locally finite quiver `G` its adjacency matrix with `(u, v)`
   entry `(Fintype.card (u ⟶ v) : R)`. Every finite balanced weakly connected quiver is strongly
   connected (`Quiver.isStronglyConnected_of_isBalanced`); when `G` is `k`-regular with `0 < k`,
   `G` is positively strongly connected (`Quiver.isSStronglyConnected_of_isRegular`) and its real
   adjacency matrix is irreducible (`Quiver.isIrreducible_adjMatrix_of_isRegular`), with constant
   all-ones eigenvector for eigenvalue `k` (`Quiver.adjMatrix_mulVec_const_one`).
2. **Simplicity of the Perron root and distinct complex eigenvalues**:
   For any finite nonempty weakly connected `k`-regular quiver `G` (including `k = 0`), `k` has
   multiplicity `1` as a root of the characteristic polynomial of `Quiver.adjMatrix ℝ G`
   (`Quiver.rootMultiplicity_charpoly_adjMatrix_eq_one_real`) and of `Quiver.adjMatrix ℂ G`
   (`Quiver.rootMultiplicity_charpoly_adjMatrix_eq_one_complex`). When `G` has at least two
   vertices (`[Nontrivial G]`), `Matrix.toLin' (Quiver.adjMatrix ℂ G)` admits at least two distinct
   complex eigenvalues (`Quiver.exists_two_distinct_eigenvalues_adjMatrix_complex`).
3. **Endomorphism criteria for decomposability and indecomposability**:
   Over any field `K` and `K`-algebra `A`, a `K`-finite-dimensional `A`-module admitting an
   `A`-endomorphism with two distinct eigenvalues in `K` is decomposable
   (`Module.not_isIndecomposableModule_of_two_distinct_eigenvalues`), while any nontrivial
   `A`-module whose endomorphism `K`-algebra decomposes as `K · 1 ⊕ I` with every element of `I`
   nilpotent has a local endomorphism ring (`IsLocalRing.of_isCompl_span_one_nilpotent`) and is
   therefore indecomposable (`Module.isIndecomposableModule_of_isCompl_span_one_nilpotent`). Both
   criteria are also transported directly to `TauCeti.QuiverRep`
   (`TauCeti.QuiverRep.not_indecomposable_of_two_distinct_eigenvalues`,
   `TauCeti.QuiverRep.indecomposable_of_isCompl_span_one_nilpotent`).
4. **Concrete non-vacuity benchmarks**:
   Verified on the directed `2`-cycle `TauCeti.CyclicMcKayQuiver 2` (`k = 1`), coordinate
   projections on `K × K`, and a `2`-dimensional Jordan module with nonzero nilpotent endomorphism
   complement.

## Main definitions

* `Quiver.adjMatrix`: adjacency matrix of a locally finite quiver with entry
  `(Fintype.card (u ⟶ v) : R)`.
* `TauCeti.CyclicMcKayQuiver.instFintypeHom`: finiteness of hom-types on `TauCeti.CyclicMcKayQuiver`
  for finite arrow-label types.

## Main results

* `Quiver.adjMatrix_def`, `Quiver.adjMatrix_apply`, `Quiver.adjMatrix_map`,
  `Quiver.inDegree_eq_sum_card_hom`, `Quiver.outDegree_eq_sum_card_hom`,
  `Quiver.adjMatrix_mulVec_const_one`
* `Quiver.IsStronglyConnected.subsingleton_weaklyConnectedComponent`,
  `Quiver.isStronglyConnected_of_isBalanced`, `Quiver.isSStronglyConnected_of_isRegular`,
  `Quiver.isIrreducible_adjMatrix_of_isRegular`
* `Quiver.rootMultiplicity_charpoly_adjMatrix_eq_one_real`,
  `Quiver.rootMultiplicity_charpoly_adjMatrix_eq_one_complex`,
  `Quiver.exists_two_distinct_eigenvalues_adjMatrix_complex`
* `IsLocalRing.of_isCompl_span_one_nilpotent`,
  `Module.not_isIndecomposableModule_of_two_distinct_eigenvalues`,
  `Module.isIndecomposableModule_of_isCompl_span_one_nilpotent`
* `TauCeti.QuiverRep.not_indecomposable_of_two_distinct_eigenvalues`,
  `TauCeti.QuiverRep.indecomposable_of_isCompl_span_one_nilpotent`
* `Quiver.exists_two_distinct_eigenvalues_cyclicMcKayQuiver_two`,
  `Module.not_isIndecomposableModule_prod_of_fst_proj`,
  `Module.isIndecomposableModule_jordanTwo`

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics, vol. 9, SIAM, Philadelphia, 1994, `doi:10.1137/1.9781611971262`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Encyclopedia of Mathematics and
  its Applications, vol. 39, Cambridge University Press, 1991, `doi:10.1017/cbo9781107325708`.
* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics, vol. 92,
  AMS, Providence, RI, 1997, `doi:10.1090/cbms/092`, `ISBN 978-0-8218-0315-8`.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, vol. 189, Springer,
  New York, 1999, `doi:10.1007/978-1-4612-0525-8`.
-/

public section

open scoped Matrix Polynomial

/-! ### Quiver adjacency matrices and strong connectivity of balanced digraphs -/

namespace Quiver

section AdjMatrix

/-- The adjacency matrix of a locally finite quiver `G` with coefficients in a semiring `R`, whose
`(u, v)`-entry is the arrow count `(Fintype.card (u ⟶ v) : R)`. -/
def adjMatrix (R : Type*) [Semiring R] (G : Type*) [Quiver G] [∀ u v : G, Fintype (u ⟶ v)] :
    Matrix G G R :=
  Matrix.of fun u v ↦ (Fintype.card (u ⟶ v) : R)

/-- Definitional unfolding of `Quiver.adjMatrix`. -/
theorem adjMatrix_def (R : Type*) [Semiring R] (G : Type*) [Quiver G]
    [∀ u v : G, Fintype (u ⟶ v)] :
    adjMatrix R G = Matrix.of fun u v ↦ (Fintype.card (u ⟶ v) : R) := (rfl)

@[simp, grind =]
theorem adjMatrix_apply {R : Type*} [Semiring R] {G : Type*} [Quiver G]
    [∀ u v : G, Fintype (u ⟶ v)] (u v : G) :
    adjMatrix R G u v = (Fintype.card (u ⟶ v) : R) := (rfl)

/-- Mapping `Quiver.adjMatrix R G` along a semiring homomorphism `f : R →+* S` yields
`Quiver.adjMatrix S G`. -/
@[simp, grind =]
theorem adjMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (G : Type*) [Quiver G]
    [∀ u v : G, Fintype (u ⟶ v)] :
    (adjMatrix R G).map f = adjMatrix S G := by
  ext u v
  simp

/-- In a finite quiver with finite hom-types, the in-degree of `v` equals the sum of arrow counts
into `v`. -/
theorem inDegree_eq_sum_card_hom {G : Type*} [Quiver G] [Fintype G] [∀ u v : G, Fintype (u ⟶ v)]
    (v : G) :
    inDegree G v = ∑ u : G, Fintype.card (u ⟶ v) := by
  rw [inDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- In a finite quiver with finite hom-types, the out-degree of `u` equals the sum of arrow counts
out of `u`. -/
theorem outDegree_eq_sum_card_hom {G : Type*} [Quiver G] [Fintype G] [∀ u v : G, Fintype (u ⟶ v)]
    (u : G) :
    outDegree G u = ∑ v : G, Fintype.card (u ⟶ v) := by
  rw [outDegree_def, Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- For a finite `k`-regular quiver `G`, the constant all-ones vector is a right eigenvector of
`Quiver.adjMatrix R G` with eigenvalue `(k : R)`. -/
theorem adjMatrix_mulVec_const_one {R : Type*} [Semiring R] {G : Type*} [Quiver G] [Fintype G]
    [∀ u v : G, Fintype (u ⟶ v)] {k : ℕ} (hG : IsRegular G k) :
    adjMatrix R G *ᵥ (fun _ ↦ (1 : R)) = (k : R) • (fun _ ↦ (1 : R)) := by
  ext u
  have hout : outDegree G u = k := ((isRegular_iff G k).mp hG u).2
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Nat.cast_sum, ← outDegree_eq_sum_card_hom, hout]

end AdjMatrix

section Connectivity

/-- Every strongly connected quiver has at most one weakly connected component. -/
theorem IsStronglyConnected.subsingleton_weaklyConnectedComponent {G : Type*} [Quiver G]
    (hG : IsStronglyConnected G) :
    Subsingleton (WeaklyConnectedComponent G) :=
  ⟨Quotient.ind₂ fun u v ↦
    (WeaklyConnectedComponent.eq u v).mpr (hG.isStronglyConnected_symmetrify u v)⟩

/-- Every finite balanced weakly connected quiver is strongly connected: at any vertex `u`, equal
sums of out-degrees and in-degrees over the vertices reachable from `u` prevent any arrow from
entering the reachable set from outside, so weak connectivity forces every vertex to be reachable
from `u`. -/
theorem isStronglyConnected_of_isBalanced {G : Type*} [Quiver G] [Finite G]
    [∀ u v : G, Finite (u ⟶ v)] [Subsingleton (WeaklyConnectedComponent G)]
    (hG : IsBalanced G) :
    IsStronglyConnected G := by
  classical
  let instFintypeG : Fintype G := Fintype.ofFinite G
  let instFintypeHom (u v : G) : Fintype (u ⟶ v) := Fintype.ofFinite (u ⟶ v)
  intro u w
  -- Step 1: Closure of the reachable set `S` under forward arrows
  let S : Finset G := Finset.univ.filter fun v ↦ Nonempty (Path u v)
  have hmem : ∀ v : G, v ∈ S ↔ Nonempty (Path u v) := fun v ↦ Finset.mem_filter_univ v
  have hfwd : ∀ {x y : G}, x ∈ S → (x ⟶ y) → y ∈ S := by
    intro x y hx e
    obtain ⟨p⟩ := (hmem x).mp hx
    exact (hmem y).mpr ⟨p.cons e⟩
  -- Step 2: Balance on `S` forces no arrows to enter `S` from `Sᶜ`
  have hout_zero : ∀ x ∈ S, ∀ y ∈ Sᶜ, Fintype.card (x ⟶ y) = 0 := by
    intro x hx y hy
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ (Finset.mem_compl.mp hy) (hfwd hx e)⟩
  have hout_sum : ∑ x ∈ S, outDegree G x = ∑ x ∈ S, ∑ y ∈ S, Fintype.card (x ⟶ y) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [outDegree_eq_sum_card_hom, ← Finset.sum_add_sum_compl S]
    have h0 : ∑ y ∈ Sᶜ, Fintype.card (x ⟶ y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ hout_zero x hx y hy
    rw [h0, add_zero]
  have hin_sum :
      ∑ y ∈ S, inDegree G y =
        (∑ x ∈ S, ∑ y ∈ S, Fintype.card (x ⟶ y)) + ∑ y ∈ S, ∑ x ∈ Sᶜ, Fintype.card (x ⟶ y) := by
    calc
      ∑ y ∈ S, inDegree G y =
          ∑ y ∈ S, ((∑ x ∈ S, Fintype.card (x ⟶ y)) + ∑ x ∈ Sᶜ, Fintype.card (x ⟶ y)) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [inDegree_eq_sum_card_hom, ← Finset.sum_add_sum_compl S]
      _ = (∑ y ∈ S, ∑ x ∈ S, Fintype.card (x ⟶ y)) + ∑ y ∈ S, ∑ x ∈ Sᶜ, Fintype.card (x ⟶ y) :=
        Finset.sum_add_distrib
      _ = (∑ x ∈ S, ∑ y ∈ S, Fintype.card (x ⟶ y)) + ∑ y ∈ S, ∑ x ∈ Sᶜ, Fintype.card (x ⟶ y) := by
        rw [Finset.sum_comm (s := S) (t := S)]
  have hbal_sum : ∑ v ∈ S, inDegree G v = ∑ v ∈ S, outDegree G v :=
    Finset.sum_congr rfl fun v _ ↦ (isBalanced_iff G).mp hG v
  have hin_zero_sum : ∑ y ∈ S, ∑ x ∈ Sᶜ, Fintype.card (x ⟶ y) = 0 := by
    have heq := hin_sum.symm.trans (hbal_sum.trans hout_sum)
    omega
  -- Step 3: Closure of `S` under backward arrows and undirected paths
  have hbwd : ∀ {x y : G}, y ∈ S → (x ⟶ y) → x ∈ S := by
    intro x y hy e
    by_contra hx
    have hxy0 : Fintype.card (x ⟶ y) = 0 := by
      have hy0 : ∑ z ∈ Sᶜ, Fintype.card (z ⟶ y) = 0 :=
        Finset.sum_eq_zero_iff.mp hin_zero_sum y hy
      exact Finset.sum_eq_zero_iff.mp hy0 x (Finset.mem_compl.mpr hx)
    exact (Fintype.card_pos_iff.mpr ⟨e⟩).ne' hxy0
  have hzig : ∀ {z : G}, @Path (Symmetrify G) _ u z → z ∈ S := by
    intro z q
    induction q with
    | nil => exact (hmem u).mpr ⟨Path.nil⟩
    | @cons a b _ e ih =>
      rcases e with f | f
      · exact hfwd ih f
      · exact hbwd ih f
  -- Step 4: Weak connectivity yields a directed path from `u` to `w`
  have hconn : (u : WeaklyConnectedComponent G) = (w : WeaklyConnectedComponent G) :=
    Subsingleton.elim _ _
  obtain ⟨q⟩ := (WeaklyConnectedComponent.eq u w).mp hconn
  exact (hmem w).mp (hzig q)

/-- Every finite weakly connected `k`-regular quiver with `0 < k` is positively strongly connected:
between any two vertices there exists a directed path of positive length. -/
theorem isSStronglyConnected_of_isRegular {G : Type*} [Quiver G] [Finite G]
    [∀ u v : G, Finite (u ⟶ v)] [Subsingleton (WeaklyConnectedComponent G)] {k : ℕ}
    (hG : IsRegular G k) (hk : 0 < k) :
    IsSStronglyConnected G := by
  have hsc : IsStronglyConnected G := isStronglyConnected_of_isBalanced hG.isBalanced
  intro u v
  have hout_pos : 0 < Nat.card (Star u) := by
    rw [← outDegree_def, ((isRegular_iff G k).mp hG u).2]
    exact hk
  obtain ⟨⟨w, e₀⟩⟩ := (Nat.card_pos_iff (α := Star u)).mp hout_pos
  exact (hsc.isSStronglyConnected_of_hom e₀) u v

/-- For a finite weakly connected `k`-regular quiver `G` with `0 < k`, the real adjacency matrix
`Quiver.adjMatrix ℝ G` is irreducible in the sense of `Matrix.IsIrreducible`. -/
theorem isIrreducible_adjMatrix_of_isRegular {G : Type*} [Quiver G] [Finite G]
    [∀ u v : G, Fintype (u ⟶ v)] [Subsingleton (WeaklyConnectedComponent G)] {k : ℕ}
    (hG : IsRegular G k) (hk : 0 < k) :
    (adjMatrix ℝ G).IsIrreducible := by
  have hssc : IsSStronglyConnected G := isSStronglyConnected_of_isRegular hG hk
  have hpath : ∀ {a b : G} (p : Path a b),
      ∃ q : @Path G (adjMatrix ℝ G).toQuiver a b,
        @Path.length G (adjMatrix ℝ G).toQuiver a b q = p.length := by
    intro a b p
    induction p with
    | nil => exact ⟨@Path.nil G (adjMatrix ℝ G).toQuiver a, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q, hq⟩ := ih
      have hpos : 0 < adjMatrix ℝ G b c := by
        rw [adjMatrix_apply]
        exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
      refine ⟨@Path.cons G (adjMatrix ℝ G).toQuiver a b c q ⟨hpos⟩, ?_⟩
      rw [@Path.length_cons G (adjMatrix ℝ G).toQuiver, hq, Path.length_cons]
  refine ⟨fun u v ↦ by rw [adjMatrix_apply]; exact Nat.cast_nonneg _, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hssc u v
  obtain ⟨q, hq⟩ := hpath p
  exact ⟨q, hq.symm ▸ hp⟩

end Connectivity

/-! ### Perron–Frobenius root simplicity and distinct complex eigenvalues -/

section PerronFrobenius

/-- For any finite nonempty weakly connected `k`-regular quiver `G` (for any `k : ℕ`, including
`k = 0`), `(k : ℝ)` is a simple root of the characteristic polynomial of `Quiver.adjMatrix ℝ G`. -/
theorem rootMultiplicity_charpoly_adjMatrix_eq_one_real {G : Type*} [Quiver G] [Fintype G]
    [DecidableEq G] [∀ u v : G, Fintype (u ⟶ v)] [Nonempty G]
    [Subsingleton (WeaklyConnectedComponent G)] {k : ℕ} (hG : IsRegular G k) :
    (adjMatrix ℝ G).charpoly.rootMultiplicity (k : ℝ) = 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hempty : ∀ u v : G, Fintype.card (u ⟶ v) = 0 := by
      intro u v
      have hout : ∑ w : G, Fintype.card (u ⟶ w) = 0 := by
        rw [← outDegree_eq_sum_card_hom, ((isRegular_iff G 0).mp hG u).2]
      exact Finset.sum_eq_zero_iff.mp hout v (Finset.mem_univ v)
    have hsub : Subsingleton G := by
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨q⟩ := (WeaklyConnectedComponent.eq u v).mp (Subsingleton.elim _ _)
      induction q with
      | nil => rfl
      | @cons a b _ e _ =>
        rcases e with f | f
        · exact False.elim ((Fintype.card_pos_iff.mpr ⟨f⟩).ne' (hempty a b))
        · exact False.elim ((Fintype.card_pos_iff.mpr ⟨f⟩).ne' (hempty b a))
    have hadj0 : adjMatrix ℝ G = 0 := by
      ext u v
      simp [hempty u v]
    obtain ⟨g₀⟩ := ‹Nonempty G›
    have hcard1 : Fintype.card G = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨g₀, fun y ↦ hsub.elim y g₀⟩
    rw [hadj0, Matrix.charpoly_zero, hcard1, pow_one, Nat.cast_zero]
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
  · exact (isIrreducible_adjMatrix_of_isRegular hG hk).rootMultiplicity_charpoly_eq_one
      (fun _ ↦ one_pos) (adjMatrix_mulVec_const_one hG)

/-- For any finite nonempty weakly connected `k`-regular quiver `G` (for any `k : ℕ`, including
`k = 0`), `(k : ℂ)` is a simple root of the characteristic polynomial of `Quiver.adjMatrix ℂ G`. -/
theorem rootMultiplicity_charpoly_adjMatrix_eq_one_complex {G : Type*} [Quiver G] [Fintype G]
    [DecidableEq G] [∀ u v : G, Fintype (u ⟶ v)] [Nonempty G]
    [Subsingleton (WeaklyConnectedComponent G)] {k : ℕ} (hG : IsRegular G k) :
    (adjMatrix ℂ G).charpoly.rootMultiplicity (k : ℂ) = 1 := by
  have hmap : (adjMatrix ℂ G).charpoly = (adjMatrix ℝ G).charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map, adjMatrix_map]
  have hk_cast : (k : ℂ) = algebraMap ℝ ℂ (k : ℝ) := (map_natCast (algebraMap ℝ ℂ) k).symm
  rw [hmap, hk_cast, ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ)]
  exact rootMultiplicity_charpoly_adjMatrix_eq_one_real hG

/-- For any finite nontrivial (`[Nontrivial G]`) weakly connected `k`-regular quiver `G`, the
complex linear operator `Matrix.toLin' (Quiver.adjMatrix ℂ G)` has at least two distinct complex
eigenvalues. -/
theorem exists_two_distinct_eigenvalues_adjMatrix_complex {G : Type*} [Quiver G] [Fintype G]
    [DecidableEq G] [∀ u v : G, Fintype (u ⟶ v)] [Nontrivial G]
    [Subsingleton (WeaklyConnectedComponent G)] {k : ℕ} (hG : IsRegular G k) :
    ∃ r μ : ℂ, r ≠ μ ∧
      Module.End.HasEigenvalue (Matrix.toLin' (adjMatrix ℂ G)) r ∧
      Module.End.HasEigenvalue (Matrix.toLin' (adjMatrix ℂ G)) μ := by
  set p : ℂ[X] := (adjMatrix ℂ G).charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic (adjMatrix ℂ G)
  have hp_deg : p.natDegree = Fintype.card G := Matrix.charpoly_natDegree_eq_dim (adjMatrix ℂ G)
  have hmult : p.rootMultiplicity (k : ℂ) = 1 :=
    rootMultiplicity_charpoly_adjMatrix_eq_one_complex hG
  have hk_root : p.IsRoot (k : ℂ) :=
    (Polynomial.rootMultiplicity_pos hp_monic.ne_zero).mp (hmult ▸ Nat.one_pos)
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard_roots : 1 < Multiset.card p.roots := by
    rw [← hsplits.natDegree_eq_card_roots, hp_deg]
    exact Fintype.one_lt_card
  have hcount : Multiset.count (k : ℂ) p.roots = 1 := by
    rw [Polynomial.count_roots, hmult]
  have hnot_all : ¬ ∀ μ ∈ p.roots, μ = (k : ℂ) := by
    intro hall
    have heq : Multiset.count (k : ℂ) p.roots = Multiset.card p.roots :=
      Multiset.count_eq_card.mpr fun μ hμ ↦ (hall μ hμ).symm
    omega
  push Not at hnot_all
  obtain ⟨μ, hμ_mem, hμ_ne⟩ := hnot_all
  have hμ_root : p.IsRoot μ := (Polynomial.mem_roots hp_monic.ne_zero).mp hμ_mem
  refine ⟨(k : ℂ), μ, hμ_ne.symm, ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hk_root
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hμ_root

end PerronFrobenius

end Quiver

/-! ### Local endomorphism algebras and module indecomposability criteria -/

/-- If a nontrivial algebra `R` over a field `K` decomposes as `K · 1 ⊕ I` for a `K`-subspace `I`
consisting entirely of nilpotent elements, then `R` is a local ring. -/
theorem IsLocalRing.of_isCompl_span_one_nilpotent {K R : Type*} [Field K] [Ring R] [Algebra K R]
    [Nontrivial R] {I : Submodule K R} (hnil : ∀ g ∈ I, IsNilpotent g)
    (hcompl : IsCompl (Submodule.span K {(1 : R)}) I) :
    IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  have hf_mem : f ∈ Submodule.span K {(1 : R)} ⊔ I := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x, hx, g, hg, rfl⟩ := Submodule.mem_sup.mp hf_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_add]
    exact Or.inr (hnil g hg).isUnit_one_sub
  · apply Or.inl
    have hunit_c : IsUnit (algebraMap K R c) := (Ne.isUnit hc).map (algebraMap K R)
    have hunit_g : IsUnit (1 - (-c⁻¹) • g) :=
      (hnil ((-c⁻¹) • g) (I.smul_mem (-c⁻¹) hg)).isUnit_one_sub
    have hprod : algebraMap K R c * (1 - (-c⁻¹) • g) = c • (1 : R) + g := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_neg, mul_inv_cancel₀ hc, neg_one_smul, sub_neg_eq_add]
    exact hprod ▸ hunit_c.mul hunit_g

namespace Module

/-- Let `K` be a field, `A` a `K`-algebra, and `V` an `A`-module that is finite-dimensional over `K`
with `[IsScalarTower K A V]`. If an `A`-endomorphism `f : Module.End A V` has two distinct
eigenvalues `μ₁ ≠ μ₂` in `K`, then `V` is not indecomposable as an `A`-module. -/
theorem not_isIndecomposableModule_of_two_distinct_eigenvalues {K A V : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] {f : Module.End A V} {μ₁ μ₂ : K} (hne : μ₁ ≠ μ₂)
    (h₁ : Module.End.HasEigenvalue (f.restrictScalars K) μ₁)
    (h₂ : Module.End.HasEigenvalue (f.restrictScalars K) μ₂) :
    ¬ TauCeti.IsIndecomposableModule A V := by
  intro hind
  have : IsNoetherian A V := isNoetherian_of_tower K inferInstance
  have : IsArtinian A V := isArtinian_of_tower K inferInstance
  let g : Module.End A V := f - μ₁ • 1
  rcases hind.isNilpotent_or_bijective g with ⟨n, hn⟩ | hbij
  · obtain ⟨w, hw⟩ := h₂.exists_hasEigenvector
    have hgw1 : g w = (μ₂ - μ₁) • w := by
      simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
      rw [show f w = (f.restrictScalars K) w from rfl, hw.apply_eq_smul]
    have hgw : ∀ m : ℕ, (g ^ m) w = (μ₂ - μ₁) ^ m • w := by
      intro m
      induction m with
      | zero => simp [one_apply_eq_self]
      | succ m ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp, ih,
          show g ((μ₂ - μ₁) ^ m • w) = (g.restrictScalars K) ((μ₂ - μ₁) ^ m • w) from rfl,
          map_smul, LinearMap.restrictScalars_apply, hgw1, smul_smul, mul_comm, ← pow_succ']
    have hzero : (μ₂ - μ₁) ^ n • w = 0 := by
      rw [← hgw n, hn, LinearMap.zero_apply]
    rcases smul_eq_zero.mp hzero with hpow | hw0
    · exact hne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)).symm
    · exact hw.2 hw0
  · obtain ⟨v, hv⟩ := h₁.exists_hasEigenvector
    have hgv : g v = 0 := by
      simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
      rw [show f v = (f.restrictScalars K) v from rfl, hv.apply_eq_smul, sub_self]
    exact hv.2 (hbij.1 (hgv.trans (map_zero g).symm))

/-- Let `K` be a field, `A` a `K`-algebra, and `V` a nontrivial `A`-module with
`[IsScalarTower K A V]`. If `I : Submodule K (Module.End A V)` consists entirely of nilpotent
endomorphisms and complements the scalar line `Submodule.span K {1}`, then `V` is indecomposable as
an `A`-module. -/
theorem isIndecomposableModule_of_isCompl_span_one_nilpotent {K A V : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V] [Nontrivial V]
    {I : Submodule K (Module.End A V)} (hnil : ∀ g ∈ I, IsNilpotent g)
    (hcompl : IsCompl (Submodule.span K {(1 : Module.End A V)}) I) :
    TauCeti.IsIndecomposableModule A V := by
  have : IsLocalRing (Module.End A V) := IsLocalRing.of_isCompl_span_one_nilpotent hnil hcompl
  exact TauCeti.isIndecomposableModule_of_isLocalRing_end

end Module

/-! ### Indecomposability and decomposability criteria for quiver representations -/

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Limits

universe u v w t

/-- If an endomorphism `f : M ⟶ M` of a pointwise finite-dimensional representation `M` of a finite
quiver `Q` over a field `K` admits an eigenvalue `μ₁` on `M.obj v₁` and a distinct eigenvalue `μ₂`
on `M.obj v₂` (`μ₁ ≠ μ₂`), then `M` is not indecomposable. -/
theorem not_indecomposable_of_two_distinct_eigenvalues {K : Type u} {Q : Type v} [Field K]
    [Quiver.{w} Q] [Finite Q] {M : QuiverRep.{u, v, w, t} K Q} (hfin : IsFinDim K Q M)
    {f : M ⟶ M} {v₁ v₂ : Paths Q} {μ₁ μ₂ : K} (hne : μ₁ ≠ μ₂)
    (h₁ : Module.End.HasEigenvalue (f.app v₁).hom μ₁)
    (h₂ : Module.End.HasEigenvalue (f.app v₂).hom μ₂) :
    ¬ Indecomposable M := by
  intro hM
  let g : End M := End.of (f - μ₁ • 𝟙 M)
  rcases isNilpotent_or_isIso hfin hM g with ⟨n, hn⟩ | hiso
  · obtain ⟨w, hw⟩ := h₂.exists_hasEigenvector
    have hgw1 : (g.asHom.app v₂).hom w = (μ₂ - μ₁) • w := by
      change ((f - μ₁ • 𝟙 M).app v₂).hom w = (μ₂ - μ₁) • w
      rw [NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app, ModuleCat.hom_sub,
        ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hw.apply_eq_smul, sub_smul]
    have hgw : ∀ m : ℕ, (((g ^ m).asHom.app v₂).hom) w = (μ₂ - μ₁) ^ m • w := by
      intro m
      induction m with
      | zero =>
        have hpow0 : (g ^ 0).asHom = 𝟙 M := rfl
        rw [hpow0, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply, pow_zero, one_smul]
      | succ m ih =>
        have hpow_hom : (g ^ (m + 1)).asHom = g.asHom ≫ (g ^ m).asHom := by
          rw [pow_succ]
          rfl
        rw [hpow_hom, NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hgw1,
          map_smul, ih, smul_smul, pow_succ']
    have hzero_hom : (g ^ n).asHom = 0 := congrArg End.asHom hn
    have hzero : (μ₂ - μ₁) ^ n • w = 0 := by
      rw [← hgw n, hzero_hom, NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    rcases smul_eq_zero.mp hzero with hpow | hw0
    · exact hne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)).symm
    · exact hw.2 hw0
  · have : IsIso (g.asHom.app v₁) := inferInstance
    have hinj : Function.Injective (g.asHom.app v₁).hom :=
      (ModuleCat.mono_iff_injective (g.asHom.app v₁)).mp inferInstance
    obtain ⟨x, hx⟩ := h₁.exists_hasEigenvector
    have hgx : (g.asHom.app v₁).hom x = 0 := by
      change ((f - μ₁ • 𝟙 M).app v₁).hom x = 0
      rw [NatTrans.app_sub, NatTrans.app_smul, NatTrans.id_app, ModuleCat.hom_sub,
        ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hx.apply_eq_smul, sub_self]
    exact hx.2 (hinj (hgx.trans (map_zero _).symm))

/-- If `M` is a nonzero representation of a quiver `Q` over a field `K` and
`I : Submodule K (End M)` consists entirely of nilpotent endomorphisms and complements
`Submodule.span K {(1 : End M)}`, then `M` is indecomposable. -/
theorem indecomposable_of_isCompl_span_one_nilpotent {K : Type u} {Q : Type v} [Field K]
    [Quiver.{w} Q] {M : QuiverRep.{u, v, w, t} K Q} (hM : ¬ IsZero M)
    {I : Submodule K (End M)} (hnil : ∀ g ∈ I, IsNilpotent g)
    (hcompl : IsCompl (Submodule.span K {(1 : End M)}) I) :
    Indecomposable M := by
  have hid : (1 : End M) ≠ 0 := fun h ↦ hM ((IsZero.iff_id_eq_zero M).mpr (congrArg End.asHom h))
  have : Nontrivial (End M) := nontrivial_of_ne 1 0 hid
  have : IsLocalRing (End M) := IsLocalRing.of_isCompl_span_one_nilpotent hnil hcompl
  exact TauCeti.indecomposable_of_isLocalRing_end

end TauCeti.QuiverRep

/-! ### Concrete non-vacuity sanity checks -/

section NonVacuity

/-- Finite hom-types on `TauCeti.CyclicMcKayQuiver n w` when the arrow-label type `ι` is finite. -/
instance TauCeti.CyclicMcKayQuiver.instFintypeHom {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    (w : ι → ZMod n) (u v : TauCeti.CyclicMcKayQuiver n w) :
    Fintype (u ⟶ v) :=
  let _ : Fintype (Quiver.Star u) := Fintype.ofEquiv ι (TauCeti.CyclicMcKayQuiver.starEquiv u).symm
  Fintype.ofEquiv {s : Quiver.Star u // s.1 = v}
    { toFun := fun ⟨⟨_, e⟩, h⟩ ↦ h ▸ e
      invFun := fun e ↦ ⟨⟨v, e⟩, rfl⟩
      left_inv := by rintro ⟨⟨_, e⟩, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }

/-- Non-vacuity benchmark: the directed `2`-cycle `TauCeti.CyclicMcKayQuiver 2` with step `1` is a
finite nontrivial weakly connected `1`-regular quiver whose complex adjacency operator admits two
distinct complex eigenvalues (`1` and `-1`). -/
theorem Quiver.exists_two_distinct_eigenvalues_cyclicMcKayQuiver_two :
    ∃ r μ : ℂ, r ≠ μ ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (Quiver.adjMatrix ℂ
          (TauCeti.CyclicMcKayQuiver 2 (fun _ : Unit ↦ (1 : ZMod 2))))) r ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (Quiver.adjMatrix ℂ
          (TauCeti.CyclicMcKayQuiver 2 (fun _ : Unit ↦ (1 : ZMod 2))))) μ := by
  let w : Unit → ZMod 2 := fun _ ↦ 1
  have : Nontrivial (TauCeti.CyclicMcKayQuiver 2 w) := ⟨⟨0⟩, ⟨1⟩, by decide⟩
  have hsc : Quiver.IsStronglyConnected (TauCeti.CyclicMcKayQuiver 2 w) := by
    rw [TauCeti.isStronglyConnected_cyclicMcKayQuiver_iff, eq_top_iff]
    intro x _
    fin_cases x
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure ⟨(), rfl⟩
  have : Subsingleton (Quiver.WeaklyConnectedComponent (TauCeti.CyclicMcKayQuiver 2 w)) :=
    hsc.subsingleton_weaklyConnectedComponent
  have hreg : Quiver.IsRegular (TauCeti.CyclicMcKayQuiver 2 w) 1 := by
    simp [w]
  exact Quiver.exists_two_distinct_eigenvalues_adjMatrix_complex hreg

/-- Non-vacuity benchmark for `Module.not_isIndecomposableModule_of_two_distinct_eigenvalues`: on
`K × K` over any field `K`, the first-coordinate projection `(x, y) ↦ (x, 0)` has distinct
eigenvalues `1 ≠ 0`, witnessing decomposability. -/
theorem Module.not_isIndecomposableModule_prod_of_fst_proj (K : Type*) [Field K] :
    ¬ TauCeti.IsIndecomposableModule K (K × K) := by
  let p : Module.End K (K × K) := (LinearMap.inl K K K).comp (LinearMap.fst K K K)
  have h1 : Module.End.HasEigenvalue (p.restrictScalars K) 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := ((1 : K), (0 : K)))
      ⟨Module.End.mem_eigenspace_iff.mpr (by simp [p]), by simp⟩
  have h0 : Module.End.HasEigenvalue (p.restrictScalars K) 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := ((0 : K), (1 : K)))
      ⟨Module.End.mem_eigenspace_iff.mpr (by simp [p]), by simp⟩
  exact Module.not_isIndecomposableModule_of_two_distinct_eigenvalues one_ne_zero h1 h0

/-- Non-vacuity benchmark for `Module.isIndecomposableModule_of_isCompl_span_one_nilpotent`: on a
`2`-dimensional vector space `K × K` over the commutative `K`-subalgebra of `Module.End K (K × K)`
generated by the nonzero nilpotent shift `(x, y) ↦ (0, x)`, the endomorphism algebra decomposes
into `K · 1` and a nonzero `1`-dimensional nilpotent subspace, so `K × K` is indecomposable. -/
theorem Module.isIndecomposableModule_jordanTwo (K : Type*) [Field K] :
    TauCeti.IsIndecomposableModule
      (Algebra.adjoin K
        ({(LinearMap.inr K K K).comp (LinearMap.fst K K K)} : Set (Module.End K (K × K))))
      (K × K) := by
  -- Step 1: Construct the `A`-linear nilpotent shift and its spanned subspace `I`
  set nilShift : Module.End K (K × K) := (LinearMap.inr K K K).comp (LinearMap.fst K K K)
  set A := Algebra.adjoin K ({nilShift} : Set (Module.End K (K × K)))
  let nilEnd : Module.End A (K × K) :=
    { toFun := nilShift
      map_add' := map_add nilShift
      map_smul' := by
        rintro ⟨a, ha⟩ v
        change nilShift (a v) = a (nilShift v)
        have hcomm : Commute nilShift a := by
          refine Algebra.adjoin_induction (fun g hg ↦ ?_) (fun c ↦ ?_)
            (fun g₁ g₂ _ _ h₁ h₂ ↦ h₁.add_right h₂) (fun g₁ g₂ _ _ h₁ h₂ ↦ h₁.mul_right h₂) ha
          · rw [Set.mem_singleton_iff.mp hg]
          · exact Algebra.commute_algebraMap_right c nilShift
        exact DFunLike.congr_fun hcomm.eq v }
  let I : Submodule K (Module.End A (K × K)) := Submodule.span K {nilEnd}
  have hnil_sq : nilEnd * nilEnd = 0 := by
    ext ⟨x, y⟩ <;> simp [nilEnd, nilShift]
  have hnil : ∀ g ∈ I, IsNilpotent g := by
    intro g hg
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
    refine ⟨2, ?_⟩
    rw [sq, smul_mul_smul_comm, hnil_sq, smul_zero]
  -- Step 2: Show `K · 1` and `I` are complementary subspaces
  have hcompl : IsCompl (Submodule.span K {(1 : Module.End A (K × K))}) I := by
    refine ⟨Submodule.disjoint_def.mpr fun f hf1 hfI ↦ ?_,
      codisjoint_iff.mpr (top_unique fun f _ ↦ ?_)⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf1
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hfI
      have h10 := congrArg Prod.fst (DFunLike.congr_fun hb (1, 0))
      simp only [LinearMap.smul_apply, one_apply_eq_self, nilEnd, nilShift,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.inr_apply, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero] at h10
      subst h10
      exact zero_smul K _
    · let a : K := (f (1, 0)).1
      let b : K := (f (1, 0)).2
      refine Submodule.mem_sup.mpr ⟨a • 1, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩,
        b • nilEnd, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, ?_⟩
      have hf01 : f (0, 1) = (0, a) := by
        have hsmul := f.map_smul ⟨nilShift, Algebra.self_mem_adjoin_singleton K nilShift⟩ (1, 0)
        change f (nilShift (1, 0)) = nilShift (f (1, 0)) at hsmul
        simpa [nilShift, a] using hsmul
      have hfxy : ∀ x y : K, f (x, y) = x • f (1, 0) + y • f (0, 1) := fun x y ↦ by
        have hd : (x, y) = x • ((1 : K), (0 : K)) + y • ((0 : K), (1 : K)) := by ext <;> simp
        calc
          f (x, y) = (f.restrictScalars K) (x • ((1 : K), (0 : K)) + y • ((0 : K), (1 : K))) :=
            congrArg f hd
          _ = x • f (1, 0) + y • f (0, 1) := by
            rw [map_add, map_smul, map_smul]
            rfl
      refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
      rw [hfxy x y, hf01]
      apply Prod.ext
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, nilEnd, nilShift,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.inr_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero, a]
        ring
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, nilEnd, nilShift,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.inr_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, a, b]
        ring
  -- Step 3: Conclude indecomposability from the nilpotent-complement criterion
  exact Module.isIndecomposableModule_of_isCompl_span_one_nilpotent hnil hcompl

end NonVacuity

end
