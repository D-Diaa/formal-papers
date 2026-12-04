/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Combinatorics.Polytope.FaceLatticeFVector.PolytopeDehnSommerville

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Polytope Face Vectors, 2D Euler–Poincaré Relation, Simplicial `g`-Vectors, and Cross-Polytopes

This module extends the convex polytope face-lattice and simplicial face-vector API in
`PaperLib.Combinatorics.Polytope` under standard Lean axioms:

1. **Exposed-face counts and the 2D Euler–Poincaré relation via the diamond property**:
   we bridge `IsExposedFace` and `faceRank` to `Convex.IsKFace`, `Convex.faceCount`, and
   `Convex.facePoly`, prove that every rank-2 V-polytope has exactly `2` vertices and satisfies
   `(Convex.facePoly P).eval (-1) = 1`, prove via vertex–edge double counting from the diamond
   property that every rank-3 V-polytope (convex polygon) has equally many vertices and edges
   (`PaperLib.Combinatorics.Polytope.faceCount_vertices_eq_edges_of_rank_three`) and satisfies
   `(Convex.facePoly P).eval (-1) = 1`, and show that pyramid construction preserves the
   Euler–Poincaré evaluation at `-1`.
2. **Simplicial `g`-vectors and Eulerian antisymmetry**:
   we define `PaperLib.Combinatorics.Polytope.simplicialGVector` as the first difference of
   `simplicialHVector`, prove telescoping reconstruction of `h` from `g`, establish Eulerian
   sphere antisymmetry `g_{d + 1 - k} = -g_k`
   (`PaperLib.Combinatorics.Polytope.simplicialGVector_antisymm_of_eulerianSphere`), and deduce
   vanishing of the middle `g`-entry in odd rank.
3. **Joins of Eulerian spheres, simplicial suspension, and cross-polytope boundaries**:
   we prove the multiplicative reduced Euler characteristic identity for simplicial joins
   (`PaperLib.Combinatorics.Polytope.one_sub_eulerChar_join`,
   `PaperLib.Combinatorics.Polytope.reducedEulerChar_join`), prove that the join of Eulerian
   spheres of ranks `d₁` and `d₂` is an Eulerian sphere of rank `d₁ + d₂`
   (`PaperLib.Combinatorics.Polytope.isEulerianSphere_join`), prove that canonical suspension
   (`PreAbstractSimplicialComplex.suspension`) preserves Eulerian spheres and multiplies the
   `h`-polynomial by `1 + X`, define the `d`-dimensional cross-polytope boundary
   (`PaperLib.Combinatorics.Polytope.crossPolytopeBoundary`) as the `d`-fold suspension of `⊥`,
   and prove exact closed forms for its `h`-polynomial `(1 + X)^d`, `f`-polynomial `(1 + 2X)^d`,
   `h`-vector `C(d, k)`, and `f`-vector `2^(k + 1) * C(d, k + 1)`.
4. **Verified sanity examples**:
   unnamed `example` checks verify the unit triangle in `ℝ^2`, the 3-dimensional octahedron
   boundary (`f = (6, 12, 8)`, `h = (1, 3, 3, 1)`, `g = (1, 2, 0, -2)`), and failure of
   `g`-vector antisymmetry on the non-Eulerian two-edge path.

## Main definitions

* `PaperLib.Combinatorics.Polytope.simplicialGVector`: first-difference `g`-vector of a
  simplicial complex at rank `d`.
* `PaperLib.Combinatorics.Polytope.CrossPolytopeVertex`: vertex type of the `d`-dimensional
  cross-polytope boundary.
* `PaperLib.Combinatorics.Polytope.crossPolytopeBoundary`: boundary simplicial complex of the
  `d`-dimensional cross-polytope, defined as the `d`-fold canonical suspension of `⊥`.

## Main results

* `PaperLib.Combinatorics.Polytope.isExposedFace_and_faceRank_succ_iff_isKFace`,
  `PaperLib.Combinatorics.Polytope.card_exposedFaces_of_faceRank_succ`
* `PaperLib.Combinatorics.Polytope.faceCount_vertices_eq_two_of_rank_two`,
  `PaperLib.Combinatorics.Polytope.eval_neg_one_facePoly_of_rank_two`
* `PaperLib.Combinatorics.Polytope.faceCount_vertices_eq_edges_of_rank_three`,
  `PaperLib.Combinatorics.Polytope.eval_neg_one_facePoly_of_rank_three`,
  `PaperLib.Combinatorics.Polytope.eval_neg_one_facePoly_pyramid`
* `PaperLib.Combinatorics.Polytope.simplicialGVector_antisymm_of_eulerianSphere`,
  `PaperLib.Combinatorics.Polytope.simplicialGVector_mid_eq_zero_of_odd_eulerianSphere`,
  `PaperLib.Combinatorics.Polytope.sum_simplicialGVector_eulerianSphere`
* `PaperLib.Combinatorics.Polytope.one_sub_eulerChar_join`,
  `PaperLib.Combinatorics.Polytope.reducedEulerChar_join`,
  `PaperLib.Combinatorics.Polytope.isEulerianSphere_join`,
  `PaperLib.Combinatorics.Polytope.simplicialHVector_join`
* `PaperLib.Combinatorics.Polytope.isEulerianSphere_suspension`,
  `PaperLib.Combinatorics.Polytope.hPolynomial_suspension`,
  `PaperLib.Combinatorics.Polytope.simplicialHVector_suspension_succ`
* `PaperLib.Combinatorics.Polytope.isEulerianSphere_bot_zero`,
  `PaperLib.Combinatorics.Polytope.isEulerianSphere_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.hPolynomial_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.simplicialHVector_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.fPolynomial_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.augFaceCount_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.faceCount_crossPolytopeBoundary`,
  `PaperLib.Combinatorics.Polytope.simplicialGVector_crossPolytopeBoundary_succ`

## References

* [M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*][aigner1999proofs] (1998), Berlin: Springer,
  Ch. 12, ISBN 3-540-63698-6, Zbl 0905.00001.
* [W. Bruns and J. Herzog, *Cohen-Macaulay rings*][brunsHerzog1998] (1998), Cambridge Studies in
  Advanced Mathematics 39, Revised ed., Cambridge University Press, Cambridge, Ch. 5, §§5.1–5.4,
  doi:10.1017/CBO9780511608681, ISBN 0-521-56674-6.
* [R. Schneider, *Convex bodies: the Brunn-Minkowski theory*][schneider2014] (2014), Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, Ch. 2, §2.4,
  doi:10.1017/CBO9781139003858, ISBN 978-1-107-60101-7, Zbl 1287.52001.
* [R. P. Stanley, *Enumerative combinatorics*][stanley2012] (2012), Cambridge Univ. Press,
  Vol. 1, Ch. 3.
* G. M. Ziegler, *Lectures on Polytopes* (1995), Graduate Texts in Mathematics 152,
  Springer-Verlag, New York, Ch. 2, §2.2; Ch. 8, §8.3.
-/

public section

namespace PaperLib.Combinatorics.Polytope

open Set Finset
open Combinatorics.PolytopeRigidity (IsVPolytope IsExposedFace faceRank simplicialHVector
  simplicialHVector_def simplicialHVector_zero simplicialHVector_one
  simplicialHVector_eq_zero_of_gt fPolynomial_eq_sum_simplicialHVector
  dehnSommerville_hVector_symm faceLattice_graded_diamondProperty
  faceRank_lt_of_ssubset isExposedFace_empty isExposedFace_self isExposedFace_iff_isFace
  isVPolytope_def faceRank_empty faceRank_of_nonempty)
open scoped Polynomial

/-! ### Section 1: Exposed Face Counts and 2D Polygon Euler–Poincaré Relation -/

private lemma nonempty_and_affineDim_of_faceRank_succ
    {E : Type*} [AddCommGroup E] [Module ℝ E] {F : Set E} {k : ℕ}
    (hrank : faceRank F = k + 1) :
    F.Nonempty ∧ Convex.affineDim F = k := by
  have hne : F.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, faceRank_empty] at hrank
    omega
  rw [faceRank_of_nonempty hne] at hrank
  exact ⟨hne, by omega⟩

/-- An exposed face of face rank `k + 1` is equivalently a `k`-face in the sense of
`Convex.IsKFace`. -/
theorem isExposedFace_and_faceRank_succ_iff_isKFace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} {k : ℕ} :
    (IsExposedFace P F ∧ faceRank F = k + 1) ↔ Convex.IsKFace P k F := by
  rw [Convex.isKFace_iff, isExposedFace_iff_isFace]
  constructor
  · rintro ⟨hF, hrank⟩
    obtain ⟨hne, hdim⟩ := nonempty_and_affineDim_of_faceRank_succ hrank
    exact ⟨hF, hne, hdim⟩
  · rintro ⟨hF, hne, hdim⟩
    exact ⟨hF, by rw [faceRank_of_nonempty hne, hdim]⟩

/-- The cardinality of exposed faces of `P` of face rank `k + 1` equals `Convex.faceCount P k`. -/
theorem card_exposedFaces_of_faceRank_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (k : ℕ) :
    Nat.card {F : Set E // IsExposedFace P F ∧ faceRank F = k + 1} = Convex.faceCount P k := by
  rw [Convex.faceCount_def]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun _ ↦ isExposedFace_and_faceRank_succ_iff_isKFace)

private lemma mem_nonemptyFacesFinset_filter_faceRank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) {r : ℕ} {F : Set E} :
    F ∈ hP.nonemptyFacesFinset.filter (fun G ↦ faceRank G = r) ↔
      IsExposedFace P F ∧ F.Nonempty ∧ faceRank F = r := by
  simp only [Finset.mem_filter, Convex.IsPolytope.nonemptyFacesFinset_def,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isExposedFace_iff_isFace]
  tauto

private lemma card_filter_nonemptyFaces_eq_faceCount
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (hP : Convex.IsPolytope P) (k : ℕ) :
    (hP.nonemptyFacesFinset.filter (fun F ↦ faceRank F = k + 1)).card =
      Convex.faceCount P k := by
  classical
  rw [Convex.faceCount_def]
  have heq :
      Nat.card {F : Set E // Convex.IsKFace P k F} =
        Nat.card {F : Set E // F ∈ hP.nonemptyFacesFinset.filter (fun F ↦ faceRank F = k + 1)} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun F ↦ by
      rw [mem_nonemptyFacesFinset_filter_faceRank hP, Convex.isKFace_iff, isExposedFace_iff_isFace]
      constructor
      · rintro ⟨hF, hne, hdim⟩
        exact ⟨hF, hne, by rw [faceRank_of_nonempty hne, hdim]⟩
      · rintro ⟨hF, hne, hrank⟩
        rw [faceRank_of_nonempty hne] at hrank
        exact ⟨hF, hne, by omega⟩
  rw [heq]
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm

private lemma card_eq_two_of_iff_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P F G : Set E} (hP : IsVPolytope P)
    (hF : IsExposedFace P F) (hG : IsExposedFace P G) (hFG : F ⊆ G)
    (hrank : faceRank G = faceRank F + 2) (s : Finset (Set E))
    (hs : ∀ H, H ∈ s ↔ IsExposedFace P H ∧ F ⊂ H ∧ H ⊂ G) :
    s.card = 2 := by
  classical
  obtain ⟨H₁, H₂, hne12, _, _, hchar⟩ :=
    faceLattice_graded_diamondProperty hP hF hG hFG hrank
  have hseq : s = ({H₁, H₂} : Finset (Set E)) := by
    ext H
    rw [hs H, Finset.mem_insert, Finset.mem_singleton]
    exact hchar H
  rw [hseq, Finset.card_pair hne12]

/-- Every rank-`2` V-polytope (a nondegenerate closed line segment) has exactly `2` vertices. -/
theorem faceCount_vertices_eq_two_of_rank_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsVPolytope P) (hrank : faceRank P = 2) :
    Convex.faceCount P 0 = 2 := by
  classical
  have hP' : Convex.IsPolytope P := by rwa [← isVPolytope_def]
  rw [← card_filter_nonemptyFaces_eq_faceCount hP' 0]
  refine card_eq_two_of_iff_interval hP (isExposedFace_empty P) (isExposedFace_self P)
    (Set.empty_subset P) (by simp [hrank]) _ fun H ↦ ?_
  rw [mem_nonemptyFacesFinset_filter_faceRank hP']
  constructor
  · rintro ⟨hHexp, hHne, hHrank⟩
    exact ⟨hHexp, Set.empty_ssubset.2 hHne,
      ssubset_iff_subset_ne.2 ⟨hHexp.subset, fun hEq ↦ by rw [hEq, hrank] at hHrank; omega⟩⟩
  · rintro ⟨hHexp, hEmpty, hHP⟩
    have hHne : H.Nonempty := Set.empty_ssubset.1 hEmpty
    have hHrank_lt : faceRank H < 2 :=
      hrank ▸ faceRank_lt_of_ssubset hP hHexp (isExposedFace_self P) hHP
    have hHrank_pos : 0 < faceRank H := by
      rw [faceRank_of_nonempty hHne]
      exact Nat.succ_pos _
    exact ⟨hHexp, hHne, by omega⟩

/-- Every rank-`2` V-polytope satisfies the Euler–Poincaré evaluation
`(Convex.facePoly P).eval (-1) = 1`, i.e., `f_0(P) - f_1(P) = 1`. -/
theorem eval_neg_one_facePoly_of_rank_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsVPolytope P) (hrank : faceRank P = 2) :
    (Convex.facePoly P).eval (-1 : ℤ) = 1 := by
  obtain ⟨hPne, hdim⟩ := nonempty_and_affineDim_of_faceRank_succ hrank
  rw [Convex.facePoly_def, hdim]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, pow_zero, pow_one, mul_one]
  have h0 : Convex.faceCount P 0 = 2 := faceCount_vertices_eq_two_of_rank_two hP hrank
  have h1 : Convex.faceCount P 1 = 1 := by
    simpa [hdim] using Convex.faceCount_affineDim_eq_one hP.convex hPne
  rw [h0, h1]
  norm_num

/-- **2D Polygon Vertex–Edge Theorem**: every rank-`3` V-polytope (a `2`-dimensional convex
polygon in any finite-dimensional real normed space) has as many vertices as edges:
`Convex.faceCount P 0 = Convex.faceCount P 1`. -/
theorem faceCount_vertices_eq_edges_of_rank_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsVPolytope P) (hrank : faceRank P = 3) :
    Convex.faceCount P 0 = Convex.faceCount P 1 := by
  classical
  have hP' : Convex.IsPolytope P := by rwa [← isVPolytope_def]
  set V : Finset (Set E) := hP'.nonemptyFacesFinset.filter (fun F ↦ faceRank F = 1)
  set Ed : Finset (Set E) := hP'.nonemptyFacesFinset.filter (fun F ↦ faceRank F = 2)
  have hVcard : V.card = Convex.faceCount P 0 :=
    card_filter_nonemptyFaces_eq_faceCount hP' 0
  have hEdcard : Ed.card = Convex.faceCount P 1 :=
    card_filter_nonemptyFaces_eq_faceCount hP' 1
  -- Step 1: Every vertex lies in exactly `2` edges by the diamond property on `[v, P]`.
  have hdegV : ∀ v ∈ V, (Ed.filter (fun e ↦ v ⊆ e)).card = 2 := by
    intro v hv
    rw [mem_nonemptyFacesFinset_filter_faceRank hP'] at hv
    rcases hv with ⟨hvExp, hvNe, hvRank⟩
    refine card_eq_two_of_iff_interval hP hvExp (isExposedFace_self P) hvExp.subset
      (by omega) _ fun e ↦ ?_
    rw [Finset.mem_filter, mem_nonemptyFacesFinset_filter_faceRank hP']
    constructor
    · rintro ⟨⟨heExp, _, heRank⟩, hve⟩
      exact ⟨heExp,
        ssubset_iff_subset_ne.2 ⟨hve, fun hEq ↦ by rw [hEq, heRank] at hvRank; omega⟩,
        ssubset_iff_subset_ne.2 ⟨heExp.subset, fun hEq ↦ by rw [hEq, hrank] at heRank; omega⟩⟩
    · rintro ⟨heExp, hve, heP⟩
      have heRank_lt : faceRank e < 3 :=
        hrank ▸ faceRank_lt_of_ssubset hP heExp (isExposedFace_self P) heP
      have hvRank_lt : 1 < faceRank e :=
        hvRank ▸ faceRank_lt_of_ssubset hP hvExp heExp hve
      exact ⟨⟨heExp, hvNe.mono hve.subset, by omega⟩, hve.subset⟩
  -- Step 2: Every edge contains exactly `2` vertices by the diamond property on `[∅, e]`.
  have hdegE : ∀ e ∈ Ed, (V.filter (fun v ↦ v ⊆ e)).card = 2 := by
    intro e he
    rw [mem_nonemptyFacesFinset_filter_faceRank hP'] at he
    rcases he with ⟨heExp, _, heRank⟩
    refine card_eq_two_of_iff_interval hP (isExposedFace_empty P) heExp
      (Set.empty_subset e) (by simp [heRank]) _ fun v ↦ ?_
    rw [Finset.mem_filter, mem_nonemptyFacesFinset_filter_faceRank hP']
    constructor
    · rintro ⟨⟨hvExp, hvNe, hvRank⟩, hve⟩
      exact ⟨hvExp, Set.empty_ssubset.2 hvNe,
        ssubset_iff_subset_ne.2 ⟨hve, fun hEq ↦ by rw [hEq, heRank] at hvRank; omega⟩⟩
    · rintro ⟨hvExp, hEmpty, hve⟩
      have hvRank_lt : faceRank v < 2 :=
        heRank ▸ faceRank_lt_of_ssubset hP hvExp heExp hve
      have hvNe : v.Nonempty := Set.empty_ssubset.1 hEmpty
      have hvRank_pos : 0 < faceRank v := by
        rw [faceRank_of_nonempty hvNe]
        exact Nat.succ_pos _
      exact ⟨⟨hvExp, hvNe, by omega⟩, hve.subset⟩
  -- Step 3: Double count incident vertex-edge pairs `(v, e)`.
  have hdouble :
      ∑ v ∈ V, (Ed.filter (fun e ↦ v ⊆ e)).card =
        ∑ e ∈ Ed, (V.filter (fun v ↦ v ⊆ e)).card := by
    calc
      ∑ v ∈ V, (Ed.filter (fun e ↦ v ⊆ e)).card
          = ∑ v ∈ V, ∑ e ∈ Ed, if v ⊆ e then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.card_filter]
      _ = ∑ e ∈ Ed, ∑ v ∈ V, if v ⊆ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ Ed, (V.filter (fun v ↦ v ⊆ e)).card := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [Finset.card_filter]
  have hlhs : ∑ v ∈ V, (Ed.filter (fun e ↦ v ⊆ e)).card = 2 * V.card := by
    rw [Finset.sum_congr rfl hdegV, Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : ∑ e ∈ Ed, (V.filter (fun v ↦ v ⊆ e)).card = 2 * Ed.card := by
    rw [Finset.sum_congr rfl hdegE, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs] at hdouble
  rw [← hVcard, ← hEdcard]
  omega

/-- **2D Polygon Euler–Poincaré Theorem**: every rank-`3` V-polytope satisfies
`(Convex.facePoly P).eval (-1) = 1`, i.e., `f_0(P) - f_1(P) + f_2(P) = 1`. -/
theorem eval_neg_one_facePoly_of_rank_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsVPolytope P) (hrank : faceRank P = 3) :
    (Convex.facePoly P).eval (-1 : ℤ) = 1 := by
  obtain ⟨hPne, hdim⟩ := nonempty_and_affineDim_of_faceRank_succ hrank
  rw [Convex.facePoly_def, hdim]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have h01 : Convex.faceCount P 0 = Convex.faceCount P 1 :=
    faceCount_vertices_eq_edges_of_rank_three hP hrank
  have h2 : Convex.faceCount P 2 = 1 := by
    simpa [hdim] using Convex.faceCount_affineDim_eq_one hP.convex hPne
  rw [h01, h2]
  ring

/-- Every pyramid over a nonempty V-polytope with an apex outside its affine span satisfies the
Euler–Poincaré evaluation `(Convex.facePoly (Convex.pyramid P o)).eval (-1) = 1`. -/
theorem eval_neg_one_facePoly_pyramid
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsVPolytope P) (hPne : P.Nonempty)
    {o : E} (ho : o ∉ affineSpan ℝ P) :
    (Convex.facePoly (Convex.pyramid P o)).eval (-1 : ℤ) = 1 := by
  have hP' : Convex.IsPolytope P := by rwa [← isVPolytope_def]
  rw [Convex.facePoly_pyramid hP' hPne ho]
  simp

/-! ### Section 2: Simplicial `g`-Vector and Eulerian Sphere Antisymmetry -/

/-- The `k`-th entry `g_k(K, d)` of the simplicial `g`-vector of `K` at rank `d`, defined by
`g_0 = h_0` and `g_{k + 1} = h_{k + 1} - h_k`. -/
noncomputable def simplicialGVector {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    ℕ → ℤ
  | 0 => simplicialHVector K d 0
  | k + 1 => simplicialHVector K d (k + 1) - simplicialHVector K d k

/-- Base value `g_0(K, d) = 1` of the simplicial `g`-vector. -/
@[simp]
theorem simplicialGVector_zero {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d : ℕ) :
    simplicialGVector K d 0 = 1 := by
  change simplicialHVector K d 0 = 1
  exact simplicialHVector_zero K d

/-- Recurrence `g_{k + 1}(K, d) = h_{k + 1}(K, d) - h_k(K, d)` of the simplicial `g`-vector. -/
theorem simplicialGVector_succ {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    simplicialGVector K d (k + 1) = simplicialHVector K d (k + 1) - simplicialHVector K d k := by
  rfl

/-- Explicit formula `g_1(K, d) = f_0(K) - d - 1` for `d ≥ 1`. -/
theorem simplicialGVector_one {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) :
    simplicialGVector K d 1 = (K.faceCount 0 : ℤ) - d - 1 := by
  rw [simplicialGVector_succ, simplicialHVector_one hd, simplicialHVector_zero]

/-- The `g`-vector vanishes strictly above index `d + 1`. -/
theorem simplicialGVector_eq_zero_of_gt {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {d k : ℕ} (hk : d + 1 < k) :
    simplicialGVector K d k = 0 := by
  cases k with
  | zero => omega
  | succ m =>
      rw [simplicialGVector_succ,
        simplicialHVector_eq_zero_of_gt (by omega),
        simplicialHVector_eq_zero_of_gt (by omega), sub_self]

/-- Telescoping reconstruction: partial sums of the `g`-vector recover the `h`-vector. -/
theorem sum_simplicialGVector {ι : Type*} (K : PreAbstractSimplicialComplex ι) (d k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), simplicialGVector K d j = simplicialHVector K d k := by
  induction k with
  | zero =>
      rw [Finset.sum_range_one, simplicialGVector_zero, simplicialHVector_zero]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, simplicialGVector_succ]
      ring

/-- **Antisymmetry of the `g`-Vector for Eulerian Spheres**: if `K` is an Eulerian sphere of rank
`d`, then `g_{d + 1 - k}(K, d) = -g_k(K, d)` for every `1 ≤ k ≤ d`. -/
theorem simplicialGVector_antisymm_of_eulerianSphere
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d k : ℕ}
    (hK : K.IsEulerianSphere d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    simplicialGVector K d (d + 1 - k) = -simplicialGVector K d k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsub : d + 1 - (m + 1) = (d - (m + 1)) + 1 := by omega
  rw [hsub, simplicialGVector_succ, simplicialGVector_succ]
  have h1 : simplicialHVector K d (d - (m + 1) + 1) = simplicialHVector K d m := by
    have heq : d - (m + 1) + 1 = d - m := by omega
    rw [heq]
    exact (dehnSommerville_hVector_symm hK (by omega)).symm
  have h2 : simplicialHVector K d (d - (m + 1)) = simplicialHVector K d (m + 1) :=
    (dehnSommerville_hVector_symm hK hkd).symm
  rw [h1, h2]
  ring

/-- In an odd-rank Eulerian sphere of rank `2m + 1`, the middle `g`-vector entry vanishes:
`g_{m + 1}(K, 2m + 1) = 0`. -/
theorem simplicialGVector_mid_eq_zero_of_odd_eulerianSphere
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hK : K.IsEulerianSphere (2 * m + 1)) :
    simplicialGVector K (2 * m + 1) (m + 1) = 0 := by
  have hanti := simplicialGVector_antisymm_of_eulerianSphere hK (k := m + 1) (by omega) (by omega)
  have hidx : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
  rw [hidx] at hanti
  omega

/-- For any Eulerian sphere `K` of rank `d`, the `g`-vector entries `g_0, …, g_d` sum to `1`. -/
theorem sum_simplicialGVector_eulerianSphere
    {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsEulerianSphere d) :
    ∑ k ∈ Finset.range (d + 1), simplicialGVector K d k = 1 := by
  rw [sum_simplicialGVector, dehnSommerville_hVector_symm hK (le_refl d), Nat.sub_self,
    simplicialHVector_zero]

/-! ### Section 3: Joins of Eulerian Spheres, Suspension, and Cross-Polytope Boundary -/

private lemma card_toLeft_add_card_toRight {α β : Type*} (ρ : Finset (α ⊕ β)) :
    ρ.card = ρ.toLeft.card + ρ.toRight.card := by
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ρ)]
  exact Finset.card_disjSum ρ.toLeft ρ.toRight

/-- The simplicial join of two finite complexes has finitely many faces. -/
theorem finite_faces_join {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K.join L).faces.Finite := by
  classical
  let AK : Finset (Finset α) := insert ∅ hK.toFinset
  let AL : Finset (Finset β) := insert ∅ hL.toFinset
  refine ((AK ×ˢ AL).image (fun p ↦ p.1.disjSum p.2)).finite_toSet.subset ?_
  intro ρ hρ
  have hmem : ρ ∈ K.join L := hρ
  rw [PreAbstractSimplicialComplex.mem_join_iff] at hmem
  rcases hmem with ⟨_, hL', hR'⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨(ρ.toLeft, ρ.toRight), Finset.mem_product.2 ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩
  · rcases hL' with h0 | h0
    · simp [AK, h0]
    · exact Finset.mem_insert_of_mem (hK.mem_toFinset.2 h0)
  · rcases hR' with h0 | h0
    · simp [AL, h0]
    · exact Finset.mem_insert_of_mem (hL.mem_toFinset.2 h0)

/-- Face-cardinality upper bounds add under the simplicial join. -/
theorem card_le_of_mem_join {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {d₁ d₂ : ℕ}
    (hK : ∀ σ ∈ K, σ.card ≤ d₁) (hL : ∀ τ ∈ L, τ.card ≤ d₂)
    {ρ : Finset (α ⊕ β)} (hρ : ρ ∈ K.join L) :
    ρ.card ≤ d₁ + d₂ := by
  rw [PreAbstractSimplicialComplex.mem_join_iff] at hρ
  rcases hρ with ⟨_, h1, h2⟩
  have hcard : ρ.card = ρ.toLeft.card + ρ.toRight.card := card_toLeft_add_card_toRight ρ
  have hleft : ρ.toLeft.card ≤ d₁ := by
    rcases h1 with h0 | h0
    · simp [h0]
    · exact hK _ h0
  have hright : ρ.toRight.card ≤ d₂ := by
    rcases h2 with h0 | h0
    · simp [h0]
    · exact hL _ h0
  omega

private lemma one_sub_eulerChar_eq_sum_aug {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) :
    1 - K.eulerChar = ∑ σ ∈ insert (∅ : Finset ι) hK.toFinset, (-1 : ℤ) ^ σ.card := by
  have hnotmem : (∅ : Finset ι) ∉ hK.toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro hempty
    exact (K.isRelLowerSet_faces hempty).1.ne_empty rfl
  rw [Finset.sum_insert hnotmem, Finset.card_empty, pow_zero, K.eulerChar_eq_sum_toFinset hK]
  have hsum : ∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ σ.card =
      -∑ σ ∈ hK.toFinset, (-1 : ℤ) ^ (σ.card + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hsum]
  ring

/-- Multiplicative identity for `1 - χ` under the simplicial join of finite complexes:
`1 - χ(K * L) = (1 - χ(K)) (1 - χ(L))`. -/
theorem one_sub_eulerChar_join {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    1 - (K.join L).eulerChar = (1 - K.eulerChar) * (1 - L.eulerChar) := by
  classical
  have hKL : (K.join L).faces.Finite := finite_faces_join hK hL
  rw [one_sub_eulerChar_eq_sum_aug hKL, one_sub_eulerChar_eq_sum_aug hK,
    one_sub_eulerChar_eq_sum_aug hL, Finset.sum_mul_sum, ← Finset.sum_product']
  let AK : Finset (Finset α) := insert ∅ hK.toFinset
  let AL : Finset (Finset β) := insert ∅ hL.toFinset
  let AKL : Finset (Finset (α ⊕ β)) := insert ∅ hKL.toFinset
  symm
  refine Finset.sum_nbij (fun p : Finset α × Finset β ↦ p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have h1 : p.1 = ∅ ∨ p.1 ∈ K := by
      rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hp1
      exact hp1
    have h2 : p.2 = ∅ ∨ p.2 ∈ L := by
      rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hp2
      exact hp2
    by_cases hne : p.1.Nonempty ∨ p.2.Nonempty
    · refine Finset.mem_insert_of_mem (hKL.mem_toFinset.2 ?_)
      exact PreAbstractSimplicialComplex.disjSum_mem_join_iff.2 ⟨hne, h1, h2⟩
    · push Not at hne
      rcases hne with ⟨h1e, h2e⟩
      rw [h1e, h2e]
      simp
  · intro p₁ _ p₂ _ hEq
    have hL' : p₁.1 = p₂.1 := by
      have := congrArg Finset.toLeft hEq
      simpa using this
    have hR' : p₁.2 = p₂.2 := by
      have := congrArg Finset.toRight hEq
      simpa using this
    exact Prod.ext hL' hR'
  · intro ρ hρ
    have hρ' : ρ = ∅ ∨ ρ ∈ K.join L := by
      rw [Finset.mem_coe, Finset.mem_insert, Set.Finite.mem_toFinset] at hρ
      exact hρ
    refine ⟨(ρ.toLeft, ρ.toRight), Finset.mem_product.2 ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩
    · rcases hρ' with rfl | hmem
      · exact Finset.mem_insert_self ∅ _
      · rw [PreAbstractSimplicialComplex.mem_join_iff] at hmem
        rcases hmem.2.1 with h0 | h0
        · rw [h0]; exact Finset.mem_insert_self ∅ _
        · exact Finset.mem_insert_of_mem (hK.mem_toFinset.2 h0)
    · rcases hρ' with rfl | hmem
      · exact Finset.mem_insert_self ∅ _
      · rw [PreAbstractSimplicialComplex.mem_join_iff] at hmem
        rcases hmem.2.2 with h0 | h0
        · rw [h0]; exact Finset.mem_insert_self ∅ _
        · exact Finset.mem_insert_of_mem (hL.mem_toFinset.2 h0)
  · intro p _
    rw [Finset.card_disjSum, pow_add]

/-- Reduced Euler characteristic of a simplicial join:
`χ̃(K * L) = -χ̃(K) χ̃(L)`. -/
theorem reducedEulerChar_join {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (K.join L).reducedEulerChar = -K.reducedEulerChar * L.reducedEulerChar := by
  have h := one_sub_eulerChar_join hK hL
  rw [PreAbstractSimplicialComplex.reducedEulerChar_def,
    PreAbstractSimplicialComplex.reducedEulerChar_def,
    PreAbstractSimplicialComplex.reducedEulerChar_def]
  linarith

/-- **Eulerian Sphere Join Theorem**: the simplicial join of an Eulerian sphere of rank `d₁` and
an Eulerian sphere of rank `d₂` is an Eulerian sphere of rank `d₁ + d₂`. -/
theorem isEulerianSphere_join {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {d₁ d₂ : ℕ}
    (hK : K.IsEulerianSphere d₁) (hL : L.IsEulerianSphere d₂) :
    (K.join L).IsEulerianSphere (d₁ + d₂) := by
  rw [PreAbstractSimplicialComplex.isEulerianSphere_iff] at hK hL ⊢
  rcases hK with ⟨hKfin, hKdim, hKeul, hKlink⟩
  rcases hL with ⟨hLfin, hLdim, hLeul, hLlink⟩
  refine ⟨finite_faces_join hKfin hLfin, fun σ hσ ↦ card_le_of_mem_join hKdim hLdim hσ, ?_, ?_⟩
  · rw [one_sub_eulerChar_join hKfin hLfin, hKeul, hLeul, pow_add]
  · intro ρ hρ
    have hρ' := hρ
    rw [PreAbstractSimplicialComplex.mem_join_iff] at hρ'
    rcases hρ' with ⟨_, hs, ht⟩
    have hcard : ρ.card = ρ.toLeft.card + ρ.toRight.card := card_toLeft_add_card_toRight ρ
    have hsle : ρ.toLeft.card ≤ d₁ := by
      rcases hs with h0 | h0
      · simp [h0]
      · exact hKdim _ h0
    have htle : ρ.toRight.card ≤ d₂ := by
      rcases ht with h0 | h0
      · simp [h0]
      · exact hLdim _ h0
    have hlink_eq :
        PreAbstractSimplicialComplex.link (K.join L) ρ =
          (PreAbstractSimplicialComplex.link K ρ.toLeft).join
            (PreAbstractSimplicialComplex.link L ρ.toRight) := by
      conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := ρ)]
      exact PreAbstractSimplicialComplex.link_join hs ht
    rw [hlink_eq,
      one_sub_eulerChar_join (hKfin.subset PreAbstractSimplicialComplex.link_le)
        (hLfin.subset PreAbstractSimplicialComplex.link_le)]
    have hL1 : 1 - (PreAbstractSimplicialComplex.link K ρ.toLeft).eulerChar =
        (-1 : ℤ) ^ (d₁ - ρ.toLeft.card) := by
      rcases hs with h0 | h0
      · rw [h0, PreAbstractSimplicialComplex.link_empty, Finset.card_empty, Nat.sub_zero]
        exact hKeul
      · exact hKlink _ h0
    have hL2 : 1 - (PreAbstractSimplicialComplex.link L ρ.toRight).eulerChar =
        (-1 : ℤ) ^ (d₂ - ρ.toRight.card) := by
      rcases ht with h0 | h0
      · rw [h0, PreAbstractSimplicialComplex.link_empty, Finset.card_empty, Nat.sub_zero]
        exact hLeul
      · exact hLlink _ h0
    rw [hL1, hL2, ← pow_add, hcard]
    congr 1
    omega

/-- Convolution formula for the simplicial `h`-vector of a join of finite bounded complexes. -/
theorem simplicialHVector_join {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {d₁ d₂ : ℕ}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hd₁ : ∀ σ ∈ K, σ.card ≤ d₁) (hd₂ : ∀ τ ∈ L, τ.card ≤ d₂) (k : ℕ) :
    simplicialHVector (K.join L) (d₁ + d₂) k =
      ∑ p ∈ Finset.antidiagonal k, simplicialHVector K d₁ p.1 * simplicialHVector L d₂ p.2 := by
  simp only [simplicialHVector_def]
  exact PreAbstractSimplicialComplex.hNumber_join hK hL hd₁ hd₂ k

private lemma isEulerianSphere_boolZeroSphere :
    (PreAbstractSimplicialComplex.simplexBoundary ({false, true} : Finset Bool)).IsEulerianSphere
      1 :=
  PreAbstractSimplicialComplex.isEulerianSphere_simplexBoundary (by decide)

/-- Canonical simplicial suspension preserves Eulerian spheres and increments the rank by `1`. -/
theorem isEulerianSphere_suspension {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsEulerianSphere d) :
    K.suspension.IsEulerianSphere (d + 1) := by
  rw [PreAbstractSimplicialComplex.suspension_def, Nat.add_comm]
  exact isEulerianSphere_join isEulerianSphere_boolZeroSphere hK

/-- Canonical simplicial suspension multiplies the `h`-polynomial by `1 + X`. -/
theorem hPolynomial_suspension {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.suspension.hPolynomial (d + 1) = K.hPolynomial d * (1 + Polynomial.X) := by
  have hS := isEulerianSphere_boolZeroSphere
  rw [PreAbstractSimplicialComplex.isEulerianSphere_iff] at hS
  rw [PreAbstractSimplicialComplex.suspension_def, Nat.add_comm,
    PreAbstractSimplicialComplex.hPolynomial_join hS.1 hK hS.2.1 hd,
    PreAbstractSimplicialComplex.hPolynomial_simplexBoundary (by decide), mul_comm]
  simp [Finset.sum_range_succ]

/-- Pascal recurrence for the `h`-vector under canonical simplicial suspension:
`h_{k + 1}(ΣK, d + 1) = h_{k + 1}(K, d) + h_k(K, d)`. -/
theorem simplicialHVector_suspension_succ {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) (k : ℕ) :
    simplicialHVector K.suspension (d + 1) (k + 1) =
      simplicialHVector K d (k + 1) + simplicialHVector K d k := by
  simp only [simplicialHVector_def,
    PreAbstractSimplicialComplex.hNumber_def]
  rw [hPolynomial_suspension hK hd, mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X]

/-- Recursive vertex type for the `d`-dimensional cross-polytope boundary (`2d` vertices),
matching iterated canonical suspension `Bool ⊕ _`. -/
@[expose] def CrossPolytopeVertex : ℕ → Type
  | 0 => PEmpty
  | d + 1 => Bool ⊕ CrossPolytopeVertex d

/-- Decidable equality on `CrossPolytopeVertex d`. -/
instance instDecidableEqCrossPolytopeVertex : (d : ℕ) → DecidableEq (CrossPolytopeVertex d)
  | 0 => inferInstanceAs (DecidableEq PEmpty.{1})
  | d + 1 =>
      let _ : DecidableEq (CrossPolytopeVertex d) := instDecidableEqCrossPolytopeVertex d
      inferInstanceAs (DecidableEq (Bool ⊕ CrossPolytopeVertex d))

/-- The boundary simplicial complex of the `d`-dimensional cross-polytope (`∂C_d^*`), constructed
as the `d`-fold canonical suspension of the empty complex `⊥` on `PEmpty`. -/
def crossPolytopeBoundary : (d : ℕ) → PreAbstractSimplicialComplex (CrossPolytopeVertex d)
  | 0 => ⊥
  | d + 1 => (crossPolytopeBoundary d).suspension

/-- Base case `∂C_0^* = ⊥` of `crossPolytopeBoundary`. -/
theorem crossPolytopeBoundary_zero :
    crossPolytopeBoundary 0 = (⊥ : PreAbstractSimplicialComplex PEmpty.{1}) := by
  rfl

/-- Inductive step `∂C_{d + 1}^* = Σ(∂C_d^*)` of `crossPolytopeBoundary`. -/
theorem crossPolytopeBoundary_succ (d : ℕ) :
    crossPolytopeBoundary (d + 1) = (crossPolytopeBoundary d).suspension := by
  rfl

/-- The empty simplicial complex on any vertex type is an Eulerian sphere of rank `0`. -/
theorem isEulerianSphere_bot_zero {ι : Type*} [DecidableEq ι] :
    (⊥ : PreAbstractSimplicialComplex ι).IsEulerianSphere 0 := by
  rw [PreAbstractSimplicialComplex.isEulerianSphere_iff]
  have hfin : (⊥ : PreAbstractSimplicialComplex ι).faces.Finite := Set.finite_empty
  have hmem : ∀ σ : Finset ι, σ ∉ (⊥ : PreAbstractSimplicialComplex ι) :=
    fun _ h ↦ h
  refine ⟨hfin, fun σ hσ ↦ (hmem σ hσ).elim, ?_, fun σ hσ ↦ (hmem σ hσ).elim⟩
  simp [PreAbstractSimplicialComplex.eulerChar_bot]

/-- The `d`-dimensional cross-polytope boundary is an Eulerian sphere of rank `d`. -/
theorem isEulerianSphere_crossPolytopeBoundary (d : ℕ) :
    (crossPolytopeBoundary d).IsEulerianSphere d := by
  induction d with
  | zero => exact isEulerianSphere_bot_zero
  | succ d ih =>
      rw [crossPolytopeBoundary_succ]
      exact isEulerianSphere_suspension ih

/-- The `h`-polynomial of the `d`-dimensional cross-polytope boundary equals `(1 + X)^d`. -/
theorem hPolynomial_crossPolytopeBoundary (d : ℕ) :
    (crossPolytopeBoundary d).hPolynomial d = (1 + Polynomial.X) ^ d := by
  induction d with
  | zero =>
      change (⊥ : PreAbstractSimplicialComplex PEmpty.{1}).hPolynomial 0 = (1 + Polynomial.X) ^ 0
      rw [PreAbstractSimplicialComplex.hPolynomial_def]
      simp
  | succ d ih =>
      have hE := isEulerianSphere_crossPolytopeBoundary d
      rw [PreAbstractSimplicialComplex.isEulerianSphere_iff] at hE
      change (crossPolytopeBoundary d).suspension.hPolynomial (d + 1) =
        (1 + Polynomial.X) ^ (d + 1)
      rw [hPolynomial_suspension hE.1 hE.2.1, ih, pow_succ]

/-- The `h`-vector of the `d`-dimensional cross-polytope boundary consists of the binomial
coefficients: `h_k(∂C_d^*, d) = C(d, k)`. -/
theorem simplicialHVector_crossPolytopeBoundary (d k : ℕ) :
    simplicialHVector (crossPolytopeBoundary d) d k = (d.choose k : ℤ) := by
  rw [simplicialHVector_def,
    PreAbstractSimplicialComplex.hNumber_def, hPolynomial_crossPolytopeBoundary,
    add_comm (1 : ℤ[X]) Polynomial.X, Polynomial.coeff_X_add_one_pow]

/-- The `f`-polynomial of the `d`-dimensional cross-polytope boundary equals `(1 + 2X)^d`. -/
theorem fPolynomial_crossPolytopeBoundary (d : ℕ) :
    (crossPolytopeBoundary d).fPolynomial d = (1 + 2 * Polynomial.X) ^ d := by
  rw [fPolynomial_eq_sum_simplicialHVector]
  have hbinom :
      (Polynomial.X + (1 + Polynomial.X) : ℤ[X]) ^ d =
        ∑ k ∈ Finset.range (d + 1),
          Polynomial.C (d.choose k : ℤ) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.C_eq_natCast]
    ring
  have hsum :
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (simplicialHVector (crossPolytopeBoundary d) d k) *
          Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - k) =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (d.choose k : ℤ) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (d - k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [simplicialHVector_crossPolytopeBoundary]
  rw [hsum, ← hbinom]
  congr 1
  ring

/-- The augmented `f`-vector of the `d`-dimensional cross-polytope boundary satisfies
`f_{j - 1}(∂C_d^*) = 2^j * C(d, j)` for all `j ≤ d`. -/
theorem augFaceCount_crossPolytopeBoundary (d j : ℕ) (hj : j ≤ d) :
    (crossPolytopeBoundary d).augFaceCount j = 2 ^ j * d.choose j := by
  have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff j) (fPolynomial_crossPolytopeBoundary d)
  rw [PreAbstractSimplicialComplex.coeff_fPolynomial, ite_eq_left hj] at hcoeff
  have hrhs : ((1 + 2 * Polynomial.X : ℤ[X]) ^ d).coeff j = ((2 ^ j * d.choose j : ℕ) : ℤ) := by
    rw [add_comm (1 : ℤ[X]), add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (d + 1),
        ((2 * Polynomial.X : ℤ[X]) ^ m * (1 : ℤ[X]) ^ (d - m) * (d.choose m : ℤ[X])).coeff j =
          if j = m then ((2 ^ j * d.choose j : ℕ) : ℤ) else 0 := by
      intro m _
      have hrew : (2 * Polynomial.X : ℤ[X]) ^ m * (1 : ℤ[X]) ^ (d - m) * (d.choose m : ℤ[X]) =
          Polynomial.C (((2 ^ m * d.choose m : ℕ) : ℤ)) * Polynomial.X ^ m := by
        rw [one_pow, mul_one, mul_pow]
        push_cast
        rw [Polynomial.C_mul, Polynomial.C_pow]
        simp only [map_ofNat, Polynomial.C_eq_natCast]
        ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hjm
      · subst hjm; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Finset.range (d + 1)) j]
    simp [Finset.mem_range.2 (by omega : j < d + 1)]
  rw [hrhs] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- **Cross-Polytope Boundary `f`-Vector Formula**: for every `k < d`, the `d`-dimensional
cross-polytope boundary has `2^(k + 1) * C(d, k + 1)` faces of dimension `k`. -/
theorem faceCount_crossPolytopeBoundary (d k : ℕ) (hk : k < d) :
    (crossPolytopeBoundary d).faceCount k = 2 ^ (k + 1) * d.choose (k + 1) := by
  rw [← PreAbstractSimplicialComplex.augFaceCount_succ]
  exact augFaceCount_crossPolytopeBoundary d (k + 1) (by omega)

/-- Explicit `g`-vector formula for the `d`-dimensional cross-polytope boundary:
`g_{k + 1}(∂C_d^*, d) = C(d, k + 1) - C(d, k)`. -/
theorem simplicialGVector_crossPolytopeBoundary_succ (d k : ℕ) :
    simplicialGVector (crossPolytopeBoundary d) d (k + 1) =
      (d.choose (k + 1) : ℤ) - (d.choose k : ℤ) := by
  rw [simplicialGVector_succ, simplicialHVector_crossPolytopeBoundary,
    simplicialHVector_crossPolytopeBoundary]

/-! ### Section 4: Sanity and Sharpness Examples -/

-- Positive 2D polygon check: the unit triangle in `ℝ^2` is a rank-`3` V-polytope with
-- `3` vertices, `3` edges, and Euler–Poincaré evaluation `(Convex.facePoly T).eval (-1) = 1`.
example :
    ∃ T : Set (Fin 2 → ℝ),
      IsVPolytope T ∧ faceRank T = 3 ∧
      Convex.faceCount T 0 = 3 ∧ Convex.faceCount T 1 = 3 ∧
      (Convex.facePoly T).eval (-1 : ℤ) = 1 := by
  let S : Set (Fin 2 → ℝ) := Convex.pyramid {(0 : Fin 2 → ℝ)} (![1, 0] : Fin 2 → ℝ)
  let T : Set (Fin 2 → ℝ) := Convex.pyramid S (![0, 1] : Fin 2 → ℝ)
  have hSpoly' : Convex.IsPolytope S :=
    Convex.isPolytope_pyramid (Convex.isPolytope_singleton (0 : Fin 2 → ℝ)) (![1, 0] : Fin 2 → ℝ)
  have hTpoly' : Convex.IsPolytope T :=
    Convex.isPolytope_pyramid hSpoly' (![0, 1] : Fin 2 → ℝ)
  have hTpoly : IsVPolytope T := by rwa [isVPolytope_def]
  have hTne : T.Nonempty := ⟨![0, 1], Convex.apex_mem_pyramid S (![0, 1] : Fin 2 → ℝ)⟩
  have hpoly : Convex.facePoly T = 3 + 3 * Polynomial.X + Polynomial.X ^ 2 :=
    Convex.facePoly_unitTriangle_fin_two
  have h1not0 : (![1, 0] : Fin 2 → ℝ) ∉ affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    intro hmem
    have hsub : affineSpan ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ≤
        AffineSubspace.mk' (0 : Fin 2 → ℝ) ⊥ := by
      refine affineSpan_le.2 ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact AffineSubspace.self_mem_mk' _ _
    have hmem' := hsub hmem
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot] at hmem'
    have h0 := congrFun hmem' 0
    norm_num at h0
  have hSdim : Convex.affineDim S = 1 := by
    have h := Convex.affineDim_pyramid (Set.singleton_nonempty (0 : Fin 2 → ℝ)) h1not0
    simpa [S, Convex.affineDim_singleton] using h
  have h2notS : (![0, 1] : Fin 2 → ℝ) ∉ affineSpan ℝ S := by
    intro hmem
    have hsub : affineSpan ℝ S ≤
        AffineSubspace.mk' (0 : Fin 2 → ℝ)
          (Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)}) := by
      refine affineSpan_le.2 ?_
      intro x hx
      have hSconv : Convex ℝ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := convex_singleton 0
      rw [Convex.mem_pyramid_iff hSconv (Set.singleton_nonempty 0)] at hx
      rcases hx with ⟨t, _, q, hq, rfl⟩
      rw [Set.mem_singleton_iff] at hq
      subst hq
      rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, smul_zero, zero_add,
        sub_zero]
      exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
    have hmem' := hsub hmem
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hmem'
    rcases hmem' with ⟨c, hc⟩
    have h1 := congrFun hc 1
    norm_num at h1
  have hTdim : Convex.affineDim T = 2 := by
    have hSne : S.Nonempty := ⟨![1, 0], Convex.apex_mem_pyramid _ _⟩
    rw [Convex.affineDim_pyramid hSne h2notS, hSdim]
  have hTrank : faceRank T = 3 := by
    rw [faceRank_of_nonempty hTne, hTdim]
  have hf0 : Convex.faceCount T 0 = 3 := by
    have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hpoly
    rw [Convex.facePoly_def, hTdim] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_ofNat_zero] at h0
    norm_num at h0
    exact Int.ofNat.inj h0
  have hf1 : Convex.faceCount T 1 = 3 := by
    rw [← faceCount_vertices_eq_edges_of_rank_three hTpoly hTrank, hf0]
  exact ⟨T, hTpoly, hTrank, hf0, hf1, eval_neg_one_facePoly_of_rank_three hTpoly hTrank⟩

-- Positive cross-polytope check: the `3`-dimensional octahedron boundary is an Eulerian sphere
-- of rank `3` with `f = (6, 12, 8)`, `h = (1, 3, 3, 1)`, and `g = (1, 2, 0, -2)`.
example :
    let K := crossPolytopeBoundary 3
    K.IsEulerianSphere 3 ∧
      K.faceCount 0 = 6 ∧ K.faceCount 1 = 12 ∧ K.faceCount 2 = 8 ∧
      simplicialHVector K 3 0 = 1 ∧ simplicialHVector K 3 1 = 3 ∧
      simplicialHVector K 3 2 = 3 ∧ simplicialHVector K 3 3 = 1 ∧
      simplicialGVector K 3 0 = 1 ∧ simplicialGVector K 3 1 = 2 ∧
      simplicialGVector K 3 2 = 0 ∧ simplicialGVector K 3 3 = -2 := by
  dsimp only
  refine ⟨isEulerianSphere_crossPolytopeBoundary 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [faceCount_crossPolytopeBoundary 3 0 (by omega)]; decide
  · rw [faceCount_crossPolytopeBoundary 3 1 (by omega)]; decide
  · rw [faceCount_crossPolytopeBoundary 3 2 (by omega)]; decide
  · rw [simplicialHVector_crossPolytopeBoundary]; decide
  · rw [simplicialHVector_crossPolytopeBoundary]; decide
  · rw [simplicialHVector_crossPolytopeBoundary]; decide
  · rw [simplicialHVector_crossPolytopeBoundary]; decide
  · exact simplicialGVector_zero _ _
  · rw [simplicialGVector_crossPolytopeBoundary_succ]; decide
  · rw [simplicialGVector_crossPolytopeBoundary_succ]; decide
  · rw [simplicialGVector_crossPolytopeBoundary_succ]; decide

-- Sharpness check: the two-edge path on `3` vertices is not an Eulerian sphere of rank `2`
-- and violates `g_2 = -g_1` (since `g_1 = 0` whereas `g_2 = -1`).
example :
    ∃ K : PreAbstractSimplicialComplex (Fin 3),
      ¬ K.IsEulerianSphere 2 ∧
      simplicialGVector K 2 2 ≠ -simplicialGVector K 2 1 := by
  refine ⟨PreAbstractSimplicialComplex.twoEdgePath,
    PreAbstractSimplicialComplex.not_isEulerianSphere_twoEdgePath, ?_⟩
  have h0 : simplicialHVector PreAbstractSimplicialComplex.twoEdgePath 2 0 = 1 :=
    simplicialHVector_zero _ _
  have h1 : simplicialHVector PreAbstractSimplicialComplex.twoEdgePath 2 1 = 1 := by
    rw [simplicialHVector_one (by omega),
      PreAbstractSimplicialComplex.faceCount_twoEdgePath_zero]
    norm_num
  have h2 : simplicialHVector PreAbstractSimplicialComplex.twoEdgePath 2 2 = 0 := by
    rw [simplicialHVector_def]
    exact PreAbstractSimplicialComplex.hNumber_twoEdgePath_two
  simp [simplicialGVector_succ, h0, h1, h2]

end PaperLib.Combinatorics.Polytope

end
