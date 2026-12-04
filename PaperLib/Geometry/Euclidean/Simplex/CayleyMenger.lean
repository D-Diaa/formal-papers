/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SchoenbergRealizability
public import PaperLib.Geometry.Euclidean.SimplexVolume
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.LinearAlgebra.Matrix.CondNegSemidef

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Euclidean Simplex Volume, Cayley–Menger Determinants, and Schoenberg Embeddability

This module develops a unified toolkit for Euclidean simplices and distance geometry in
real inner product spaces and finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.Euclidean.Simplex.edgeMatrix`: the `n × n` edge matrix of an
  `(n + 1)`-point configuration in `EuclideanSpace ℝ (Fin n)` with columns `p i.succ - p 0`.
* `PaperLib.Geometry.Euclidean.Simplex.sqDistMat`: the `(n + 1) × (n + 1)` squared-distance matrix
  of an `(n + 1)`-point configuration in a pseudometric space.
* `PaperLib.Geometry.Euclidean.Simplex.cayleyMengerMat`: the bordered `(n + 2) × (n + 2)`
  Cayley–Menger matrix of an `(n + 1) × (n + 1)` matrix `D` with border at index `0`.
* `PaperLib.Geometry.Euclidean.Simplex.centeringMat`: the `(n + 1) × (n + 1)` orthogonal
  centering projection matrix `I - (n + 1)⁻¹ 1 1ᵀ`.
* `PaperLib.Geometry.Euclidean.Simplex.centeredGramMat`: the double-centered Gram matrix
  `-(1 / 2) J D J` associated with a squared-distance matrix `D`.
* `PaperLib.Geometry.Euclidean.Simplex.rightTriangle345`,
  `PaperLib.Geometry.Euclidean.Simplex.starK13SqDistMat`,
  `PaperLib.Geometry.Euclidean.Simplex.unitEquilateralSqDist4`: concrete non-degenerate witnesses
  and counterexamples, including the 3–4–5 right triangle, the non-Euclidean 4-point star metric
  `K_{1,3}`, and the unit regular tetrahedron.

## Main results

* `PaperLib.Geometry.Euclidean.Simplex.edgeMatrix_transpose_mul_self_eq_gram`,
  `PaperLib.Geometry.Euclidean.Simplex.simplexVol_eq_abs_det_div_factorial`,
  `PaperLib.Geometry.Euclidean.Simplex.det_edgeMatrix_ne_zero_iff_affineIndependent`,
  `PaperLib.Geometry.Euclidean.Simplex.simplex_volume_eq_abs_det_div_factorial`,
  `PaperLib.Geometry.Euclidean.Simplex.simplexVolume_eq_abs_det_div_factorial`,
  `PaperLib.Geometry.Euclidean.Simplex.volume_convexHull_simplex_eq_ennreal`,
  `PaperLib.Geometry.Euclidean.Simplex.volume_real_convexHull_eq_abs_det_div_factorial`,
  `PaperLib.Geometry.Euclidean.Simplex.volume_convexHull_eq_ennreal`:
  Gram factorization of the edge matrix and the exact `n`-simplex Lebesgue volume formula
  `|det E| / n!` for both non-degenerate simplices and arbitrary (possibly degenerate) tuples.
* `PaperLib.Geometry.Euclidean.Simplex.det_cayleyMengerMat_eq_cayleyMengerMatrixOfDist`,
  `PaperLib.Geometry.Euclidean.Simplex.cayleyMenger_det_eq_sq_simplexVol`,
  `PaperLib.Geometry.Euclidean.Simplex.cayleyMenger_det_eq_sq_volume`,
  `PaperLib.Geometry.Euclidean.Simplex.cayleyMenger_det_eq_sq_lebesgue_volume`,
  `PaperLib.Geometry.Euclidean.Simplex.cayleyMenger_det_sign_pos`,
  `PaperLib.Geometry.Euclidean.Simplex.cayleyMenger_det_nonneg_of_sign`:
  equivalence with `EuclideanGeometry.cayleyMengerMatrixOfDist`, the general Cayley–Menger
  determinant identity for simplex volume, and sign positivity.
* `PaperLib.Geometry.Euclidean.Simplex.det_cayleyMengerMat_fin3`,
  `PaperLib.Geometry.Euclidean.Simplex.heron_area_from_cayleyMenger`,
  `PaperLib.Geometry.Euclidean.Simplex.heron_area_sqrt_from_cayleyMenger`,
  `PaperLib.Geometry.Euclidean.Simplex.det_cayleyMengerMat_fin4`,
  `PaperLib.Geometry.Euclidean.Simplex.tartaglia_volume_from_cayleyMenger`,
  `PaperLib.Geometry.Euclidean.Simplex.tartaglia_volume_expanded`:
  Heron's triangle area formula and Tartaglia's / Piero della Francesca's tetrahedron volume
  formula derived from the `4 × 4` and `5 × 5` Cayley–Menger determinants.
* `PaperLib.Geometry.Euclidean.Simplex.centeredGramMat_posSemidef_iff_condNegSemidef`,
  `PaperLib.Geometry.Euclidean.Simplex.condNegSemidef_iff_forall_dotProduct_mulVec_nonpos`,
  `PaperLib.Geometry.Euclidean.Simplex.centeredGramMat_posSemidef_iff_matrixCondNegSemidef`,
  `PaperLib.Geometry.Euclidean.Simplex.condNegSemidef_sqDistMat`,
  `PaperLib.Geometry.Euclidean.Simplex.entry_nonneg_of_condNegSemidef`,
  `PaperLib.Geometry.Euclidean.Simplex.schoenberg_euclidean_embeddable_dim_iff`,
  `PaperLib.Geometry.Euclidean.Simplex.schoenberg_euclidean_embeddable_iff_centeredGram`,
  `PaperLib.Geometry.Euclidean.Simplex.schoenberg_euclidean_embeddable_iff`,
  `PaperLib.Geometry.Euclidean.Simplex.schoenberg_euclidean_embeddable_iff_condNegSemidef`:
  algebraic properties of `centeringMat` and `centeredGramMat`, bridge with
  `Matrix.CondNegSemidef`, and Schoenberg's (1935) theorem characterizing Euclidean embeddability
  and embedding dimension.
* `PaperLib.Geometry.Euclidean.Simplex.not_embeddable_starK13`,
  `PaperLib.Geometry.Euclidean.Simplex.embeddable_unitEquilateralSqDist4`,
  `PaperLib.Geometry.Euclidean.Simplex.det_cayleyMengerMat_unitEquilateralSqDist4`:
  non-embeddability of the star metric `K_{1,3}` and Euclidean realizability and Cayley–Menger
  determinant of the unit regular tetrahedron.

## References

* A. Cayley, *On a theorem in the geometry of position* (1841), Cambridge Mathematical Journal 2,
  267-271.
* K. Menger, *Untersuchungen über allgemeine Metrik* (1928), Mathematische Annalen 100, 75-163,
  doi:10.1007/bf01448840.
* I. J. Schoenberg, *Remarks to Maurice Fréchet's article "Sur la définition axiomatique d'une
  classe d'espaces distanciés vectoriellement applicable sur l'espace de Hilbert"* (1935), Annals of
  Mathematics 36(3), 724-732, doi:10.2307/1968654.
* L. M. Blumenthal, *Theory and Applications of Distance Geometry* (1970), Chelsea Publishing
  Company, New York, Chapter IV.
* [M. Berger, *Geometry I*][berger1987] (1987), Universitext, Chapter 9 (§§9.7, 9.14),
  ISBN 978-3-540-11658-5.

## Tags

simplex volume, Cayley–Menger determinant, Heron formula, Tartaglia formula, centering matrix,
Schoenberg embeddability, conditional negative semidefiniteness
-/

public section

namespace PaperLib.Geometry.Euclidean.Simplex

open scoped BigOperators _root_.Matrix RealInnerProductSpace

/-! ### 1. Edge Matrix and Exact `n`-Simplex Lebesgue Volume Formula -/

section EdgeMatrixVolume

/-- The `n × n` edge matrix of an `(n + 1)`-point configuration `p` in `EuclideanSpace ℝ (Fin n)`,
whose `i`-th column is the edge vector `p i.succ - p 0`. -/
def edgeMatrix {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k i ↦ (p i.succ - p 0) k

/-- Entry evaluation of `edgeMatrix p` at `(k, i)`. -/
theorem edgeMatrix_apply {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (k i : Fin n) :
    edgeMatrix p k i = (p i.succ - p 0) k := by
  simp [edgeMatrix]

/-- Translating a point configuration by `v` leaves `edgeMatrix` invariant. -/
theorem edgeMatrix_vadd_const {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    edgeMatrix (fun i ↦ v +ᵥ p i) = edgeMatrix p := by
  ext k i
  simp only [edgeMatrix_apply, vadd_eq_add, PiLp.sub_apply, PiLp.add_apply]
  ring

/-- Shifting a point configuration by `+ v` leaves `edgeMatrix` invariant. -/
@[simp]
theorem edgeMatrix_add_const {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    edgeMatrix (fun i ↦ p i + v) = edgeMatrix p := by
  ext k i
  simp only [edgeMatrix_apply, PiLp.sub_apply, PiLp.add_apply]
  ring

/-- Action of `edgeMatrix p` on a coefficient vector `c : Fin n → ℝ`: the `k`-th coordinate
equals the `k`-th coordinate of the linear combination `∑ i : Fin n, c i • (p i.succ - p 0)`. -/
theorem edgeMatrix_mulVec {n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (c : Fin n → ℝ) (k : Fin n) :
    (edgeMatrix p *ᵥ c) k = (∑ i : Fin n, c i • (p i.succ - p 0)) k := by
  rw [WithLp.ofLp_sum]
  simp only [Matrix.mulVec, dotProduct, edgeMatrix_apply, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The Gram matrix of the edge vectors `p i.succ -ᵥ p 0` equals
`(edgeMatrix p)ᵀ * edgeMatrix p`. -/
theorem edgeMatrix_transpose_mul_self_eq_gram {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    (edgeMatrix p)ᵀ * edgeMatrix p = Matrix.gram ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeMatrix_apply, Matrix.gram_apply,
    vsub_eq_sub, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The extended simplex volume `Affine.simplexVol p` of any `(n + 1)`-point family in `ℝ^n`
equals `|det (edgeMatrix p)| / n!`. -/
theorem simplexVol_eq_abs_det_div_factorial {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Affine.simplexVol p = |(edgeMatrix p).det| / (n.factorial : ℝ) := by
  have hsq : ((n.factorial : ℝ) * Affine.simplexVol p) ^ 2 = |(edgeMatrix p).det| ^ 2 := by
    rw [Affine.simplexVol_sq_eq_gram_det, ← edgeMatrix_transpose_mul_self_eq_gram,
      Matrix.det_mul, Matrix.det_transpose, ← sq, sq_abs]
  have hnonneg₁ : 0 ≤ (n.factorial : ℝ) * Affine.simplexVol p :=
    mul_nonneg (Nat.cast_nonneg _) (Affine.simplexVol_nonneg p)
  have hnonneg₂ : 0 ≤ |(edgeMatrix p).det| := abs_nonneg _
  have heq : (n.factorial : ℝ) * Affine.simplexVol p = |(edgeMatrix p).det| := by
    nlinarith [sq_nonneg ((n.factorial : ℝ) * Affine.simplexVol p - |(edgeMatrix p).det|)]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hfac, mul_comm, heq]

/-- The edge matrix determinant of `p : Fin (n + 1) → ℝ^n` is nonzero if and only if `p` is
affinely independent over `ℝ`. -/
theorem det_edgeMatrix_ne_zero_iff_affineIndependent {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    (edgeMatrix p).det ≠ 0 ↔ AffineIndependent ℝ p := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [← Affine.simplexVol_pos_iff, simplexVol_eq_abs_det_div_factorial,
    div_pos_iff_of_pos_right hfac,
    abs_pos]

/-- The edge matrix determinant of `p : Fin (n + 1) → ℝ^n` vanishes if and only if `p` is
affinely dependent over `ℝ`. -/
theorem det_edgeMatrix_eq_zero_iff_not_affineIndependent {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    (edgeMatrix p).det = 0 ↔ ¬ AffineIndependent ℝ p := by
  simpa using (det_edgeMatrix_ne_zero_iff_affineIndependent p).not

/-- The intrinsic volume `s.volume` of an `n`-simplex in `EuclideanSpace ℝ (Fin n)` equals
`|det (edgeMatrix s.points)| / n!`. -/
theorem simplex_volume_eq_abs_det_div_factorial {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    s.volume = |(edgeMatrix s.points).det| / (n.factorial : ℝ) := by
  rw [← Affine.simplexVol_of_affineIndependent s.independent]
  exact simplexVol_eq_abs_det_div_factorial s.points

/-- The real Lebesgue measure of the convex hull of the vertices of an `n`-simplex in
`EuclideanSpace ℝ (Fin n)` equals `|det (edgeMatrix s.points)| / n!`. -/
theorem simplexVolume_eq_abs_det_div_factorial {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    MeasureTheory.volume.real (convexHull ℝ (Set.range s.points)) =
      |(edgeMatrix s.points).det| / (n.factorial : ℝ) := by
  rw [Affine.Simplex.convexHull_eq_closedInterior,
    ← Affine.Simplex.volume_eq_volume_real_closedInterior
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) s]
  exact simplex_volume_eq_abs_det_div_factorial s

/-- The `ℝ≥0∞`-valued Lebesgue measure of the convex hull of an `n`-simplex in
`EuclideanSpace ℝ (Fin n)` equals `ENNReal.ofReal (|det (edgeMatrix s.points)| / n!)`. -/
theorem volume_convexHull_simplex_eq_ennreal {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    MeasureTheory.volume (convexHull ℝ (Set.range s.points)) =
      ENNReal.ofReal (|(edgeMatrix s.points).det| / (n.factorial : ℝ)) := by
  have hcmp : IsCompact (convexHull ℝ (Set.range s.points)) :=
    (Set.finite_range s.points).isCompact_convexHull (𝕜 := ℝ)
  have hfin : MeasureTheory.volume (convexHull ℝ (Set.range s.points)) ≠ ⊤ :=
    hcmp.measure_lt_top.ne
  rw [← simplexVolume_eq_abs_det_div_factorial s, MeasureTheory.ofReal_measureReal hfin]

private lemma vectorSpan_range_eq_span_edge {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    vectorSpan ℝ (Set.range p) =
      Submodule.span ℝ (Set.range fun i : Fin n ↦ p i.succ -ᵥ p 0) := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ p (0 : Fin (n + 1))]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i
    simp
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩

private lemma vectorSpan_ne_top_of_not_affineIndependent {n : ℕ}
    {p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (h : ¬ AffineIndependent ℝ p) :
    vectorSpan ℝ (Set.range p) ≠ ⊤ := by
  intro htop
  have hspan : Submodule.span ℝ (Set.range fun i : Fin n ↦ p i.succ -ᵥ p 0) = ⊤ := by
    rw [← vectorSpan_range_eq_span_edge, htop]
  have hli : LinearIndependent ℝ (fun i : Fin n ↦ p i.succ -ᵥ p 0) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp)
  have hcomp : (fun i : {x : Fin (n + 1) // x ≠ 0} ↦ p i.1 -ᵥ p 0) =
      (fun j : Fin n ↦ p j.succ -ᵥ p 0) ∘ (finSuccAboveEquiv (0 : Fin (n + 1))).symm := by
    ext j
    have hidx : (finSuccAboveEquiv (0 : Fin (n + 1))
        ((finSuccAboveEquiv (0 : Fin (n + 1))).symm j)).1 = j.1 :=
      congrArg Subtype.val ((finSuccAboveEquiv (0 : Fin (n + 1))).apply_symm_apply j)
    simp only [Function.comp_apply, ← hidx, finSuccAboveEquiv_apply, Fin.succAbove_zero]
  have hli' : LinearIndependent ℝ (fun i : {x : Fin (n + 1) // x ≠ 0} ↦ p i.1 -ᵥ p 0) := by
    rw [hcomp]
    exact hli.comp _ (finSuccAboveEquiv (0 : Fin (n + 1))).symm.injective
  exact h ((affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr hli')

/-- The real Lebesgue measure of the convex hull of any `(n + 1)`-point family in
`EuclideanSpace ℝ (Fin n)` equals `|det (edgeMatrix p)| / n!`, holding equally for
affinely independent and degenerate configurations. -/
theorem volume_real_convexHull_eq_abs_det_div_factorial {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.volume.real (convexHull ℝ (Set.range p)) =
      |(edgeMatrix p).det| / (n.factorial : ℝ) := by
  classical
  by_cases h : AffineIndependent ℝ p
  · exact simplexVolume_eq_abs_det_div_factorial ⟨p, h⟩
  · have hrhs : |(edgeMatrix p).det| / (n.factorial : ℝ) = 0 := by
      rw [← simplexVol_eq_abs_det_div_factorial p,
        Affine.simplexVol_of_not_affineIndependent h]
    rw [hrhs]
    have hS : vectorSpan ℝ (Set.range p) ≠ ⊤ :=
      vectorSpan_ne_top_of_not_affineIndependent h
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      (vectorSpan ℝ (Set.range p) : Set (EuclideanSpace ℝ (Fin n)))
    have hsub : convexHull ℝ (Set.range p) ⊆ (fun v ↦ -p 0 + v) ⁻¹' S := by
      intro x hx
      have hxaff : x ∈ affineSpan ℝ (Set.range p) :=
        convexHull_subset_affineSpan (Set.range p) hx
      have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) := subset_affineSpan ℝ _ ⟨0, rfl⟩
      have hmem : x -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
        AffineSubspace.vsub_mem_direction hxaff hp0
      rw [direction_affineSpan, vsub_eq_sub] at hmem
      have heq : -p 0 + x = x - p 0 := by abel
      simpa [S, heq] using hmem
    have hzero_sub : MeasureTheory.volume S = 0 :=
      MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume
        (vectorSpan ℝ (Set.range p)) hS
    have hzero_pre : MeasureTheory.volume ((fun v ↦ -p 0 + v) ⁻¹' S) = 0 := by
      rw [MeasureTheory.measure_preimage_add]
      exact hzero_sub
    have hzero : MeasureTheory.volume (convexHull ℝ (Set.range p)) = 0 :=
      MeasureTheory.measure_mono_null hsub hzero_pre
    simp [MeasureTheory.Measure.real, hzero]

/-- The `ℝ≥0∞`-valued Lebesgue measure of the convex hull of any `(n + 1)`-point family in
`EuclideanSpace ℝ (Fin n)` equals `ENNReal.ofReal (|det (edgeMatrix p)| / n!)`. -/
theorem volume_convexHull_eq_ennreal {n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    MeasureTheory.volume (convexHull ℝ (Set.range p)) =
      ENNReal.ofReal (|(edgeMatrix p).det| / (n.factorial : ℝ)) := by
  have hcmp : IsCompact (convexHull ℝ (Set.range p)) :=
    (Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)
  have hfin : MeasureTheory.volume (convexHull ℝ (Set.range p)) ≠ ⊤ :=
    hcmp.measure_lt_top.ne
  rw [← volume_real_convexHull_eq_abs_det_div_factorial p, MeasureTheory.ofReal_measureReal hfin]

end EdgeMatrixVolume

/-! ### 2. Squared Distance Matrix and Bordered Cayley–Menger Matrix -/

section SquaredDistanceAndCayleyMenger

/-- The `(n + 1) × (n + 1)` squared-distance matrix of an `(n + 1)`-point configuration `p`
in a pseudometric space `P`. -/
def sqDistMat {P : Type*} [PseudoMetricSpace P] {n : ℕ} (p : Fin (n + 1) → P) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ dist (p i) (p j) ^ 2

/-- Entry evaluation of `sqDistMat p` at `(i, j)`. -/
theorem sqDistMat_apply {P : Type*} [PseudoMetricSpace P] {n : ℕ} (p : Fin (n + 1) → P)
    (i j : Fin (n + 1)) :
    sqDistMat p i j = dist (p i) (p j) ^ 2 := by
  simp [sqDistMat]

/-- The diagonal entries of `sqDistMat p` vanish. -/
@[simp]
theorem sqDistMat_diag {P : Type*} [PseudoMetricSpace P] {n : ℕ} (p : Fin (n + 1) → P)
    (i : Fin (n + 1)) :
    sqDistMat p i i = 0 := by
  simp [sqDistMat_apply]

/-- The squared-distance matrix `sqDistMat p` is symmetric. -/
theorem isSymm_sqDistMat {P : Type*} [PseudoMetricSpace P] {n : ℕ} (p : Fin (n + 1) → P) :
    (sqDistMat p).IsSymm := by
  ext i j
  simp [sqDistMat_apply, dist_comm]

/-- Every entry of `sqDistMat p` is nonnegative. -/
theorem sqDistMat_nonneg {P : Type*} [PseudoMetricSpace P] {n : ℕ} (p : Fin (n + 1) → P)
    (i j : Fin (n + 1)) :
    0 ≤ sqDistMat p i j :=
  sq_nonneg _

/-- Isometries preserve the squared-distance matrix `sqDistMat`. -/
theorem sqDistMat_comp_isometry {P P₂ : Type*} [PseudoMetricSpace P] [PseudoMetricSpace P₂]
    {n : ℕ} (p : Fin (n + 1) → P) {f : P → P₂} (hf : Isometry f) :
    sqDistMat (f ∘ p) = sqDistMat p := by
  ext i j
  simp [sqDistMat_apply, hf.dist_eq]

/-- Affine isometries preserve `sqDistMat`. -/
@[simp]
theorem sqDistMat_comp_affineIsometry {𝕜 V V₂ P P₂ : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] [PseudoMetricSpace P] [NormedAddTorsor V P]
    [SeminormedAddCommGroup V₂] [NormedSpace 𝕜 V₂] [PseudoMetricSpace P₂] [NormedAddTorsor V₂ P₂]
    {n : ℕ} (p : Fin (n + 1) → P) (f : P →ᵃⁱ[𝕜] P₂) :
    sqDistMat (f ∘ p) = sqDistMat p :=
  sqDistMat_comp_isometry p f.isometry

/-- Constant translations preserve `sqDistMat`. -/
@[simp]
theorem sqDistMat_vadd_const {V P : Type*} [SeminormedAddCommGroup V]
    [PseudoMetricSpace P] [NormedAddTorsor V P] {n : ℕ} (p : Fin (n + 1) → P) (v : V) :
    sqDistMat (fun i ↦ v +ᵥ p i) = sqDistMat p := by
  ext i j
  simp [sqDistMat_apply]

/-- The bordered `(n + 2) × (n + 2)` Cayley–Menger matrix of an `(n + 1) × (n + 1)` matrix `D`,
with the bordering row and column placed at index `0`. -/
def cayleyMengerMat {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (0 : ℝ) (fun _ ↦ 1) j)
      (fun i' ↦ Fin.cases (1 : ℝ) (fun j' ↦ D i' j') j) i

/-- Entrywise characterization of `cayleyMengerMat D`. -/
theorem cayleyMengerMat_apply {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 2)) :
    cayleyMengerMat D i j =
      Fin.cases (Fin.cases (0 : ℝ) (fun _ ↦ 1) j)
        (fun i' ↦ Fin.cases (1 : ℝ) (fun j' ↦ D i' j') j) i := by
  simp [cayleyMengerMat]

/-- The `(0, 0)` border entry of `cayleyMengerMat D` is `0`. -/
@[simp]
theorem cayleyMengerMat_zero_zero {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    cayleyMengerMat D 0 0 = 0 := by
  simp [cayleyMengerMat_apply]

/-- The `(0, j.succ)` border entry of `cayleyMengerMat D` is `1`. -/
@[simp]
theorem cayleyMengerMat_zero_succ {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) :
    cayleyMengerMat D 0 j.succ = 1 := by
  simp [cayleyMengerMat_apply]

/-- The `(i.succ, 0)` border entry of `cayleyMengerMat D` is `1`. -/
@[simp]
theorem cayleyMengerMat_succ_zero {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) :
    cayleyMengerMat D i.succ 0 = 1 := by
  simp [cayleyMengerMat_apply]

/-- The `(i.succ, j.succ)` interior entry of `cayleyMengerMat D` is `D i j`. -/
@[simp]
theorem cayleyMengerMat_succ_succ {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    cayleyMengerMat D i.succ j.succ = D i j := by
  simp [cayleyMengerMat_apply]

/-- Transposing `cayleyMengerMat D` equals `cayleyMengerMat Dᵀ`. -/
@[simp]
theorem cayleyMengerMat_transpose {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (cayleyMengerMat D)ᵀ = cayleyMengerMat Dᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- If `D` is symmetric, then `cayleyMengerMat D` is symmetric. -/
theorem isSymm_cayleyMengerMat {n : ℕ} {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hD : D.IsSymm) :
    (cayleyMengerMat D).IsSymm := by
  rw [Matrix.IsSymm, cayleyMengerMat_transpose, hD.eq]

private def finSuccEquivOption (n : ℕ) : Fin (n + 2) ≃ Option (Fin (n + 1)) where
  toFun := Fin.cases none some
  invFun := Option.elim' 0 Fin.succ
  left_inv := Fin.cases rfl (fun _ ↦ rfl)
  right_inv := Option.rec rfl (fun _ ↦ rfl)

/-- The determinant of `cayleyMengerMat D` equals the determinant of the `Option`-indexed
bordered matrix `EuclideanGeometry.cayleyMengerMatrixOfDist D`. -/
theorem det_cayleyMengerMat_eq_cayleyMengerMatrixOfDist {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (cayleyMengerMat D).det = (EuclideanGeometry.cayleyMengerMatrixOfDist D).det := by
  let e := finSuccEquivOption n
  have hsub : cayleyMengerMat D =
      (EuclideanGeometry.cayleyMengerMatrixOfDist D).submatrix e e := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [e, finSuccEquivOption]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- The Cayley–Menger determinant identity for an arbitrary `(n + 1)`-point configuration `p`
in a Euclidean affine space, expressed via `Affine.simplexVol`. -/
theorem cayleyMenger_det_eq_sq_simplexVol {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}
    (p : Fin (n + 1) → P) :
    (-1 : ℝ) ^ (n + 1) * (cayleyMengerMat (sqDistMat p)).det =
      2 ^ n * (n.factorial : ℝ) ^ 2 * Affine.simplexVol p ^ 2 := by
  let q : Fin (n + 1) → V := fun i ↦ p i -ᵥ p 0
  have hq : ∀ i j : Fin (n + 1), ‖q i - q j‖ ^ 2 = sqDistMat p i j := by
    intro i j
    simp [q, sqDistMat_apply, vsub_sub_vsub_cancel_right, dist_eq_norm_vsub]
  have hcm : (cayleyMengerMat (sqDistMat p)).det =
      (-1 : ℝ) ^ (n + 1) * 2 ^ n * (EuclideanGeometry.schoenbergGram (sqDistMat p) 0).det := by
    rw [det_cayleyMengerMat_eq_cayleyMengerMatrixOfDist,
      EuclideanGeometry.det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram (sqDistMat p)
        (isSymm_sqDistMat p) (sqDistMat_diag p) 0]
    simp
  have hgram_eq : EuclideanGeometry.schoenbergGram (sqDistMat p) 0 =
      Matrix.gram ℝ (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ q i.1 - q 0) :=
    EuclideanGeometry.schoenbergGram_eq_gram hq 0
  have hdet_gram : (EuclideanGeometry.schoenbergGram (sqDistMat p) 0).det =
      (Matrix.gram ℝ (fun j : Fin n ↦ p j.succ -ᵥ p 0)).det := by
    rw [hgram_eq]
    let e := finSuccAboveEquiv (0 : Fin (n + 1))
    have hsub : Matrix.gram ℝ (fun j : Fin n ↦ p j.succ -ᵥ p 0) =
        (Matrix.gram ℝ (fun i : {i : Fin (n + 1) // i ≠ 0} ↦ q i.1 - q 0)).submatrix e e := by
      ext i j
      simp [e, q, finSuccAboveEquiv_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hcm, hdet_gram, ← Affine.simplexVol_sq_eq_gram_det]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℝ) ^ (n + 1) *
        ((-1 : ℝ) ^ (n + 1) * 2 ^ n * ((n.factorial : ℝ) * Affine.simplexVol p) ^ 2)
        = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1)) *
            (2 ^ n * ((n.factorial : ℝ) * Affine.simplexVol p) ^ 2) := by ring
    _ = 2 ^ n * (n.factorial : ℝ) ^ 2 * Affine.simplexVol p ^ 2 := by
        rw [hsign]; ring

/-- The Cayley–Menger determinant identity for an `n`-simplex `s` in a Euclidean affine space. -/
theorem cayleyMenger_det_eq_sq_volume {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}
    (s : Affine.Simplex ℝ P n) :
    (-1 : ℝ) ^ (n + 1) * (cayleyMengerMat (sqDistMat s.points)).det =
      2 ^ n * (n.factorial : ℝ) ^ 2 * s.volume ^ 2 := by
  simpa [Affine.simplexVol_of_affineIndependent s.independent] using
    cayleyMenger_det_eq_sq_simplexVol s.points

/-- The Cayley–Menger determinant identity for an `n`-simplex in `EuclideanSpace ℝ (Fin n)`
expressed in terms of real Lebesgue measure of its convex hull. -/
theorem cayleyMenger_det_eq_sq_lebesgue_volume {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (-1 : ℝ) ^ (n + 1) * (cayleyMengerMat (sqDistMat s.points)).det =
      2 ^ n * (n.factorial : ℝ) ^ 2 *
        MeasureTheory.volume.real (convexHull ℝ (Set.range s.points)) ^ 2 := by
  rw [simplexVolume_eq_abs_det_div_factorial s, ← simplex_volume_eq_abs_det_div_factorial s]
  exact cayleyMenger_det_eq_sq_volume s

/-- The signed Cayley–Menger determinant `(-1)^(n + 1) * det (cayleyMengerMat (sqDistMat s.points))`
is strictly positive for every non-degenerate `n`-simplex `s`. -/
theorem cayleyMenger_det_sign_pos {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}
    (s : Affine.Simplex ℝ P n) :
    0 < (-1 : ℝ) ^ (n + 1) * (cayleyMengerMat (sqDistMat s.points)).det := by
  rw [cayleyMenger_det_eq_sq_volume s]
  have _h2 : (0 : ℝ) < 2 ^ n := by positivity
  have _hfac : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have _hvol : 0 < s.volume ^ 2 := sq_pos_of_pos s.volume_pos
  positivity

/-- The signed Cayley–Menger determinant `(-1)^(n + 1) * det (cayleyMengerMat (sqDistMat p))`
is nonnegative for every `(n + 1)`-point configuration `p` in a Euclidean affine space. -/
theorem cayleyMenger_det_nonneg_of_sign {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ}
    (p : Fin (n + 1) → P) :
    0 ≤ (-1 : ℝ) ^ (n + 1) * (cayleyMengerMat (sqDistMat p)).det := by
  rw [cayleyMenger_det_eq_sq_simplexVol p]
  positivity

end SquaredDistanceAndCayleyMenger

/-! ### 3. Heron's Triangle Area Formula and Tartaglia's Tetrahedron Volume Formula -/

section HeronAndTartaglia

/-- Exact expansion of the `4 × 4` Cayley–Menger determinant of a symmetric zero-diagonal
`3 × 3` matrix `D`. -/
theorem det_cayleyMengerMat_fin3 {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    (hdiag : ∀ i, D i i = 0) :
    (cayleyMengerMat D).det =
      D 0 1 ^ 2 + D 0 2 ^ 2 + D 1 2 ^ 2 -
        2 * (D 0 1 * D 0 2 + D 0 1 * D 1 2 + D 0 2 * D 1 2) := by
  rw [det_cayleyMengerMat_eq_cayleyMengerMatrixOfDist,
    EuclideanGeometry.det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram D hD hdiag 0]
  have hdet : (EuclideanGeometry.schoenbergGram D 0).det =
      ((EuclideanGeometry.schoenbergGram D 0).submatrix
        (finSuccAboveEquiv (0 : Fin 3)) (finSuccAboveEquiv (0 : Fin 3))).det :=
    (Matrix.det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 3)) _).symm
  rw [hdet, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, EuclideanGeometry.schoenbergGram_apply,
    finSuccAboveEquiv_apply,
    Fin.succAbove_zero, Fintype.card_fin]
  have hs0 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have hs1 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [hs0, hs1, hdiag 1, hdiag 2]
  have h21 : D 2 1 = D 1 2 := congrArg (fun M : Matrix _ _ ℝ ↦ M 1 2) hD.eq
  rw [h21]
  ring

/-- Heron's formula for the squared area of a triangle in a Euclidean affine space,
derived from the `4 × 4` Cayley–Menger determinant. -/
theorem heron_area_from_cayleyMenger {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 0) (t.points 2)
    let c := dist (t.points 0) (t.points 1)
    let s := (a + b + c) / 2
    t.volume ^ 2 = s * (s - a) * (s - b) * (s - c) := by
  intro a b c s
  have hcm := cayleyMenger_det_eq_sq_volume t
  rw [det_cayleyMengerMat_fin3 (isSymm_sqDistMat t.points) (sqDistMat_diag t.points)] at hcm
  simp only [sqDistMat_apply] at hcm
  have hcm' : 16 * t.volume ^ 2 =
      -((c ^ 2) ^ 2 + (b ^ 2) ^ 2 + (a ^ 2) ^ 2 -
        2 * (c ^ 2 * b ^ 2 + c ^ 2 * a ^ 2 + b ^ 2 * a ^ 2)) := by
    have h1 : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
    have h2 : (2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) ^ 2 = 16 := by norm_num
    rw [h1, h2] at hcm
    change -1 * ((c ^ 2) ^ 2 + (b ^ 2) ^ 2 + (a ^ 2) ^ 2 -
      2 * (c ^ 2 * b ^ 2 + c ^ 2 * a ^ 2 + b ^ 2 * a ^ 2)) = 16 * t.volume ^ 2 at hcm
    linarith
  have halg : 16 * (s * (s - a) * (s - b) * (s - c)) =
      -((c ^ 2) ^ 2 + (b ^ 2) ^ 2 + (a ^ 2) ^ 2 -
        2 * (c ^ 2 * b ^ 2 + c ^ 2 * a ^ 2 + b ^ 2 * a ^ 2)) := by
    dsimp [s]
    ring
  linarith

/-- Heron's formula for the area of a triangle in a Euclidean affine space in square-root form. -/
theorem heron_area_sqrt_from_cayleyMenger {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 0) (t.points 2)
    let c := dist (t.points 0) (t.points 1)
    let s := (a + b + c) / 2
    t.volume = Real.sqrt (s * (s - a) * (s - b) * (s - c)) := by
  intro a b c s
  rw [← heron_area_from_cayleyMenger t, Real.sqrt_sq t.volume_pos.le]

/-- Exact expansion of the `5 × 5` Cayley–Menger determinant of a symmetric zero-diagonal
`4 × 4` matrix `D` into Piero della Francesca's / Tartaglia's six-edge polynomial. -/
theorem det_cayleyMengerMat_fin4 {D : Matrix (Fin 4) (Fin 4) ℝ} (hD : D.IsSymm)
    (hdiag : ∀ i, D i i = 0) :
    (cayleyMengerMat D).det =
      2 * (D 0 1 * D 2 3 * (D 0 2 + D 1 3 + D 0 3 + D 1 2 - D 0 1 - D 2 3) +
        D 0 2 * D 1 3 * (D 0 3 + D 1 2 + D 0 1 + D 2 3 - D 0 2 - D 1 3) +
        D 0 3 * D 1 2 * (D 0 1 + D 2 3 + D 0 2 + D 1 3 - D 0 3 - D 1 2) -
        D 0 1 * D 0 2 * D 1 2 - D 0 1 * D 1 3 * D 0 3 -
        D 2 3 * D 0 2 * D 0 3 - D 2 3 * D 1 3 * D 1 2) := by
  rw [det_cayleyMengerMat_eq_cayleyMengerMatrixOfDist,
    EuclideanGeometry.det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram D hD hdiag 0]
  have hdet : (EuclideanGeometry.schoenbergGram D 0).det =
      ((EuclideanGeometry.schoenbergGram D 0).submatrix
        (finSuccAboveEquiv (0 : Fin 4)) (finSuccAboveEquiv (0 : Fin 4))).det :=
    (Matrix.det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 4)) _).symm
  rw [hdet, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, EuclideanGeometry.schoenbergGram_apply,
    finSuccAboveEquiv_apply,
    Fin.succAbove_zero, Fintype.card_fin]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hs0, hs1, hs2, hdiag 1, hdiag 2, hdiag 3]
  have h21 : D 2 1 = D 1 2 := congrArg (fun M : Matrix _ _ ℝ ↦ M 1 2) hD.eq
  have h31 : D 3 1 = D 1 3 := congrArg (fun M : Matrix _ _ ℝ ↦ M 1 3) hD.eq
  have h32 : D 3 2 = D 2 3 := congrArg (fun M : Matrix _ _ ℝ ↦ M 2 3) hD.eq
  rw [h21, h31, h32]
  ring

/-- Tartaglia's tetrahedron volume formula in bordered Cayley–Menger determinant form:
`288 * V^2 = det (cayleyMengerMat (sqDistMat T.points))`. -/
theorem tartaglia_volume_from_cayleyMenger {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Simplex ℝ P 3) :
    288 * T.volume ^ 2 = (cayleyMengerMat (sqDistMat T.points)).det := by
  have hcm := cayleyMenger_det_eq_sq_volume T
  have h1 : (-1 : ℝ) ^ (3 + 1) = 1 := by norm_num
  have h2 : (2 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) ^ 2 = 288 := by norm_num
  rw [h1, one_mul, h2] at hcm
  exact hcm.symm

/-- Tartaglia's / Piero della Francesca's expanded six-edge polynomial formula for
`144 * T.volume ^ 2` of a tetrahedron `T`. -/
theorem tartaglia_volume_expanded {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Simplex ℝ P 3) :
    let d01 := dist (T.points 0) (T.points 1) ^ 2
    let d02 := dist (T.points 0) (T.points 2) ^ 2
    let d03 := dist (T.points 0) (T.points 3) ^ 2
    let d23 := dist (T.points 2) (T.points 3) ^ 2
    let d13 := dist (T.points 1) (T.points 3) ^ 2
    let d12 := dist (T.points 1) (T.points 2) ^ 2
    144 * T.volume ^ 2 =
      d01 * d23 * (d02 + d13 + d03 + d12 - d01 - d23) +
      d02 * d13 * (d03 + d12 + d01 + d23 - d02 - d13) +
      d03 * d12 * (d01 + d23 + d02 + d13 - d03 - d12) -
      d01 * d02 * d12 - d01 * d13 * d03 - d23 * d02 * d03 - d23 * d13 * d12 := by
  intro d01 d02 d03 d23 d13 d12
  have hcm := tartaglia_volume_from_cayleyMenger T
  rw [det_cayleyMengerMat_fin4 (isSymm_sqDistMat T.points) (sqDistMat_diag T.points)] at hcm
  simp only [sqDistMat_apply] at hcm
  linarith

end HeronAndTartaglia

/-! ### 4. Centering Matrix, Centered Gram Matrix, and Schoenberg's Theorem -/

section CenteringAndSchoenberg

/-- The `(n + 1) × (n + 1)` centering matrix `J = I - (n + 1)⁻¹ 1 1ᵀ`, representing orthogonal
projection onto the zero-sum hyperplane in `ℝ^(n + 1)`. -/
noncomputable def centeringMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - ((n + 1 : ℝ)⁻¹) • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Evaluation of `centeringMat n` at entry `(i, j)`. -/
theorem centeringMat_apply (n : ℕ) (i j : Fin (n + 1)) :
    centeringMat n i j = (if i = j then (1 : ℝ) else 0) - ((n + 1 : ℝ)⁻¹) := by
  simp [centeringMat, Matrix.one_apply]

/-- Diagonal entries of `centeringMat n` equal `1 - (n + 1)⁻¹`. -/
@[simp]
theorem centeringMat_apply_self (n : ℕ) (i : Fin (n + 1)) :
    centeringMat n i i = 1 - (n + 1 : ℝ)⁻¹ := by
  simp [centeringMat_apply]

/-- Off-diagonal entries of `centeringMat n` equal `-(n + 1)⁻¹`. -/
@[simp]
theorem centeringMat_apply_ne (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    centeringMat n i j = -((n + 1 : ℝ)⁻¹) := by
  simp [centeringMat_apply, hij]

/-- The centering matrix `centeringMat n` is symmetric. -/
theorem isSymm_centeringMat (n : ℕ) : (centeringMat n).IsSymm := by
  ext i j
  simp [centeringMat_apply, eq_comm]

/-- The transpose of `centeringMat n` equals `centeringMat n`. -/
@[simp]
theorem centeringMat_transpose (n : ℕ) : (centeringMat n)ᵀ = centeringMat n :=
  (isSymm_centeringMat n).eq

/-- The centering matrix `centeringMat n` is idempotent: `J * J = J`. -/
@[simp]
theorem centeringMat_mul_self (n : ℕ) : centeringMat n * centeringMat n = centeringMat n := by
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  ext i j
  simp only [Matrix.mul_apply, centeringMat_apply]
  calc
    ∑ k : Fin (n + 1),
        ((if i = k then (1 : ℝ) else 0) - (n + 1 : ℝ)⁻¹) *
        ((if k = j then (1 : ℝ) else 0) - (n + 1 : ℝ)⁻¹)
        = ∑ k : Fin (n + 1),
            ((if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
             (if i = k then (1 : ℝ) else 0) * (n + 1 : ℝ)⁻¹ -
             (n + 1 : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0) +
             (n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (if i = j then (1 : ℝ) else 0) - (n + 1 : ℝ)⁻¹ - (n + 1 : ℝ)⁻¹ +
          (n + 1 : ℝ) * ((n + 1 : ℝ)⁻¹ * (n + 1 : ℝ)⁻¹) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
    _ = (if i = j then (1 : ℝ) else 0) - (n + 1 : ℝ)⁻¹ := by
          field_simp [hne]
          ring

/-- The constant all-ones vector lies in the kernel of `centeringMat n`. -/
@[simp]
theorem centeringMat_mulVec_const_one (n : ℕ) :
    centeringMat n *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hne : (n + 1 : ℝ) ≠ 0 := by positivity
  ext i
  simp [Matrix.mulVec, dotProduct, centeringMat_apply, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_inv_cancel₀ hne]

/-- Every vector in the image of `centeringMat n` has zero coordinate sum. -/
@[simp]
theorem sum_centeringMat_mulVec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∑ i, (centeringMat n *ᵥ x) i = 0 := by
  have h1 : dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (centeringMat n *ᵥ x) =
      dotProduct ((centeringMat n)ᵀ *ᵥ (fun _ ↦ (1 : ℝ))) x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : ∑ i, (centeringMat n *ᵥ x) i =
      dotProduct (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (centeringMat n *ᵥ x) := by
    simp only [dotProduct, one_mul]
  rw [h2, h1, centeringMat_transpose, centeringMat_mulVec_const_one, zero_dotProduct]

/-- Every vector with zero coordinate sum is fixed by `centeringMat n`. -/
theorem centeringMat_mulVec_of_sum_eq_zero {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∑ i, x i = 0) :
    centeringMat n *ᵥ x = x := by
  ext i
  simp [Matrix.mulVec, dotProduct, centeringMat_apply, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hx]

/-- The centering matrix `centeringMat n` is positive semidefinite. -/
theorem posSemidef_centeringMat (n : ℕ) : (centeringMat n).PosSemidef := by
  have hsq : (centeringMat n)ᴴ * centeringMat n = centeringMat n := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, centeringMat_transpose,
      centeringMat_mul_self]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (centeringMat n)

/-- The double-centered Gram matrix `G(D) = -(1/2) J D J` associated with an
`(n + 1) × (n + 1)` squared-distance matrix `D`. -/
noncomputable def centeredGramMat {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (-(1 / 2 : ℝ)) • (centeringMat n * D * centeringMat n)

/-- Explicit double-centered entry formula for `centeredGramMat D`:
`G(D)_{ij} = -(1/2) * (D_{ij} - (n + 1)⁻¹ ∑_k D_{ik} - (n + 1)⁻¹ ∑_k D_{kj}
  + (n + 1)⁻¹ ^ 2 ∑_{k,l} D_{kl})`. -/
theorem centeredGramMat_apply {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    centeredGramMat D i j =
      -(1 / 2 : ℝ) *
        (D i j - (n + 1 : ℝ)⁻¹ * ∑ k, D i k - (n + 1 : ℝ)⁻¹ * ∑ k, D k j +
          (n + 1 : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, D k l) := by
  simp only [centeredGramMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    centeringMat_apply]
  have hrow (l : Fin (n + 1)) :
      ∑ k : Fin (n + 1), ((if i = k then (1 : ℝ) else 0) - (n + 1 : ℝ)⁻¹) * D k l =
        D i l - (n + 1 : ℝ)⁻¹ * ∑ k : Fin (n + 1), D k l := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  simp_rw [hrow]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum2 : ∑ x : Fin (n + 1), D i x * (n + 1 : ℝ)⁻¹ =
      (n + 1 : ℝ)⁻¹ * ∑ k, D i k := by
    rw [← Finset.sum_mul, mul_comm]
  have hsum3 : ∑ x : Fin (n + 1), ((n + 1 : ℝ)⁻¹ * ∑ k, D k x) * (n + 1 : ℝ)⁻¹ =
      (n + 1 : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, D k l := by
    calc
      ∑ x : Fin (n + 1), ((n + 1 : ℝ)⁻¹ * ∑ k, D k x) * (n + 1 : ℝ)⁻¹
          = (n + 1 : ℝ)⁻¹ ^ 2 * ∑ x : Fin (n + 1), ∑ k : Fin (n + 1), D k x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (n + 1 : ℝ)⁻¹ ^ 2 * ∑ k, ∑ l, D k l := by
            rw [Finset.sum_comm]
  rw [hsum2, hsum3]
  ring

/-- Transposing `centeredGramMat D` equals `centeredGramMat Dᵀ`. -/
@[simp]
theorem centeredGramMat_transpose {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (centeredGramMat D)ᵀ = centeredGramMat Dᵀ := by
  simp [centeredGramMat, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- If `D` is symmetric, then `centeredGramMat D` is symmetric. -/
theorem isSymm_centeredGramMat {n : ℕ} {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hD : D.IsSymm) :
    (centeredGramMat D).IsSymm := by
  rw [Matrix.IsSymm, centeredGramMat_transpose, hD.eq]

/-- The all-ones vector lies in the kernel of `centeredGramMat D`. -/
@[simp]
theorem centeredGramMat_mulVec_const_one {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    centeredGramMat D *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [centeredGramMat, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    centeringMat_mulVec_const_one, Matrix.mulVec_zero, smul_zero]

/-- Every vector in the image of `centeredGramMat D` has zero coordinate sum. -/
@[simp]
theorem sum_centeredGramMat_mulVec {n : ℕ} (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin (n + 1) → ℝ) :
    ∑ i, (centeredGramMat D *ᵥ x) i = 0 := by
  rw [centeredGramMat, Matrix.smul_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_centeringMat_mulVec, mul_zero]

/-- Quadratic form identity for `centeredGramMat D`:
`xᵀ G(D) x = -(1/2) (J x)ᵀ D (J x)`. -/
theorem dotProduct_centeredGramMat_mulVec {n : ℕ}
    (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) :
    dotProduct x (centeredGramMat D *ᵥ x) =
      -(1 / 2 : ℝ) * dotProduct (centeringMat n *ᵥ x) (D *ᵥ (centeringMat n *ᵥ x)) := by
  rw [centeredGramMat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, centeringMat_transpose]

/-- For a symmetric matrix `D`, `centeredGramMat D` is positive semidefinite if and only if
`D` is conditionally negative semidefinite on the zero-sum hyperplane. -/
theorem centeredGramMat_posSemidef_iff_condNegSemidef {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) :
    (centeredGramMat D).PosSemidef ↔
      ∀ x : Fin (n + 1) → ℝ, ∑ i, x i = 0 → dotProduct x (D *ᵥ x) ≤ 0 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩ x hx
    have hnonneg : 0 ≤ dotProduct x (centeredGramMat D *ᵥ x) := by
      simpa using hpsd x
    rw [dotProduct_centeredGramMat_mulVec, centeringMat_mulVec_of_sum_eq_zero hx] at hnonneg
    linarith
  · intro hneg
    have hherm : (centeredGramMat D).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_centeredGramMat hD).eq
    refine ⟨hherm, fun x ↦ ?_⟩
    simp only [star_trivial]
    rw [dotProduct_centeredGramMat_mulVec]
    have hle := hneg (centeringMat n *ᵥ x) (sum_centeringMat_mulVec x)
    linarith

/-- Equivalence between `TauCeti`'s `Matrix.CondNegSemidef D` and the zero-sum hyperplane
quadratic-form condition for finite real symmetric matrices `D : Matrix ι ι ℝ`. -/
theorem condNegSemidef_iff_forall_dotProduct_mulVec_nonpos {ι : Type*} [Fintype ι]
    {D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    D.CondNegSemidef ↔
      ∀ x : ι → ℝ, ∑ i, x i = 0 → dotProduct x (D *ᵥ x) ≤ 0 := by
  constructor
  · intro hcond x hx
    have hfin := (Matrix.condNegSemidef_iff_finite_sum.mp hcond).2 id x hx
    simpa [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc] using hfin
  · intro hneg
    refine Matrix.condNegSemidef_def.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hD, fun x hx ↦ ?_⟩
    have hx' : ∑ i : ι, x i = 0 := by
      simpa [Finsupp.sum_fintype] using hx
    have hle := hneg (fun i ↦ x i) hx'
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
      mul_assoc] using hle

/-- For a symmetric matrix `D`, `centeredGramMat D` is positive semidefinite if and only if
`D.CondNegSemidef`. -/
theorem centeredGramMat_posSemidef_iff_matrixCondNegSemidef {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) :
    (centeredGramMat D).PosSemidef ↔ D.CondNegSemidef :=
  (centeredGramMat_posSemidef_iff_condNegSemidef hD).trans
    (condNegSemidef_iff_forall_dotProduct_mulVec_nonpos hD).symm

/-- The squared-distance matrix `sqDistMat p` of any `(n + 1)`-point configuration in a real
inner product space is conditionally negative semidefinite in the sense of
`Matrix.CondNegSemidef`. -/
theorem condNegSemidef_sqDistMat {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (p : Fin (n + 1) → E) :
    (sqDistMat p).CondNegSemidef := by
  rw [condNegSemidef_iff_forall_dotProduct_mulVec_nonpos (isSymm_sqDistMat p)]
  intro x hx
  have hsum_vec :
      dotProduct x (sqDistMat p *ᵥ x) = -2 * ‖∑ i : Fin (n + 1), x i • p i‖ ^ 2 := by
    have hexp : ∀ i j : Fin (n + 1),
        sqDistMat p i j = ‖p i‖ ^ 2 + ‖p j‖ ^ 2 - 2 * ⟪p i, p j⟫ := fun i j ↦ by
      rw [sqDistMat_apply, dist_eq_norm, norm_sub_sq_real]
      ring
    have hnorm : ‖∑ i : Fin (n + 1), x i • p i‖ ^ 2 =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * x j * ⟪p i, p j⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    simp only [dotProduct, Matrix.mulVec, hexp]
    have h1 : (∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1),
        (‖p i‖ ^ 2 + ‖p j‖ ^ 2 - 2 * ⟪p i, p j⟫) * x j) =
        (∑ i, x i * ‖p i‖ ^ 2) * (∑ j, x j) + (∑ i, x i) * (∑ j, ‖p j‖ ^ 2 * x j) -
          2 * ∑ i, ∑ j, x i * x j * ⟪p i, p j⟫ := by
      have hA : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (‖p i‖ ^ 2 * x j)) =
          (∑ i, x i * ‖p i‖ ^ 2) * ∑ j, x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hB : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (‖p j‖ ^ 2 * x j)) =
          (∑ i, x i) * ∑ j, ‖p j‖ ^ 2 * x j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
      have hC : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (2 * ⟪p i, p j⟫ * x j)) =
          2 * ∑ i, ∑ j, x i * x j * ⟪p i, p j⟫ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hLHS : (∑ i : Fin (n + 1), x i * ∑ j : Fin (n + 1),
          (‖p i‖ ^ 2 + ‖p j‖ ^ 2 - 2 * ⟪p i, p j⟫) * x j) =
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (‖p i‖ ^ 2 * x j)) +
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (‖p j‖ ^ 2 * x j)) -
          (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * (2 * ⟪p i, p j⟫ * x j)) := by
        simp only [add_mul, sub_mul, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hLHS, hA, hB, hC]
    rw [h1, hx, mul_zero, zero_mul, add_zero, zero_sub, ← hnorm]
    ring
  rw [hsum_vec]
  nlinarith [sq_nonneg ‖∑ i : Fin (n + 1), x i • p i‖]

/-- Every symmetric zero-diagonal matrix that is conditionally negative semidefinite on the
zero-sum hyperplane has nonnegative entries. -/
theorem entry_nonneg_of_condNegSemidef {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0)
    (hneg : ∀ x : Fin (n + 1) → ℝ, ∑ i, x i = 0 → dotProduct x (D *ᵥ x) ≤ 0)
    (i j : Fin (n + 1)) :
    0 ≤ D i j := by
  by_cases hij : i = j
  · subst hij; rw [hdiag]
  · let x : Fin (n + 1) → ℝ := fun k ↦ (if k = i then (1 : ℝ) else 0) - (if k = j then 1 else 0)
    have hsum : ∑ k, x k = 0 := by
      simp [x, Finset.sum_sub_distrib]
    have hle := hneg x hsum
    have hji : D j i = D i j := congrArg (fun M : Matrix _ _ ℝ ↦ M i j) hD.eq
    have hquad : dotProduct x (D *ᵥ x) = -2 * D i j := by
      simp only [dotProduct, Matrix.mulVec, x]
      have hmul : ∀ k, (∑ l, D k l * ((if l = i then (1 : ℝ) else 0) - if l = j then 1 else 0)) =
          D k i - D k j := by
        intro k
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hmul]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, hdiag, hji]
      ring
    linarith

private def zeroSumLiftMat (n : ℕ) :
    Matrix (Fin (n + 1)) {i : Fin (n + 1) // i ≠ 0} ℝ :=
  Matrix.of fun k j ↦ if k = 0 then (-1 : ℝ) else if k = j.1 then 1 else 0

private noncomputable def centeredProjMat (n : ℕ) :
    Matrix {i : Fin (n + 1) // i ≠ 0} (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ centeringMat n i.1 j

private lemma sum_zeroSumLiftMat_mul {n : ℕ} (f : Fin (n + 1) → ℝ)
    (j : {i : Fin (n + 1) // i ≠ 0}) :
    ∑ l : Fin (n + 1), zeroSumLiftMat n l j * f l = f j.1 - f 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have hmem : j.1 ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
    Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ l ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase j.1,
      zeroSumLiftMat n l j * f l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlj : l ≠ j.1 := (Finset.mem_erase.mp hl).1
    have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    simp [zeroSumLiftMat, hl0, hlj]
  rw [hrest, add_zero]
  simp only [zeroSumLiftMat, ne_eq, Matrix.of_apply, ↓reduceIte, neg_mul, one_mul, j.2]
  ring

private lemma sum_mul_zeroSumLiftMat {n : ℕ} (f : Fin (n + 1) → ℝ)
    (j : {i : Fin (n + 1) // i ≠ 0}) :
    ∑ l : Fin (n + 1), f l * zeroSumLiftMat n l j = f j.1 - f 0 := by
  simpa only [mul_comm] using sum_zeroSumLiftMat_mul f j

private lemma centeringMat_mul_zeroSumLiftMat (n : ℕ) :
    centeringMat n * zeroSumLiftMat n = zeroSumLiftMat n := by
  ext k j
  have hcol : ∑ l : Fin (n + 1), zeroSumLiftMat n l j = 0 := by
    simpa only [mul_one] using sum_zeroSumLiftMat_mul (fun _ ↦ (1 : ℝ)) j |>.trans (sub_self 1)
  have hmv := congrFun (centeringMat_mulVec_of_sum_eq_zero hcol) k
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmv

private lemma zeroSumLiftMat_mul_centeredProjMat (n : ℕ) :
    zeroSumLiftMat n * centeredProjMat n = centeringMat n := by
  ext k j
  simp only [Matrix.mul_apply, zeroSumLiftMat, centeredProjMat, Matrix.of_apply]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib]
    have hsum : ∑ l : Fin (n + 1), centeringMat n l j = 0 := by
      have hcol : (fun l ↦ centeringMat n l j) = centeringMat n *ᵥ Pi.single j (1 : ℝ) := by
        ext l
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hcol]
      exact sum_centeringMat_mulVec _
    have hsplit : ∑ l : Fin (n + 1), centeringMat n l j =
        centeringMat n 0 j + ∑ l : {i : Fin (n + 1) // i ≠ 0}, centeringMat n l.1 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      congr 1
      exact Finset.sum_subtype (Finset.univ.erase (0 : Fin (n + 1)))
        (p := fun x : Fin (n + 1) ↦ x ≠ 0) (fun x ↦ by simp)
        (fun l ↦ centeringMat n l j)
    linarith
  · simp only [hk, ↓reduceIte]
    have hmem : (⟨k, hk⟩ : {i : Fin (n + 1) // i ≠ 0}) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ x ∈ Finset.univ.erase (⟨k, hk⟩ : {i : Fin (n + 1) // i ≠ 0}),
        (if k = x.1 then (1 : ℝ) else 0) * centeringMat n x.1 j = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hne : k ≠ x.1 := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq.symm)
      simp only [ne_eq, hne, ↓reduceIte, zero_mul]
    rw [hrest, add_zero]
    simp

private lemma schoenbergGram_eq_lift_mul_centeredGramMat_mul {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    EuclideanGeometry.schoenbergGram D 0 =
      (zeroSumLiftMat n)ᵀ * centeredGramMat D * zeroSumLiftMat n := by
  -- Step 1: Absorb `centeringMat n` into the lifting matrix `zeroSumLiftMat n`.
  have h1 : (zeroSumLiftMat n)ᵀ * centeredGramMat D * zeroSumLiftMat n =
      (-(1 / 2 : ℝ)) • ((zeroSumLiftMat n)ᵀ * D * zeroSumLiftMat n) := by
    rw [centeredGramMat, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hL : (zeroSumLiftMat n)ᵀ * centeringMat n = (zeroSumLiftMat n)ᵀ := by
      calc
        (zeroSumLiftMat n)ᵀ * centeringMat n
            = (zeroSumLiftMat n)ᵀ * (centeringMat n)ᵀ := by rw [centeringMat_transpose]
        _ = (centeringMat n * zeroSumLiftMat n)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = (zeroSumLiftMat n)ᵀ := by rw [centeringMat_mul_zeroSumLiftMat]
    calc
      (zeroSumLiftMat n)ᵀ * (centeringMat n * D * centeringMat n) * zeroSumLiftMat n
          = ((zeroSumLiftMat n)ᵀ * centeringMat n) * D * (centeringMat n * zeroSumLiftMat n) := by
            simp only [Matrix.mul_assoc]
      _ = (zeroSumLiftMat n)ᵀ * D * zeroSumLiftMat n := by
            rw [hL, centeringMat_mul_zeroSumLiftMat]
  -- Step 2: Evaluate the `(i, j)` entry via `sum_zeroSumLiftMat_mul` and `sum_mul_zeroSumLiftMat`.
  rw [h1]
  ext i j
  simp only [EuclideanGeometry.schoenbergGram_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [sum_zeroSumLiftMat_mul (fun l ↦ D l _), sum_mul_zeroSumLiftMat (fun k ↦ D i.1 k - D 0 k)]
  have hi0 : D i.1 0 = D 0 i.1 := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 i.1) hD.eq
  rw [hdiag 0, hi0]
  ring

private lemma centeredGramMat_eq_proj_mul_schoenbergGram_mul {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    centeredGramMat D =
      (centeredProjMat n)ᵀ * EuclideanGeometry.schoenbergGram D 0 * centeredProjMat n := by
  rw [schoenbergGram_eq_lift_mul_centeredGramMat_mul hD hdiag]
  have hP : (centeredProjMat n)ᵀ * (zeroSumLiftMat n)ᵀ = centeringMat n := by
    rw [← Matrix.transpose_mul, zeroSumLiftMat_mul_centeredProjMat, centeringMat_transpose]
  have hmul : (centeredProjMat n)ᵀ * ((zeroSumLiftMat n)ᵀ * centeredGramMat D * zeroSumLiftMat n) *
      centeredProjMat n =
      ((centeredProjMat n)ᵀ * (zeroSumLiftMat n)ᵀ) * centeredGramMat D *
        (zeroSumLiftMat n * centeredProjMat n) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, hP, zeroSumLiftMat_mul_centeredProjMat, centeredGramMat, Matrix.mul_smul,
    Matrix.smul_mul]
  congr 1
  symm
  calc
    centeringMat n * (centeringMat n * D * centeringMat n) * centeringMat n
        = (centeringMat n * centeringMat n) * D * (centeringMat n * centeringMat n) := by
          simp only [Matrix.mul_assoc]
    _ = centeringMat n * D * centeringMat n := by rw [centeringMat_mul_self]

private lemma centeredGramMat_posSemidef_iff_schoenbergGram {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (centeredGramMat D).PosSemidef ↔ (EuclideanGeometry.schoenbergGram D 0).PosSemidef := by
  constructor
  · intro hpsd
    rw [schoenbergGram_eq_lift_mul_centeredGramMat_mul hD hdiag]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd.conjTranspose_mul_mul_same (zeroSumLiftMat n)
  · intro hpsd
    rw [centeredGramMat_eq_proj_mul_schoenbergGram_mul hD hdiag]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd.conjTranspose_mul_mul_same (centeredProjMat n)

private lemma rank_centeredGramMat_eq_rank_schoenbergGram {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (centeredGramMat D).rank = (EuclideanGeometry.schoenbergGram D 0).rank := by
  apply le_antisymm
  · rw [centeredGramMat_eq_proj_mul_schoenbergGram_mul hD hdiag]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [schoenbergGram_eq_lift_mul_centeredGramMat_mul hD hdiag]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Schoenberg's (1935) theorem with embedding-dimension bound: a symmetric zero-diagonal
`(n + 1) × (n + 1)` matrix `D` is the squared-distance matrix of `n + 1` points in
`EuclideanSpace ℝ (Fin d)` if and only if `centeredGramMat D` is positive semidefinite
of rank at most `d`. -/
theorem schoenberg_euclidean_embeddable_dim_iff {n d : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin d), ∀ i j, ‖p i - p j‖ ^ 2 = D i j) ↔
      (centeredGramMat D).PosSemidef ∧ (centeredGramMat D).rank ≤ d := by
  rw [EuclideanGeometry.exists_euclidean_sq_dist_eq_iff D hD hdiag 0 d,
    centeredGramMat_posSemidef_iff_schoenbergGram hD hdiag,
    rank_centeredGramMat_eq_rank_schoenbergGram hD hdiag]

/-- Schoenberg's (1935) theorem in centered Gram form: a symmetric zero-diagonal
`(n + 1) × (n + 1)` matrix `D` embeds in `EuclideanSpace ℝ (Fin n)` if and only if
`centeredGramMat D` is positive semidefinite. -/
theorem schoenberg_euclidean_embeddable_iff_centeredGram {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ i j, ‖p i - p j‖ ^ 2 = D i j) ↔
      (centeredGramMat D).PosSemidef := by
  rw [schoenberg_euclidean_embeddable_dim_iff hD hdiag]
  constructor
  · exact And.left
  · intro hpsd
    refine ⟨hpsd, ?_⟩
    rw [rank_centeredGramMat_eq_rank_schoenbergGram hD hdiag]
    have hcard : Fintype.card {i : Fin (n + 1) // i ≠ 0} = n := by
      rw [Fintype.card_congr (finSuccAboveEquiv (0 : Fin (n + 1))).symm, Fintype.card_fin]
    exact (Matrix.rank_le_card_width (EuclideanGeometry.schoenbergGram D 0)).trans_eq hcard

/-- Schoenberg's (1935) theorem in conditionally negative semidefinite form: a symmetric
zero-diagonal `(n + 1) × (n + 1)` matrix `D` embeds in `EuclideanSpace ℝ (Fin n)` if and only
if `xᵀ D x ≤ 0` for every zero-sum vector `x ∈ ℝ^(n + 1)`. -/
theorem schoenberg_euclidean_embeddable_iff {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ i j, ‖p i - p j‖ ^ 2 = D i j) ↔
      ∀ x : Fin (n + 1) → ℝ, ∑ i, x i = 0 → dotProduct x (D *ᵥ x) ≤ 0 := by
  rw [schoenberg_euclidean_embeddable_iff_centeredGram hD hdiag,
    centeredGramMat_posSemidef_iff_condNegSemidef hD]

/-- Schoenberg's (1935) theorem via `TauCeti`'s `Matrix.CondNegSemidef`: a symmetric
zero-diagonal `(n + 1) × (n + 1)` matrix `D` embeds in `EuclideanSpace ℝ (Fin n)` if and only
if `D.CondNegSemidef`. -/
theorem schoenberg_euclidean_embeddable_iff_condNegSemidef {n : ℕ}
    {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hD : D.IsSymm) (hdiag : ∀ i, D i i = 0) :
    (∃ p : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ i j, ‖p i - p j‖ ^ 2 = D i j) ↔
      D.CondNegSemidef := by
  rw [schoenberg_euclidean_embeddable_iff hD hdiag,
    condNegSemidef_iff_forall_dotProduct_mulVec_nonpos hD]

end CenteringAndSchoenberg

/-! ### 5. Concrete Non-Degenerate Witnesses and Counterexamples -/

section ConcreteWitnesses

/-- The right triangle in `EuclideanSpace ℝ (Fin 2)` with vertices `(0, 0)`, `(3, 0)`,
and `(0, 4)` (side lengths `3`, `4`, `5`). -/
noncomputable def rightTriangle345 : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 4]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv] at h0 h1
    have hne12 : (⟨1, by decide⟩ : {x : Fin 3 // x ≠ 0}) ≠ ⟨2, by decide⟩ := by decide
    simp only [Finset.sum_pair hne12, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hg1
    · exact hg2

/-- Vertex tuple of `rightTriangle345`. -/
theorem rightTriangle345_points :
    rightTriangle345.points = ![!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 4]] := by
  simp [rightTriangle345]

/-- Vertex `0` of `rightTriangle345` is `(0, 0)`. -/
@[simp]
theorem rightTriangle345_points_zero :
    rightTriangle345.points 0 = !₂[(0 : ℝ), 0] := by
  simp [rightTriangle345_points]

/-- Vertex `1` of `rightTriangle345` is `(3, 0)`. -/
@[simp]
theorem rightTriangle345_points_one :
    rightTriangle345.points 1 = !₂[(3 : ℝ), 0] := by
  simp [rightTriangle345_points]

/-- Vertex `2` of `rightTriangle345` is `(0, 4)`. -/
@[simp]
theorem rightTriangle345_points_two :
    rightTriangle345.points 2 = !₂[(0 : ℝ), 4] := by
  simp [rightTriangle345_points]

/-- The intrinsic area of the 3–4–5 right triangle is `6`. -/
theorem rightTriangle345_volume : rightTriangle345.volume = 6 := by
  rw [simplex_volume_eq_abs_det_div_factorial, Matrix.det_fin_two]
  simp only [edgeMatrix_apply, Nat.factorial, Fin.isValue, Fin.succ_zero_eq_one,
    rightTriangle345_points_one, rightTriangle345_points_zero, Fin.succ_one_eq_two,
    rightTriangle345_points_two, PiLp.sub_apply, Matrix.cons_val_zero, sub_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- The Lebesgue area of the convex hull of the 3–4–5 right triangle is `6`. -/
theorem rightTriangle345_lebesgue_volume :
    MeasureTheory.volume.real (convexHull ℝ (Set.range rightTriangle345.points)) = 6 := by
  rw [simplexVolume_eq_abs_det_div_factorial, ← simplex_volume_eq_abs_det_div_factorial]
  exact rightTriangle345_volume

/-- The `4 × 4` Cayley–Menger determinant of the 3–4–5 right triangle is `-576`. -/
theorem rightTriangle345_cayleyMenger_det :
    (cayleyMengerMat (sqDistMat rightTriangle345.points)).det = -576 := by
  have hcm := cayleyMenger_det_eq_sq_volume rightTriangle345
  rw [rightTriangle345_volume] at hcm
  have h1 : (-1 : ℝ) ^ (2 + 1) = -1 := by norm_num
  have h2 : (2 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) ^ 2 * 6 ^ 2 = 576 := by norm_num
  rw [h1, h2] at hcm
  linarith

/-- The `4 × 4` squared-distance matrix of the 4-point star metric `K_{1,3}`:
squared distance `1` between center `0` and each leaf `1, 2, 3`, and squared distance `4`
between distinct leaves. Every triple satisfies the metric triangle inequality, yet the
space admits no isometric embedding into any Euclidean space. -/
def starK13SqDistMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 4

/-- Entrywise evaluation of `starK13SqDistMat`. -/
theorem starK13SqDistMat_apply (i j : Fin 4) :
    starK13SqDistMat i j = if i = j then (0 : ℝ) else if i = 0 ∨ j = 0 then 1 else 4 := by
  simp [starK13SqDistMat]

/-- `starK13SqDistMat` is symmetric. -/
theorem isSymm_starK13SqDistMat : starK13SqDistMat.IsSymm := by
  ext i j
  simp [starK13SqDistMat_apply, eq_comm, or_comm]

/-- `starK13SqDistMat` has zero diagonal. -/
@[simp]
theorem starK13SqDistMat_diag (i : Fin 4) : starK13SqDistMat i i = 0 := by
  simp [starK13SqDistMat_apply]

/-- The centered Gram matrix of the 4-point star metric `K_{1,3}` is not positive semidefinite. -/
theorem not_centeredGramMat_posSemidef_starK13 :
    ¬ (centeredGramMat starK13SqDistMat).PosSemidef := by
  rw [centeredGramMat_posSemidef_iff_condNegSemidef isSymm_starK13SqDistMat]
  push Not
  let v : Fin 4 → ℝ := ![-3, 1, 1, 1]
  refine ⟨v, ?_, ?_⟩
  · change ∑ i : Fin 4, v i = 0
    simp only [v, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  · change 0 < dotProduct v (starK13SqDistMat *ᵥ v)
    simp only [v, dotProduct, Matrix.mulVec, Fin.sum_univ_four, starK13SqDistMat_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, or_true, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num

/-- The 4-point star metric `K_{1,3}` admits no isometric embedding into `EuclideanSpace ℝ (Fin d)`
for any dimension `d : ℕ`. -/
theorem not_embeddable_starK13 (d : ℕ) :
    ¬ ∃ p : Fin 4 → EuclideanSpace ℝ (Fin d), ∀ i j, ‖p i - p j‖ ^ 2 = starK13SqDistMat i j := by
  rw [schoenberg_euclidean_embeddable_dim_iff isSymm_starK13SqDistMat starK13SqDistMat_diag]
  exact fun h ↦ not_centeredGramMat_posSemidef_starK13 h.1

/-- The `4 × 4` squared-distance matrix of a unit regular tetrahedron (`0` on the diagonal,
`1` off the diagonal). -/
def unitEquilateralSqDist4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `unitEquilateralSqDist4`. -/
theorem unitEquilateralSqDist4_apply (i j : Fin 4) :
    unitEquilateralSqDist4 i j = if i = j then (0 : ℝ) else 1 := by
  simp [unitEquilateralSqDist4]

/-- `unitEquilateralSqDist4` is symmetric. -/
theorem isSymm_unitEquilateralSqDist4 : unitEquilateralSqDist4.IsSymm := by
  ext i j
  simp [unitEquilateralSqDist4_apply, eq_comm]

/-- `unitEquilateralSqDist4` has zero diagonal. -/
@[simp]
theorem unitEquilateralSqDist4_diag (i : Fin 4) : unitEquilateralSqDist4 i i = 0 := by
  simp [unitEquilateralSqDist4_apply]

/-- The unit regular 4-point distance matrix embeds isometrically in `EuclideanSpace ℝ (Fin 3)`. -/
theorem embeddable_unitEquilateralSqDist4 :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 3),
      ∀ i j, ‖p i - p j‖ ^ 2 = unitEquilateralSqDist4 i j := by
  rw [schoenberg_euclidean_embeddable_iff isSymm_unitEquilateralSqDist4
    unitEquilateralSqDist4_diag]
  intro x hx
  let x' : Fin 4 → ℝ := x
  have hx' : ∑ i : Fin 4, x' i = 0 := hx
  have hquad : dotProduct x' (unitEquilateralSqDist4 *ᵥ x') =
      (∑ i : Fin 4, x' i) ^ 2 - ∑ i : Fin 4, x' i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, unitEquilateralSqDist4_apply, Fin.sum_univ_four,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  change dotProduct x' (unitEquilateralSqDist4 *ᵥ x') ≤ 0
  rw [hquad, hx', zero_pow two_ne_zero, zero_sub]
  have hnonneg : 0 ≤ ∑ i : Fin 4, x' i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (x' i)
  linarith

/-- The `5 × 5` Cayley–Menger determinant of `unitEquilateralSqDist4` equals `4`. -/
theorem det_cayleyMengerMat_unitEquilateralSqDist4 :
    (cayleyMengerMat unitEquilateralSqDist4).det = 4 := by
  rw [det_cayleyMengerMat_fin4 isSymm_unitEquilateralSqDist4 unitEquilateralSqDist4_diag]
  simp only [unitEquilateralSqDist4_apply]
  norm_num

end ConcreteWitnesses

end PaperLib.Geometry.Euclidean.Simplex
