/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic

/-!
# Borel, Polish, and Compact Structure on the Elliptope

This module establishes that countable-index matrix spaces over a Polish Borel base are Polish and
standard Borel, and deduces that the `d`-dimensional real elliptope `Matrix.elliptope d`
(`↥(Matrix.elliptope d)`), equipped with the subspace topology and subspace measurable space
inherited from `Matrix (Fin d) (Fin d) ℝ`, is a nonempty compact Polish and standard Borel space.

## Main results

* `Matrix.polishSpace_of_matrix`, `Matrix.standardBorelSpace_of_matrix`: Polish and standard
  Borel structure on countable-index matrices over a Polish Borel base.
* `Matrix.polishSpace_elliptope`, `Matrix.instPolishSpaceElliptope`: `PolishSpace` structure on
  `↥(Matrix.elliptope d)`.
* `Matrix.standardBorelSpace_elliptope`, `Matrix.instStandardBorelSpaceElliptope`:
  `StandardBorelSpace` structure on `↥(Matrix.elliptope d)`.
* `Matrix.compactSpace_elliptope`, `Matrix.instCompactSpaceElliptope`,
  `Matrix.instNonemptyElliptope`: compactness and nonemptiness of `↥(Matrix.elliptope d)`.

## References

* V. I. Bogachev, *Measure Theory*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.

## Tags

elliptope, correlation matrix, Polish space, standard Borel space, compact space
-/

public section

open MeasureTheory TopologicalSpace

namespace Matrix

/-- Countable-index matrices over a Polish space form a Polish space under the entrywise product
topology. -/
theorem polishSpace_of_matrix {m n α : Type*} [Countable m] [Countable n] [TopologicalSpace α]
    [PolishSpace α] : PolishSpace (Matrix m n α) :=
  let h : Matrix m n α ≃ₜ (m → n → α) :=
    { toEquiv := Matrix.of.symm
      continuous_toFun := continuous_matrixOf.mp continuous_id
      continuous_invFun := continuous_matrixOf.mpr continuous_id }
  h.isClosedEmbedding.polishSpace

/-- Countable-index matrices over a Polish Borel space form a standard Borel space. -/
theorem standardBorelSpace_of_matrix {m n α : Type*} [Countable m] [Countable n]
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α] :
    StandardBorelSpace (Matrix m n α) :=
  let _ : PolishSpace (Matrix m n α) := polishSpace_of_matrix
  standardBorel_of_polish

/-- The `d`-dimensional elliptope `↥(elliptope d)` is a Polish space. -/
theorem polishSpace_elliptope (d : ℕ) : PolishSpace ↥(elliptope d) :=
  let _ : PolishSpace (Matrix (Fin d) (Fin d) ℝ) := polishSpace_of_matrix
  (isClosed_elliptope d).polishSpace

instance instPolishSpaceElliptope (d : ℕ) : PolishSpace ↥(elliptope d) :=
  polishSpace_elliptope d

/-- The `d`-dimensional elliptope `↥(elliptope d)` is a standard Borel space. -/
theorem standardBorelSpace_elliptope (d : ℕ) : StandardBorelSpace ↥(elliptope d) :=
  standardBorel_of_polish

instance instStandardBorelSpaceElliptope (d : ℕ) : StandardBorelSpace ↥(elliptope d) :=
  standardBorelSpace_elliptope d

/-- The `d`-dimensional elliptope `↥(elliptope d)` is compact. -/
theorem compactSpace_elliptope (d : ℕ) : CompactSpace ↥(elliptope d) :=
  isCompact_iff_compactSpace.mp (isCompact_elliptope d)

instance instCompactSpaceElliptope (d : ℕ) : CompactSpace ↥(elliptope d) :=
  compactSpace_elliptope d

/-- The `d`-dimensional elliptope `↥(elliptope d)` is nonempty (witnessed by the identity
matrix). -/
instance instNonemptyElliptope (d : ℕ) : Nonempty ↥(elliptope d) :=
  ⟨⟨1, one_mem_elliptope d⟩⟩

end Matrix
