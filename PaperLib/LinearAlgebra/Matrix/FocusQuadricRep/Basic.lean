/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Focus-Directrix Quadrics, Linear General Position, and Degree-Two Monomial Matrices

This module develops foundational definitions and basic properties across four interrelated
components of Euclidean and algebraic geometry, proved unconditionally under standard Lean axioms:

1. **Focus-directrix quadrics in `ℝ^n`** (`PaperLib.EuclideanGeometry.FocusQuadric` and related
   predicates): quadric hypersurfaces defined by the focus-directrix distance relation
   `‖P - F‖ = |⟪u, P⟫ - α|` with non-collinear point locus, quotiented by the
   orientation-reversing symmetry `(u, α) ↔ (-u, -α)`, together with their positive and negative
   sheets, eccentricity `e = ‖u‖`, semilatus rectum `|l| = |⟪u, F⟫ - α|`, geometric classification
   into spheres, prolate spheroids, two-sheeted hyperboloids of revolution, cones of revolution,
   and paraboloids of revolution, affine hyperplanes, and infimal Euclidean set distance.
2. **Linear general position and spacetime vectors in `ℝ^n`** (`PaperLib.EuclideanSpace`): the
   hyperplane-intersection characterization `PaperLib.EuclideanSpace.InLinearGeneralPosition` of
   point families in `ℝ^n`, proved equivalent to affine independence of subfamilies of size at
   most `n + 1` (`EuclideanSpace.InGeneralPosition`), along with `(n + 1)`-dimensional spacetime
   lifts `PaperLib.EuclideanSpace.spacetimeVec`.
3. **Lorentz signature matrices, left pseudoinverses, and degree-`≤ 2` monomial evaluation
   matrices** (`PaperLib.Matrix`): the diagonal Lorentz signature matrix
   `PaperLib.Matrix.lorentzMatrix`, the left Moore–Penrose pseudoinverse `(Mᵀ * M)⁻¹ * Mᵀ`
   (`PaperLib.Matrix.leftPseudoinverse`) for full-column-rank real matrices, the
   coordinate-projection matrix `PaperLib.Matrix.deleteLastMatrix`, and evaluation matrices
   `PaperLib.Matrix.monomialEvalMatrix` and `PaperLib.Matrix.posMonomialEvalMatrix` for monomials
   of total degree at most `2` in `n` variables.
4. **Multivariate polynomial evaluation on `ℝ^n` and algebraic quadrics**: pointwise evaluation
   `PaperLib.MvPolynomial.evalPoint` of polynomials in `ℝ[X_0, ..., X_{n-1}]` on
   `EuclideanSpace ℝ (Fin n)` and the vanishing-locus predicate
   `PaperLib.EuclideanGeometry.IsAlgebraicQuadric` for degree-`2` algebraic quadrics.

## Main definitions

* `PaperLib.EuclideanGeometry.focusQuadricSet`, `PaperLib.EuclideanGeometry.posSheet`,
  `PaperLib.EuclideanGeometry.negSheet`, `PaperLib.EuclideanGeometry.FocusQuadricRep`,
  `PaperLib.EuclideanGeometry.FocusQuadric`: focus-directrix quadrics in
  `EuclideanSpace ℝ (Fin n)`, their sheets, invariants (`eccentricity`, `semilatusRectum`), and
  five geometric classes (`IsSphere`, `IsProlateSpheroid`, `IsHyperboloidOfRevolution`,
  `IsConeOfRevolution`, `IsParaboloidOfRevolution`).
* `PaperLib.EuclideanGeometry.IsFocusOfQuadricSet`,
  `PaperLib.EuclideanGeometry.IsHyperboloidWithFocusSet`,
  `PaperLib.EuclideanGeometry.IsAffineHyperplane`, `PaperLib.EuclideanGeometry.setDistance`:
  point-set focus and hyperboloid predicates, affine hyperplanes, and infimal set distance.
* `PaperLib.EuclideanSpace.InLinearGeneralPosition`, `PaperLib.EuclideanSpace.spacetimeVec`:
  linear general position and `(n + 1)`-coordinate lifts.
* `PaperLib.Matrix.lorentzMatrix`, `PaperLib.Matrix.leftPseudoinverse`,
  `PaperLib.Matrix.deleteLastMatrix`, `PaperLib.Matrix.DegLeTwoMonomial`,
  `PaperLib.Matrix.PosDegLeTwoMonomial`, `PaperLib.Matrix.evalDegLeTwoMonomial`,
  `PaperLib.Matrix.monomialEvalMatrix`, `PaperLib.Matrix.posMonomialEvalMatrix`: Lorentz metric
  matrix, left pseudoinverse, projection matrix, and degree-`≤ 2` monomial evaluation matrices.
* `PaperLib.MvPolynomial.evalPoint`, `PaperLib.EuclideanGeometry.IsAlgebraicQuadric`: polynomial
  evaluation on `EuclideanSpace ℝ (Fin n)` and degree-`2` algebraic quadrics.

## Main results

* `PaperLib.EuclideanGeometry.focusQuadricSet_eq_union_sheets`,
  `PaperLib.EuclideanGeometry.FocusQuadric.mk_eq_mk_iff`,
  `PaperLib.EuclideanGeometry.FocusQuadric.not_collinear`,
  `PaperLib.EuclideanGeometry.FocusQuadric.pointSet_nonempty`,
  `PaperLib.EuclideanGeometry.FocusQuadric.two_le_dim`,
  `PaperLib.EuclideanGeometry.FocusQuadric.nonempty_of_two_le`: quotient equality, sheet
  decomposition, non-collinearity, nonemptiness, and dimension bounds for focus-directrix quadrics.
* `PaperLib.EuclideanSpace.inLinearGeneralPosition_iff_inGeneralPosition`: equivalence between
  linear general position and affine general position in `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.Matrix.lorentzMatrix_mul_self`, `PaperLib.Matrix.det_lorentzMatrix`,
  `PaperLib.Matrix.transpose_mul_self_det_ne_zero_of_rank_eq_card`,
  `PaperLib.Matrix.leftPseudoinverse_mul_eq_one`,
  `PaperLib.Matrix.leftPseudoinverse_mulVec_of_mulVec`,
  `PaperLib.Matrix.leftPseudoinverse_eq_inv_of_isUnit`: Lorentz signature identities and left
  pseudoinverse invertibility for full-column-rank real matrices.
* `PaperLib.MvPolynomial.continuous_evalPoint`: continuity of multivariate polynomial evaluation on
  `EuclideanSpace ℝ (Fin n)`.

## References

* [D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*][coxlittleoshea1997]
  (1997), Springer, Ch. 1, ISBN 978-0-387-94680-1.
* [J. Gallier, *Geometric Methods and Applications for Computer Science and
  Engineering*][Gallier2011GeometricMethods] (2011), Springer New York, NY, Ch. 2, Ch. 18,
  doi:10.1007/978-1-4419-9961-0.
* [S. Axler, *Linear Algebra Done Right*][axler2024] (2024), Springer, Ch. 6-7, ISBN
  978-3-031-41025-3.

## Tags

focus-directrix quadric, eccentricity, general position, Lorentz matrix, left pseudoinverse,
monomial evaluation matrix, algebraic quadric
-/

public section

open scoped RealInnerProductSpace Matrix

noncomputable section

namespace PaperLib

namespace EuclideanGeometry

/-! ### Focus-directrix quadrics, affine hyperplanes, and set distance -/

/-- Focus-directrix point locus `{P ∈ ℝ^n | ‖P - F‖ = |⟪u, P⟫ - α|}` determined by a focus
`F ∈ ℝ^n`, normal vector `u ∈ ℝ^n`, and scalar offset `α ∈ ℝ`. -/
def focusQuadricSet {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (_root_.EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = |⟪u, P⟫ - α|}

/-- Membership characterization for `PaperLib.EuclideanGeometry.focusQuadricSet`. -/
@[simp]
theorem mem_focusQuadricSet {n : ℕ} {F u P : _root_.EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ focusQuadricSet F u α ↔ ‖P - F‖ = |⟪u, P⟫ - α| := Iff.rfl

/-- Negating `(u, α)` leaves `PaperLib.EuclideanGeometry.focusQuadricSet` invariant. -/
@[simp]
theorem focusQuadricSet_neg {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricSet F (-u) (-α) = focusQuadricSet F u α := by
  ext P
  simp only [mem_focusQuadricSet, inner_neg_left]
  rw [show -⟪u, P⟫ - -α = -(⟪u, P⟫ - α) by ring, abs_neg]

/-- Positive half-space sheet `{P ∈ ℝ^n | ‖P - F‖ = ⟪u, P⟫ - α}` of a focus-directrix locus. -/
def posSheet {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (_root_.EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = ⟪u, P⟫ - α}

/-- Membership characterization for `PaperLib.EuclideanGeometry.posSheet`. -/
@[simp]
theorem mem_posSheet {n : ℕ} {F u P : _root_.EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ posSheet F u α ↔ ‖P - F‖ = ⟪u, P⟫ - α := Iff.rfl

/-- Negative half-space sheet `{P ∈ ℝ^n | ‖P - F‖ = -(⟪u, P⟫ - α)}` of a focus-directrix
locus. -/
def negSheet {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Set (_root_.EuclideanSpace ℝ (Fin n)) :=
  {P | ‖P - F‖ = -(⟪u, P⟫ - α)}

/-- Membership characterization for `PaperLib.EuclideanGeometry.negSheet`. -/
@[simp]
theorem mem_negSheet {n : ℕ} {F u P : _root_.EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    P ∈ negSheet F u α ↔ ‖P - F‖ = -(⟪u, P⟫ - α) := Iff.rfl

/-- Negating `(u, α)` turns `posSheet` into `negSheet`. -/
@[simp]
theorem posSheet_neg {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    posSheet F (-u) (-α) = negSheet F u α := by
  ext P
  simp only [mem_posSheet, mem_negSheet, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Negating `(u, α)` turns `negSheet` into `posSheet`. -/
@[simp]
theorem negSheet_neg {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    negSheet F (-u) (-α) = posSheet F u α := by
  ext P
  simp only [mem_posSheet, mem_negSheet, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- Decomposition of a focus-directrix point locus into the union of its positive and negative
sheets. -/
theorem focusQuadricSet_eq_union_sheets {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    focusQuadricSet F u α = posSheet F u α ∪ negSheet F u α := by
  ext P
  simp only [mem_focusQuadricSet, Set.mem_union, mem_posSheet, mem_negSheet]
  constructor
  · intro h
    rcases le_or_gt 0 (⟪u, P⟫ - α) with hle | hlt
    · left
      rwa [abs_of_nonneg hle] at h
    · right
      rwa [abs_of_neg hlt] at h
  · rintro (h | h)
    · rw [h, abs_of_nonneg (by linarith [norm_nonneg (P - F)])]
    · have hle : ⟪u, P⟫ - α ≤ 0 := by linarith [norm_nonneg (P - F)]
      rw [h, abs_of_nonpos hle]

/-- Every positive sheet is contained in the focus-directrix point locus. -/
theorem posSheet_subset_focusQuadricSet {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    posSheet F u α ⊆ focusQuadricSet F u α := by
  rw [focusQuadricSet_eq_union_sheets]
  exact Set.subset_union_left

/-- Every negative sheet is contained in the focus-directrix point locus. -/
theorem negSheet_subset_focusQuadricSet {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    negSheet F u α ⊆ focusQuadricSet F u α := by
  rw [focusQuadricSet_eq_union_sheets]
  exact Set.subset_union_right

/-- Focus-directrix triple `(F, u, α)` in `ℝ^n` whose locus contains non-collinear points. -/
@[ext]
structure FocusQuadricRep (n : ℕ) where
  /-- Focus `F ∈ ℝ^n`. -/
  focus : _root_.EuclideanSpace ℝ (Fin n)
  /-- Normal vector `u ∈ ℝ^n` whose norm `‖u‖` equals the eccentricity. -/
  vec : _root_.EuclideanSpace ℝ (Fin n)
  /-- Offset scalar `α ∈ ℝ`. -/
  offset : ℝ
  /-- Non-collinearity of the focus-directrix point locus. -/
  not_collinear : ¬ Collinear ℝ (focusQuadricSet focus vec offset)

/-- Equivalence of focus-directrix triples up to simultaneous sign reversal
`(u, α) ↔ (-u, -α)`, which swaps the positive and negative sheets while preserving the focus,
eccentricity, semilatus rectum, and point locus. -/
@[expose] def focusQuadricSetoid (n : ℕ) : Setoid (FocusQuadricRep n) where
  r p q :=
    p.focus = q.focus ∧
      ((p.vec = q.vec ∧ p.offset = q.offset) ∨ (p.vec = -q.vec ∧ p.offset = -q.offset))
  iseqv := by
    refine ⟨fun p ↦ ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
      · exact ⟨hf.symm, Or.inl ⟨hv.symm, ho.symm⟩⟩
      · exact ⟨hf.symm, Or.inr ⟨neg_eq_iff_eq_neg.mp hv.symm, neg_eq_iff_eq_neg.mp ho.symm⟩⟩
    · rintro p q r ⟨hf1, ⟨hv1, ho1⟩ | ⟨hv1, ho1⟩⟩ ⟨hf2, ⟨hv2, ho2⟩ | ⟨hv2, ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inl ⟨hv1.trans hv2, ho1.trans ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inr ⟨hv1.trans hv2, ho1.trans ho2⟩⟩
      · exact ⟨hf1.trans hf2, Or.inr ⟨by rw [hv1, hv2], by linarith⟩⟩
      · exact ⟨hf1.trans hf2, Or.inl ⟨by rw [hv1, hv2, neg_neg], by linarith⟩⟩

/-- A quadric with a focus in `ℝ^n`, defined as a non-collinear focus-directrix triple modulo the
sheet-orientation sign reversal `(u, α) ↔ (-u, -α)`. -/
@[expose] def FocusQuadric (n : ℕ) : Type :=
  Quotient (focusQuadricSetoid n)

/-- Construct a `FocusQuadric n` from a focus `F`, normal vector `u`, offset `α`, and proof of
non-collinearity. -/
@[expose] def FocusQuadric.mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) : FocusQuadric n :=
  Quotient.mk (focusQuadricSetoid n) ⟨F, u, α, hnc⟩

/-- Induction principle on `FocusQuadric n` along `FocusQuadric.mk`. -/
theorem FocusQuadric.ind {n : ℕ} {motive : FocusQuadric n → Prop}
    (mk : ∀ (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
      (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)), motive (FocusQuadric.mk F u α hnc))
    (Q : FocusQuadric n) : motive Q :=
  Quotient.inductionOn Q fun p ↦ mk p.focus p.vec p.offset p.not_collinear

/-- Sign reversal `(u, α) ↦ (-u, -α)` yields the same `FocusQuadric`. -/
@[simp]
theorem FocusQuadric.mk_neg {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    FocusQuadric.mk F (-u) (-α) (by simpa only [focusQuadricSet_neg] using hnc) =
      FocusQuadric.mk F u α hnc := by
  apply Quotient.sound
  exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Equality criterion for two focus-directrix quadrics given by representatives. -/
theorem FocusQuadric.mk_eq_mk_iff {n : ℕ} {F₁ u₁ : _root_.EuclideanSpace ℝ (Fin n)} {α₁ : ℝ}
    {h₁ : ¬ Collinear ℝ (focusQuadricSet F₁ u₁ α₁)}
    {F₂ u₂ : _root_.EuclideanSpace ℝ (Fin n)} {α₂ : ℝ}
    {h₂ : ¬ Collinear ℝ (focusQuadricSet F₂ u₂ α₂)} :
    FocusQuadric.mk F₁ u₁ α₁ h₁ = FocusQuadric.mk F₂ u₂ α₂ h₂ ↔
      F₁ = F₂ ∧ ((u₁ = u₂ ∧ α₁ = α₂) ∨ (u₁ = -u₂ ∧ α₁ = -α₂)) :=
  Quotient.eq

/-- Designated focus `F ∈ ℝ^n` of a `FocusQuadric`. -/
def FocusQuadric.focus {n : ℕ} (Q : FocusQuadric n) : _root_.EuclideanSpace ℝ (Fin n) :=
  Quotient.liftOn Q (fun p ↦ p.focus) (fun _ _ h ↦ h.1)

/-- Focus of `FocusQuadric.mk F u α hnc`. -/
@[simp]
theorem FocusQuadric.focus_mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).focus = F := by
  rw [FocusQuadric.focus, FocusQuadric.mk, Quotient.liftOn_mk]

/-- Underlying point set `Q ⊆ ℝ^n` of a `FocusQuadric`. -/
def FocusQuadric.pointSet {n : ℕ} (Q : FocusQuadric n) : Set (_root_.EuclideanSpace ℝ (Fin n)) :=
  Quotient.liftOn Q (fun p ↦ focusQuadricSet p.focus p.vec p.offset) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp only [hf, hv, ho]
    · simp only [hf, hv, ho, focusQuadricSet_neg]

/-- Point set of `FocusQuadric.mk F u α hnc`. -/
@[simp]
theorem FocusQuadric.pointSet_mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).pointSet = focusQuadricSet F u α := by
  rw [FocusQuadric.pointSet, FocusQuadric.mk, Quotient.liftOn_mk]

/-- The underlying point set of a `FocusQuadric` is not collinear. -/
theorem FocusQuadric.not_collinear {n : ℕ} (Q : FocusQuadric n) :
    ¬ Collinear ℝ Q.pointSet :=
  Quotient.inductionOn Q fun p ↦ p.not_collinear

/-- The underlying point set of a `FocusQuadric` is nonempty. -/
theorem FocusQuadric.pointSet_nonempty {n : ℕ} (Q : FocusQuadric n) : Q.pointSet.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact Q.not_collinear (h ▸ collinear_empty ℝ (_root_.EuclideanSpace ℝ (Fin n)))

/-- Every `FocusQuadric n` lives in dimension `n ≥ 2`. -/
theorem FocusQuadric.two_le_dim {n : ℕ} (Q : FocusQuadric n) : 2 ≤ n := by
  by_contra hlt
  have hle : Module.finrank ℝ (vectorSpan ℝ Q.pointSet) ≤ 1 := by
    calc Module.finrank ℝ (vectorSpan ℝ Q.pointSet)
        ≤ Module.finrank ℝ (_root_.EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      _ = n := finrank_euclideanSpace_fin
      _ ≤ 1 := by omega
  exact Q.not_collinear (collinear_iff_finrank_le_one.mpr hle)

/-- For every `n ≥ 2`, `FocusQuadric n` is nonempty (witnessed by the unit sphere). -/
theorem FocusQuadric.nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nonempty (FocusQuadric n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e₀ : _root_.EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ 1
  let e₁ : _root_.EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₁ 1
  have he₀ : e₀ ∈ focusQuadricSet (0 : _root_.EuclideanSpace ℝ (Fin n)) 0 1 := by
    simp [e₀, PiLp.norm_single]
  have hne₀ : -e₀ ∈ focusQuadricSet (0 : _root_.EuclideanSpace ℝ (Fin n)) 0 1 := by
    simp [e₀, PiLp.norm_single]
  have he₁ : e₁ ∈ focusQuadricSet (0 : _root_.EuclideanSpace ℝ (Fin n)) 0 1 := by
    simp [e₁, PiLp.norm_single]
  refine ⟨FocusQuadric.mk 0 0 1 fun hcol ↦ ?_⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem he₀).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv (-e₀) hne₀
  obtain ⟨r₂, hr₂⟩ := hv e₁ he₁
  have h_e0_i0 : e₀ i₀ = 1 := by simp [e₀]
  have h_e0_i1 : e₀ i₁ = 0 := by simp [e₀, h01.symm]
  have h_e1_i1 : e₁ i₁ = 1 := by simp [e₁]
  have hi0 := congr_arg (fun w : _root_.EuclideanSpace ℝ (Fin n) ↦ w i₀) hr₁
  have hi1 := congr_arg (fun w : _root_.EuclideanSpace ℝ (Fin n) ↦ w i₁) hr₁
  have hj1 := congr_arg (fun w : _root_.EuclideanSpace ℝ (Fin n) ↦ w i₁) hr₂
  simp only [PiLp.neg_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    h_e0_i0, h_e0_i1, h_e1_i1] at hi0 hi1 hj1
  have hr1_ne : r₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hi0; linarith
  have hv1 : v i₁ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hr1_ne
  rw [hv1, mul_zero] at hj1
  linarith

/-- Eccentricity `e = ‖u‖ ≥ 0` of a `FocusQuadric`. -/
def FocusQuadric.eccentricity {n : ℕ} (Q : FocusQuadric n) : ℝ :=
  Quotient.liftOn Q (fun p ↦ ‖p.vec‖) <| by
    rintro p q ⟨_, ⟨hv, _⟩ | ⟨hv, _⟩⟩ <;> simp [hv]

/-- Eccentricity of `FocusQuadric.mk F u α hnc`. -/
@[simp]
theorem FocusQuadric.eccentricity_mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).eccentricity = ‖u‖ := by
  rw [FocusQuadric.eccentricity, FocusQuadric.mk, Quotient.liftOn_mk]

/-- The eccentricity of a `FocusQuadric` is nonnegative. -/
theorem FocusQuadric.eccentricity_nonneg {n : ℕ} (Q : FocusQuadric n) :
    0 ≤ Q.eccentricity :=
  Quotient.inductionOn Q fun p ↦ norm_nonneg p.vec

/-- Semilatus rectum `|l| = |⟪u, F⟫ - α|` of a `FocusQuadric`. -/
def FocusQuadric.semilatusRectum {n : ℕ} (Q : FocusQuadric n) : ℝ :=
  Quotient.liftOn Q (fun p ↦ |⟪p.vec, p.focus⟫ - p.offset|) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp only [hf, hv, ho]
    · simp only [hf, hv, ho, inner_neg_left]
      rw [show -⟪q.vec, q.focus⟫ - -q.offset = -(⟪q.vec, q.focus⟫ - q.offset) by ring, abs_neg]

/-- Semilatus rectum of `FocusQuadric.mk F u α hnc`. -/
@[simp]
theorem FocusQuadric.semilatusRectum_mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) :
    (FocusQuadric.mk F u α hnc).semilatusRectum = |⟪u, F⟫ - α| := by
  rw [FocusQuadric.semilatusRectum, FocusQuadric.mk, Quotient.liftOn_mk]

/-- The semilatus rectum of a `FocusQuadric` is nonnegative. -/
theorem FocusQuadric.semilatusRectum_nonneg {n : ℕ} (Q : FocusQuadric n) :
    0 ≤ Q.semilatusRectum :=
  Quotient.inductionOn Q fun _ ↦ abs_nonneg _

/-- A nonempty subset `S ⊆ ℝ^n` is a sheet of `Q` if `S` equals the positive or negative sheet of a
representative of `Q`. -/
def FocusQuadric.IsSheet {n : ℕ} (Q : FocusQuadric n)
    (S : Set (_root_.EuclideanSpace ℝ (Fin n))) : Prop :=
  Quotient.liftOn Q
    (fun p ↦ S.Nonempty ∧ (S = posSheet p.focus p.vec p.offset ∨
      S = negSheet p.focus p.vec p.offset)) <| by
    rintro p q ⟨hf, ⟨hv, ho⟩ | ⟨hv, ho⟩⟩
    · simp only [hf, hv, ho]
    · simp only [hf, hv, ho, posSheet_neg, negSheet_neg, Or.comm]

/-- Sheet characterization on `FocusQuadric.mk F u α hnc`. -/
theorem FocusQuadric.isSheet_mk {n : ℕ} (F u : _root_.EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (hnc : ¬ Collinear ℝ (focusQuadricSet F u α)) (S : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    (FocusQuadric.mk F u α hnc).IsSheet S ↔
      S.Nonempty ∧ (S = posSheet F u α ∨ S = negSheet F u α) := Iff.rfl

/-- Every sheet of a `FocusQuadric` is nonempty. -/
theorem FocusQuadric.IsSheet.nonempty {n : ℕ} {Q : FocusQuadric n}
    {S : Set (_root_.EuclideanSpace ℝ (Fin n))} (hS : Q.IsSheet S) : S.Nonempty :=
  Quotient.inductionOn Q (fun _ h ↦ h.1) hS

/-- Every sheet of a `FocusQuadric` is a subset of `Q.pointSet`. -/
theorem FocusQuadric.IsSheet.subset_pointSet {n : ℕ} {Q : FocusQuadric n}
    {S : Set (_root_.EuclideanSpace ℝ (Fin n))} (hS : Q.IsSheet S) : S ⊆ Q.pointSet := by
  induction Q using FocusQuadric.ind with
  | mk F u α hnc =>
    rw [FocusQuadric.pointSet_mk]
    rcases (FocusQuadric.isSheet_mk F u α hnc S).mp hS with ⟨_, rfl | rfl⟩
    · exact posSheet_subset_focusQuadricSet F u α
    · exact negSheet_subset_focusQuadricSet F u α

/-- Sphere (`e = 0` and `|l| > 0`). -/
def FocusQuadric.IsSphere {n : ℕ} (Q : FocusQuadric n) : Prop :=
  Q.eccentricity = 0 ∧ 0 < Q.semilatusRectum

/-- Characterization of `PaperLib.EuclideanGeometry.FocusQuadric.IsSphere`. -/
theorem FocusQuadric.isSphere_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsSphere ↔ Q.eccentricity = 0 ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- A sphere has eccentricity `0`. -/
theorem FocusQuadric.IsSphere.eccentricity_eq_zero {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsSphere) : Q.eccentricity = 0 := hQ.1

/-- A sphere has positive semilatus rectum. -/
theorem FocusQuadric.IsSphere.semilatusRectum_pos {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsSphere) : 0 < Q.semilatusRectum := hQ.2

/-- Prolate spheroid (`0 < e < 1` and `|l| > 0`). -/
def FocusQuadric.IsProlateSpheroid {n : ℕ} (Q : FocusQuadric n) : Prop :=
  0 < Q.eccentricity ∧ Q.eccentricity < 1 ∧ 0 < Q.semilatusRectum

/-- Characterization of `PaperLib.EuclideanGeometry.FocusQuadric.IsProlateSpheroid`. -/
theorem FocusQuadric.isProlateSpheroid_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsProlateSpheroid ↔ 0 < Q.eccentricity ∧ Q.eccentricity < 1 ∧ 0 < Q.semilatusRectum :=
  Iff.rfl

/-- A prolate spheroid has positive eccentricity. -/
theorem FocusQuadric.IsProlateSpheroid.eccentricity_pos {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsProlateSpheroid) : 0 < Q.eccentricity := hQ.1

/-- A prolate spheroid has eccentricity strictly less than `1`. -/
theorem FocusQuadric.IsProlateSpheroid.eccentricity_lt_one {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsProlateSpheroid) : Q.eccentricity < 1 := hQ.2.1

/-- A prolate spheroid has positive semilatus rectum. -/
theorem FocusQuadric.IsProlateSpheroid.semilatusRectum_pos {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsProlateSpheroid) : 0 < Q.semilatusRectum := hQ.2.2

/-- Hyperboloid of revolution of two sheets (`e > 1` and `|l| > 0`). -/
def FocusQuadric.IsHyperboloidOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  1 < Q.eccentricity ∧ 0 < Q.semilatusRectum

/-- Characterization of `PaperLib.EuclideanGeometry.FocusQuadric.IsHyperboloidOfRevolution`. -/
theorem FocusQuadric.isHyperboloidOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsHyperboloidOfRevolution ↔ 1 < Q.eccentricity ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- A hyperboloid of revolution has eccentricity strictly greater than `1`. -/
theorem FocusQuadric.IsHyperboloidOfRevolution.one_lt_eccentricity {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsHyperboloidOfRevolution) : 1 < Q.eccentricity := hQ.1

/-- A hyperboloid of revolution has positive semilatus rectum. -/
theorem FocusQuadric.IsHyperboloidOfRevolution.semilatusRectum_pos {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsHyperboloidOfRevolution) : 0 < Q.semilatusRectum := hQ.2

/-- Cone of revolution (`e > 1` and `|l| = 0`). -/
def FocusQuadric.IsConeOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  1 < Q.eccentricity ∧ Q.semilatusRectum = 0

/-- Characterization of `PaperLib.EuclideanGeometry.FocusQuadric.IsConeOfRevolution`. -/
theorem FocusQuadric.isConeOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsConeOfRevolution ↔ 1 < Q.eccentricity ∧ Q.semilatusRectum = 0 := Iff.rfl

/-- A cone of revolution has eccentricity strictly greater than `1`. -/
theorem FocusQuadric.IsConeOfRevolution.one_lt_eccentricity {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsConeOfRevolution) : 1 < Q.eccentricity := hQ.1

/-- A cone of revolution has zero semilatus rectum. -/
theorem FocusQuadric.IsConeOfRevolution.semilatusRectum_eq_zero {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsConeOfRevolution) : Q.semilatusRectum = 0 := hQ.2

/-- Paraboloid of revolution (`e = 1` and `|l| > 0`). -/
def FocusQuadric.IsParaboloidOfRevolution {n : ℕ} (Q : FocusQuadric n) : Prop :=
  Q.eccentricity = 1 ∧ 0 < Q.semilatusRectum

/-- Characterization of `PaperLib.EuclideanGeometry.FocusQuadric.IsParaboloidOfRevolution`. -/
theorem FocusQuadric.isParaboloidOfRevolution_iff {n : ℕ} (Q : FocusQuadric n) :
    Q.IsParaboloidOfRevolution ↔ Q.eccentricity = 1 ∧ 0 < Q.semilatusRectum := Iff.rfl

/-- A paraboloid of revolution has eccentricity `1`. -/
theorem FocusQuadric.IsParaboloidOfRevolution.eccentricity_eq_one {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsParaboloidOfRevolution) : Q.eccentricity = 1 := hQ.1

/-- A paraboloid of revolution has positive semilatus rectum. -/
theorem FocusQuadric.IsParaboloidOfRevolution.semilatusRectum_pos {n : ℕ} {Q : FocusQuadric n}
    (hQ : Q.IsParaboloidOfRevolution) : 0 < Q.semilatusRectum := hQ.2

/-- Point `F' ∈ ℝ^n` is a focus of the point set `Qset` if `Qset` arises from a focus-directrix
quadric with focus `F'`. -/
def IsFocusOfQuadricSet {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n)))
    (F' : _root_.EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ Q' : FocusQuadric n, Q'.pointSet = Qset ∧ Q'.focus = F'

/-- Characterization of `PaperLib.EuclideanGeometry.IsFocusOfQuadricSet`. -/
theorem isFocusOfQuadricSet_iff {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n)))
    (F' : _root_.EuclideanSpace ℝ (Fin n)) :
    IsFocusOfQuadricSet Qset F' ↔ ∃ Q' : FocusQuadric n, Q'.pointSet = Qset ∧ Q'.focus = F' :=
  Iff.rfl

/-- Point set `Qset ⊆ ℝ^n` is a hyperboloid of revolution with a focus. -/
def IsHyperboloidWithFocusSet {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.pointSet = Qset

/-- Characterization of `PaperLib.EuclideanGeometry.IsHyperboloidWithFocusSet`. -/
theorem isHyperboloidWithFocusSet_iff {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    IsHyperboloidWithFocusSet Qset ↔
      ∃ Q : FocusQuadric n, Q.IsHyperboloidOfRevolution ∧ Q.pointSet = Qset := Iff.rfl

/-- An affine hyperplane in `ℝ^n` is a nonempty affine subspace of dimension `n - 1`
(expressed as `finrank H.direction + 1 = n`). -/
def IsAffineHyperplane {n : ℕ} (H : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n))) : Prop :=
  (H : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = n

/-- Characterization of `PaperLib.EuclideanGeometry.IsAffineHyperplane`. -/
theorem isAffineHyperplane_iff {n : ℕ} (H : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n))) :
    IsAffineHyperplane H ↔
      (H : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = n :=
  Iff.rfl

/-- Every affine hyperplane is nonempty. -/
theorem IsAffineHyperplane.nonempty {n : ℕ}
    {H : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n))} (hH : IsAffineHyperplane H) :
    (H : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty := hH.1

/-- The direction subspace of an affine hyperplane in `ℝ^n` satisfies
`finrank H.direction + 1 = n`. -/
theorem IsAffineHyperplane.finrank_direction_add_one {n : ℕ}
    {H : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n))} (hH : IsAffineHyperplane H) :
    Module.finrank ℝ H.direction + 1 = n := hH.2

/-- Infimal Euclidean distance `sInf {dist p q | p ∈ S₁, q ∈ S₂}` between two subsets of `ℝ^n`
(totalized to `0` when either subset is empty). -/
def setDistance {n : ℕ} (S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf (Set.image2 dist S₁ S₂)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.setDistance`. -/
theorem setDistance_def {n : ℕ} (S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    setDistance S₁ S₂ = sInf (Set.image2 dist S₁ S₂) := by
  rw [setDistance]

/-- Infimal Euclidean set distance is always nonnegative. -/
theorem setDistance_nonneg {n : ℕ} (S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    0 ≤ setDistance S₁ S₂ := by
  rw [setDistance_def]
  exact Real.sInf_nonneg fun d ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg

/-- Infimal Euclidean set distance is symmetric in its two set arguments. -/
theorem setDistance_comm {n : ℕ} (S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    setDistance S₁ S₂ = setDistance S₂ S₁ := by
  simp only [setDistance_def]
  congr 1
  ext d
  simp only [Set.mem_image2]
  constructor <;> rintro ⟨p, hp, q, hq, rfl⟩ <;> exact ⟨q, hq, p, hp, dist_comm _ _⟩

/-- Infimal distance between `S₁` and `S₂` is at most the distance between any pair of points
`p ∈ S₁` and `q ∈ S₂`. -/
theorem setDistance_le_dist {n : ℕ} {S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))}
    {p q : _root_.EuclideanSpace ℝ (Fin n)} (hp : p ∈ S₁) (hq : q ∈ S₂) :
    setDistance S₁ S₂ ≤ dist p q := by
  rw [setDistance_def]
  exact csInf_le ⟨0, fun d ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩ ⟨p, hp, q, hq, rfl⟩

/-- Lower bound characterization of `setDistance` for nonempty subsets `S₁` and `S₂`. -/
theorem le_setDistance_iff {n : ℕ} {S₁ S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) {r : ℝ} :
    r ≤ setDistance S₁ S₂ ↔ ∀ p ∈ S₁, ∀ q ∈ S₂, r ≤ dist p q := by
  have hbdd : BddBelow (Set.image2 dist S₁ S₂) :=
    ⟨0, fun _ ⟨_, _, _, _, hd⟩ ↦ hd ▸ dist_nonneg⟩
  rw [setDistance_def, le_csInf_iff hbdd (h₁.image2 h₂)]
  simp only [Set.mem_image2, forall_exists_index, and_imp]
  exact ⟨fun h p hp q hq ↦ h (dist p q) p hp q hq rfl,
    fun h _ p hp q hq hd ↦ hd ▸ h p hp q hq⟩

/-- Infimal distance from the empty set vanishes by totalization of `sInf` on `ℝ`. -/
@[simp]
theorem setDistance_empty_left {n : ℕ} (S₂ : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    setDistance ∅ S₂ = 0 := by
  simp [setDistance_def]

/-- Infimal distance to the empty set vanishes by totalization of `sInf` on `ℝ`. -/
@[simp]
theorem setDistance_empty_right {n : ℕ} (S₁ : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    setDistance S₁ ∅ = 0 := by
  simp [setDistance_def]

end EuclideanGeometry

namespace EuclideanSpace

/-! ### Linear general position and spacetime lifts -/

/-- Points `(p_i)_{i ∈ ι}` in `ℝ^n` are in linear general position if for every `1 ≤ k ≤ n`,
every `(k - 1)`-dimensional affine subspace of `ℝ^n` contains at most `k` of the points. -/
def InLinearGeneralPosition {ι : Type*} {n : ℕ}
    (p : ι → _root_.EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n →
    ∀ U : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n)),
      (U : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty →
      Module.finrank ℝ U.direction = k - 1 →
      ∀ S : Finset ι, (∀ i ∈ S, p i ∈ U) → S.card ≤ k

/-- Definitional unfolding of `PaperLib.EuclideanSpace.InLinearGeneralPosition`. -/
theorem inLinearGeneralPosition_def {ι : Type*} {n : ℕ}
    (p : ι → _root_.EuclideanSpace ℝ (Fin n)) :
    InLinearGeneralPosition p ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ U : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n)),
          (U : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty →
          Module.finrank ℝ U.direction = k - 1 →
          ∀ S : Finset ι, (∀ i ∈ S, p i ∈ U) → S.card ≤ k := Iff.rfl

/-- Projection lemma for `PaperLib.EuclideanSpace.InLinearGeneralPosition`. -/
theorem InLinearGeneralPosition.card_le {ι : Type*} {n : ℕ}
    {p : ι → _root_.EuclideanSpace ℝ (Fin n)} (hp : InLinearGeneralPosition p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {U : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n))}
    (hUne : (U : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty)
    (hUdir : Module.finrank ℝ U.direction = k - 1)
    {S : Finset ι} (hSU : ∀ i ∈ S, p i ∈ U) : S.card ≤ k :=
  hp k hk1 hkn U hUne hUdir S hSU

/-- Equivalence between `InLinearGeneralPosition` (every `(k - 1)`-dimensional affine subspace
contains at most `k` points for `1 ≤ k ≤ n`) and `EuclideanSpace.InGeneralPosition` (every
subfamily of cardinality at most `n + 1` is affinely independent). -/
theorem inLinearGeneralPosition_iff_inGeneralPosition {ι : Type*} {n : ℕ}
    (p : ι → _root_.EuclideanSpace ℝ (Fin n)) :
    InLinearGeneralPosition p ↔ _root_.EuclideanSpace.InGeneralPosition p := by
  classical
  rw [inLinearGeneralPosition_def, _root_.EuclideanSpace.inGeneralPosition_iff]
  constructor
  · -- Forward: affine dependence on `≤ n + 1` points places them in a smaller affine span.
    intro hp s hs
    by_cases hs1 : s.card ≤ 1
    · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hs1)
      exact affineIndependent_of_subsingleton ℝ (fun i : s ↦ p i.1)
    · have hs2 : 2 ≤ s.card := by omega
      let m := s.card - 1
      have hm1 : 1 ≤ m := by omega
      have hmn : m ≤ n := by omega
      have hcard : Fintype.card s = m + 1 := by
        rw [Fintype.card_coe]
        omega
      by_contra hdep
      have hneq :=
        (affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun i : s ↦ p i.1) hcard).not.mp hdep
      have hle := finrank_vectorSpan_range_le ℝ (fun i : s ↦ p i.1) hcard
      have hlt : Module.finrank ℝ (vectorSpan ℝ (Set.range fun i : s ↦ p i.1)) < m :=
        lt_of_le_of_ne hle hneq
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      let U : AffineSubspace ℝ (_root_.EuclideanSpace ℝ (Fin n)) :=
        affineSpan ℝ (Set.range fun i : s ↦ p i.1)
      have hUne : (U : Set (_root_.EuclideanSpace ℝ (Fin n))).Nonempty :=
        ⟨p i₀, subset_affineSpan ℝ _ ⟨⟨i₀, hi₀⟩, rfl⟩⟩
      have hUdir : U.direction = vectorSpan ℝ (Set.range fun i : s ↦ p i.1) :=
        direction_affineSpan ℝ _
      let k := Module.finrank ℝ U.direction + 1
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by
        dsimp only [k]
        rw [hUdir]
        omega
      have hmem : ∀ i ∈ s, p i ∈ U := fun i hi ↦ subset_affineSpan ℝ _ ⟨⟨i, hi⟩, rfl⟩
      have hle_k := hp k hk1 hkn U hUne (by simp [k]) s hmem
      dsimp only [k] at hle_k
      rw [hUdir] at hle_k
      omega
  · -- Converse: `k + 1` points in a `(k - 1)`-flat cannot be affinely independent.
    intro hp k hk1 hkn U _ hUdir S hSU
    by_contra hgt
    have hge : k + 1 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hge
    have hind : AffineIndependent ℝ (fun i : T ↦ p i.1) := hp T (by omega)
    have hcardT : Fintype.card T = k + 1 := by simpa using hTcard
    have hfinT := hind.finrank_vectorSpan hcardT
    have hle_aff : affineSpan ℝ (Set.range fun i : T ↦ p i.1) ≤ U := by
      refine affineSpan_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hSU i.1 (hTS i.2)
    have hle_dir : vectorSpan ℝ (Set.range fun i : T ↦ p i.1) ≤ U.direction := by
      rw [← direction_affineSpan ℝ (Set.range fun i : T ↦ p i.1)]
      exact AffineSubspace.direction_le hle_aff
    have hle_fin := Submodule.finrank_mono hle_dir
    rw [hfinT, hUdir] at hle_fin
    omega

/-- Spacetime vector `(t', x') ∈ ℝ^{n+1}` placing the scalar coordinate `t'` at index `0` and
the spatial coordinates of `x' ∈ ℝ^n` at indices `1, ..., n`. -/
def spacetimeVec {n : ℕ} (t' : ℝ) (x' : _root_.EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons t' (fun j : Fin n ↦ x' j)

/-- Zero-th coordinate of `PaperLib.EuclideanSpace.spacetimeVec`. -/
@[simp]
theorem spacetimeVec_zero {n : ℕ} (t' : ℝ) (x' : _root_.EuclideanSpace ℝ (Fin n)) :
    spacetimeVec t' x' 0 = t' := by
  simp [spacetimeVec]

/-- Spatial coordinates of `PaperLib.EuclideanSpace.spacetimeVec`. -/
@[simp]
theorem spacetimeVec_succ {n : ℕ} (t' : ℝ) (x' : _root_.EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    spacetimeVec t' x' j.succ = x' j := by
  simp [spacetimeVec]

/-- Definitional `Fin.cons` representation of `PaperLib.EuclideanSpace.spacetimeVec`. -/
theorem spacetimeVec_eq_cons {n : ℕ} (t' : ℝ) (x' : _root_.EuclideanSpace ℝ (Fin n)) :
    spacetimeVec t' x' = Fin.cons t' (fun j : Fin n ↦ x' j) := by
  rw [spacetimeVec]

/-- Continuity of `(t', x') ↦ spacetimeVec t' x'`. -/
@[fun_prop]
theorem continuous_spacetimeVec {n : ℕ} :
    Continuous (fun p : ℝ × _root_.EuclideanSpace ℝ (Fin n) ↦ spacetimeVec p.1 p.2) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [spacetimeVec_zero] using continuous_fst
  · simpa only [spacetimeVec_succ, Function.comp_def] using
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_snd

end EuclideanSpace

namespace Matrix

/-! ### Lorentz matrix, left pseudoinverse, projection matrix, and monomial evaluation matrices -/

/-- The `(n + 1) × (n + 1)` diagonal Lorentz signature matrix `diag(-1, 1, ..., 1)`. -/
def lorentzMatrix (n : ℕ) : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  _root_.Matrix.diagonal (Fin.cons (-1 : ℝ) (fun _ : Fin n ↦ (1 : ℝ)))

/-- `(0, 0)`-entry of `PaperLib.Matrix.lorentzMatrix n`. -/
@[simp]
theorem lorentzMatrix_zero_zero (n : ℕ) : lorentzMatrix n 0 0 = -1 := by
  simp [lorentzMatrix]

/-- Spatial diagonal entry `(j.succ, j.succ)` of `PaperLib.Matrix.lorentzMatrix n`. -/
@[simp]
theorem lorentzMatrix_succ_succ (n : ℕ) (j : Fin n) : lorentzMatrix n j.succ j.succ = 1 := by
  simp [lorentzMatrix]

/-- Off-diagonal entries of `PaperLib.Matrix.lorentzMatrix n` vanish. -/
theorem lorentzMatrix_offDiag {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    lorentzMatrix n i j = 0 := by
  simp [lorentzMatrix, hij]

/-- Entry formula for `PaperLib.Matrix.lorentzMatrix n`. -/
theorem lorentzMatrix_apply {n : ℕ} (i j : Fin (n + 1)) :
    lorentzMatrix n i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  by_cases hij : i = j
  · subst hij
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [lorentzMatrix]
  · simp [lorentzMatrix_offDiag hij, hij]

/-- `PaperLib.Matrix.lorentzMatrix n` is symmetric. -/
@[simp]
theorem lorentzMatrix_transpose (n : ℕ) : (lorentzMatrix n)ᵀ = lorentzMatrix n :=
  _root_.Matrix.diagonal_transpose _

/-- `PaperLib.Matrix.lorentzMatrix n` squares to the identity matrix. -/
@[simp]
theorem lorentzMatrix_mul_self (n : ℕ) : lorentzMatrix n * lorentzMatrix n = 1 := by
  rw [lorentzMatrix, _root_.Matrix.diagonal_mul_diagonal]
  convert _root_.Matrix.diagonal_one (n := Fin (n + 1)) (α := ℝ) using 2
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Determinant of `PaperLib.Matrix.lorentzMatrix n` equals `-1`. -/
@[simp]
theorem det_lorentzMatrix (n : ℕ) : (lorentzMatrix n).det = -1 := by
  rw [lorentzMatrix, _root_.Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-- `PaperLib.Matrix.lorentzMatrix n` is invertible. -/
theorem isUnit_lorentzMatrix (n : ℕ) : IsUnit (lorentzMatrix n) :=
  (_root_.Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_lorentzMatrix]
    exact isUnit_one.neg

/-- Left Moore–Penrose pseudoinverse `(Mᵀ * M)⁻¹ * Mᵀ` of a real matrix `M`. -/
def leftPseudoinverse {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : _root_.Matrix r c ℝ) : _root_.Matrix c r ℝ :=
  (Mᵀ * M)⁻¹ * Mᵀ

/-- Definitional unfolding of `PaperLib.Matrix.leftPseudoinverse`. -/
theorem leftPseudoinverse_def {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : _root_.Matrix r c ℝ) :
    leftPseudoinverse M = (Mᵀ * M)⁻¹ * Mᵀ := by
  rw [leftPseudoinverse]

/-- A full-column-rank real matrix `M` has invertible Gram matrix: `(Mᵀ * M).det ≠ 0`. -/
theorem transpose_mul_self_det_ne_zero_of_rank_eq_card {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (M : _root_.Matrix r c ℝ) (hM : M.rank = Fintype.card c) :
    (Mᵀ * M).det ≠ 0 := by
  have hrank : (Mᵀ * M).rank = Fintype.card c :=
    (_root_.Matrix.rank_transpose_mul_self M).trans hM
  have hsurj : (Mᵀ * M).mulVec.Surjective :=
    _root_.Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
  have hinj : Function.Injective (Mᵀ * M).mulVec := by
    rw [← _root_.Matrix.coe_mulVecLin]
    exact LinearMap.injective_iff_surjective.mpr hsurj
  have hunit : IsUnit (Mᵀ * M) := _root_.Matrix.mulVec_injective_iff_isUnit.mp hinj
  exact ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- A full-column-rank real matrix `M` has invertible Gram matrix `Mᵀ * M`. -/
theorem transpose_mul_self_isUnit_of_rank_eq_card {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq c] (M : _root_.Matrix r c ℝ) (hM : M.rank = Fintype.card c) :
    IsUnit (Mᵀ * M) :=
  (_root_.Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (transpose_mul_self_det_ne_zero_of_rank_eq_card M hM))

/-- Left inverse identity `leftPseudoinverse M * M = 1` for a full-column-rank real matrix `M`. -/
theorem leftPseudoinverse_mul_eq_one {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : _root_.Matrix r c ℝ) (hM : M.rank = Fintype.card c) :
    leftPseudoinverse M * M = 1 := by
  have hdet : IsUnit (Mᵀ * M).det :=
    Ne.isUnit (transpose_mul_self_det_ne_zero_of_rank_eq_card M hM)
  rw [leftPseudoinverse_def, _root_.Matrix.mul_assoc, _root_.Matrix.nonsing_inv_mul _ hdet]

/-- Left pseudoinverse recovers `w` from `M.mulVec w = b` when `M` has full column rank. -/
theorem leftPseudoinverse_mulVec_of_mulVec {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : _root_.Matrix r c ℝ) (hM : M.rank = Fintype.card c) {w : c → ℝ} {b : r → ℝ}
    (hb : M.mulVec w = b) :
    (leftPseudoinverse M).mulVec b = w := by
  rw [← hb, _root_.Matrix.mulVec_mulVec, leftPseudoinverse_mul_eq_one M hM,
    _root_.Matrix.one_mulVec]

/-- For an invertible square real matrix `M`, `leftPseudoinverse M = M⁻¹`. -/
theorem leftPseudoinverse_eq_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (M : _root_.Matrix n n ℝ) (hM : IsUnit M) :
    leftPseudoinverse M = M⁻¹ := by
  have hdet : IsUnit M.det := (_root_.Matrix.isUnit_iff_isUnit_det M).mp hM
  have hrank : M.rank = Fintype.card n := by
    simpa only [_root_.Matrix.mul_one, _root_.Matrix.rank_one] using
      _root_.Matrix.rank_mul_eq_right_of_isUnit_det M (1 : _root_.Matrix n n ℝ) hdet
  calc leftPseudoinverse M
      = leftPseudoinverse M * (M * M⁻¹) := by
          rw [_root_.Matrix.mul_nonsing_inv M hdet, _root_.Matrix.mul_one]
    _ = (leftPseudoinverse M * M) * M⁻¹ := (_root_.Matrix.mul_assoc _ _ _).symm
    _ = M⁻¹ := by rw [leftPseudoinverse_mul_eq_one M hrank, _root_.Matrix.one_mul]

/-- Projection matrix `[I_{n+1} | 0] ∈ ℝ^{(n+1) × (n+2)}` dropping the last coordinate. -/
def deleteLastMatrix (n : ℕ) : _root_.Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  _root_.Matrix.of fun (i : Fin (n + 1)) (j : Fin (n + 2)) ↦ if i.castSucc = j then 1 else 0

/-- Entry formula for `PaperLib.Matrix.deleteLastMatrix n`. -/
theorem deleteLastMatrix_apply (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    deleteLastMatrix n i j = if i.castSucc = j then 1 else 0 := by
  rw [deleteLastMatrix, _root_.Matrix.of_apply]

/-- Coordinatewise action of `PaperLib.Matrix.deleteLastMatrix n` on vectors. -/
@[simp]
theorem deleteLastMatrix_mulVec {n : ℕ} (w : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (deleteLastMatrix n).mulVec w i = w i.castSucc := by
  simp [deleteLastMatrix, _root_.Matrix.mulVec, dotProduct]

/-- `PaperLib.Matrix.deleteLastMatrix n` acts on `w : Fin (n + 2) → ℝ` as `Fin.init w`. -/
theorem deleteLastMatrix_mulVec_eq_init {n : ℕ} (w : Fin (n + 2) → ℝ) :
    (deleteLastMatrix n).mulVec w = Fin.init w := by
  ext i
  exact deleteLastMatrix_mulVec w i

/-- Exponent tuples `(e_0, ..., e_{n-1}) ∈ {0, 1, 2}^n` with total degree `∑_j e_j ≤ 2`,
indexing all monomials of degree at most `2` in `n` variables. -/
abbrev DegLeTwoMonomial (n : ℕ) : Type :=
  {e : Fin n → Fin 3 // (∑ j : Fin n, (e j : ℕ)) ≤ 2}

/-- Exponent tuples `(e_0, ..., e_{n-1}) ∈ {0, 1, 2}^n` with `1 ≤ ∑_j e_j ≤ 2`, indexing all
nonconstant monomials of degree `1` or `2` in `n` variables. -/
abbrev PosDegLeTwoMonomial (n : ℕ) : Type :=
  {e : Fin n → Fin 3 // 1 ≤ (∑ j : Fin n, (e j : ℕ)) ∧ (∑ j : Fin n, (e j : ℕ)) ≤ 2}

/-- Evaluate the degree-`≤ 2` monomial `∏_j x_j^{e_j}` at `x ∈ ℝ^n`. -/
def evalDegLeTwoMonomial {n : ℕ} (e : DegLeTwoMonomial n)
    (x : _root_.EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ j : Fin n, (x j) ^ (e.1 j : ℕ)

/-- Definitional unfolding of `PaperLib.Matrix.evalDegLeTwoMonomial`. -/
theorem evalDegLeTwoMonomial_def {n : ℕ} (e : DegLeTwoMonomial n)
    (x : _root_.EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial e x = ∏ j : Fin n, (x j) ^ (e.1 j : ℕ) := by
  rw [evalDegLeTwoMonomial]

/-- Continuity of `x ↦ evalDegLeTwoMonomial e x` on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_evalDegLeTwoMonomial {n : ℕ} (e : DegLeTwoMonomial n) :
    Continuous (evalDegLeTwoMonomial e) := by
  simp only [funext (evalDegLeTwoMonomial_def e)]
  fun_prop

/-- Monomial evaluation matrix `M(a_0, ..., a_{m-1})` evaluating all monomials of degree at most
`2` in `n` variables at `a_0, ..., a_{m-1} ∈ ℝ^n`. -/
def monomialEvalMatrix {m n : ℕ} (a : Fin m → _root_.EuclideanSpace ℝ (Fin n)) :
    _root_.Matrix (Fin m) (DegLeTwoMonomial n) ℝ :=
  _root_.Matrix.of fun (i : Fin m) (e : DegLeTwoMonomial n) ↦ evalDegLeTwoMonomial e (a i)

/-- Entry evaluation for `PaperLib.Matrix.monomialEvalMatrix`. -/
@[simp]
theorem monomialEvalMatrix_apply {m n : ℕ} (a : Fin m → _root_.EuclideanSpace ℝ (Fin n))
    (i : Fin m) (e : DegLeTwoMonomial n) :
    monomialEvalMatrix a i e = evalDegLeTwoMonomial e (a i) := by
  rw [monomialEvalMatrix, _root_.Matrix.of_apply]

/-- Positive-degree monomial evaluation matrix `M^+(b_0, ..., b_{m-1})` evaluating all monomials
of degree `1` or `2` in `n` variables at `b_0, ..., b_{m-1} ∈ ℝ^n`. -/
def posMonomialEvalMatrix {m n : ℕ} (b : Fin m → _root_.EuclideanSpace ℝ (Fin n)) :
    _root_.Matrix (Fin m) (PosDegLeTwoMonomial n) ℝ :=
  _root_.Matrix.of fun (i : Fin m) (e : PosDegLeTwoMonomial n) ↦
    ∏ j : Fin n, (b i j) ^ (e.1 j : ℕ)

/-- Entry evaluation for `PaperLib.Matrix.posMonomialEvalMatrix`. -/
@[simp]
theorem posMonomialEvalMatrix_apply {m n : ℕ} (b : Fin m → _root_.EuclideanSpace ℝ (Fin n))
    (i : Fin m) (e : PosDegLeTwoMonomial n) :
    posMonomialEvalMatrix b i e = ∏ j : Fin n, (b i j) ^ (e.1 j : ℕ) := by
  rw [posMonomialEvalMatrix, _root_.Matrix.of_apply]

end Matrix

namespace MvPolynomial

/-! ### Multivariate polynomial evaluation on Euclidean space -/

/-- Evaluate a multivariate polynomial `f ∈ ℝ[X_0, ..., X_{n-1}]` at `x ∈ ℝ^n`. -/
def evalPoint {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f : _root_.MvPolynomial (Fin n) ℝ) : ℝ :=
  _root_.MvPolynomial.eval (fun j : Fin n ↦ x j) f

/-- Definitional unfolding of `PaperLib.MvPolynomial.evalPoint`. -/
theorem evalPoint_def {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x f = _root_.MvPolynomial.eval (fun j : Fin n ↦ x j) f := by
  rw [evalPoint]

/-- Evaluation of coordinate variable `MvPolynomial.X j` at `x ∈ ℝ^n`. -/
@[simp]
theorem evalPoint_X {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    evalPoint x (_root_.MvPolynomial.X j) = x j := by
  simp [evalPoint]

/-- Evaluation of constant polynomial `MvPolynomial.C c` at `x ∈ ℝ^n`. -/
@[simp]
theorem evalPoint_C {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    evalPoint x (_root_.MvPolynomial.C c) = c := by
  simp [evalPoint]

/-- Evaluation of `0` vanishes at every point. -/
@[simp]
theorem evalPoint_zero {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n)) :
    evalPoint x 0 = 0 := by
  simp [evalPoint]

/-- Evaluation of `1` equals `1` at every point. -/
@[simp]
theorem evalPoint_one {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n)) :
    evalPoint x 1 = 1 := by
  simp [evalPoint]

/-- Pointwise evaluation is additive. -/
@[simp]
theorem evalPoint_add {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f g : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x (f + g) = evalPoint x f + evalPoint x g := by
  simp [evalPoint]

/-- Pointwise evaluation respects subtraction. -/
@[simp]
theorem evalPoint_sub {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f g : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x (f - g) = evalPoint x f - evalPoint x g := by
  simp [evalPoint]

/-- Pointwise evaluation respects negation. -/
@[simp]
theorem evalPoint_neg {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x (-f) = -evalPoint x f := by
  simp [evalPoint]

/-- Pointwise evaluation is multiplicative. -/
@[simp]
theorem evalPoint_mul {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f g : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x (f * g) = evalPoint x f * evalPoint x g := by
  simp [evalPoint]

/-- Pointwise evaluation respects scalar multiplication. -/
@[simp]
theorem evalPoint_smul {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (f : _root_.MvPolynomial (Fin n) ℝ) :
    evalPoint x (c • f) = c * evalPoint x f := by
  simp [evalPoint]

/-- Pointwise evaluation respects powers. -/
@[simp]
theorem evalPoint_pow {n : ℕ} (x : _root_.EuclideanSpace ℝ (Fin n))
    (f : _root_.MvPolynomial (Fin n) ℝ) (k : ℕ) :
    evalPoint x (f ^ k) = (evalPoint x f) ^ k := by
  simp [evalPoint]

/-- Pointwise evaluation `x ↦ evalPoint x f` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_evalPoint {n : ℕ} (f : _root_.MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : _root_.EuclideanSpace ℝ (Fin n) ↦ evalPoint x f) := by
  induction f using _root_.MvPolynomial.induction_on with
  | C a =>
    simp only [evalPoint_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [evalPoint_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [evalPoint_mul, evalPoint_X]
    exact hp.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)

end MvPolynomial

namespace EuclideanGeometry

/-! ### Algebraic quadrics in Euclidean space -/

/-- An algebraic quadric in `ℝ^n` is the zero locus `{y ∈ ℝ^n | evalPoint y q = 0}` of a
multivariate polynomial `q ∈ ℝ[X_0, ..., X_{n-1}]` of total degree `2`. -/
def IsAlgebraicQuadric {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ q : _root_.MvPolynomial (Fin n) ℝ, q.totalDegree = 2 ∧
    Qset = {y | MvPolynomial.evalPoint y q = 0}

/-- Characterization of `PaperLib.EuclideanGeometry.IsAlgebraicQuadric`. -/
theorem isAlgebraicQuadric_iff {n : ℕ} (Qset : Set (_root_.EuclideanSpace ℝ (Fin n))) :
    IsAlgebraicQuadric Qset ↔
      ∃ q : _root_.MvPolynomial (Fin n) ℝ, q.totalDegree = 2 ∧
        Qset = {y | MvPolynomial.evalPoint y q = 0} :=
  Iff.rfl

/-- Extract a witnessing degree-`2` polynomial from `IsAlgebraicQuadric Qset`. -/
theorem IsAlgebraicQuadric.exists_poly {n : ℕ} {Qset : Set (_root_.EuclideanSpace ℝ (Fin n))}
    (hQ : IsAlgebraicQuadric Qset) :
    ∃ q : _root_.MvPolynomial (Fin n) ℝ, q.totalDegree = 2 ∧
      Qset = {y | MvPolynomial.evalPoint y q = 0} :=
  hQ

end EuclideanGeometry

/-! ### Private sanity and non-vacuity examples -/

example : Nonempty (EuclideanGeometry.FocusQuadric 2) :=
  EuclideanGeometry.FocusQuadric.nonempty_of_two_le le_rfl

example : EuclideanGeometry.IsAffineHyperplane
    (AffineSubspace.mk' (0 : _root_.EuclideanSpace ℝ (Fin 2))
      (Submodule.span ℝ {PiLp.single 2 (0 : Fin 2) (1 : ℝ)})) := by
  refine ⟨⟨0, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩
  rw [AffineSubspace.direction_mk', finrank_span_singleton]
  · simp [PiLp.single_apply, PiLp.ext_iff]

example : EuclideanSpace.InLinearGeneralPosition
    (fun i : Fin 3 ↦ _root_.EuclideanSpace.momentCurve 2 (i : ℝ)) := by
  rw [EuclideanSpace.inLinearGeneralPosition_iff_inGeneralPosition]
  exact _root_.EuclideanSpace.inGeneralPosition_momentCurve
    (Nat.cast_injective.comp Fin.val_injective)

example : Matrix.lorentzMatrix 2 * Matrix.lorentzMatrix 2 = 1 :=
  Matrix.lorentzMatrix_mul_self 2

example : (Matrix.lorentzMatrix 2).det = -1 :=
  Matrix.det_lorentzMatrix 2

example : Matrix.leftPseudoinverse (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [Matrix.leftPseudoinverse_eq_inv_of_isUnit _ isUnit_one, inv_one]

example : EuclideanGeometry.IsAlgebraicQuadric
    {y : _root_.EuclideanSpace ℝ (Fin 2) |
      MvPolynomial.evalPoint y (_root_.MvPolynomial.X 0 ^ 2) = 0} := by
  refine ⟨_root_.MvPolynomial.X 0 ^ 2, ?_, rfl⟩
  rw [_root_.MvPolynomial.totalDegree_X_pow]

end PaperLib
