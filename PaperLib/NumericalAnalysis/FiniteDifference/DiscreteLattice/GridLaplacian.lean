module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Connected

/-!
# Multi-Dimensional Grid Laplacians, Discrete Green's Identity, and Boundary Masks

Reusable $d$-dimensional Cartesian finite-difference grid geometry on `Fin d → Fin n`, exact
interior/boundary cardinality formulas (site-centered $2m - 1$ and bond-centered $2m$), the
$d$-dimensional Dirichlet Laplacian operator and matrix, discrete Green's identity, strict negative
definiteness for $d \ge 1$ (with $d = 0$ sharpness), coordinate-by-coordinate grid connectivity with
Metzler irreducibility for Schrödinger perturbations, normalized grid coordinates, and the smooth
multiplicative trigonometric boundary mask with universal interior representability.

## Main definitions

- `PaperLib.NumericalAnalysis.GridPoint`, `PaperLib.NumericalAnalysis.IsGridInterior`,
  `PaperLib.NumericalAnalysis.IsGridBoundary`, `PaperLib.NumericalAnalysis.GridInterior`,
  `PaperLib.NumericalAnalysis.gridInteriorEquiv`.
- `PaperLib.NumericalAnalysis.gridStepUp`, `PaperLib.NumericalAnalysis.gridStepDown`,
  `PaperLib.NumericalAnalysis.gridLaplacian`.
- `PaperLib.NumericalAnalysis.gridAdj`, `PaperLib.NumericalAnalysis.gridInteriorLaplacianMatrix`,
  `PaperLib.NumericalAnalysis.extendDirichletZero`.
- `PaperLib.NumericalAnalysis.trigBoundaryMask`, `PaperLib.NumericalAnalysis.normalizeIndex`,
  `PaperLib.NumericalAnalysis.normalizeVec`.

## Main results

- `PaperLib.NumericalAnalysis.isGridBoundary_iff_exists`,
  `PaperLib.NumericalAnalysis.card_gridPoint`, `PaperLib.NumericalAnalysis.card_gridInterior`,
  `PaperLib.NumericalAnalysis.card_gridInterior_zero_dim`,
  `PaperLib.NumericalAnalysis.card_gridInterior_siteCentered`,
  `PaperLib.NumericalAnalysis.card_gridInterior_bondCentered`,
  `PaperLib.NumericalAnalysis.isEmpty_gridInterior_of_le_two`,
  `PaperLib.NumericalAnalysis.nonempty_gridInterior_of_three_le`.
- `PaperLib.NumericalAnalysis.gridLaplacian_one_eq`,
  `PaperLib.NumericalAnalysis.gridLaplacian_two_eq`,
  `PaperLib.NumericalAnalysis.gridInteriorLaplacianMatrix_mulVec_eq_gridLaplacian`,
  `PaperLib.NumericalAnalysis.isSymm_gridInteriorLaplacianMatrix`,
  `PaperLib.NumericalAnalysis.neg_dotProduct_gridInteriorLaplacianMatrix_mulVec`,
  `PaperLib.NumericalAnalysis.posSemidef_neg_gridInteriorLaplacianMatrix`,
  `PaperLib.NumericalAnalysis.posDef_neg_gridInteriorLaplacianMatrix`,
  `PaperLib.NumericalAnalysis.not_posDef_neg_gridInteriorLaplacianMatrix_zero`,
  `PaperLib.NumericalAnalysis.isUnit_gridInteriorLaplacianMatrix`.
- `PaperLib.NumericalAnalysis.gridAdj_reflTransGen`,
  `PaperLib.NumericalAnalysis.offDiag_nonneg_smul_gridInteriorLaplacianMatrix_add_diagonal`,
  `PaperLib.NumericalAnalysis.reflTransGen_smul_gridInteriorLaplacianMatrix_add_diagonal`,
  `PaperLib.NumericalAnalysis.no_disconnecting_cut_smul_gridInteriorLaplacianMatrix_add_diagonal`,
  and the weighted maximum-principle uniqueness theorem
`PaperLib.NumericalAnalysis.eq_smul_of_smul_gridInteriorLaplacianMatrix_add_diagonal_mulVec_eq_zero`
  for positive kernel vectors.
- `PaperLib.NumericalAnalysis.contDiff_trigBoundaryMask`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_nonneg_of_mem_Icc`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_eq_zero_iff_of_mem_Icc`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_pos_iff_of_mem_Icc`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_eq_zero_of_forall_int`,
  `PaperLib.NumericalAnalysis.normalizeIndex_mem_Icc`,
  `PaperLib.NumericalAnalysis.strictMono_normalizeIndex`,
  `PaperLib.NumericalAnalysis.normalizeIndex_mem_Ioo_iff`,
  `PaperLib.NumericalAnalysis.trigBoundaryMask_normalizeVec_pos`,
  `PaperLib.NumericalAnalysis.exists_contDiff_mul_trigBoundaryMask_eq`,
  `PaperLib.NumericalAnalysis.exists_mul_trigBoundaryMask_eq`.

## References

- R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, DOI: `10.1137/1.9780898717839`.
- J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, 2nd ed.,
  SIAM, 2004, DOI: `10.1137/1.9780898717938`.
-/

public section

open scoped BigOperators ContDiff Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Grid Geometry, Interior/Boundary Partition, and Cardinalities -/

section GridGeometry

/-- A point on the $d$-dimensional finite Cartesian grid $\{0, \dots, n - 1\}^d$. -/
abbrev GridPoint (d n : ℕ) : Type := Fin d → Fin n

/-- A grid point `i : GridPoint d n` is interior if `0 < (i k).val` and `(i k).val + 1 < n` for
all `k : Fin d`. -/
@[expose] def IsGridInterior {d n : ℕ} (i : GridPoint d n) : Prop :=
  ∀ k : Fin d, 0 < (i k).val ∧ (i k).val + 1 < n

/-- Characterization of `PaperLib.NumericalAnalysis.IsGridInterior`. -/
theorem isGridInterior_iff {d n : ℕ} {i : GridPoint d n} :
    IsGridInterior i ↔ ∀ k : Fin d, 0 < (i k).val ∧ (i k).val + 1 < n := Iff.rfl

/-- Decidability of `IsGridInterior`. -/
instance instDecidablePredIsGridInterior {d n : ℕ} :
    DecidablePred (IsGridInterior (d := d) (n := n)) :=
  fun _ ↦ decidable_of_iff _ isGridInterior_iff.symm

/-- A grid point `i : GridPoint d n` lies on the discrete boundary if it is not interior. -/
@[expose] def IsGridBoundary {d n : ℕ} (i : GridPoint d n) : Prop := ¬ IsGridInterior i

/-- Characterization of `PaperLib.NumericalAnalysis.IsGridBoundary`. -/
theorem isGridBoundary_iff {d n : ℕ} {i : GridPoint d n} :
    IsGridBoundary i ↔ ¬ IsGridInterior i := Iff.rfl

/-- Coordinatewise characterization of `IsGridBoundary`: some coordinate hits `0` or `n - 1`. -/
theorem isGridBoundary_iff_exists {d n : ℕ} {i : GridPoint d n} :
    IsGridBoundary i ↔ ∃ k : Fin d, (i k).val = 0 ∨ (i k).val + 1 = n := by
  rw [isGridBoundary_iff, isGridInterior_iff]; push Not
  exact exists_congr fun k ↦ by have hk := (i k).isLt; omega

/-- Subtype of interior grid points in `GridPoint d n`. -/
abbrev GridInterior (d n : ℕ) : Type := {i : GridPoint d n // IsGridInterior i}

/-- Coordinate-shift bijection between `GridInterior d n` and `Fin d → Fin (n - 2)` for `2 ≤ n`. -/
def gridInteriorEquiv (d n : ℕ) (hn : 2 ≤ n) : GridInterior d n ≃ (Fin d → Fin (n - 2)) where
  toFun i k := ⟨(i.1 k).val - 1, by have h := i.2 k; omega⟩
  invFun j :=
    ⟨fun k ↦ ⟨(j k).val + 1, by have h := (j k).isLt; omega⟩,
      fun k ↦ by dsimp only; have h := (j k).isLt; exact ⟨by omega, by omega⟩⟩
  left_inv i := by ext k; have h := (i.2 k).1; simp only; omega
  right_inv j := by ext k; simp only [Nat.add_sub_cancel]

/-- Coordinate formula for the forward map of `gridInteriorEquiv`. -/
@[simp] theorem gridInteriorEquiv_apply {d n : ℕ} (hn : 2 ≤ n) (i : GridInterior d n)
    (k : Fin d) : (gridInteriorEquiv d n hn i k).val = (i.1 k).val - 1 := by rfl

/-- Coordinate formula for the inverse map of `gridInteriorEquiv`. -/
@[simp] theorem gridInteriorEquiv_symm_apply {d n : ℕ} (hn : 2 ≤ n) (j : Fin d → Fin (n - 2))
    (k : Fin d) : (((gridInteriorEquiv d n hn).symm j).1 k).val = (j k).val + 1 := by rfl

/-- Total number of points on `GridPoint d n` is `n ^ d`. -/
theorem card_gridPoint (d n : ℕ) : Fintype.card (GridPoint d n) = n ^ d := by
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- Exact cardinality of `GridInterior d n` when `2 ≤ n`: `(n - 2) ^ d`. -/
theorem card_gridInterior (d n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (GridInterior d n) = (n - 2) ^ d := by
  simp only [Fintype.card_congr (gridInteriorEquiv d n hn), Fintype.card_fun, Fintype.card_fin]

/-- When `d = 0`, `GridInterior 0 n` has cardinality `1` for every `n : ℕ`. -/
theorem card_gridInterior_zero_dim (n : ℕ) : Fintype.card (GridInterior 0 n) = 1 := by
  have hunique : Unique (GridInterior 0 n) :=
    { default := ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
      uniq := fun _ ↦ Subtype.ext (funext fun k ↦ Fin.elim0 k) }
  exact Fintype.card_unique

/-- Exact interior cardinality for site-centered grids `2 * m - 1` (`2 ≤ m`): `(2 * m - 3) ^ d`. -/
theorem card_gridInterior_siteCentered (d m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (GridInterior d (2 * m - 1)) = (2 * m - 3) ^ d := by
  rw [card_gridInterior d (2 * m - 1) (by omega), show 2 * m - 1 - 2 = 2 * m - 3 by omega]

/-- Exact interior cardinality for bond-centered grids `2 * m` (`1 ≤ m`): `(2 * m - 2) ^ d`. -/
theorem card_gridInterior_bondCentered (d m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (GridInterior d (2 * m)) = (2 * m - 2) ^ d :=
  card_gridInterior d (2 * m) (by omega)

/-- For `1 ≤ d` and `n ≤ 2`, the interior `GridInterior d n` is empty. -/
theorem isEmpty_gridInterior_of_le_two {d n : ℕ} (hd : 1 ≤ d) (hn : n ≤ 2) :
    IsEmpty (GridInterior d n) := ⟨fun i ↦ by have h := i.2 ⟨0, hd⟩; omega⟩

/-- For `3 ≤ n` (and any `d : ℕ`), `GridInterior d n` is nonempty. -/
theorem nonempty_gridInterior_of_three_le {d n : ℕ} (hn : 3 ≤ n) :
    Nonempty (GridInterior d n) :=
  ⟨⟨fun _ ↦ ⟨1, by omega⟩, fun _ ↦ by dsimp only; exact ⟨by omega, by omega⟩⟩⟩
end GridGeometry

/-! ### 2. Neighbor Steps and Discrete `d`-Dimensional Laplacian -/

section GridLaplacianOp
/-- Forward neighbor of an interior grid point `i` along coordinate `k` (`(i k).val + 1`). -/
def gridStepUp {d n : ℕ} (i : GridPoint d n) (hi : IsGridInterior i) (k : Fin d) :
    GridPoint d n := Function.update i k ⟨(i k).val + 1, (hi k).2⟩

/-- Evaluation of `gridStepUp` at the stepped coordinate `k`. -/
@[simp, grind =] theorem gridStepUp_apply_self {d n : ℕ} (i : GridPoint d n)
    (hi : IsGridInterior i) (k : Fin d) : gridStepUp i hi k k = ⟨(i k).val + 1, (hi k).2⟩ := by
  simp [gridStepUp]

/-- Evaluation of `gridStepUp` at a coordinate `r ≠ k`. -/
@[simp, grind =] theorem gridStepUp_apply_ne {d n : ℕ} (i : GridPoint d n)
    (hi : IsGridInterior i) {k r : Fin d} (hr : r ≠ k) : gridStepUp i hi k r = i r := by
  simp [gridStepUp, hr]

/-- Integer value of `gridStepUp i hi k k`. -/
theorem gridStepUp_val_self {d n : ℕ} (i : GridPoint d n) (hi : IsGridInterior i) (k : Fin d) :
    (gridStepUp i hi k k).val = (i k).val + 1 := by simp

/-- Backward neighbor of an interior grid point `i` along coordinate `k` (`(i k).val - 1`). -/
def gridStepDown {d n : ℕ} (i : GridPoint d n) (hi : IsGridInterior i) (k : Fin d) :
    GridPoint d n :=
  Function.update i k ⟨(i k).val - 1, lt_trans (Nat.sub_lt (hi k).1 Nat.one_pos) (i k).isLt⟩

/-- Evaluation of `gridStepDown` at the stepped coordinate `k`. -/
@[simp, grind =] theorem gridStepDown_apply_self {d n : ℕ} (i : GridPoint d n)
    (hi : IsGridInterior i) (k : Fin d) : gridStepDown i hi k k =
      ⟨(i k).val - 1, lt_trans (Nat.sub_lt (hi k).1 Nat.one_pos) (i k).isLt⟩ := by
  simp [gridStepDown]

/-- Evaluation of `gridStepDown` at a coordinate `r ≠ k`. -/
@[simp, grind =] theorem gridStepDown_apply_ne {d n : ℕ} (i : GridPoint d n)
    (hi : IsGridInterior i) {k r : Fin d} (hr : r ≠ k) : gridStepDown i hi k r = i r := by
  simp [gridStepDown, hr]

/-- Integer value of `gridStepDown i hi k k`. -/
theorem gridStepDown_val_self {d n : ℕ} (i : GridPoint d n) (hi : IsGridInterior i) (k : Fin d) :
    (gridStepDown i hi k k).val = (i k).val - 1 := by simp

/-- Discrete $d$-dimensional Laplacian on `GridPoint d n`: sums centered second differences over
`k : Fin d` on interior points and vanishes on boundary points. -/
def gridLaplacian {d n : ℕ} (u : GridPoint d n → ℝ) (i : GridPoint d n) : ℝ :=
  if hi : IsGridInterior i then
    ∑ k : Fin d, (u (gridStepUp i hi k) - 2 * u i + u (gridStepDown i hi k)) else 0

/-- Evaluation of `gridLaplacian` at an interior point. -/
theorem gridLaplacian_of_isGridInterior {d n : ℕ} (u : GridPoint d n → ℝ) {i : GridPoint d n}
    (hi : IsGridInterior i) :
    gridLaplacian u i = ∑ k : Fin d, (u (gridStepUp i hi k) - 2 * u i + u (gridStepDown i hi k)) :=
  by rw [gridLaplacian, dite_eq_left_of_eq_true (eq_true hi)]

/-- `gridLaplacian` vanishes on boundary points. -/
@[simp, grind =] theorem gridLaplacian_of_isGridBoundary {d n : ℕ} (u : GridPoint d n → ℝ)
    {i : GridPoint d n} (hi : IsGridBoundary i) : gridLaplacian u i = 0 := by
  rw [gridLaplacian, dite_eq_right_of_eq_false (eq_false hi)]

/-- `gridLaplacian` vanishes on the zero function. -/
@[simp] theorem gridLaplacian_zero {d n : ℕ} (i : GridPoint d n) :
    gridLaplacian (0 : GridPoint d n → ℝ) i = 0 := by
  by_cases hi : IsGridInterior i
  · simp [gridLaplacian_of_isGridInterior _ hi]
  · simp [gridLaplacian_of_isGridBoundary _ hi]

/-- Additivity of `gridLaplacian`. -/
theorem gridLaplacian_add {d n : ℕ} (u v : GridPoint d n → ℝ) (i : GridPoint d n) :
    gridLaplacian (u + v) i = gridLaplacian u i + gridLaplacian v i := by
  by_cases hi : IsGridInterior i
  · simp only [gridLaplacian_of_isGridInterior _ hi, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [gridLaplacian_of_isGridBoundary _ hi]

/-- Scalar homogeneity of `gridLaplacian`. -/
theorem gridLaplacian_smul {d n : ℕ} (c : ℝ) (u : GridPoint d n → ℝ) (i : GridPoint d n) :
    gridLaplacian (c • u) i = c * gridLaplacian u i := by
  by_cases hi : IsGridInterior i
  · simp only [gridLaplacian_of_isGridInterior _ hi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [gridLaplacian_of_isGridBoundary _ hi]

/-- `gridLaplacian` annihilates constant functions at every grid point. -/
theorem gridLaplacian_const {d n : ℕ} (c : ℝ) (i : GridPoint d n) :
    gridLaplacian (fun _ ↦ c) i = 0 := by
  by_cases hi : IsGridInterior i
  · rw [gridLaplacian_of_isGridInterior _ hi]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  · simp [gridLaplacian_of_isGridBoundary _ hi]

/-- Explicit 1D (`d = 1`) three-point stencil formula for `gridLaplacian`. -/
theorem gridLaplacian_one_eq {n : ℕ} (u : GridPoint 1 n → ℝ) {i : GridPoint 1 n}
    (hi : IsGridInterior i) :
    gridLaplacian u i = u (gridStepUp i hi 0) - 2 * u i + u (gridStepDown i hi 0) := by
  rw [gridLaplacian_of_isGridInterior _ hi, Fin.sum_univ_one]

/-- Explicit 2D (`d = 2`) five-point stencil formula for `gridLaplacian`. -/
theorem gridLaplacian_two_eq {n : ℕ} (u : GridPoint 2 n → ℝ) {i : GridPoint 2 n}
    (hi : IsGridInterior i) :
    gridLaplacian u i = u (gridStepUp i hi 0) + u (gridStepDown i hi 0) +
      u (gridStepUp i hi 1) + u (gridStepDown i hi 1) - 4 * u i := by
  rw [gridLaplacian_of_isGridInterior _ hi, Fin.sum_univ_two]; ring
end GridLaplacianOp

/-! ### 3. Interior Dirichlet Laplacian Matrix, Green's Identity, and Connectivity -/

section DirichletMatrix
/-- Nearest-neighbor lattice adjacency on `GridInterior d n`. -/
def gridAdj {d n : ℕ} (a b : GridInterior d n) : Prop :=
  ∃ k : Fin d, ((a.1 k).val + 1 = (b.1 k).val ∨ (b.1 k).val + 1 = (a.1 k).val) ∧
    ∀ r : Fin d, r ≠ k → a.1 r = b.1 r

/-- Characterization of `PaperLib.NumericalAnalysis.gridAdj`. -/
theorem gridAdj_iff {d n : ℕ} {a b : GridInterior d n} :
    gridAdj a b ↔ ∃ k : Fin d,
      ((a.1 k).val + 1 = (b.1 k).val ∨ (b.1 k).val + 1 = (a.1 k).val) ∧
        ∀ r : Fin d, r ≠ k → a.1 r = b.1 r := Iff.rfl

/-- Decidability of `gridAdj`. -/
instance instDecidableRelGridAdj {d n : ℕ} : DecidableRel (gridAdj (d := d) (n := n)) :=
  fun _ _ ↦ decidable_of_iff _ gridAdj_iff.symm

/-- Symmetry of `gridAdj`. -/
theorem gridAdj.symm {d n : ℕ} {a b : GridInterior d n} (hab : gridAdj a b) : gridAdj b a :=
  let ⟨k, hstep, hother⟩ := hab; ⟨k, hstep.symm, fun r hr ↦ (hother r hr).symm⟩

/-- Symmetry equivalence for `gridAdj`. -/
theorem gridAdj_symm_iff {d n : ℕ} {a b : GridInterior d n} : gridAdj a b ↔ gridAdj b a :=
  ⟨gridAdj.symm, gridAdj.symm⟩

/-- Adjacent interior points are distinct. -/
theorem gridAdj.ne {d n : ℕ} {a b : GridInterior d n} (hab : gridAdj a b) : a ≠ b := by
  intro heq; subst heq; obtain ⟨k, hstep, _⟩ := hab; omega

/-- Characterization of interior adjacency in terms of `gridStepUp` and `gridStepDown`. -/
theorem gridAdj_iff_exists_gridStep {d n : ℕ} (a b : GridInterior d n) :
    gridAdj a b ↔ ∃ k : Fin d, b.1 = gridStepUp a.1 a.2 k ∨ b.1 = gridStepDown a.1 a.2 k := by
  constructor
  · rintro ⟨k, hstep | hstep, hother⟩
    · refine ⟨k, Or.inl (funext fun r ↦ ?_)⟩
      by_cases hr : r = k
      · subst hr; exact Fin.ext (by simp [hstep])
      · simp [hr, (hother r hr).symm]
    · refine ⟨k, Or.inr (funext fun r ↦ ?_)⟩
      by_cases hr : r = k
      · subst hr; exact Fin.ext (by simp; omega)
      · simp [hr, (hother r hr).symm]
  · rintro ⟨k, hb | hb⟩
    · refine ⟨k, Or.inl ?_, fun r hr ↦ ?_⟩
      · have h := congrArg (fun f ↦ (f k).val) hb; simp only [gridStepUp_val_self] at h; omega
      · have h := congrFun hb r; simp [hr] at h; exact h.symm
    · refine ⟨k, Or.inr ?_, fun r hr ↦ ?_⟩
      · have h := congrArg (fun f ↦ (f k).val) hb
        have ha := (a.2 k).1; simp only [gridStepDown_val_self] at h; omega
      · have h := congrFun hb r; simp [hr] at h; exact h.symm

/-- Interior Dirichlet Laplacian matrix on `GridInterior d n`: `-2 * d` on diagonal, `1` on
`gridAdj a b`, and `0` elsewhere. -/
def gridInteriorLaplacianMatrix (d n : ℕ) : Matrix (GridInterior d n) (GridInterior d n) ℝ :=
  Matrix.of fun a b ↦ if a = b then -2 * (d : ℝ) else if gridAdj a b then 1 else 0

/-- Entrywise formula for `PaperLib.NumericalAnalysis.gridInteriorLaplacianMatrix`. -/
@[simp, grind =] theorem gridInteriorLaplacianMatrix_apply (d n : ℕ) (a b : GridInterior d n) :
    gridInteriorLaplacianMatrix d n a b =
      if a = b then -2 * (d : ℝ) else if gridAdj a b then 1 else 0 := by rfl

/-- Zero-Dirichlet boundary extension of `v : GridInterior d n → ℝ` to `GridPoint d n → ℝ`. -/
def extendDirichletZero {d n : ℕ} (v : GridInterior d n → ℝ) (i : GridPoint d n) : ℝ :=
  if hi : IsGridInterior i then v ⟨i, hi⟩ else 0

/-- Evaluation of `extendDirichletZero` on an interior point. -/
@[simp, grind =] theorem extendDirichletZero_of_isGridInterior {d n : ℕ} (v : GridInterior d n → ℝ)
    {i : GridPoint d n} (hi : IsGridInterior i) : extendDirichletZero v i = v ⟨i, hi⟩ := by
  rw [extendDirichletZero, dite_eq_left_of_eq_true (eq_true hi)]

/-- Evaluation of `extendDirichletZero` on a boundary point. -/
@[simp, grind =] theorem extendDirichletZero_of_isGridBoundary {d n : ℕ} (v : GridInterior d n → ℝ)
    {i : GridPoint d n} (hi : IsGridBoundary i) : extendDirichletZero v i = 0 := by
  rw [extendDirichletZero, dite_eq_right_of_eq_false (eq_false hi)]

/-- Exact equivalence between matrix-vector multiplication by `gridInteriorLaplacianMatrix d n` and
the discrete grid Laplacian of `extendDirichletZero v`. -/
theorem gridInteriorLaplacianMatrix_mulVec_eq_gridLaplacian {d n : ℕ}
    (v : GridInterior d n → ℝ) (i : GridInterior d n) :
    (gridInteriorLaplacianMatrix d n *ᵥ v) i = gridLaplacian (extendDirichletZero v) i.1 := by
  let stepPt : Fin d × Bool → GridPoint d n := fun p ↦
    if p.2 then gridStepUp i.1 i.2 p.1 else gridStepDown i.1 i.2 p.1
  have hstepPt_inj : Function.Injective stepPt := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ hEq
    have hv := congrArg (fun f : GridPoint d n ↦ (f k₁).val) hEq
    have ha := (i.2 k₁).1
    by_cases hk : k₁ = k₂
    · subst hk; cases b₁ <;> cases b₂
      · rfl
      · simp only [stepPt, Bool.false_eq_true, ↓reduceIte, gridStepDown_apply_self,
          gridStepUp_apply_self, Fin.val_mk] at hv; omega
      · simp only [stepPt, Bool.false_eq_true, ↓reduceIte, gridStepDown_apply_self,
          gridStepUp_apply_self, Fin.val_mk] at hv; omega
      · rfl
    · exfalso; cases b₁ <;> cases b₂ <;> simp [stepPt, hk] at hv <;> omega
  have hrow : ∀ j : GridInterior d n, gridInteriorLaplacianMatrix d n i j * v j =
      (if i = j then -2 * (d : ℝ) * v i else 0) +
        (if gridAdj i j then extendDirichletZero v j.1 else 0) := fun j ↦ by
    by_cases hij : i = j
    · subst hij; have hnot : ¬ gridAdj i i := fun h ↦ h.ne rfl; simp [hnot]
    · by_cases hadj : gridAdj i j <;> simp [hij, hadj, j.2]
  rw [Matrix.mulVec, dotProduct]; simp_rw [hrow, Finset.sum_add_distrib]
  have hdiag : (∑ j : GridInterior d n, if i = j then -2 * (d : ℝ) * v i else 0) =
      -2 * (d : ℝ) * v i := by simp
  have hoff : (∑ j : GridInterior d n, if gridAdj i j then extendDirichletZero v j.1 else 0) =
      ∑ p : Fin d × Bool, extendDirichletZero v (stepPt p) := by
    have hsplit : ∀ p, extendDirichletZero v (stepPt p) =
        if IsGridInterior (stepPt p) then extendDirichletZero v (stepPt p) else 0 := fun p ↦ by
      by_cases hp : IsGridInterior (stepPt p)
      · simp [hp]
      · simp only [hp, ↓reduceIte]; exact extendDirichletZero_of_isGridBoundary v hp
    rw [Finset.sum_congr rfl fun p _ ↦ hsplit p, ← Finset.sum_filter, ← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun p hp ↦ ⟨stepPt p, (Finset.mem_filter.mp hp).2⟩)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (gridAdj_iff_exists_gridStep i _).mpr
        ⟨p.1, by rcases p with ⟨k, _ | _⟩ <;> simp [stepPt]⟩⟩)
      (fun _ _ _ _ hEq ↦ hstepPt_inj (congrArg Subtype.val hEq))
      (fun j hj ↦ by
        obtain ⟨k, hk | hk⟩ := (gridAdj_iff_exists_gridStep i j).mp (Finset.mem_filter.mp hj).2
        · exact ⟨(k, true), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [stepPt, hk] using j.2⟩, Subtype.ext hk.symm⟩
        · exact ⟨(k, false), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [stepPt, hk] using j.2⟩, Subtype.ext hk.symm⟩)
      (fun _ _ ↦ rfl)
  rw [hdiag, hoff, Fintype.sum_prod_type, gridLaplacian_of_isGridInterior _ i.2]
  simp only [Fintype.sum_bool, stepPt, ↓reduceIte, extendDirichletZero_of_isGridInterior _ i.2]
  have hdiag_sum : -2 * (d : ℝ) * v i = ∑ _k : Fin d, (-2 * v i) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hdiag_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Symmetry of `gridInteriorLaplacianMatrix d n`. -/
theorem isSymm_gridInteriorLaplacianMatrix (d n : ℕ) : (gridInteriorLaplacianMatrix d n).IsSymm :=
  Matrix.IsSymm.ext fun a b ↦ by
    simp only [gridInteriorLaplacianMatrix_apply, eq_comm (a := b) (b := a), gridAdj_symm_iff]

private lemma sum_ite_of_isGridInterior_imp {d n : ℕ} {P : GridPoint d n → Prop} [DecidablePred P]
    (f : GridPoint d n → ℝ) (hP : ∀ x, IsGridInterior x → P x)
    (hf : ∀ x, ¬ IsGridInterior x → f x = 0) :
    (∑ x : GridPoint d n, if P x then f x else 0) = ∑ i : GridInterior d n, f i.1 := by
  have heq : (∑ x : GridPoint d n, if P x then f x else 0) =
      ∑ x : GridPoint d n, if IsGridInterior x then f x else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : IsGridInterior x <;> simp [hx, hP, hf]
  rw [heq, ← Finset.sum_filter]
  exact Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_forwardDiff_sq_eq {d n : ℕ} (v : GridInterior d n → ℝ) (k : Fin d) :
    (∑ x : GridPoint d n,
      if hx : (x k).val + 1 < n then
        (extendDirichletZero v (Function.update x k ⟨(x k).val + 1, hx⟩) -
          extendDirichletZero v x) ^ 2
      else 0) =
      -∑ i : GridInterior d n,
        v i * (extendDirichletZero v (gridStepUp i.1 i.2 k) - 2 * v i +
          extendDirichletZero v (gridStepDown i.1 i.2 k)) := by
  let u := extendDirichletZero v
  let stepF : GridPoint d n → GridPoint d n := fun x ↦
    if hx : (x k).val + 1 < n then Function.update x k ⟨(x k).val + 1, hx⟩ else x
  let stepB : GridPoint d n → GridPoint d n := fun y ↦
    if hy : 0 < (y k).val then
      Function.update y k ⟨(y k).val - 1, lt_trans (Nat.sub_lt hy Nat.one_pos) (y k).isLt⟩ else y
  have hstep_inv : ∀ x, (x k).val + 1 < n → 0 < ((stepF x) k).val ∧ stepB (stepF x) = x :=
    fun x hx ↦ by
      have hval : (stepF x k).val = (x k).val + 1 := by simp [stepF, hx]
      refine ⟨by omega, ?_⟩; ext r; by_cases hr : r = k <;> simp [stepB, stepF, hx, hr]
  have hstepB_inv : ∀ y, 0 < (y k).val → (stepB y k).val + 1 < n ∧ stepF (stepB y) = y :=
    fun y hy ↦ by
      have hval : (stepB y k).val = (y k).val - 1 := by simp [stepB, hy]
      have hlt : (stepB y k).val + 1 < n := by have := (y k).isLt; omega
      refine ⟨hlt, ?_⟩; ext r; by_cases hr : r = k
      · subst r; have hsf : stepF (stepB y) k = ⟨(stepB y k).val + 1, hlt⟩ := by
          simp only [stepF, hlt, ↓reduceDIte, Function.update_self]
        rw [hsf]; simp only [hval]; omega
      · have hsf : stepF (stepB y) r = stepB y r := by
          simp only [stepF, hlt, ↓reduceDIte, Function.update_of_ne hr]
        rw [hsf]; simp only [stepB, hy, ↓reduceDIte, Function.update_of_ne hr]
  have hshift : ∀ g : GridPoint d n → ℝ,
      (∑ x, if (x k).val + 1 < n then g (stepF x) else 0) =
        ∑ y, if 0 < (y k).val then g y else 0 := fun g ↦ by
    simp_rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ stepF x)
      (fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hstep_inv x (Finset.mem_filter.mp hx).2).1⟩)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        rw [← (hstep_inv x₁ (Finset.mem_filter.mp hx₁).2).2,
          ← (hstep_inv x₂ (Finset.mem_filter.mp hx₂).2).2, hEq])
      (fun y hy ↦ ⟨stepB y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hstepB_inv y (Finset.mem_filter.mp hy).2).1⟩,
        (hstepB_inv y (Finset.mem_filter.mp hy).2).2⟩) (fun _ _ ↦ rfl)
  have hu_bdy : ∀ x, ¬ IsGridInterior x → u x = 0 := fun x hx ↦
    extendDirichletZero_of_isGridBoundary v hx
  have h1 : (∑ x, if (x k).val + 1 < n then u (stepF x) ^ 2 else 0) =
      ∑ i : GridInterior d n, v i ^ 2 := by
    rw [hshift (fun y ↦ u y ^ 2), sum_ite_of_isGridInterior_imp _ (fun y hy ↦ (hy k).1)
      (fun y hy ↦ by simp [hu_bdy y hy])]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, i.2]
  have h2 : (∑ x, if (x k).val + 1 < n then u x ^ 2 else 0) = ∑ i : GridInterior d n, v i ^ 2 := by
    rw [sum_ite_of_isGridInterior_imp (fun x ↦ u x ^ 2) (fun x hx ↦ (hx k).2)
      (fun x hx ↦ by simp [hu_bdy x hx])]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [u, i.2]
  have h3 : (∑ x, if (x k).val + 1 < n then u (stepF x) * u x else 0) =
      ∑ i : GridInterior d n, u (gridStepUp i.1 i.2 k) * v i := by
    rw [sum_ite_of_isGridInterior_imp (fun x ↦ u (stepF x) * u x) (fun x hx ↦ (hx k).2)
      (fun x hx ↦ by simp [hu_bdy x hx])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hst : stepF i.1 = gridStepUp i.1 i.2 k := by simp [stepF, (i.2 k).2, gridStepUp]
      simp [u, i.2, hst]
  have h4 : (∑ x, if (x k).val + 1 < n then u (stepF x) * u x else 0) =
      ∑ i : GridInterior d n, v i * u (gridStepDown i.1 i.2 k) := by
    have heq : (∑ x, if (x k).val + 1 < n then u (stepF x) * u x else 0) =
        ∑ x, if (x k).val + 1 < n then u (stepF x) * u (stepB (stepF x)) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by
        split_ifs with hx
        · rw [(hstep_inv x hx).2]
        · rfl
    rw [heq, hshift (fun y ↦ u y * u (stepB y)), sum_ite_of_isGridInterior_imp _
      (fun y hy ↦ (hy k).1) (fun y hy ↦ by simp [hu_bdy y hy])]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hst : stepB i.1 = gridStepDown i.1 i.2 k := by simp [stepB, (i.2 k).1, gridStepDown]
      simp [u, i.2, hst]
  have hterm : ∀ x : GridPoint d n,
      (if hx : (x k).val + 1 < n then
        (u (Function.update x k ⟨(x k).val + 1, hx⟩) - u x) ^ 2 else 0) =
        (if (x k).val + 1 < n then u (stepF x) ^ 2 else 0) +
          (if (x k).val + 1 < n then u x ^ 2 else 0) -
          (if (x k).val + 1 < n then u (stepF x) * u x else 0) -
          (if (x k).val + 1 < n then u (stepF x) * u x else 0) := fun x ↦ by
    by_cases hx : (x k).val + 1 < n
    · simp only [hx, ↓reduceDIte, ↓reduceIte, stepF]; ring
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hrhs : ∀ i : GridInterior d n,
      -(v i * (extendDirichletZero v (gridStepUp i.1 i.2 k) - 2 * v i +
          extendDirichletZero v (gridStepDown i.1 i.2 k))) =
        v i ^ 2 + v i ^ 2 - extendDirichletZero v (gridStepUp i.1 i.2 k) * v i -
          v i * extendDirichletZero v (gridStepDown i.1 i.2 k) := fun i ↦ by ring
  rw [h1, h2]; nth_rw 1 [h3]; rw [h4, ← Finset.sum_neg_distrib]
  dsimp only [u]; simp_rw [hrhs, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Discrete Green's identity for the interior Dirichlet Laplacian matrix:
`-(v ⬝ᵥ (gridInteriorLaplacianMatrix d n *ᵥ v))` equals the sum of squared forward differences
of `extendDirichletZero v` over all grid edges. -/
theorem neg_dotProduct_gridInteriorLaplacianMatrix_mulVec {d n : ℕ} (v : GridInterior d n → ℝ) :
    -(v ⬝ᵥ (gridInteriorLaplacianMatrix d n *ᵥ v)) =
      ∑ k : Fin d, ∑ x : GridPoint d n, if hx : (x k).val + 1 < n then
        (extendDirichletZero v (Function.update x k ⟨(x k).val + 1, hx⟩) -
          extendDirichletZero v x) ^ 2 else 0 := by
  simp_rw [sum_forwardDiff_sq_eq v, Finset.sum_neg_distrib]
  refine congrArg Neg.neg ?_; rw [dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gridInteriorLaplacianMatrix_mulVec_eq_gridLaplacian v i,
    gridLaplacian_of_isGridInterior _ i.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [extendDirichletZero_of_isGridInterior v i.2]

/-- `-(gridInteriorLaplacianMatrix d n)` is positive semidefinite for all `d n : ℕ`. -/
theorem posSemidef_neg_gridInteriorLaplacianMatrix (d n : ℕ) :
    (-gridInteriorLaplacianMatrix d n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_gridInteriorLaplacianMatrix d n).neg
    fun v ↦ ?_
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
    neg_dotProduct_gridInteriorLaplacianMatrix_mulVec]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl

private lemma eq_zero_of_diff_eq_zero_along {d n : ℕ} {u : GridPoint d n → ℝ}
    (hu_bdy : ∀ y, ¬ IsGridInterior y → u y = 0) (k : Fin d)
    (hstep : ∀ y (hy : (y k).val + 1 < n),
      u (Function.update y k ⟨(y k).val + 1, hy⟩) - u y = 0) : ∀ x : GridPoint d n, u x = 0 := by
  intro x
  have hwalk : ∀ (m : ℕ) (hm : m < n), u (Function.update x k ⟨m, hm⟩) = 0 := by
    intro m; induction m with
    | zero => intro hm; exact hu_bdy _ fun hint ↦ by have h0 := (hint k).1; simp at h0
    | succ m ih =>
      intro hm; have hm_lt : m < n := Nat.lt_of_succ_lt hm
      let y := Function.update x k ⟨m, hm_lt⟩
      have hy : (y k).val + 1 < n := by simp only [y, Function.update_self, Fin.val_mk]; exact hm
      have hdiff := hstep y hy
      have hy_upd : Function.update y k ⟨(y k).val + 1, hy⟩ = Function.update x k ⟨m + 1, hm⟩ := by
        ext r; by_cases hr : r = k <;> [subst hr; skip] <;> simp [y, *]
      rw [hy_upd] at hdiff; linarith [ih hm_lt]
  have hx_upd : Function.update x k ⟨(x k).val, (x k).isLt⟩ = x := by
    ext r; by_cases hr : r = k <;> [subst hr; skip] <;> simp [*]
  rw [← hx_upd]; exact hwalk (x k).val (x k).isLt

/-- For every `d ≥ 1` and every `n : ℕ`, `-(gridInteriorLaplacianMatrix d n)` is strictly
positive definite. -/
theorem posDef_neg_gridInteriorLaplacianMatrix {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (-gridInteriorLaplacianMatrix d n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_gridInteriorLaplacianMatrix d n).neg
    fun v hv ↦ ?_
  rcases (posSemidef_neg_gridInteriorLaplacianMatrix d n).dotProduct_mulVec_nonneg v |>.lt_or_eq
    with hpos | hzero
  · exact hpos
  · exfalso; apply hv
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      neg_dotProduct_gridInteriorLaplacianMatrix_mulVec] at hzero
    have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun x _ ↦ by
      split_ifs <;> positivity).mp hzero.symm
    let k₀ : Fin d := ⟨0, hd⟩
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
      split_ifs <;> positivity).mp (hsum_zero k₀ (Finset.mem_univ k₀))
    have hstep : ∀ x (hx : (x k₀).val + 1 < n),
        extendDirichletZero v (Function.update x k₀ ⟨(x k₀).val + 1, hx⟩) -
          extendDirichletZero v x = 0 := fun x hx ↦ by
      have hsq := hterm_zero x (Finset.mem_univ x)
      rw [dite_eq_left_of_eq_true (eq_true hx)] at hsq; exact sq_eq_zero_iff.mp hsq
    have hall := eq_zero_of_diff_eq_zero_along
      (fun y hy ↦ extendDirichletZero_of_isGridBoundary v hy) k₀ hstep
    ext i; simpa [extendDirichletZero_of_isGridInterior v i.2] using hall i.1

/-- Sharpness of `d ≥ 1`: when `d = 0`, `GridInterior 0 n` has one element and
`-(gridInteriorLaplacianMatrix 0 n) = 0` is not positive definite. -/
theorem not_posDef_neg_gridInteriorLaplacianMatrix_zero (n : ℕ) :
    ¬ (-gridInteriorLaplacianMatrix 0 n).PosDef := by
  intro hpos; let i₀ : GridInterior 0 n := ⟨Fin.elim0, fun k ↦ Fin.elim0 k⟩
  have h1 : (1 : GridInterior 0 n → ℝ) ≠ 0 := fun h ↦ by have h0 := congrFun h i₀; simp at h0
  have hlt := hpos.dotProduct_mulVec_pos h1
  have hmat : (-gridInteriorLaplacianMatrix 0 n) = 0 := by
    ext a b
    simp only [Matrix.neg_apply, gridInteriorLaplacianMatrix_apply, Nat.cast_zero, mul_zero,
      Matrix.zero_apply]
    split_ifs with h1 h2
    · exact neg_zero
    · exact Fin.elim0 (Classical.choose h2)
    · exact neg_zero
  rw [hmat, Matrix.zero_mulVec, dotProduct_zero] at hlt; exact lt_irrefl 0 hlt

/-- For `d ≥ 1`, `gridInteriorLaplacianMatrix d n` is a unit (invertible). -/
theorem isUnit_gridInteriorLaplacianMatrix {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    IsUnit (gridInteriorLaplacianMatrix d n) := by
  simpa using (posDef_neg_gridInteriorLaplacianMatrix hd n).isUnit.neg

private lemma isGridInterior_update {d n : ℕ} {i : GridPoint d n} (hi : IsGridInterior i)
    (k : Fin d) {t : Fin n} (ht : 0 < t.val ∧ t.val + 1 < n) :
    IsGridInterior (Function.update i k t) := fun r ↦ by
  by_cases hr : r = k
  · subst hr; simp [ht]
  · simp [hr, hi r]

private lemma gridAdj_reflTransGen_coord_le {d n : ℕ} (p : GridInterior d n) (k : Fin d)
    (t : Fin n) (ht : 0 < t.val ∧ t.val + 1 < n) (hle : (p.1 k).val ≤ t.val) :
    Relation.ReflTransGen (fun x y : GridInterior d n ↦ x ≠ y ∧ gridAdj x y) p
      ⟨Function.update p.1 k t, isGridInterior_update p.2 k ht⟩ := by
  have hwalk : ∀ (m : ℕ) (q : GridInterior d n), (q.1 k).val + m = t.val →
      Relation.ReflTransGen (fun x y : GridInterior d n ↦ x ≠ y ∧ gridAdj x y) q
        ⟨Function.update q.1 k t, isGridInterior_update q.2 k ht⟩ := by
    intro m; induction m with
    | zero =>
      intro q hm; have hqt : q.1 k = t := Fin.ext (by omega)
      have hEq : q = ⟨Function.update q.1 k t, isGridInterior_update q.2 k ht⟩ := by
        ext r; by_cases hr : r = k
        · subst hr; simp [hqt]
        · simp [hr]
      rw [← hEq]
    | succ m ih =>
      intro q hm
      let q' : GridInterior d n := ⟨gridStepUp q.1 q.2 k, isGridInterior_update q.2 k
        ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
      have hadj : q ≠ q' ∧ gridAdj q q' := by
        refine ⟨fun heq ↦ ?_, (gridAdj_iff_exists_gridStep q q').mpr ⟨k, Or.inl rfl⟩⟩
        have h0 := congrArg (fun z : GridInterior d n ↦ (z.1 k).val) heq; simp [q'] at h0
      have htail := ih q' (by simp [q']; omega)
      have hsub : (⟨Function.update q'.1 k t, isGridInterior_update q'.2 k ht⟩ : GridInterior d n) =
          ⟨Function.update q.1 k t, isGridInterior_update q.2 k ht⟩ := Subtype.ext (by
        ext r; by_cases hr : r = k <;> [subst hr; skip] <;> simp [q', *])
      rw [hsub] at htail; exact Relation.ReflTransGen.head hadj htail
  exact hwalk (t.val - (p.1 k).val) p (by omega)

private lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hR : ∀ x y, R x y → R y x) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

private lemma gridAdj_reflTransGen_coord {d n : ℕ} (p : GridInterior d n) (k : Fin d)
    (t : Fin n) (ht : 0 < t.val ∧ t.val + 1 < n) :
    Relation.ReflTransGen (fun x y : GridInterior d n ↦ x ≠ y ∧ gridAdj x y) p
      ⟨Function.update p.1 k t, isGridInterior_update p.2 k ht⟩ := by
  rcases le_total (p.1 k).val t.val with hle | hle
  · exact gridAdj_reflTransGen_coord_le p k t ht hle
  · let q : GridInterior d n := ⟨Function.update p.1 k t, isGridInterior_update p.2 k ht⟩
    have hback := gridAdj_reflTransGen_coord_le q k (p.1 k) (p.2 k) (by simp [q, hle])
    have hEq : (⟨Function.update q.1 k (p.1 k), isGridInterior_update q.2 k (p.2 k)⟩ :
        GridInterior d n) = p := by
      ext r; by_cases hr : r = k
      · rw [hr]; simp
      · simp [q, hr]
    rw [hEq] at hback; exact reflTransGen_symm (fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩) hback

/-- Connectivity of the interior grid graph: any two interior grid points `a b : GridInterior d n`
are connected by a finite path of nearest-neighbor interior steps. -/
theorem gridAdj_reflTransGen (d n : ℕ) (a b : GridInterior d n) :
    Relation.ReflTransGen (fun x y : GridInterior d n ↦ x ≠ y ∧ gridAdj x y) a b := by
  let mix : ℕ → GridInterior d n := fun m ↦
    ⟨fun r ↦ if r.val < m then b.1 r else a.1 r, fun r ↦ by
      dsimp only; split_ifs <;> [exact b.2 r; exact a.2 r]⟩
  have hprefix : ∀ m : ℕ, m ≤ d →
      Relation.ReflTransGen (fun x y : GridInterior d n ↦ x ≠ y ∧ gridAdj x y) a (mix m) := by
    intro m; induction m with
    | zero => intro _; have h0 : mix 0 = a := by ext r; simp [mix]
              rw [h0]
    | succ m ih =>
      intro hm; let k : Fin d := ⟨m, hm⟩
      have hstep := gridAdj_reflTransGen_coord (mix m) k (b.1 k) (b.2 k)
      have hm1 : (⟨Function.update (mix m).1 k (b.1 k),
          isGridInterior_update (mix m).2 k (b.2 k)⟩ : GridInterior d n) = mix (m + 1) := by
        ext r; by_cases hr : r = k
        · subst hr; simp [mix, k]
        · have hrval : r.val ≠ m := fun h ↦ hr (Fin.ext h)
          simp only [Function.update_of_ne hr, mix]; split_ifs <;> first | rfl | omega
      rw [hm1] at hstep; exact Relation.ReflTransGen.trans (ih (Nat.le_of_succ_le hm)) hstep
  have hd : mix d = b := by ext r; simp [mix, r.isLt]
  rw [← hd]; exact hprefix d le_rfl

/-- Metzler (off-diagonal nonnegativity) property of `c • gridInteriorLaplacianMatrix d n +
Matrix.diagonal q` whenever `0 ≤ c`. -/
theorem offDiag_nonneg_smul_gridInteriorLaplacianMatrix_add_diagonal {d n : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (q : GridInterior d n → ℝ) (a b : GridInterior d n) (hab : a ≠ b) :
    0 ≤ (c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q) a b := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hab,
    add_zero, gridInteriorLaplacianMatrix_apply, hab, ↓reduceIte]
  split_ifs <;> first | exact mul_nonneg hc zero_le_one | exact mul_nonneg hc le_rfl

/-- Off-diagonal positivity of `c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q` along
grid edges when `0 < c`, yielding strong connectivity of the positive-entry directed graph. -/
theorem reflTransGen_smul_gridInteriorLaplacianMatrix_add_diagonal {d n : ℕ} {c : ℝ}
    (hc : 0 < c) (q : GridInterior d n → ℝ) (a b : GridInterior d n) :
    Relation.ReflTransGen (fun x y : GridInterior d n ↦
      x ≠ y ∧ 0 < (c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q) x y) a b := by
  refine Relation.ReflTransGen.mono (fun x y ⟨hxy, hadj⟩ ↦ ⟨hxy, ?_⟩) _ _
    (gridAdj_reflTransGen d n a b)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_ne _ hxy,
    add_zero, gridInteriorLaplacianMatrix_apply, hxy, ↓reduceIte, hadj, mul_one]
  exact hc

/-- Absence of disconnecting cuts for `c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q`
(`0 < c`). -/
theorem no_disconnecting_cut_smul_gridInteriorLaplacianMatrix_add_diagonal {d n : ℕ} {c : ℝ}
    (hc : 0 < c) (q : GridInterior d n → ℝ) (s : Set (GridInterior d n))
    (hs_ne : s.Nonempty) (hs_univ : s ≠ Set.univ) :
    ¬ ∀ a ∈ s, ∀ b ∉ s, (c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q) a b = 0 :=
  (Matrix.forall_reflTransGen_ne_and_pos_iff _
    (offDiag_nonneg_smul_gridInteriorLaplacianMatrix_add_diagonal hc.le q)).mp
    (reflTransGen_smul_gridInteriorLaplacianMatrix_add_diagonal hc q) s hs_ne hs_univ

/-- Weighted maximum-principle uniqueness for positive kernel vectors of
`c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q` (`0 < c`). -/
theorem eq_smul_of_smul_gridInteriorLaplacianMatrix_add_diagonal_mulVec_eq_zero {d n : ℕ} {c : ℝ}
    (hc : 0 < c) (q : GridInterior d n → ℝ) (m x : GridInterior d n → ℝ)
    (hm : ∀ i, 0 < m i)
    (hAm : (c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q) *ᵥ m = 0)
    (hAx : (c • gridInteriorLaplacianMatrix d n + Matrix.diagonal q) *ᵥ x = 0) :
    ∃ r : ℝ, x = r • m :=
  Matrix.eq_smul_of_mulVec_eq_zero _
    (offDiag_nonneg_smul_gridInteriorLaplacianMatrix_add_diagonal hc.le q)
    (reflTransGen_smul_gridInteriorLaplacianMatrix_add_diagonal hc q) m x hm hAm hAx

end DirichletMatrix

/-! ### 4. Multiplicative Trigonometric Boundary Mask and Universal Interior Representability -/

section TrigBoundaryMask

/-- Multiplicative trigonometric boundary mask `∏ k : Fin d, Real.sin (Real.pi * x k)` on
`Fin d → ℝ`, vanishing on the boundary of `[0, 1]^d` and strictly positive on `(0, 1)^d`. -/
noncomputable def trigBoundaryMask {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, Real.sin (Real.pi * x k)

/-- Evaluation formula for `PaperLib.NumericalAnalysis.trigBoundaryMask`. -/
theorem trigBoundaryMask_apply {d : ℕ} (x : Fin d → ℝ) :
    trigBoundaryMask x = ∏ k : Fin d, Real.sin (Real.pi * x k) := by rfl

/-- When `d = 0`, the empty product gives `trigBoundaryMask x = 1`. -/
@[simp] theorem trigBoundaryMask_zero_dim (x : Fin 0 → ℝ) : trigBoundaryMask x = 1 := by
  simp [trigBoundaryMask_apply]

/-- `trigBoundaryMask` is `ContDiff ℝ ⊤` (real-analytic, hence `C^∞`) on `Fin d → ℝ`. -/
@[fun_prop] theorem contDiff_trigBoundaryMask {d : ℕ} : ContDiff ℝ ⊤ (trigBoundaryMask (d := d)) :=
  contDiff_prod fun _ _ ↦ by fun_prop

/-- Nonnegativity of `trigBoundaryMask x` on `[0, 1]^d`. -/
theorem trigBoundaryMask_nonneg_of_mem_Icc {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ trigBoundaryMask x :=
  Finset.prod_nonneg fun k _ ↦ Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (hx k).1) (by nlinarith [(hx k).2, Real.pi_pos])

/-- Exact zero-locus characterization of `trigBoundaryMask` on `[0, 1]^d`. -/
theorem trigBoundaryMask_eq_zero_iff_of_mem_Icc {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) :
    trigBoundaryMask x = 0 ↔ ∃ k : Fin d, x k = 0 ∨ x k = 1 := by
  rw [trigBoundaryMask_apply, Finset.prod_eq_zero_iff]
  refine exists_congr fun k ↦ ?_; simp only [Finset.mem_univ, true_and]
  constructor
  · intro hsin
    rcases (hx k).1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · rcases (hx k).2.eq_or_lt with h1 | h1
      · exact Or.inr h1
      · exfalso; exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
          (by nlinarith [Real.pi_pos])).ne' hsin
  · rintro (hk0 | hk1)
    · rw [hk0, mul_zero, Real.sin_zero]
    · rw [hk1, mul_one, Real.sin_pi]

/-- Positivity of `trigBoundaryMask` on `(0, 1)^d`. -/
theorem trigBoundaryMask_pos_of_mem_Ioo {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, x k ∈ Set.Ioo (0 : ℝ) 1) : 0 < trigBoundaryMask x :=
  Finset.prod_pos fun k _ ↦ Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (hx k).1) (by nlinarith [(hx k).2, Real.pi_pos])

/-- Exact positivity characterization of `trigBoundaryMask` on `[0, 1]^d`. -/
theorem trigBoundaryMask_pos_iff_of_mem_Icc {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, x k ∈ Set.Icc (0 : ℝ) 1) :
    0 < trigBoundaryMask x ↔ ∀ k : Fin d, x k ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · intro hpos k
    have hnot : ¬ (x k = 0 ∨ x k = 1) := fun h ↦
      hpos.ne' ((trigBoundaryMask_eq_zero_iff_of_mem_Icc hx).mpr ⟨k, h⟩)
    push Not at hnot
    exact ⟨lt_of_le_of_ne (hx k).1 (Ne.symm hnot.1), lt_of_le_of_ne (hx k).2 hnot.2⟩
  · exact trigBoundaryMask_pos_of_mem_Ioo

/-- Integer degeneration: if `1 ≤ d` and every coordinate of `x` is an integer, then
`trigBoundaryMask x = 0`. -/
theorem trigBoundaryMask_eq_zero_of_forall_int {d : ℕ} (hd : 1 ≤ d) {x : Fin d → ℝ}
    (hx : ∀ k : Fin d, ∃ m : ℤ, x k = (m : ℝ)) : trigBoundaryMask x = 0 := by
  let k₀ : Fin d := ⟨0, hd⟩; obtain ⟨m, hm⟩ := hx k₀; rw [trigBoundaryMask_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_; rw [hm, mul_comm, Real.sin_int_mul_pi]

/-- Sharpness of `1 ≤ d` for integer degeneration: when `d = 0`, `trigBoundaryMask x = 1 ≠ 0`. -/
theorem trigBoundaryMask_zero_dim_ne_zero (x : Fin 0 → ℝ) : trigBoundaryMask x ≠ 0 := by simp

/-- Normalized coordinate `(i.val : ℝ) / ((n : ℝ) - 1)` in `[0, 1]` for `2 ≤ n`. -/
noncomputable def normalizeIndex {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / ((n : ℝ) - 1)

/-- Coordinate formula `normalizeIndex i = (i.val : ℝ) / ((n : ℝ) - 1)`. -/
theorem normalizeIndex_eq {n : ℕ} (i : Fin n) :
    normalizeIndex i = (i.val : ℝ) / ((n : ℝ) - 1) := by rfl

/-- Normalized grid coordinate map `GridPoint d n → (Fin d → ℝ)`. -/
noncomputable def normalizeVec {d n : ℕ} (i : GridPoint d n) : Fin d → ℝ :=
  fun k ↦ normalizeIndex (i k)

/-- Coordinate evaluation of `PaperLib.NumericalAnalysis.normalizeVec`. -/
@[simp, grind =] theorem normalizeVec_apply {d n : ℕ} (i : GridPoint d n) (k : Fin d) :
    normalizeVec i k = normalizeIndex (i k) := by rfl

private lemma sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For `2 ≤ n`, every normalized coordinate `normalizeIndex i` lies in `[0, 1]`. -/
theorem normalizeIndex_mem_Icc {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    normalizeIndex i ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := sub_one_pos_of_two_le hn
  have hi_le : (i.val : ℝ) ≤ (n : ℝ) - 1 := by
    have hi' : (i.val : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt i.isLt
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hi'
  exact ⟨div_nonneg (Nat.cast_nonneg i.val) hden.le, (div_le_one hden).mpr hi_le⟩

/-- For `2 ≤ n`, `normalizeIndex` is strictly monotone on `Fin n`. -/
theorem strictMono_normalizeIndex {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (normalizeIndex (n := n)) := fun _ _ hij ↦
  div_lt_div_of_pos_right (by exact_mod_cast hij) (sub_one_pos_of_two_le hn)

/-- For `2 ≤ n`, `normalizeIndex` is injective. -/
theorem normalizeIndex_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (normalizeIndex (n := n)) := (strictMono_normalizeIndex hn).injective

/-- For `2 ≤ n`, `normalizeVec` is injective on `GridPoint d n`. -/
theorem normalizeVec_injective {d n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (normalizeVec (d := d) (n := n)) := fun _ _ hEq ↦
  funext fun k ↦ Fin.ext (congrArg Fin.val (normalizeIndex_injective hn (congrFun hEq k)))

/-- For `2 ≤ n`, `normalizeIndex i ∈ (0, 1)` if and only if `0 < i.val ∧ i.val + 1 < n`. -/
theorem normalizeIndex_mem_Ioo_iff {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    normalizeIndex i ∈ Set.Ioo (0 : ℝ) 1 ↔ 0 < i.val ∧ i.val + 1 < n := by
  have hden := sub_one_pos_of_two_le hn; have h1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨hpos, hlt⟩
    rw [normalizeIndex_eq, div_pos_iff_of_pos_right hden] at hpos
    rw [normalizeIndex_eq, div_lt_one hden] at hlt
    have hi0 : 0 < i.val := by exact_mod_cast hpos
    have hi1 : (i.val : ℝ) < ((n - 1 : ℕ) : ℝ) := by rwa [Nat.cast_sub h1, Nat.cast_one]
    have hi1' : i.val < n - 1 := by exact_mod_cast hi1
    exact ⟨hi0, by omega⟩
  · rintro ⟨hpos, hlt⟩
    have hi_lt : (i.val : ℝ) < (n : ℝ) - 1 := by
      have hi1 : (i.val : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.val < n - 1)
      rwa [Nat.cast_sub h1, Nat.cast_one] at hi1
    exact ⟨div_pos (by exact_mod_cast hpos) hden, (div_lt_one hden).mpr hi_lt⟩

/-- Positivity of `trigBoundaryMask (normalizeVec i.1)` at every interior grid point for `2 ≤ n`. -/
theorem trigBoundaryMask_normalizeVec_pos {d n : ℕ} (hn : 2 ≤ n) (i : GridInterior d n) :
    0 < trigBoundaryMask (normalizeVec i.1) :=
  trigBoundaryMask_pos_of_mem_Ioo fun k ↦ (normalizeIndex_mem_Ioo_iff hn (i.1 k)).mpr (i.2 k)

/-- Universal smooth interior representability: for `3 ≤ n`, every interior grid
function `g : GridInterior d n → ℝ` can be realized on all interior points as
`trigBoundaryMask (normalizeVec i.1) * f (normalizeVec i.1)` for a `ContDiff ℝ ⊤` function `f`
(constructed as a tensor-product Lagrange interpolant). -/
theorem exists_contDiff_mul_trigBoundaryMask_eq {d n : ℕ} (hn : 3 ≤ n)
    (g : GridInterior d n → ℝ) :
    ∃ f : (Fin d → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧
      ∀ i : GridInterior d n,
        trigBoundaryMask (normalizeVec i.1) * f (normalizeVec i.1) = g i := by
  have hn2 : 2 ≤ n := by omega
  let lag : GridInterior d n → (Fin d → ℝ) → ℝ := fun i x ↦
    ∏ k : Fin d, ∏ r ∈ Finset.univ.erase (i.1 k),
      (x k - normalizeIndex r) / (normalizeIndex (i.1 k) - normalizeIndex r)
  let f : (Fin d → ℝ) → ℝ := fun x ↦
    ∑ i : GridInterior d n, (g i / trigBoundaryMask (normalizeVec i.1)) * lag i x
  refine ⟨f, ?_, fun i ↦ ?_⟩
  · refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
    refine contDiff_prod fun k _ ↦ contDiff_prod fun r _ ↦ ?_; fun_prop
  · have hlag_self : lag i (normalizeVec i.1) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ Finset.prod_eq_one fun r hr ↦ ?_
      have hne : i.1 k ≠ r := (Finset.mem_erase.mp hr).1.symm
      exact div_self (sub_ne_zero.mpr ((normalizeIndex_injective hn2).ne hne))
    have hlag_ne : ∀ j : GridInterior d n, j ≠ i → lag j (normalizeVec i.1) = 0 := by
      intro j hji
      have hex : ∃ k : Fin d, j.1 k ≠ i.1 k := by
        by_contra h; push Not at h; exact hji (Subtype.ext (funext h))
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩) (by simp))
    have hsum : f (normalizeVec i.1) = g i / trigBoundaryMask (normalizeVec i.1) := by
      rw [show f (normalizeVec i.1) =
          ∑ j : GridInterior d n,
            (g j / trigBoundaryMask (normalizeVec j.1)) * lag j (normalizeVec i.1) from rfl,
        Finset.sum_eq_single i (fun j _ hji ↦ by simp [hlag_ne j hji])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim), hlag_self, mul_one]
    rw [hsum, mul_div_cancel₀ _ (trigBoundaryMask_normalizeVec_pos hn2 i).ne']

/-- Universal interior representability: for `3 ≤ n`, every interior grid function
`g : GridInterior d n → ℝ` is realized as
`trigBoundaryMask (normalizeVec i.1) * f (normalizeVec i.1)`. -/
theorem exists_mul_trigBoundaryMask_eq {d n : ℕ} (hn : 3 ≤ n)
    (g : GridInterior d n → ℝ) :
    ∃ f : (Fin d → ℝ) → ℝ,
      ∀ i : GridInterior d n,
        trigBoundaryMask (normalizeVec i.1) * f (normalizeVec i.1) = g i :=
  let ⟨f, _, hf⟩ := exists_contDiff_mul_trigBoundaryMask_eq hn g; ⟨f, hf⟩
end TrigBoundaryMask

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
-- Non-vacuity witness: on a `4 × 4` 2D grid, `GridInterior 2 4` has cardinality `4`.
example : Fintype.card (GridInterior 2 4) = 4 := by
  rw [card_gridInterior 2 4 (by norm_num)]; norm_num

-- Non-vacuity witness: for `d = 1, n = 3`, `GridInterior 1 3` has cardinality `1` and
-- `-(gridInteriorLaplacianMatrix 1 3)` is strictly positive definite.
example :
    Fintype.card (GridInterior 1 3) = 1 ∧ (-gridInteriorLaplacianMatrix 1 3).PosDef :=
  ⟨by rw [card_gridInterior 1 3 (by norm_num)]; norm_num,
    posDef_neg_gridInteriorLaplacianMatrix le_rfl 3⟩

-- Non-vacuity witness: at `(1 / 2, 1 / 2) : Fin 2 → ℝ`, `trigBoundaryMask` equals `1 > 0`.
example : trigBoundaryMask (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 := by
  simp only [trigBoundaryMask_apply, Fin.prod_univ_two, mul_one_div, Real.sin_pi_div_two, mul_one]

-- Boundary-vanishing witness: at `![0, 1 / 2] : Fin 2 → ℝ`, `trigBoundaryMask` equals `0`.
example : trigBoundaryMask ![0, (1 / 2 : ℝ)] = 0 := by
  simp [trigBoundaryMask_apply, Fin.prod_univ_two]
end Witnesses

end PaperLib.NumericalAnalysis
