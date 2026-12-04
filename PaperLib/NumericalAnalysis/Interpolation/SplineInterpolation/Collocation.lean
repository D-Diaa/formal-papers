module

public import PaperLib.NumericalAnalysis.Interpolation.SplineInterpolation.Basis

import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.NumericalAnalysis.Interpolation.SplineInterpolation.TotalNonnegativity

/-!
# Univariate B-Spline Collocation, Schoenberg–Whitney Theory, and Greville Abscissae

This module develops univariate Cox–de Boor B-spline collocation on open knot vectors
(`BSpline.KnotVector.IsOpen`) on top of
`PaperLib.NumericalAnalysis.Interpolation.SplineInterpolation.{Basis,TotalNonnegativity}`:

1. **Univariate collocation matrix & 1D Schoenberg–Whitney
   (`PaperLib.BSpline.collocationMatrix`)**:
   partition-of-unity row sums, `(Ξ.degree + 1)`-banded row support, total nonnegativity of all
   ordered minors (`det_submatrix_collocationMatrix_nonneg`), strict positivity of the collocation
   determinant (`det_collocationMatrix_pos`), full 1D Schoenberg–Whitney invertibility equivalence
   (`isUnit_det_collocationMatrix_iff`), checkerboard sign pattern of `(collocationMatrix Ξ x)⁻¹`
   (`checkerboard_inv_collocationMatrix`), and support positivity from alternating splines
   (`basisFun_pos_of_alternating`).
2. **Greville abscissae (`PaperLib.BSpline.grevilleNode`)**: endpoint values (`firstKnot`,
   `lastKnot`), strict monotonicity (`strictMono_grevilleNode`), containment in `paramInterval`,
   Schoenberg–Whitney positivity (`basisFun_grevilleNode_pos`), and unconditional Greville
   unisolvence (`isUnit_det_collocationMatrix_grevilleNode`).

## Main declarations

* `PaperLib.BSpline.collocationMatrix`, `PaperLib.BSpline.collocationMatrix_def`,
  `PaperLib.BSpline.collocationMatrix_apply`, `PaperLib.BSpline.sum_collocationMatrix_row`,
  `PaperLib.BSpline.exists_row_support_collocationMatrix`,
  `PaperLib.BSpline.card_row_support_collocationMatrix_le`,
  `PaperLib.BSpline.basisFun_pos_of_isUnit_det_collocationMatrix`,
  `PaperLib.BSpline.det_submatrix_collocationMatrix_nonneg`,
  `PaperLib.BSpline.det_collocationMatrix_pos`, `PaperLib.BSpline.isUnit_det_collocationMatrix_iff`,
  `PaperLib.BSpline.checkerboard_inv_collocationMatrix`,
  `PaperLib.BSpline.basisFun_pos_of_alternating`.
* `PaperLib.BSpline.grevilleNode`, `PaperLib.BSpline.grevilleNode_def`,
  `PaperLib.BSpline.grevilleNode_apply`, `PaperLib.BSpline.grevilleNode_zero`,
  `PaperLib.BSpline.grevilleNode_last`, `PaperLib.BSpline.strictMono_grevilleNode`,
  `PaperLib.BSpline.grevilleNode_mem_paramInterval`, `PaperLib.BSpline.basisFun_grevilleNode_pos`,
  `PaperLib.BSpline.det_collocationMatrix_grevilleNode_pos`,
  `PaperLib.BSpline.isUnit_det_collocationMatrix_grevilleNode`.

## References

* I. J. Schoenberg and Anne Whitney, *On Polya frequency function. III. The positivity of
  translation determinants with an application to the interpolation problem by spline curves*,
  Trans. Amer. Math. Soc. **74** (1953), 246–259, `doi:10.1090/s0002-9947-1953-0053177-x`.
* Carl de Boor and Allan M. Pinkus, *Backward error analysis for totally positive linear
  systems*, Numer. Math. **27** (1976), 485–490, `doi:10.1007/bf01399609`.
* Carl de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
* Richard W. Johnson, *Higher order B-spline collocation at the Greville abscissae*, Appl. Numer.
  Math. (2004), `doi:10.1016/j.apnum.2004.04.002`.
* Larry L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press,
  Cambridge, 2007, `doi:10.1017/cbo9780511618994`.
* Allan Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511691713`.
-/

public section

namespace PaperLib.BSpline

open _root_.BSpline

/-! ### 1. Univariate Collocation Matrix and 1D Schoenberg–Whitney -/

/-- Univariate B-spline collocation matrix `(M x) i j = KnotVector.basisFun Ξ j (x i)` for a
knot vector `Ξ` and collocation nodes `x : Fin Ξ.numBasis → ℝ`. -/
@[expose] noncomputable def collocationMatrix (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) :
    Matrix (Fin Ξ.numBasis) (Fin Ξ.numBasis) ℝ :=
  Matrix.of fun i j ↦ KnotVector.basisFun Ξ j (x i)

/-- Definitional formula for `PaperLib.BSpline.collocationMatrix`. -/
theorem collocationMatrix_def (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ) :
    collocationMatrix Ξ x = Matrix.of fun i j ↦ KnotVector.basisFun Ξ j (x i) := rfl

/-- Entrywise evaluation of `PaperLib.BSpline.collocationMatrix`. -/
@[grind =]
theorem collocationMatrix_apply (Ξ : KnotVector) (x : Fin Ξ.numBasis → ℝ)
    (i j : Fin Ξ.numBasis) :
    collocationMatrix Ξ x i j = KnotVector.basisFun Ξ j (x i) := rfl

/-- Each row of `PaperLib.BSpline.collocationMatrix Ξ x` sums to `1` when
`x i ∈ Ξ.paramInterval`. -/
theorem sum_collocationMatrix_row {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (x : Fin Ξ.numBasis → ℝ)
    {i : Fin Ξ.numBasis} (hi : x i ∈ Ξ.paramInterval) :
    ∑ j : Fin Ξ.numBasis, collocationMatrix Ξ x i j = 1 :=
  KnotVector.sum_basisFun_eq_one hΞ hi

/-- Row support localization: at any node `x i ∈ Ξ.paramInterval`, every nonzero column `j` in
row `i` of `PaperLib.BSpline.collocationMatrix Ξ x` lies in an interval `[q, q + Ξ.degree]` of
at most `Ξ.degree + 1` consecutive indices. -/
theorem exists_row_support_collocationMatrix {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (x : Fin Ξ.numBasis → ℝ) {i : Fin Ξ.numBasis} (hi : x i ∈ Ξ.paramInterval) :
    ∃ q : ℕ, q + Ξ.degree < Ξ.numBasis ∧
      ∀ j : Fin Ξ.numBasis, collocationMatrix Ξ x i j ≠ 0 →
        q ≤ j.val ∧ j.val ≤ q + Ξ.degree := by
  have hpN := KnotVector.IsOpen.degree_add_one_le_numBasis hΞ
  have hmem := hi
  rw [KnotVector.paramInterval_def] at hmem
  rcases eq_or_lt_of_le hmem.2 with hlast | hlt
  · refine ⟨Ξ.numBasis - 1 - Ξ.degree, by omega, fun j hj ↦ ?_⟩
    rw [collocationMatrix_apply, hlast, KnotVector.basisFun_lastKnot hΞ j] at hj
    have hj_eq : j.val = Ξ.numBasis - 1 := by
      by_contra hne
      rw [ite_eq_right hne] at hj
      exact hj rfl
    omega
  · have hkn := KnotVector.IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ
    have hkp : Ξ.expandedKnot Ξ.degree = Ξ.firstKnot :=
      KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
    let S : Finset ℕ := (Finset.Icc Ξ.degree (Ξ.numBasis - 1)).filter
      fun s ↦ x i < Ξ.expandedKnot (s + 1)
    have hS : S.Nonempty := ⟨Ξ.numBasis - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hkn.symm ▸ hlt⟩⟩
    let s : ℕ := S.min' hS
    have hs_mem : s ∈ S := Finset.min'_mem S hS
    have hs_Icc : s ∈ Finset.Icc Ξ.degree (Ξ.numBasis - 1) := (Finset.mem_filter.mp hs_mem).1
    have hs_lt : x i < Ξ.expandedKnot (s + 1) := (Finset.mem_filter.mp hs_mem).2
    have hs_le : Ξ.expandedKnot s ≤ x i := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs_Icc).1 with hEq | hLt
      · rw [← hEq, hkp]; exact hmem.1
      · have hs1_not : s - 1 ∉ S := fun hm ↦
          not_lt_of_ge (Finset.min'_le S (s - 1) hm) (by omega)
        rw [Finset.mem_filter] at hs1_not
        push Not at hs1_not
        have hs1_le : s - 1 ∈ Finset.Icc Ξ.degree (Ξ.numBasis - 1) := by
          rw [Finset.mem_Icc] at hs_Icc ⊢
          omega
        have hs1_val := hs1_not hs1_le
        rw [show s - 1 + 1 = s by omega] at hs1_val
        exact hs1_val
    refine ⟨s - Ξ.degree, by rw [Finset.mem_Icc] at hs_Icc; omega, fun j hj ↦ ?_⟩
    rw [collocationMatrix_apply, KnotVector.basisFun_apply,
      clampedBasis_eq_basis_of_lt _ _ _ _ (hkn.symm ▸ hlt)] at hj
    have hact := mem_activeSpanIndices_of_basis_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible)
      ⟨hs_le, hs_lt⟩ hj
    rw [mem_activeSpanIndices] at hact
    rw [Finset.mem_Icc] at hs_Icc
    omega

/-- Bound on the number of nonzero entries in any row of
`PaperLib.BSpline.collocationMatrix Ξ x` for `x i ∈ Ξ.paramInterval`: at most `Ξ.degree + 1`. -/
theorem card_row_support_collocationMatrix_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (x : Fin Ξ.numBasis → ℝ) {i : Fin Ξ.numBasis} (hi : x i ∈ Ξ.paramInterval) :
    (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ collocationMatrix Ξ x i j ≠ 0).card ≤
      Ξ.degree + 1 := by
  obtain ⟨q, -, hq⟩ := exists_row_support_collocationMatrix hΞ x hi
  have hsub : (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ collocationMatrix Ξ x i j ≠ 0) ⊆
      (Finset.Icc q (q + Ξ.degree)).image (fun k ↦
        if hk : k < Ξ.numBasis then ⟨k, hk⟩ else ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    have hj_rng := hq j hj.2
    rw [Finset.mem_image]
    refine ⟨j.val, Finset.mem_Icc.mpr hj_rng, ?_⟩
    rw [dite_eq_left j.isLt]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

private lemma support_bounds_of_basisFun_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {j : Fin Ξ.numBasis} {y : ℝ} (hy : y ∈ Ξ.paramInterval)
    (hpos : 0 < KnotVector.basisFun Ξ j y) :
    (j.val = 0 ∨ Ξ.expandedKnot j.val < y) ∧
      (j.val = Ξ.numBasis - 1 ∨ y < Ξ.expandedKnot (j.val + Ξ.degree + 1)) := by
  by_cases hj0 : j.val = 0
  · refine ⟨Or.inl hj0, ?_⟩
    have hmem := (KnotVector.basisFun_pos_iff_of_eq_zero hΞ hp hj0 hy).mp hpos
    exact Or.inr (by simpa [hj0] using hmem.2)
  · by_cases hj_last : j.val = Ξ.numBasis - 1
    · have hmem := (KnotVector.basisFun_pos_iff_of_eq_last hΞ hp hj_last hy).mp hpos
      exact ⟨Or.inr (hj_last ▸ hmem.1), Or.inl hj_last⟩
    · have hj_int : 0 < j.val ∧ j.val < Ξ.numBasis - 1 := ⟨Nat.pos_of_ne_zero hj0, by omega⟩
      have hmem := (KnotVector.basisFun_pos_iff_of_interior hΞ hj_int.1 hj_int.2 hy).mp hpos
      exact ⟨Or.inr hmem.1, Or.inr hmem.2⟩

private lemma knot_dichotomy_of_basisFun_eq_zero {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {r : Fin Ξ.numBasis} {y : ℝ} (hy : y ∈ Ξ.paramInterval)
    (hz : KnotVector.basisFun Ξ r y = 0) :
    (0 < r.val ∧ y ≤ Ξ.expandedKnot r.val) ∨
      (r.val < Ξ.numBasis - 1 ∧ Ξ.expandedKnot (r.val + Ξ.degree + 1) ≤ y) := by
  by_cases hr0 : r.val = 0
  · refine Or.inr ⟨by have := KnotVector.IsOpen.degree_add_one_le_numBasis hΞ; omega, ?_⟩
    by_contra hlt
    push Not at hlt
    have hy' := hy
    rw [KnotVector.paramInterval_def] at hy'
    have hpos := (KnotVector.basisFun_pos_iff_of_eq_zero hΞ hp hr0 hy).mpr
      ⟨hy'.1, by simpa [hr0] using hlt⟩
    linarith
  · by_cases hr_last : r.val = Ξ.numBasis - 1
    · refine Or.inl ⟨Nat.pos_of_ne_zero hr0, ?_⟩
      by_contra hlt
      push Not at hlt
      have hy' := hy
      rw [KnotVector.paramInterval_def] at hy'
      have hpos := (KnotVector.basisFun_pos_iff_of_eq_last hΞ hp hr_last hy).mpr
        ⟨by simpa [hr_last] using hlt, hy'.2⟩
      linarith
    · have hr_int : 0 < r.val ∧ r.val < Ξ.numBasis - 1 := ⟨Nat.pos_of_ne_zero hr0, by omega⟩
      by_cases hle : y ≤ Ξ.expandedKnot r.val
      · exact Or.inl ⟨hr_int.1, hle⟩
      · refine Or.inr ⟨hr_int.2, ?_⟩
        by_contra hlt
        push Not at hlt
        have hpos := (KnotVector.basisFun_pos_iff_of_interior hΞ hr_int.1 hr_int.2 hy).mpr
          ⟨not_le.mp hle, hlt⟩
        linarith

private lemma basisFun_eq_zero_of_le_row_ge_col {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : Monotone x)
    {r i j : Fin Ξ.numBasis} (hir : i ≤ r) (hrj : r ≤ j) (hxr : x r ≤ Ξ.expandedKnot r.val)
    (hr0 : 0 < r.val) :
    KnotVector.basisFun Ξ j (x i) = 0 := by
  by_contra hne
  have hpos : 0 < KnotVector.basisFun Ξ j (x i) :=
    lt_of_le_of_ne (KnotVector.basisFun_nonneg hΞ j (x i)) (Ne.symm hne)
  have hbnd := support_bounds_of_basisFun_pos hΞ hp (hx_mem i) hpos
  have hj0 : j.val ≠ 0 := by omega
  have hlt := hbnd.1.resolve_left hj0
  have hle_knot : Ξ.expandedKnot r.val ≤ Ξ.expandedKnot j.val :=
    (Ξ.expandedKnot_monotone hΞ.isAdmissible) hrj
  have hle_x : x i ≤ x r := hx_mono hir
  linarith

private lemma basisFun_eq_zero_of_ge_row_le_col {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : Monotone x)
    {r i j : Fin Ξ.numBasis} (hri : r ≤ i) (hjr : j ≤ r)
    (hxr : Ξ.expandedKnot (r.val + Ξ.degree + 1) ≤ x r) (hr_last : r.val < Ξ.numBasis - 1) :
    KnotVector.basisFun Ξ j (x i) = 0 := by
  by_contra hne
  have hpos : 0 < KnotVector.basisFun Ξ j (x i) :=
    lt_of_le_of_ne (KnotVector.basisFun_nonneg hΞ j (x i)) (Ne.symm hne)
  have hbnd := support_bounds_of_basisFun_pos hΞ hp (hx_mem i) hpos
  have hj_last : j.val ≠ Ξ.numBasis - 1 := by omega
  have hlt := hbnd.2.resolve_left hj_last
  have hle_knot : Ξ.expandedKnot (j.val + Ξ.degree + 1) ≤ Ξ.expandedKnot (r.val + Ξ.degree + 1) :=
    (Ξ.expandedKnot_monotone hΞ.isAdmissible) (by omega)
  have hle_x : x r ≤ x i := hx_mono hri
  linarith

/-- Forward direction of the 1D Schoenberg–Whitney theorem: invertibility of the collocation
matrix at strictly increasing nodes in `Ξ.paramInterval` implies
`0 < KnotVector.basisFun Ξ i (x i)` for all `i`. -/
theorem basisFun_pos_of_isUnit_det_collocationMatrix {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval)
    (hx_mono : StrictMono x) (hdet : IsUnit (collocationMatrix Ξ x).det) :
    ∀ i : Fin Ξ.numBasis, 0 < KnotVector.basisFun Ξ i (x i) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr_le⟩ := hnot
  have hr_zero : KnotVector.basisFun Ξ r (x r) = 0 :=
    le_antisymm hr_le (KnotVector.basisFun_nonneg hΞ r (x r))
  have hdet0 : (collocationMatrix Ξ x).det = 0 := by
    rcases knot_dichotomy_of_basisFun_eq_zero hΞ hp (hx_mem r) hr_zero with
      ⟨hr0, hxr⟩ | ⟨hr_last, hxr⟩
    · refine Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt (collocationMatrix Ξ x)
        (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ i ≤ r)
        (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ r ≤ j) ?_ ?_
      · have hI : (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ i ≤ r).card = r.val + 1 := by
          rw [show (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ i ≤ r) =
              Finset.Iic r by ext i; simp, Fin.card_Iic]
        have hJ : (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ r ≤ j).card =
            Ξ.numBasis - r.val := by
          rw [show (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ r ≤ j) =
              Finset.Ici r by ext j; simp, Fin.card_Ici]
        rw [hI, hJ, Fintype.card_fin]
        omega
      · intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        rw [collocationMatrix_apply]
        exact basisFun_eq_zero_of_le_row_ge_col hΞ hp hx_mem hx_mono.monotone hi.2 hj.2 hxr hr0
    · refine Matrix.det_eq_zero_of_submatrix_eq_zero_of_add_gt (collocationMatrix Ξ x)
        (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ r ≤ i)
        (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ j ≤ r) ?_ ?_
      · have hI : (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ r ≤ i).card =
            Ξ.numBasis - r.val := by
          rw [show (Finset.univ.filter fun i : Fin Ξ.numBasis ↦ r ≤ i) =
              Finset.Ici r by ext i; simp, Fin.card_Ici]
        have hJ : (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ j ≤ r).card = r.val + 1 := by
          rw [show (Finset.univ.filter fun j : Fin Ξ.numBasis ↦ j ≤ r) =
              Finset.Iic r by ext j; simp, Fin.card_Iic]
        rw [hI, hJ, Fintype.card_fin]
        omega
      · intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        rw [collocationMatrix_apply]
        exact basisFun_eq_zero_of_ge_row_le_col hΞ hp hx_mem hx_mono.monotone hi.2 hj.2 hxr hr_last
  exact hdet.ne_zero hdet0

/-- **Total nonnegativity of univariate B-spline collocation matrices**: every `q × q` ordered
minor of `collocationMatrix Ξ x` (`StrictMono I`, `StrictMono J`) is nonnegative (`≥ 0`). -/
theorem det_submatrix_collocationMatrix_nonneg {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    {q : ℕ} {I J : Fin q → Fin Ξ.numBasis} (hI : StrictMono I) (hJ : StrictMono J) :
    0 ≤ ((collocationMatrix Ξ x).submatrix I J).det := by
  have hsub : (collocationMatrix Ξ x).submatrix I J =
      Matrix.of fun i r ↦ KnotVector.basisFun Ξ (J r) ((x ∘ I) i) := by
    ext i r; rfl
  rw [hsub]
  exact det_submatrix_basisFun_nonneg hΞ hp (fun i ↦ hx_mem (I i)) (hx_mono.comp hI) hJ

/-- **Strict positivity of the collocation determinant** (backward direction of 1D
Schoenberg–Whitney): if `0 < KnotVector.basisFun Ξ i (x i)` for all `i`, then
`0 < (collocationMatrix Ξ x).det`. -/
theorem det_collocationMatrix_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    (hdiag : ∀ i : Fin Ξ.numBasis, 0 < KnotVector.basisFun Ξ i (x i)) :
    0 < (collocationMatrix Ξ x).det := by
  have hmat : collocationMatrix Ξ x = Matrix.of fun i r ↦ KnotVector.basisFun Ξ (id r) (x i) := by
    ext i r; rfl
  rw [hmat]
  exact det_submatrix_basisFun_pos_of_diag_pos hΞ hp hx_mem hx_mono strictMono_id hdiag

/-- **1D Schoenberg–Whitney theorem**: for an open knot vector `Ξ` of degree `1 ≤ Ξ.degree` and
strictly increasing collocation nodes `x : Fin Ξ.numBasis → ℝ` in `Ξ.paramInterval`, the
collocation matrix `collocationMatrix Ξ x` is invertible iff `0 < KnotVector.basisFun Ξ i (x i)`
for every `i : Fin Ξ.numBasis`. -/
@[grind =]
theorem isUnit_det_collocationMatrix_iff {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x) :
    IsUnit (collocationMatrix Ξ x).det ↔
      ∀ i : Fin Ξ.numBasis, 0 < KnotVector.basisFun Ξ i (x i) :=
  ⟨basisFun_pos_of_isUnit_det_collocationMatrix hΞ hp hx_mem hx_mono,
    fun hdiag ↦ (det_collocationMatrix_pos hΞ hp hx_mem hx_mono hdiag).ne'.isUnit⟩

/-- **Checkerboard sign pattern of the inverse collocation matrix**: under the Schoenberg–Whitney
positivity conditions, every entry `(collocationMatrix Ξ x)⁻¹ j i` has the checkerboard sign
`(-1)^(i + j)`, i.e. `0 ≤ (-1 : ℝ) ^ (i.val + j.val) * (collocationMatrix Ξ x)⁻¹ j i`. -/
theorem checkerboard_inv_collocationMatrix {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    (hdiag : ∀ i : Fin Ξ.numBasis, 0 < KnotVector.basisFun Ξ i (x i)) (i j : Fin Ξ.numBasis) :
    0 ≤ (-1 : ℝ) ^ (i.val + j.val) * (collocationMatrix Ξ x)⁻¹ j i := by
  have hdet_pos : 0 < (collocationMatrix Ξ x).det :=
    det_collocationMatrix_pos hΞ hp hx_mem hx_mono hdiag
  have hunit : IsUnit (collocationMatrix Ξ x).det := hdet_pos.ne'.isUnit
  rw [Matrix.nonsing_inv_apply _ hunit, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (KnotVector.IsOpen.numBasis_pos hΞ).ne'
  let e : Fin (m + 1) ≃ Fin Ξ.numBasis := finCongr hm.symm
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (collocationMatrix Ξ x).submatrix e e
  have hadj : (collocationMatrix Ξ x).adjugate j i = A.adjugate (e.symm j) (e.symm i) := by
    have hsub := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M (e.symm j) (e.symm i))
      (Matrix.adjugate_submatrix_equiv_self e (collocationMatrix Ξ x))
    rw [Matrix.submatrix_apply] at hsub
    exact hsub.symm
  rw [hadj, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hminor_nn : 0 ≤ (A.submatrix (e.symm i).succAbove (e.symm j).succAbove).det := by
    have he_mono : StrictMono e := fun a b hab ↦ Fin.lt_def.mpr (by simpa [e] using hab)
    have hsub_eq : A.submatrix (e.symm i).succAbove (e.symm j).succAbove =
        (collocationMatrix Ξ x).submatrix (e ∘ (e.symm i).succAbove)
          (e ∘ (e.symm j).succAbove) := by
      ext r c; rfl
    rw [hsub_eq]
    exact det_submatrix_collocationMatrix_nonneg hΞ hp hx_mem hx_mono
      (he_mono.comp (Fin.strictMono_succAbove (e.symm i)))
      (he_mono.comp (Fin.strictMono_succAbove (e.symm j)))
  have hsign_eq : (e.symm i).val + (e.symm j).val = i.val + j.val := by
    simp [e]
  rw [hsign_eq]
  have hmul_sign : (-1 : ℝ) ^ (i.val + j.val) *
      (((hunit.unit⁻¹ : ℝˣ) : ℝ) * ((-1 : ℝ) ^ (i.val + j.val) *
        (A.submatrix (e.symm i).succAbove (e.symm j).succAbove).det)) =
      ((hunit.unit⁻¹ : ℝˣ) : ℝ) *
        (A.submatrix (e.symm i).succAbove (e.symm j).succAbove).det := by
    have hs : (-1 : ℝ) ^ (i.val + j.val) * (-1 : ℝ) ^ (i.val + j.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination ((hunit.unit⁻¹ : ℝˣ) : ℝ) *
      (A.submatrix (e.symm i).succAbove (e.symm j).succAbove).det * hs
  change 0 ≤ (-1 : ℝ) ^ (i.val + j.val) * (((hunit.unit⁻¹ : ℝˣ) : ℝ) *
    ((-1 : ℝ) ^ (i.val + j.val) *
      (A.submatrix (e.symm i).succAbove (e.symm j).succAbove).det))
  rw [hmul_sign]
  have hinv_pos : 0 < ((hunit.unit⁻¹ : ℝˣ) : ℝ) := by
    have hmul : (collocationMatrix Ξ x).det * ((hunit.unit⁻¹ : ℝˣ) : ℝ) = 1 := by
      simpa [IsUnit.unit_spec] using hunit.mul_val_inv
    exact pos_of_mul_pos_right (hmul.symm ▸ zero_lt_one) hdet_pos.le
  exact mul_nonneg hinv_pos.le hminor_nn

/-- **Alternating-spline support theorem**: if a spline
`s y = ∑ j, c j * KnotVector.basisFun Ξ j y` strictly alternates in sign at strictly increasing
nodes `x : Fin Ξ.numBasis → ℝ` in `Ξ.paramInterval` (`∀ i, 0 < σ * (-1 : ℝ) ^ i.val * s (x i)`
for some `σ : ℝ`), then the Schoenberg–Whitney diagonal positivity conditions
`∀ i, 0 < KnotVector.basisFun Ξ i (x i)` hold. -/
theorem basisFun_pos_of_alternating {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {x : Fin Ξ.numBasis → ℝ} (hx_mem : ∀ i, x i ∈ Ξ.paramInterval) (hx_mono : StrictMono x)
    (c : Fin Ξ.numBasis → ℝ) {σ : ℝ}
    (halt : ∀ i : Fin Ξ.numBasis,
      0 < σ * (-1 : ℝ) ^ i.val * (∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j (x i))) :
    ∀ i : Fin Ξ.numBasis, 0 < KnotVector.basisFun Ξ i (x i) := by
  classical
  let s : ℝ → ℝ := fun y ↦ ∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j y
  by_contra hnot
  push Not at hnot
  obtain ⟨r₀, hr₀_le⟩ := hnot
  have hr₀_zero : KnotVector.basisFun Ξ r₀ (x r₀) = 0 :=
    le_antisymm hr₀_le (KnotVector.basisFun_nonneg hΞ r₀ (x r₀))
  have hdich : ∀ r : Fin Ξ.numBasis, KnotVector.basisFun Ξ r (x r) = 0 →
      (0 < r.val ∧ x r ≤ Ξ.expandedKnot r.val) ∨
        (r.val < Ξ.numBasis - 1 ∧ Ξ.expandedKnot (r.val + Ξ.degree + 1) ≤ x r) :=
    fun r hr ↦ knot_dichotomy_of_basisFun_eq_zero hΞ hp (hx_mem r) hr
  let badL : Finset (Fin Ξ.numBasis) :=
    Finset.univ.filter fun r ↦ 0 < r.val ∧ x r ≤ Ξ.expandedKnot r.val
  let badR : Finset (Fin Ξ.numBasis) :=
    Finset.univ.filter fun r ↦ r.val < Ξ.numBasis - 1 ∧ Ξ.expandedKnot (r.val + Ξ.degree + 1) ≤ x r
  have hbad_exists : badL.Nonempty ∨ badR.Nonempty := by
    rcases hdich r₀ hr₀_zero with h | h
    · exact Or.inl ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · exact Or.inr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hblock : ∃ (lo hi : ℕ) (_ : lo < hi) (_ : hi < Ξ.numBasis) (colOff : ℕ),
      colOff ≤ 1 ∧
      (∀ i : Fin Ξ.numBasis, lo ≤ i.val → i.val ≤ hi →
        ∀ j : Fin Ξ.numBasis, (j.val < lo + colOff ∨ hi - 1 + colOff < j.val) →
          KnotVector.basisFun Ξ j (x i) = 0) ∧
      (∀ q : Fin (hi - lo),
        ∀ hq : lo + colOff + q.val < Ξ.numBasis,
          0 < KnotVector.basisFun Ξ ⟨lo + colOff + q.val, hq⟩ (x ⟨lo + colOff + q.val, hq⟩)) := by
    by_cases hL : badL.Nonempty
    · let r := badL.min' hL
      have hr_mem := Finset.mem_filter.mp (Finset.min'_mem badL hL)
      have hr_pos : 0 < r.val := hr_mem.2.1
      have hr_le : x r ≤ Ξ.expandedKnot r.val := hr_mem.2.2
      let badR_lt := badR.filter fun a ↦ a < r
      by_cases hRL : badR_lt.Nonempty
      · let a := badR_lt.max' hRL
        have ha_mem := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem badR_lt hRL)).1
        have ha_lt_r : a < r := (Finset.mem_filter.mp (Finset.max'_mem badR_lt hRL)).2
        have ha_last : a.val < Ξ.numBasis - 1 := ha_mem.2.1
        have ha_ge : Ξ.expandedKnot (a.val + Ξ.degree + 1) ≤ x a := ha_mem.2.2
        have hlo_lt : a.val + 1 < r.val := by
          by_contra hle
          have hsum1 := KnotVector.sum_basisFun_eq_one hΞ (hx_mem r)
          have hsum0 : ∑ j : Fin Ξ.numBasis, KnotVector.basisFun Ξ j (x r) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rcases le_or_gt j a with hja | haj
            · exact basisFun_eq_zero_of_ge_row_le_col hΞ hp hx_mem hx_mono.monotone
                ha_lt_r.le hja ha_ge ha_last
            · have hrj : r ≤ j := Fin.le_def.mpr (by omega)
              exact basisFun_eq_zero_of_le_row_ge_col hΞ hp hx_mem hx_mono.monotone
                le_rfl hrj hr_le hr_pos
          linarith
        refine ⟨a.val + 1, r.val, hlo_lt, r.isLt, 0, Nat.zero_le 1, fun i hi1 hi2 j hj ↦ ?_,
          fun q ↦ ?_⟩
        · rcases hj with hjL | hjR
          · have hja : j ≤ a := Fin.le_def.mpr (by omega)
            have hai : a ≤ i := Fin.le_def.mpr (by omega)
            exact basisFun_eq_zero_of_ge_row_le_col hΞ hp hx_mem hx_mono.monotone hai hja ha_ge
              ha_last
          · have hrj : r ≤ j := Fin.le_def.mpr (by omega)
            have hir : i ≤ r := Fin.le_def.mpr hi2
            exact basisFun_eq_zero_of_le_row_ge_col hΞ hp hx_mem hx_mono.monotone hir hrj hr_le
              hr_pos
        · refine fun hq ↦ ?_
          let m : Fin Ξ.numBasis := ⟨a.val + 1 + 0 + q.val, hq⟩
          change 0 < KnotVector.basisFun Ξ m (x m)
          by_contra hle
          have hm0 : KnotVector.basisFun Ξ m (x m) = 0 :=
            le_antisymm (not_lt.mp hle) (KnotVector.basisFun_nonneg hΞ m (x m))
          rcases hdich m hm0 with hml | hmr
          · have hm_lt_r : m < r := Fin.lt_def.mpr (by dsimp [m]; omega)
            have hm_mem : m ∈ badL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩
            exact (not_le_of_gt hm_lt_r) (Finset.min'_le badL m hm_mem)
          · have ha_lt_m : a < m := Fin.lt_def.mpr (by dsimp [m]; omega)
            have hm_lt_r : m < r := Fin.lt_def.mpr (by dsimp [m]; omega)
            have hm_mem : m ∈ badR_lt := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr⟩, hm_lt_r⟩
            exact (not_le_of_gt ha_lt_m) (Finset.le_max' badR_lt m hm_mem)
      · refine ⟨0, r.val, hr_pos, r.isLt, 0, Nat.zero_le 1, fun i _ hi2 j hj ↦ ?_, fun q ↦ ?_⟩
        · rcases hj with hjL | hjR
          · omega
          · have hrj : r ≤ j := Fin.le_def.mpr (by omega)
            have hir : i ≤ r := Fin.le_def.mpr hi2
            exact basisFun_eq_zero_of_le_row_ge_col hΞ hp hx_mem hx_mono.monotone hir hrj hr_le
              hr_pos
        · refine fun hq ↦ ?_
          let m : Fin Ξ.numBasis := ⟨0 + 0 + q.val, hq⟩
          change 0 < KnotVector.basisFun Ξ m (x m)
          by_contra hle
          have hm0 : KnotVector.basisFun Ξ m (x m) = 0 :=
            le_antisymm (not_lt.mp hle) (KnotVector.basisFun_nonneg hΞ m (x m))
          rcases hdich m hm0 with hml | hmr
          · have hm_lt_r : m < r := Fin.lt_def.mpr (by dsimp [m]; omega)
            have hm_mem : m ∈ badL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩
            exact (not_le_of_gt hm_lt_r) (Finset.min'_le badL m hm_mem)
          · have hm_lt_r : m < r := Fin.lt_def.mpr (by dsimp [m]; omega)
            have hm_mem : m ∈ badR_lt := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr⟩, hm_lt_r⟩
            exact hRL ⟨m, hm_mem⟩
    · have hR : badR.Nonempty := hbad_exists.resolve_left hL
      let a := badR.max' hR
      have ha_mem := Finset.mem_filter.mp (Finset.max'_mem badR hR)
      have ha_last : a.val < Ξ.numBasis - 1 := ha_mem.2.1
      have ha_ge : Ξ.expandedKnot (a.val + Ξ.degree + 1) ≤ x a := ha_mem.2.2
      refine ⟨a.val, Ξ.numBasis - 1, ha_last,
        Nat.sub_lt (KnotVector.IsOpen.numBasis_pos hΞ) Nat.one_pos, 1, le_rfl,
        fun i hi1 _ j hj ↦ ?_, fun q ↦ ?_⟩
      · rcases hj with hjL | hjR
        · have hja : j ≤ a := Fin.le_def.mpr (by omega)
          have hai : a ≤ i := Fin.le_def.mpr hi1
          exact basisFun_eq_zero_of_ge_row_le_col hΞ hp hx_mem hx_mono.monotone hai hja ha_ge
            ha_last
        · omega
      · refine fun hq ↦ ?_
        let m : Fin Ξ.numBasis := ⟨a.val + 1 + q.val, hq⟩
        change 0 < KnotVector.basisFun Ξ m (x m)
        by_contra hle
        have hm0 : KnotVector.basisFun Ξ m (x m) = 0 :=
          le_antisymm (not_lt.mp hle) (KnotVector.basisFun_nonneg hΞ m (x m))
        rcases hdich m hm0 with hml | hmr
        · exact hL ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hml⟩⟩
        · have ha_lt_m : a < m := Fin.lt_def.mpr (by dsimp [m]; omega)
          have hm_mem : m ∈ badR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmr⟩
          exact (not_le_of_gt ha_lt_m) (Finset.le_max' badR m hm_mem)
  obtain ⟨lo, hi, hlo_hi, hhi, colOff, hcolOff, hzero_out, hdiag_pos⟩ := hblock
  let k : ℕ := hi - lo
  let rowIdx : Fin (k + 1) → Fin Ξ.numBasis := fun r ↦ ⟨lo + r.val, by omega⟩
  let colIdx : Fin k → Fin Ξ.numBasis := fun q ↦ ⟨lo + colOff + q.val, by omega⟩
  have hrow_mono : StrictMono rowIdx := fun a b hab ↦ Fin.lt_def.mpr (by dsimp [rowIdx]; omega)
  have hcol_mono : StrictMono colIdx := fun a b hab ↦ Fin.lt_def.mpr (by dsimp [colIdx]; omega)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r t ↦
    Fin.cases (s (x (rowIdx r))) (fun q ↦ KnotVector.basisFun Ξ (colIdx q) (x (rowIdx r))) t
  have hs_comb : ∀ r : Fin (k + 1),
      M r 0 = ∑ q : Fin k, c (colIdx q) * M r q.succ := fun r ↦ by
    simp only [M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, s]
    have hsub_sum : ∑ j : Fin Ξ.numBasis, c j * KnotVector.basisFun Ξ j (x (rowIdx r)) =
        ∑ j ∈ Finset.univ.image colIdx, c j * KnotVector.basisFun Ξ j (x (rowIdx r)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hj_out : j.val < lo + colOff ∨ hi - 1 + colOff < j.val := by
        by_contra hno
        push Not at hno
        apply hj_not
        rw [Finset.mem_image]
        refine ⟨⟨j.val - (lo + colOff), by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [colIdx]; omega
      rw [hzero_out (rowIdx r) (by dsimp [rowIdx]; omega) (by dsimp [rowIdx]; omega) j hj_out,
        mul_zero]
    rw [hsub_sum, Finset.sum_image (fun a _ b _ h ↦ hcol_mono.injective h)]
  have hdet_zero : M.det = 0 := by
    let c' : Fin (k + 1) → ℝ := Fin.cases 0 (fun q ↦ c (colIdx q))
    have hsum_col : (fun r : Fin (k + 1) ↦ ∑ t : Fin (k + 1), c' t • M r t) =
        fun r ↦ M r 0 := by
      ext r
      rw [Fin.sum_univ_succ, show c' 0 = 0 from rfl, zero_smul, zero_add, hs_comb r]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      change c (colIdx q) * M r q.succ = c (colIdx q) * M r q.succ
      rfl
    have hM_eq : M.updateCol 0 (fun r ↦ ∑ t : Fin (k + 1), c' t • M r t) = M := by
      rw [hsum_col, Matrix.updateCol_eq_self]
    have h0 := Matrix.det_updateCol_sum M 0 c'
    rw [hM_eq, show c' 0 = 0 from rfl, zero_smul] at h0
    exact h0
  rw [Matrix.det_succ_column_zero] at hdet_zero
  have hminor_nn : ∀ q' : Fin (k + 1),
      0 ≤ (M.submatrix q'.succAbove Fin.succ).det := fun q' ↦ by
    have hsub : M.submatrix q'.succAbove Fin.succ =
        (collocationMatrix Ξ x).submatrix (rowIdx ∘ q'.succAbove) colIdx := by
      ext a b
      simp [M, Matrix.submatrix_apply, collocationMatrix_apply]
    rw [hsub]
    exact det_submatrix_collocationMatrix_nonneg hΞ hp hx_mem hx_mono
      (hrow_mono.comp (Fin.strictMono_succAbove q')) hcol_mono
  let q_good : Fin (k + 1) := if colOff = 0 then Fin.last k else 0
  have hminor_pos : 0 < (M.submatrix q_good.succAbove Fin.succ).det := by
    have hsub : M.submatrix q_good.succAbove Fin.succ =
        Matrix.of fun (a : Fin k) (b : Fin k) ↦
          KnotVector.basisFun Ξ (colIdx b) (x (rowIdx (q_good.succAbove a))) := by
      ext a b
      simp [M, Matrix.submatrix_apply]
    rw [hsub]
    refine det_submatrix_basisFun_pos_of_diag_pos hΞ hp
      (fun a ↦ hx_mem (rowIdx (q_good.succAbove a)))
      (hx_mono.comp (hrow_mono.comp (Fin.strictMono_succAbove q_good))) hcol_mono fun q ↦ ?_
    have hidx_eq : rowIdx (q_good.succAbove q) = ⟨lo + colOff + q.val, by omega⟩ := by
      ext
      dsimp only [q_good, rowIdx]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcolOff with h0 | h1
      · rw [ite_eq_left h0, h0, Fin.succAbove_last, Fin.val_castSucc, add_zero]
      · rw [ite_eq_right (by omega : colOff ≠ 0), h1, Fin.zero_succAbove, Fin.val_succ]; omega
    rw [hidx_eq]
    have hq_diag := hdiag_pos ⟨q.val, by omega⟩ (by omega)
    simpa [k] using hq_diag
  have hconst_sign : ∀ q' : Fin (k + 1),
      0 < σ * (-1 : ℝ) ^ lo * ((-1 : ℝ) ^ (q' : ℕ) * M q' 0) := fun q' ↦ by
    have ha := halt (rowIdx q')
    change 0 < σ * (-1 : ℝ) ^ (rowIdx q').val * s (x (rowIdx q')) at ha
    have hM_val : M q' 0 = s (x (rowIdx q')) := by simp [M]
    have hpow : (-1 : ℝ) ^ lo * (-1 : ℝ) ^ (q' : ℕ) = (-1 : ℝ) ^ (rowIdx q').val := by
      rw [← pow_add]
    rw [hM_val]
    have hrew : σ * (-1 : ℝ) ^ lo * ((-1 : ℝ) ^ (q' : ℕ) * s (x (rowIdx q'))) =
        σ * (-1 : ℝ) ^ (rowIdx q').val * s (x (rowIdx q')) := by
      rw [← hpow]; ring
    rwa [hrew]
  have hsum_pos :
      0 < σ * (-1 : ℝ) ^ lo *
        (∑ q' : Fin (k + 1), (-1 : ℝ) ^ (q' : ℕ) * M q' 0 *
          (M.submatrix q'.succAbove Fin.succ).det) := by
    rw [Finset.mul_sum]
    refine Finset.sum_pos' (fun q' _ ↦ ?_) ⟨q_good, Finset.mem_univ _, ?_⟩
    · rw [← mul_assoc]
      exact mul_nonneg (hconst_sign q').le (hminor_nn q')
    · rw [← mul_assoc]
      exact mul_pos (hconst_sign q_good) hminor_pos
  have hsum_eq_zero : σ * (-1 : ℝ) ^ lo *
      (∑ q' : Fin (k + 1), (-1 : ℝ) ^ (q' : ℕ) * M q' 0 *
        (M.submatrix q'.succAbove Fin.succ).det) = 0 := by
    change σ * (-1 : ℝ) ^ lo *
        (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * M i 0 * (M.submatrix i.succAbove Fin.succ).det) =
      0
    rw [hdet_zero, mul_zero]
  linarith

/-! ### 2. Greville Abscissae and Unisolvence -/

/-- The `i`-th Greville abscissa (knot average) for `Ξ : KnotVector` of degree `Ξ.degree`:
`ξ_i = (1 / p) * ∑_{r=1}^p t_{i + r}`. -/
@[expose] noncomputable def grevilleNode (Ξ : KnotVector) (i : Fin Ξ.numBasis) : ℝ :=
  (Ξ.degree : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r)

/-- Definitional formula for `PaperLib.BSpline.grevilleNode`. -/
theorem grevilleNode_def (Ξ : KnotVector) (i : Fin Ξ.numBasis) :
    grevilleNode Ξ i =
      (Ξ.degree : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) := rfl

/-- Evaluation formula for `PaperLib.BSpline.grevilleNode`. -/
@[grind =]
theorem grevilleNode_apply (Ξ : KnotVector) (i : Fin Ξ.numBasis) :
    grevilleNode Ξ i =
      (Ξ.degree : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) := rfl

/-- For an open knot vector of degree `1 ≤ Ξ.degree`, the first Greville node equals
`Ξ.firstKnot`. -/
@[simp]
theorem grevilleNode_zero {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    grevilleNode Ξ ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩ = Ξ.firstKnot := by
  rw [grevilleNode_apply]
  have hsum : ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (0 + r) =
      (Ξ.degree : ℝ) * Ξ.firstKnot := by
    have hcon : ∀ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (0 + r) = Ξ.firstKnot := fun r hr ↦
      KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le hΞ
        (by rw [Finset.mem_Icc] at hr; omega)
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- For an open knot vector of degree `1 ≤ Ξ.degree`, the last Greville node equals
`Ξ.lastKnot`. -/
@[simp]
theorem grevilleNode_last {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    grevilleNode Ξ ⟨Ξ.numBasis - 1, Nat.sub_lt (KnotVector.IsOpen.numBasis_pos hΞ) Nat.one_pos⟩ =
      Ξ.lastKnot := by
  rw [grevilleNode_apply]
  have hsum : ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (Ξ.numBasis - 1 + r) =
      (Ξ.degree : ℝ) * Ξ.lastKnot := by
    have hcon : ∀ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (Ξ.numBasis - 1 + r) = Ξ.lastKnot :=
      fun r hr ↦
        KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ
          (by rw [Finset.mem_Icc] at hr; omega)
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The Greville abscissae `grevilleNode Ξ` are strictly increasing on `Fin Ξ.numBasis` when
`hΞ : Ξ.IsOpen` and `hp : 1 ≤ Ξ.degree`. -/
theorem strictMono_grevilleNode {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree) :
    StrictMono (grevilleNode Ξ) := by
  intro i j hij
  rw [grevilleNode_apply, grevilleNode_apply]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (by positivity))
  have hmono := Ξ.expandedKnot_monotone hΞ.isAdmissible
  have hlt_step : Ξ.expandedKnot (i.val + 1) < Ξ.expandedKnot (i.val + 1 + Ξ.degree) :=
    KnotVector.IsOpen.expandedKnot_lt_add_degree_of_pos hΞ (by omega) (by omega)
  have hle_j : ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + 1 + r) ≤
      ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (j.val + r) :=
    Finset.sum_le_sum fun r _ ↦ hmono (by omega)
  have hdiff : ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + 1 + r) -
      ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) =
      Ξ.expandedKnot (i.val + 1 + Ξ.degree) - Ξ.expandedKnot (i.val + 1) := by
    have hsplit1 : Finset.Icc 1 Ξ.degree = insert 1 (Finset.Icc 2 Ξ.degree) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc 1 Ξ.degree = insert Ξ.degree (Finset.Icc 1 (Ξ.degree - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbij : ∑ r ∈ Finset.Icc 1 (Ξ.degree - 1), Ξ.expandedKnot (i.val + 1 + r) =
        ∑ r ∈ Finset.Icc 2 Ξ.degree, Ξ.expandedKnot (i.val + r) :=
      Finset.sum_bij (fun r _ ↦ r + 1)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
          by have := (Finset.mem_Icc.mp hr).2; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
          by have := (Finset.mem_Icc.mp hr).2; omega⟩, by
            have := (Finset.mem_Icc.mp hr).1; omega⟩)
        (fun r _ ↦ by
          rw [show i.val + 1 + r = i.val + (r + 1) by omega])
    conv_lhs =>
      lhs
      rw [hsplit2, Finset.sum_insert (by simp; omega), hbij]
    conv_lhs =>
      rhs
      rw [hsplit1, Finset.sum_insert (by simp)]
    ring
  linarith

/-- Every Greville node `grevilleNode Ξ i` lies in `Ξ.paramInterval`. -/
theorem grevilleNode_mem_paramInterval {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (i : Fin Ξ.numBasis) :
    grevilleNode Ξ i ∈ Ξ.paramInterval := by
  have hmono := (strictMono_grevilleNode hΞ hp).monotone
  have h0 : (⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩ : Fin Ξ.numBasis) ≤ i :=
    Fin.le_def.mpr (Nat.zero_le i.val)
  have h1 : i ≤ ⟨Ξ.numBasis - 1, Nat.sub_lt (KnotVector.IsOpen.numBasis_pos hΞ) Nat.one_pos⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)
  rw [KnotVector.paramInterval_def]
  exact ⟨(grevilleNode_zero hΞ hp).symm.le.trans (hmono h0),
    (hmono h1).trans (grevilleNode_last hΞ hp).le⟩

/-- Every Greville node `grevilleNode Ξ i` satisfies the Schoenberg–Whitney positivity condition
`0 < KnotVector.basisFun Ξ i (grevilleNode Ξ i)`. -/
theorem basisFun_grevilleNode_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (i : Fin Ξ.numBasis) :
    0 < KnotVector.basisFun Ξ i (grevilleNode Ξ i) := by
  have hmem := grevilleNode_mem_paramInterval hΞ hp i
  by_cases hi0 : i.val = 0
  · have heq : i = ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩ := Fin.ext hi0
    rw [heq, grevilleNode_zero hΞ hp,
      KnotVector.basisFun_firstKnot hΞ ⟨0, KnotVector.IsOpen.numBasis_pos hΞ⟩, ite_eq_left rfl]
    exact zero_lt_one
  · by_cases hi_last : i.val = Ξ.numBasis - 1
    · have heq : i =
          ⟨Ξ.numBasis - 1, Nat.sub_lt (KnotVector.IsOpen.numBasis_pos hΞ) Nat.one_pos⟩ :=
        Fin.ext hi_last
      rw [heq, grevilleNode_last hΞ hp, KnotVector.basisFun_lastKnot hΞ _, ite_eq_left rfl]
      exact zero_lt_one
    · have hi_int : 0 < i.val ∧ i.val < Ξ.numBasis - 1 := ⟨Nat.pos_of_ne_zero hi0, by omega⟩
      rw [KnotVector.basisFun_pos_iff_of_interior hΞ hi_int.1 hi_int.2 hmem]
      have hmono := Ξ.expandedKnot_monotone hΞ.isAdmissible
      have hp_pos : (0 : ℝ) < Ξ.degree := by positivity
      have hlow : Ξ.expandedKnot i.val < grevilleNode Ξ i := by
        rw [grevilleNode_apply]
        have hlt_r : Ξ.expandedKnot i.val < Ξ.expandedKnot (i.val + Ξ.degree) :=
          KnotVector.IsOpen.expandedKnot_lt_add_degree_of_pos hΞ hi_int.1 i.isLt
        have hsplit : Finset.Icc 1 Ξ.degree = insert Ξ.degree (Finset.Icc 1 (Ξ.degree - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum_gt : (Ξ.degree : ℝ) * Ξ.expandedKnot i.val <
            ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) := by
          rw [hsplit, Finset.sum_insert (by simp; omega)]
          have hrest : ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot i.val ≤
              ∑ r ∈ Finset.Icc 1 (Ξ.degree - 1), Ξ.expandedKnot (i.val + r) := by
            calc ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot i.val
                = ∑ _r ∈ Finset.Icc 1 (Ξ.degree - 1), Ξ.expandedKnot i.val := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                    show Ξ.degree - 1 + 1 - 1 = Ξ.degree - 1 by omega]
              _ ≤ ∑ r ∈ Finset.Icc 1 (Ξ.degree - 1), Ξ.expandedKnot (i.val + r) :=
                  Finset.sum_le_sum fun r _ ↦ hmono (by omega)
          have hcast : ((Ξ.degree - 1 : ℕ) : ℝ) + 1 = (Ξ.degree : ℝ) := by
            exact_mod_cast (by omega : (Ξ.degree - 1) + 1 = Ξ.degree)
          have hmul_eq : ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot i.val + Ξ.expandedKnot i.val =
              (Ξ.degree : ℝ) * Ξ.expandedKnot i.val := by
            rw [← hcast]; ring
          linarith
        calc Ξ.expandedKnot i.val = (Ξ.degree : ℝ)⁻¹ * ((Ξ.degree : ℝ) * Ξ.expandedKnot i.val) := by
              rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
          _ < (Ξ.degree : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) :=
              mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hp_pos)
      have hhigh : grevilleNode Ξ i < Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
        rw [grevilleNode_apply]
        have hlt_r : Ξ.expandedKnot (i.val + 1) < Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
          have h1 := KnotVector.IsOpen.expandedKnot_lt_add_degree_of_pos hΞ
            (by omega : 0 < i.val + 1) (by omega : i.val + 1 < Ξ.numBasis)
          rwa [show i.val + 1 + Ξ.degree = i.val + Ξ.degree + 1 by omega] at h1
        have hsplit : Finset.Icc 1 Ξ.degree = insert 1 (Finset.Icc 2 Ξ.degree) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum_lt : ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r) <
            (Ξ.degree : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
          rw [hsplit, Finset.sum_insert (by simp)]
          have hrest : ∑ r ∈ Finset.Icc 2 Ξ.degree, Ξ.expandedKnot (i.val + r) ≤
              ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
            calc ∑ r ∈ Finset.Icc 2 Ξ.degree, Ξ.expandedKnot (i.val + r)
                ≤ ∑ _r ∈ Finset.Icc 2 Ξ.degree, Ξ.expandedKnot (i.val + Ξ.degree + 1) :=
                  Finset.sum_le_sum fun r hr ↦ hmono (by rw [Finset.mem_Icc] at hr; omega)
              _ = ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
                    show Ξ.degree + 1 - 2 = Ξ.degree - 1 by omega]
          have hcast : ((Ξ.degree - 1 : ℕ) : ℝ) + 1 = (Ξ.degree : ℝ) := by
            exact_mod_cast (by omega : (Ξ.degree - 1) + 1 = Ξ.degree)
          have hmul_eq : Ξ.expandedKnot (i.val + Ξ.degree + 1) +
              ((Ξ.degree - 1 : ℕ) : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1) =
              (Ξ.degree : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
            rw [← hcast]; ring
          linarith
        calc (Ξ.degree : ℝ)⁻¹ * ∑ r ∈ Finset.Icc 1 Ξ.degree, Ξ.expandedKnot (i.val + r)
            < (Ξ.degree : ℝ)⁻¹ * ((Ξ.degree : ℝ) * Ξ.expandedKnot (i.val + Ξ.degree + 1)) :=
              mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hp_pos)
          _ = Ξ.expandedKnot (i.val + Ξ.degree + 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      exact ⟨hlow, hhigh⟩

/-- The collocation matrix at the Greville abscissae has strictly positive determinant. -/
theorem det_collocationMatrix_grevilleNode_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) :
    0 < (collocationMatrix Ξ (grevilleNode Ξ)).det :=
  det_collocationMatrix_pos hΞ hp (grevilleNode_mem_paramInterval hΞ hp)
    (strictMono_grevilleNode hΞ hp) (basisFun_grevilleNode_pos hΞ hp)

/-- **Unisolvence of Greville abscissae**: `collocationMatrix Ξ (grevilleNode Ξ)` is invertible
whenever `Ξ` is open and `1 ≤ Ξ.degree`. -/
theorem isUnit_det_collocationMatrix_grevilleNode {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (hp : 1 ≤ Ξ.degree) :
    IsUnit (collocationMatrix Ξ (grevilleNode Ξ)).det :=
  (det_collocationMatrix_grevilleNode_pos hΞ hp).ne'.isUnit

end PaperLib.BSpline
