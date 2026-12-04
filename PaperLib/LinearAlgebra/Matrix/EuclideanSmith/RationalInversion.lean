module

public import PaperLib.LinearAlgebra.Matrix.EuclideanSmith.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rational Lifting, Pole-Avoidance Subrings, Smith Solution Parametrization, and Invariant Zeros

This module develops rational-function lifting, subring-regular matrix inversion, and point
evaluation over polynomial matrices `Matrix (Fin k) (Fin m) K[X]` (`[Field K]`), building on the
monic rectangular Smith normal form and unimodular block partitions from
`PaperLib.LinearAlgebra.Matrix.EuclideanSmith.Basic`.

## Main declarations

* `PaperLib.Matrix.toRatFuncMat`, `PaperLib.Matrix.toRatFuncMat_def`,
  `PaperLib.Matrix.toRatFuncMat_apply`, `PaperLib.Matrix.toRatFuncMat_zero`,
  `PaperLib.Matrix.toRatFuncMat_one`, `PaperLib.Matrix.toRatFuncMat_neg`,
  `PaperLib.Matrix.toRatFuncMat_add`, `PaperLib.Matrix.toRatFuncMat_sub`,
  `PaperLib.Matrix.toRatFuncMat_mul`, `PaperLib.Matrix.toRatFuncMat_transpose`,
  `PaperLib.Matrix.toRatFuncMat_diagonal`, `PaperLib.Matrix.toRatFuncMat_rectDiagonal`,
  `PaperLib.Matrix.toRatFuncMat_colsPrefix`, `PaperLib.Matrix.toRatFuncMat_colsSuffix`,
  `PaperLib.Matrix.toRatFuncMat_rowsPrefix`, `PaperLib.Matrix.toRatFuncMat_rowsSuffix`,
  `PaperLib.Matrix.toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix`: entrywise
  rational-function lifting of polynomial matrices and block compatibility.
* `PaperLib.Matrix.toRatFuncGL`, `PaperLib.Matrix.toRatFuncGL_def`,
  `PaperLib.Matrix.coe_toRatFuncGL`, `PaperLib.Matrix.coe_inv_toRatFuncGL`: group homomorphism
  lifting `GL (Fin k) K[X]` to `GL (Fin k) (RatFunc K)`.
* `PaperLib.Matrix.avoidPoleSubring`, `PaperLib.Matrix.avoidPoleSubring_def`,
  `PaperLib.Matrix.mem_avoidPoleSubring_iff`, `PaperLib.Matrix.algebraMap_mem_avoidPoleSubring`,
  `PaperLib.Matrix.div_poly_mem_avoidPoleSubring_iff`,
  `PaperLib.Matrix.div_poly_mem_avoidPoleSubring_of_rootMultiplicity_le`,
  `PaperLib.Matrix.div_poly_mem_avoidPoleSubring_iff'`,
  `PaperLib.Matrix.inv_algebraMap_mem_avoidPoleSubring_iff`,
  `PaperLib.Matrix.eval_map_eq_zero_of_div_poly_mem_avoidPoleSubring`,
  `PaperLib.Matrix.div_poly_mem_avoidPoleSubring_iff_eval_of_rootMultiplicity_le_one`,
  `PaperLib.Matrix.div_poly_mem_avoidPoleSubring_iff_eval_of_simple_root`: subring of rational
  functions whose denominators avoid poles on `Ω : Set L` along `φ : K →+* L`, with exact
  root-multiplicity divisibility and simple-root cancellation criteria.
* `PaperLib.Matrix.rank_toRatFuncMat_eq`, `PaperLib.Matrix.mem_range_toRatFuncMat_iff_rowsSuffix`,
  `PaperLib.Matrix.mem_range_toRatFuncMat_iff_proj`,
  `PaperLib.Matrix.range_submatrix_cols_eq_of_rank_eq`,
  `PaperLib.Matrix.range_submatrix_cols_eq_of_linearIndependent`: normal rank, row-annihilator and
  idempotent-projector column-image characterizations, and column-basis range equality.
* `PaperLib.Matrix.smithRightInverseMat`, `PaperLib.Matrix.smithRightInverseMat_def`,
  `PaperLib.Matrix.toRatFuncMat_mul_smithRightInverseMat`,
  `PaperLib.Matrix.smithRightInverseMat_mul_toRatFuncMat`,
  `PaperLib.Matrix.colsSuffix_mul_rowsSuffix_inv_eq_one_sub`,
  `PaperLib.Matrix.mulVec_toRatFuncMat_eq_iff_smith`,
  `PaperLib.Matrix.smithRightInverseMat_mul_toRatFuncMat_eq_one`,
  `PaperLib.Matrix.leftInverse_mulVec_eq_smithRightInverseMat`: Smith right/pseudoinverse matrix,
  complete rational solution parametrization, and uniqueness of left-inverse action on the column
  range.
* `PaperLib.Matrix.mem_subring_mulVec_toRatFuncMat_eq_iff`,
  `PaperLib.Matrix.exists_mem_subring_mulVec_toRatFuncMat_eq_iff`: complete subring-regular
  solvability criterion and solution parametrization for any subring `S : Subring (RatFunc K)`
  containing `K[X]`.
* `PaperLib.Matrix.exists_mul_eq_one_of_rect_snf_isUnit`,
  `PaperLib.Matrix.exists_mul_eq_one_iff_rect_snf_ones`, `PaperLib.Matrix.adapted_forney_theorem`,
  `PaperLib.Matrix.adapted_forney_theorem_of_smith`,
  `PaperLib.Matrix.adapted_forney_theorem_mulVec`: adapted Forney polynomial-primitivity theorems.
* `PaperLib.Matrix.evalPolyMat`, `PaperLib.Matrix.evalPolyMat_def`,
  `PaperLib.Matrix.evalPolyMat_apply`, `PaperLib.Matrix.evalPolyMat_zero`,
  `PaperLib.Matrix.evalPolyMat_one`, `PaperLib.Matrix.evalPolyMat_neg`,
  `PaperLib.Matrix.evalPolyMat_add`, `PaperLib.Matrix.evalPolyMat_sub`,
  `PaperLib.Matrix.evalPolyMat_mul`, `PaperLib.Matrix.evalPolyMat_transpose`,
  `PaperLib.Matrix.evalPolyMat_diagonal`, `PaperLib.Matrix.evalPolyMat_rectDiagonal`,
  `PaperLib.Matrix.evalPolyMat_unit_isUnit`, `PaperLib.Matrix.rank_evalPolyMat_mul_GL_left`,
  `PaperLib.Matrix.rank_evalPolyMat_mul_GL_right`, `PaperLib.Matrix.rank_evalPolyMat_eq`,
  `PaperLib.Matrix.rank_evalPolyMat_lt_iff`: polynomial matrix evaluation, unimodular invariance of
  evaluated rank, and invariant-zero rank-drop characterization.
* `PaperLib.Matrix.smith_rational_rhp_witness_two_by_three`,
  `PaperLib.Matrix.smith_rational_witness_rank_deficient_two_by_two`: concrete closed-RHP
  regularity, rational solvability/obstruction, and invariant-zero rank-drop witnesses over `ℝ[X]`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open Polynomial

/-! ### Rational lifting and subring regularity -/

section RationalLifting

section RatLift

variable (K : Type*) [Field K]

/-- Entrywise rational-function lifting `Matrix (Fin k) (Fin m) K[X] → Matrix (Fin k) (Fin m)
(RatFunc K)` induced by `algebraMap K[X] (RatFunc K)`. -/
@[expose] noncomputable def toRatFuncMat {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) :
    Matrix (Fin k) (Fin m) (RatFunc K) :=
  A.map (algebraMap K[X] (RatFunc K))

/-- Definitional equation for `PaperLib.Matrix.toRatFuncMat`. -/
theorem toRatFuncMat_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) :
    toRatFuncMat K A = A.map (algebraMap K[X] (RatFunc K)) := rfl

@[simp, grind =]
theorem toRatFuncMat_apply {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (i : Fin k) (j : Fin m) :
    toRatFuncMat K A i j = algebraMap K[X] (RatFunc K) (A i j) := rfl

@[simp, grind =]
theorem toRatFuncMat_zero (k m : ℕ) :
    toRatFuncMat K (0 : Matrix (Fin k) (Fin m) K[X]) = 0 := by ext i j; simp

@[simp, grind =]
theorem toRatFuncMat_one (k : ℕ) :
    toRatFuncMat K (1 : Matrix (Fin k) (Fin k) K[X]) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp, grind =]
theorem toRatFuncMat_neg {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) :
    toRatFuncMat K (-A) = -toRatFuncMat K A := by ext i j; simp

@[simp, grind =]
theorem toRatFuncMat_add {k m : ℕ} (A B : Matrix (Fin k) (Fin m) K[X]) :
    toRatFuncMat K (A + B) = toRatFuncMat K A + toRatFuncMat K B := by ext i j; simp

@[simp, grind =]
theorem toRatFuncMat_sub {k m : ℕ} (A B : Matrix (Fin k) (Fin m) K[X]) :
    toRatFuncMat K (A - B) = toRatFuncMat K A - toRatFuncMat K B := by ext i j; simp

@[simp, grind =]
theorem toRatFuncMat_mul {k n m : ℕ} (A : Matrix (Fin k) (Fin n) K[X])
    (B : Matrix (Fin n) (Fin m) K[X]) :
    toRatFuncMat K (A * B) = toRatFuncMat K A * toRatFuncMat K B := by
  ext i j; simp [Matrix.mul_apply]

@[simp, grind =]
theorem toRatFuncMat_transpose {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) :
    toRatFuncMat K Aᵀ = (toRatFuncMat K A)ᵀ := rfl

@[simp, grind =]
theorem toRatFuncMat_diagonal {r : ℕ} (d : Fin r → K[X]) :
    toRatFuncMat K (diagonal d) = diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) := by
  ext i j; by_cases h : i = j <;> simp [h]

@[simp, grind =]
theorem toRatFuncMat_rectDiagonal (k m : ℕ) {r : ℕ} (d : Fin r → K[X]) :
    toRatFuncMat K (rectDiagonal k m d) =
      rectDiagonal k m (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) := by
  ext i j
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · simp [rectDiagonal_apply_same _ _ _ i j h.1 h.2]
  · simp [rectDiagonal_def, h]

@[simp, grind =]
theorem toRatFuncMat_colsPrefix {k r : ℕ} (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) K[X]) :
    toRatFuncMat K (colsPrefix hrk M) = colsPrefix hrk (toRatFuncMat K M) := by
  ext i j; simp [colsPrefix_apply]

@[simp, grind =]
theorem toRatFuncMat_colsSuffix {k r : ℕ} (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) K[X]) :
    toRatFuncMat K (colsSuffix hrk M) = colsSuffix hrk (toRatFuncMat K M) := by
  ext i j; simp [colsSuffix_apply]

@[simp, grind =]
theorem toRatFuncMat_rowsPrefix {k r : ℕ} (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) K[X]) :
    toRatFuncMat K (rowsPrefix hrk M) = rowsPrefix hrk (toRatFuncMat K M) := by
  ext i j; simp [rowsPrefix_apply]

@[simp, grind =]
theorem toRatFuncMat_rowsSuffix {k r : ℕ} (hrk : r ≤ k) (M : Matrix (Fin k) (Fin k) K[X]) :
    toRatFuncMat K (rowsSuffix hrk M) = rowsSuffix hrk (toRatFuncMat K M) := by
  ext i j; simp [rowsSuffix_apply]

/-- Entrywise lifting of `GL (Fin k) K[X]` into `GL (Fin k) (RatFunc K)`. -/
@[expose] noncomputable def toRatFuncGL (k : ℕ) : GL (Fin k) K[X] →* GL (Fin k) (RatFunc K) :=
  Matrix.GeneralLinearGroup.map (algebraMap K[X] (RatFunc K))

/-- Definitional equation for `PaperLib.Matrix.toRatFuncGL`. -/
theorem toRatFuncGL_def (k : ℕ) :
    toRatFuncGL K k = Matrix.GeneralLinearGroup.map (algebraMap K[X] (RatFunc K)) := rfl

@[simp, grind =]
theorem coe_toRatFuncGL {k : ℕ} (U : GL (Fin k) K[X]) :
    (toRatFuncGL K k U : Matrix (Fin k) (Fin k) (RatFunc K)) =
      toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]) := rfl

@[grind =]
theorem coe_inv_toRatFuncGL {k : ℕ} (U : GL (Fin k) K[X]) :
    (↑(toRatFuncGL K k U)⁻¹ : Matrix (Fin k) (Fin k) (RatFunc K)) =
      toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X]) := by
  rw [← map_inv]; rfl

end RatLift

section AvoidPoleSubring

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) (Ω : Set L)

/-- The subring of rational functions in `RatFunc K` whose normalized denominators (mapped along
`φ : K →+* L`) have no roots on `Ω : Set L`. -/
@[expose] def avoidPoleSubring : Subring (RatFunc K) where
  carrier := {f : RatFunc K | ∀ z ∈ Ω, (f.denom.map φ).eval z ≠ 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy z hz hzero := by
    have hmul : (x.denom.map φ).eval z * (y.denom.map φ).eval z = 0 := by
      rw [← Polynomial.eval_mul, ← Polynomial.map_mul]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd φ (RatFunc.denom_add_dvd x y)) hzero
    exact (mul_eq_zero.mp hmul).elim (hx z hz) (hy z hz)
  neg_mem' {x} hx z hz hzero := by
    have hdvd : (-x).denom ∣ x.denom := by
      rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero x)]
      exact ⟨-x.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
    exact hx z hz (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd φ hdvd) hzero)
  mul_mem' {x y} hx hy z hz hzero := by
    have hmul : (x.denom.map φ).eval z * (y.denom.map φ).eval z = 0 := by
      rw [← Polynomial.eval_mul, ← Polynomial.map_mul]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (Polynomial.map_dvd φ (RatFunc.denom_mul_dvd x y)) hzero
    exact (mul_eq_zero.mp hmul).elim (hx z hz) (hy z hz)

/-- Definitional carrier equation for `PaperLib.Matrix.avoidPoleSubring`. -/
theorem avoidPoleSubring_def :
    (avoidPoleSubring φ Ω : Set (RatFunc K)) =
      {f : RatFunc K | ∀ z ∈ Ω, (f.denom.map φ).eval z ≠ 0} := rfl

@[grind =]
theorem mem_avoidPoleSubring_iff (f : RatFunc K) :
    f ∈ avoidPoleSubring φ Ω ↔ ∀ z ∈ Ω, (f.denom.map φ).eval z ≠ 0 := Iff.rfl

/-- Every polynomial in `K[X]` lies in `avoidPoleSubring φ Ω`. -/
theorem algebraMap_mem_avoidPoleSubring (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ avoidPoleSubring φ Ω := by simp [mem_avoidPoleSubring_iff]

private lemma not_eval_num_and_denom_eq_zero (f : RatFunc K) (z : L)
    (hnum : (f.num.map φ).eval z = 0) (hden : (f.denom.map φ).eval z = 0) : False := by
  obtain ⟨a, b, hab⟩ := show IsCoprime (f.num.map φ) (f.denom.map φ) by
    simpa only [Polynomial.coe_mapRingHom] using
      (RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom φ)
  have hev := congrArg (Polynomial.eval z) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, hnum, hden, mul_zero, add_zero,
    Polynomial.eval_one] at hev
  exact zero_ne_one hev

/-- Exact root-multiplicity divisibility characterization of membership in `avoidPoleSubring φ Ω`
for a quotient of nonzero polynomials `p, q : K[X]` (since Mathlib assigns `0` as the root
multiplicity of the zero polynomial). -/
theorem div_poly_mem_avoidPoleSubring_iff {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈ avoidPoleSubring φ Ω ↔
      ∀ z ∈ Ω, (q.map φ).rootMultiplicity z ≤ (p.map φ).rootMultiplicity z := by
  let f : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hmul : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hfne : f ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
  have hnum_ne : f.num.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr (RatFunc.num_ne_zero hfne)
  have hden_ne : f.denom.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr (RatFunc.denom_ne_zero f)
  have hp_ne : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hp
  have hq_ne : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
  have hmap : f.num.map φ * q.map φ = p.map φ * f.denom.map φ := by
    simpa only [Polynomial.map_mul] using congrArg (Polynomial.map φ) hmul
  have hsum (z : L) : (f.num.map φ).rootMultiplicity z + (q.map φ).rootMultiplicity z =
      (p.map φ).rootMultiplicity z + (f.denom.map φ).rootMultiplicity z := by
    rw [← Polynomial.rootMultiplicity_mul (mul_ne_zero hnum_ne hq_ne), hmap,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp_ne hden_ne)]
  rw [mem_avoidPoleSubring_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz heval ↦ ?_⟩
  · have hden0 : (f.denom.map φ).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero (fun hr ↦ h z hz hr)
    have := hsum z; omega
  · have hnum0 : (f.num.map φ).rootMultiplicity z = 0 :=
      Polynomial.rootMultiplicity_eq_zero fun h0 ↦ not_eval_num_and_denom_eq_zero φ f z h0 heval
    have hden_pos : 0 < (f.denom.map φ).rootMultiplicity z :=
      (Polynomial.rootMultiplicity_pos hden_ne).mpr heval
    have := hsum z; have := h z hz; omega

/-- Sufficient root-multiplicity condition for a polynomial quotient `p / q` (`q ≠ 0`) to belong
to `avoidPoleSubring φ Ω`, covering `p = 0` as well. -/
theorem div_poly_mem_avoidPoleSubring_of_rootMultiplicity_le {p q : K[X]} (hq : q ≠ 0)
    (hle : ∀ z ∈ Ω, (q.map φ).rootMultiplicity z ≤ (p.map φ).rootMultiplicity z) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈ avoidPoleSubring φ Ω := by
  by_cases hp : p = 0
  · subst hp; simp
  · exact (div_poly_mem_avoidPoleSubring_iff φ Ω hp hq).mpr hle

/-- Unrestricted characterization of `p / q ∈ avoidPoleSubring φ Ω` for `q ≠ 0`. -/
theorem div_poly_mem_avoidPoleSubring_iff' {p q : K[X]} (hq : q ≠ 0) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈ avoidPoleSubring φ Ω ↔
      p = 0 ∨ ∀ z ∈ Ω, (q.map φ).rootMultiplicity z ≤ (p.map φ).rootMultiplicity z := by
  by_cases hp : p = 0
  · subst hp; simp
  · simp [hp, div_poly_mem_avoidPoleSubring_iff φ Ω hp hq]

/-- Multiplicative inverse of a nonzero polynomial `q : K[X]` belongs to `avoidPoleSubring φ Ω`
if and only if `q.map φ` has no roots in `Ω`. -/
theorem inv_algebraMap_mem_avoidPoleSubring_iff {q : K[X]} (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) q)⁻¹ ∈ avoidPoleSubring φ Ω ↔
      ∀ z ∈ Ω, (q.map φ).eval z ≠ 0 := by
  have h1 : (algebraMap K[X] (RatFunc K) q)⁻¹ =
      algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) q := by rw [map_one, one_div]
  rw [h1, div_poly_mem_avoidPoleSubring_iff φ Ω one_ne_zero hq]
  have hq_ne : q.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hq
  refine forall₂_congr fun z _ ↦ ?_
  rw [Polynomial.map_one, ← Polynomial.C_1, Polynomial.rootMultiplicity_C, Nat.le_zero,
    Polynomial.rootMultiplicity_eq_zero_iff, Polynomial.IsRoot.def]
  simp [hq_ne]

/-- If `p / q` (`q ≠ 0`) avoids poles on `Ω` and `z ∈ Ω` is a root of `q.map φ`, then `z` is also
a root of `p.map φ`. -/
theorem eval_map_eq_zero_of_div_poly_mem_avoidPoleSubring {φ : K →+* L} {Ω : Set L}
    {p q : K[X]} (hq : q ≠ 0) {z : L} (hz : z ∈ Ω)
    (hmem : algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈
      avoidPoleSubring φ Ω) (hroot : (q.map φ).eval z = 0) : (p.map φ).eval z = 0 := by
  let f : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hmul : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hev := congrArg (fun r : K[X] ↦ (r.map φ).eval z) hmul
  simp only [Polynomial.map_mul, Polynomial.eval_mul, hroot, mul_zero] at hev
  exact (mul_eq_zero.mp hev.symm).resolve_right ((mem_avoidPoleSubring_iff φ Ω f).mp hmem z hz)

/-- When `q.map φ` has only simple roots on `Ω`, a quotient `p / q` (`q ≠ 0`) belongs to
`avoidPoleSubring φ Ω` if and only if every root of `q.map φ` in `Ω` is a root of `p.map φ`. -/
theorem div_poly_mem_avoidPoleSubring_iff_eval_of_rootMultiplicity_le_one {p q : K[X]}
    (hq : q ≠ 0) (hsimple : ∀ z ∈ Ω, (q.map φ).rootMultiplicity z ≤ 1) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈ avoidPoleSubring φ Ω ↔
      ∀ z ∈ Ω, (q.map φ).eval z = 0 → (p.map φ).eval z = 0 := by
  refine ⟨fun hmem z hz hroot ↦
      eval_map_eq_zero_of_div_poly_mem_avoidPoleSubring hq hz hmem hroot, fun hroots ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; simp
  · refine div_poly_mem_avoidPoleSubring_of_rootMultiplicity_le φ Ω hq fun z hz ↦ ?_
    by_cases hqz : (q.map φ).eval z = 0
    · have hp_ne : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hp
      exact (hsimple z hz).trans ((Polynomial.rootMultiplicity_pos hp_ne).mpr (hroots z hz hqz))
    · rw [Polynomial.rootMultiplicity_eq_zero hqz]; exact Nat.zero_le _

/-- Simple-root cancellation equivalence at a single point `z : L`: if `(q.map φ).eval z = 0` and
`(q.map φ).rootMultiplicity z = 1`, then `p / q ∈ avoidPoleSubring φ {z}` if and only if
`(p.map φ).eval z = 0`. -/
theorem div_poly_mem_avoidPoleSubring_iff_eval_of_simple_root {p q : K[X]} {z : L}
    (hroot : (q.map φ).eval z = 0) (hmult : (q.map φ).rootMultiplicity z = 1) :
    algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q ∈ avoidPoleSubring φ {z} ↔
      (p.map φ).eval z = 0 := by
  have hq : q ≠ 0 := fun h0 ↦ by subst h0; simp at hmult
  rw [div_poly_mem_avoidPoleSubring_iff_eval_of_rootMultiplicity_le_one φ {z} hq
    (fun w hw ↦ by subst hw; exact hmult.le)]
  exact ⟨fun h ↦ h z rfl hroot, fun hp w hw _ ↦ by subst hw; exact hp⟩

end AvoidPoleSubring

end RationalLifting

/-! ### Normal rank, column image, and linearly independent column span -/

section NormalRankAndImage

private lemma diagonal_mul_diagonal_inv {K : Type*} [Field K] {r : ℕ} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0) :
    diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
        diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, diagonal_eq_one]
  exact funext fun i ↦ mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero (hd i))

private lemma diagonal_inv_mul_diagonal {K : Type*} [Field K] {r : ℕ} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0) :
    diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
        diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) = 1 := by
  rw [diagonal_mul_diagonal, diagonal_eq_one]
  exact funext fun i ↦ inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero (hd i))

private lemma toRatFunc_rowsPrefix_inv_mul_colsPrefix {K : Type*} [Field K] {m r : ℕ}
    (hrm : r ≤ m) (V : GL (Fin m) K[X]) :
    rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
      colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) = 1 := by
  simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
    rowsPrefix_inv_mul_colsPrefix hrm (toRatFuncGL K m V)

private lemma toRatFunc_rowsPrefix_mul_colsPrefix_inv {K : Type*} [Field K] {k r : ℕ}
    (hrk : r ≤ k) (U : GL (Fin k) K[X]) :
    rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
      colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) = 1 := by
  simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
    rowsPrefix_mul_colsPrefix_inv hrk (toRatFuncGL K k U)

private lemma toRatFunc_colsPrefix_inv_mul_rowsPrefix_add {K : Type*} [Field K] {k r : ℕ}
    (hrk : r ≤ k) (U : GL (Fin k) K[X]) :
    colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) +
      colsSuffix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) = 1 := by
  simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
    colsPrefix_inv_mul_rowsPrefix_add hrk (toRatFuncGL K k U)

/-- Rational lifting of the unimodular block reconstruction from a rectangular polynomial Smith
normal form. -/
theorem toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix {K : Type*} [Field K]
    {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) :
    toRatFuncMat K A =
      colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
        rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) := by
  have hA := congrArg (toRatFuncMat K) (eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF)
  simpa only [toRatFuncMat_mul, toRatFuncMat_colsPrefix, toRatFuncMat_diagonal,
    toRatFuncMat_rowsPrefix] using hA

/-- **Normal rank from rectangular polynomial Smith normal form.** If `U * A * V = rectDiagonal k
m d` with nonzero invariant factors `d : Fin r → K[X]`, then `toRatFuncMat K A` has rank `r` over
`RatFunc K`. -/
theorem rank_toRatFuncMat_eq {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) :
    (toRatFuncMat K A).rank = r := by
  have hfac := toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF
  have hle : (toRatFuncMat K A).rank ≤ r := by
    rw [hfac, Matrix.mul_assoc]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  have hextr := congrArg (toRatFuncMat K) (rowsPrefix_mul_colsPrefix_of_mul_mul_eq hrk hrm hSNF)
  simp only [toRatFuncMat_mul, toRatFuncMat_rowsPrefix, toRatFuncMat_colsPrefix,
    toRatFuncMat_diagonal] at hextr
  have hD_unit : IsUnit (diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i))) :=
    ⟨⟨diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)),
      diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹),
      diagonal_mul_diagonal_inv hd, diagonal_inv_mul_diagonal hd⟩, rfl⟩
  have hr_eq : (diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i))).rank = r := by
    simpa only [Fintype.card_fin] using rank_of_isUnit _ hD_unit
  have hge : r ≤ (toRatFuncMat K A).rank := by
    calc r = (diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i))).rank := hr_eq.symm
      _ = (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
            toRatFuncMat K A *
            colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X]))).rank := by
          rw [hextr]
      _ ≤ (toRatFuncMat K A).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- **Column-image annihilator characterization.** A rational vector `y : Fin k → RatFunc K` lies
in the column space of `toRatFuncMat K A` if and only if it is annihilated on the left by the
trailing `(k - r)` rows of `toRatFuncMat K U`. -/
theorem mem_range_toRatFuncMat_iff_rowsSuffix {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (y : Fin k → RatFunc K) :
    y ∈ LinearMap.range (toRatFuncMat K A).mulVecLin ↔
      rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y = 0 := by
  have hann : rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
      toRatFuncMat K A = 0 := by
    have h0 := congrArg (toRatFuncMat K) (rowsSuffix_mul_eq_zero_of_mul_mul_eq hrk hrm hSNF)
    simpa only [toRatFuncMat_mul, toRatFuncMat_rowsSuffix, toRatFuncMat_zero] using h0
  constructor
  · rintro ⟨u, rfl⟩; rw [mulVecLin_apply, mulVec_mulVec, hann, zero_mulVec]
  · intro hy
    let w : Fin r → RatFunc K :=
      diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *ᵥ
        (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y)
    refine ⟨colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ w, ?_⟩
    rw [mulVecLin_apply, toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF]
    have hV := toRatFunc_rowsPrefix_inv_mul_colsPrefix hrm V
    have hU := toRatFunc_colsPrefix_inv_mul_rowsPrefix_add hrk U
    calc (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
          diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
          rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X]))) *ᵥ
          (colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ w)
        = colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *ᵥ
            (diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *ᵥ
              ((rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
                colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X]))) *ᵥ w)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
            rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))) *ᵥ y := by
          rw [hV, one_mulVec]
          simp only [w, mulVec_mulVec, ← Matrix.mul_assoc, diagonal_mul_diagonal_inv hd,
            Matrix.one_mul]
      _ = y := by
          have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) (RatFunc K) ↦ M *ᵥ y) hU
          simpa [add_mulVec, ← mulVec_mulVec, hy, one_mulVec] using h1

/-- **Column-image projector characterization.** A rational vector `y : Fin k → RatFunc K` lies
in the column space of `toRatFuncMat K A` if and only if it is fixed by the oblique projection
`(↑U⁻¹)_{*, <r} * U_{<r, *}`. -/
theorem mem_range_toRatFuncMat_iff_proj {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (y : Fin k → RatFunc K) :
    y ∈ LinearMap.range (toRatFuncMat K A).mulVecLin ↔
      (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))) *ᵥ y = y := by
  rw [mem_range_toRatFuncMat_iff_rowsSuffix hrk hrm hd hSNF]
  have hres := toRatFunc_colsPrefix_inv_mul_rowsPrefix_add hrk U
  have horth : rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
      colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) = 0 := by
    simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
      rowsSuffix_mul_colsPrefix_inv hrk (toRatFuncGL K k U)
  constructor
  · intro hy
    have h1 := congrArg (fun M : Matrix (Fin k) (Fin k) (RatFunc K) ↦ M *ᵥ y) hres
    simpa [add_mulVec, ← mulVec_mulVec, hy, one_mulVec] using h1
  · intro hproj
    calc rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y
        = ((rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
            colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X]))) *
            rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))) *ᵥ y := by
          conv_lhs => rw [← hproj]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [horth, Matrix.zero_mul, zero_mulVec]

/-- Over any field `F`, any `r` linearly independent columns of a rank-`r` matrix `M` span the
entire column space of `M`. -/
theorem range_submatrix_cols_eq_of_rank_eq {F : Type*} [Field F] {k m r : ℕ}
    {M : Matrix (Fin k) (Fin m) F} (hRank : M.rank = r) (idx : Fin r → Fin m)
    (hIndep : LinearIndependent F (M.submatrix id idx).col) :
    LinearMap.range (M.submatrix id idx).mulVecLin = LinearMap.range M.mulVecLin := by
  have hle : LinearMap.range (M.submatrix id idx).mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa [col_submatrix_eq_comp] using col_mem_range_mulVecLin M (idx j)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [Matrix.range_mulVecLin, finrank_span_eq_card hIndep, Fintype.card_fin, ← Matrix.rank, hRank]

/-- Any `r` linearly independent columns of `toRatFuncMat K A` span its entire column space,
given a rectangular polynomial Smith normal form of rank `r`. -/
theorem range_submatrix_cols_eq_of_linearIndependent {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (idx : Fin r → Fin m)
    (hIndep : LinearIndependent (RatFunc K) ((toRatFuncMat K A).submatrix id idx).col) :
    LinearMap.range ((toRatFuncMat K A).submatrix id idx).mulVecLin =
      LinearMap.range (toRatFuncMat K A).mulVecLin :=
  range_submatrix_cols_eq_of_rank_eq (rank_toRatFuncMat_eq hrk hrm hd hSNF) idx hIndep

end NormalRankAndImage

/-! ### Smith rational solution parametrization, left inverses, and adapted Forney's theorem -/

section SmithParametrization

/-- Canonical rational generalized inverse `V_{*, <r} * diag(d⁻¹) * U_{<r, *}` associated to a
rectangular polynomial Smith normal form `U * A * V = rectDiagonal k m d`. -/
@[expose] noncomputable def smithRightInverseMat {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (U : GL (Fin k) K[X]) (V : GL (Fin m) K[X])
    (d : Fin r → K[X]) : Matrix (Fin m) (Fin k) (RatFunc K) :=
  colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
    diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
    rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))

/-- Definitional equation for `PaperLib.Matrix.smithRightInverseMat`. -/
theorem smithRightInverseMat_def {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (U : GL (Fin k) K[X]) (V : GL (Fin m) K[X])
    (d : Fin r → K[X]) :
    smithRightInverseMat hrk hrm U V d =
      colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) := rfl

/-- Right multiplication by `smithRightInverseMat` projects onto the column space of
`toRatFuncMat K A`. -/
theorem toRatFuncMat_mul_smithRightInverseMat {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) :
    toRatFuncMat K A * smithRightInverseMat hrk hrm U V d =
      colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) := by
  rw [toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF,
    smithRightInverseMat_def]
  calc (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
        rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X]))) *
        (colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
          diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
          rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])))
      = colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
          (diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
            (rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
              colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X]))) *
            diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹)) *
          rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) := by
        simp only [Matrix.mul_assoc]
    _ = colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
          rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) := by
        rw [toRatFunc_rowsPrefix_inv_mul_colsPrefix hrm V, Matrix.mul_one,
          diagonal_mul_diagonal_inv hd, Matrix.mul_one]

/-- Left multiplication of `toRatFuncMat K A` by `smithRightInverseMat` yields the complementary
domain projector `V_{*, <r} * (↑V⁻¹)_{<r, *}`. -/
theorem smithRightInverseMat_mul_toRatFuncMat {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) :
    smithRightInverseMat hrk hrm U V d * toRatFuncMat K A =
      colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) := by
  rw [smithRightInverseMat_def,
    toRatFuncMat_eq_colsPrefix_mul_diagonal_mul_rowsPrefix hrk hrm hSNF]
  calc (colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))) *
        (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
          diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i)) *
          rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])))
      = colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
          (diagonal (fun i ↦ (algebraMap K[X] (RatFunc K) (d i))⁻¹) *
            (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *
              colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X]))) *
            diagonal (fun i ↦ algebraMap K[X] (RatFunc K) (d i))) *
          rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) := by
        simp only [Matrix.mul_assoc]
    _ = colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
          rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) := by
        rw [toRatFunc_rowsPrefix_mul_colsPrefix_inv hrk U, Matrix.mul_one,
          diagonal_inv_mul_diagonal hd, Matrix.mul_one]

/-- Complementary projector identity `V_{*, ≥r} * (↑V⁻¹)_{≥r, *} = 1 - V_{*, <r} * (↑V⁻¹)_{<r, *}`
for the rational lift of `V : GL (Fin m) K[X]`. -/
theorem colsSuffix_mul_rowsSuffix_inv_eq_one_sub {K : Type*} [Field K] {m r : ℕ}
    (hrm : r ≤ m) (V : GL (Fin m) K[X]) :
    colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) =
      1 - colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) := by
  have hsum : colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
      rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) +
      colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
        rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) = 1 := by
    simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
      colsPrefix_mul_rowsPrefix_inv_add hrm (toRatFuncGL K m V)
  exact eq_sub_of_add_eq' hsum

/-- **Complete Smith rational solution parametrization.** For any `u : Fin m → RatFunc K` and
`y : Fin k → RatFunc K`, `toRatFuncMat K A *ᵥ u = y` if and only if `U_{≥r, *} *ᵥ y = 0` and
`u = smithRightInverseMat hrk hrm U V d *ᵥ y + V_{*, ≥r} *ᵥ κ` for some
`κ : Fin (m - r) → RatFunc K`. -/
theorem mulVec_toRatFuncMat_eq_iff_smith {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (u : Fin m → RatFunc K) (y : Fin k → RatFunc K) :
    toRatFuncMat K A *ᵥ u = y ↔
      rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y = 0 ∧
        ∃ κ : Fin (m - r) → RatFunc K,
          u = smithRightInverseMat hrk hrm U V d *ᵥ y +
            colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ κ := by
  constructor
  · intro huy
    refine ⟨(mem_range_toRatFuncMat_iff_rowsSuffix hrk hrm hd hSNF y).mp ⟨u, huy⟩,
      rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *ᵥ u, ?_⟩
    have hprod := smithRightInverseMat_mul_toRatFuncMat hrk hrm hd hSNF
    have hsub := colsSuffix_mul_rowsSuffix_inv_eq_one_sub hrm V
    calc u = (1 : Matrix (Fin m) (Fin m) (RatFunc K)) *ᵥ u := (one_mulVec u).symm
      _ = (colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
            rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) +
            colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
              rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X]))) *ᵥ u := by
          rw [hsub, add_sub_cancel]
      _ = (smithRightInverseMat hrk hrm U V d * toRatFuncMat K A) *ᵥ u +
            (colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *
              rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X]))) *ᵥ u := by
          rw [add_mulVec, hprod]
      _ = smithRightInverseMat hrk hrm U V d *ᵥ y +
            colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ
              (rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *ᵥ u) := by
          rw [← mulVec_mulVec, huy, ← mulVec_mulVec]
  · rintro ⟨hy, κ, rfl⟩
    have hann : toRatFuncMat K A *
        colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) = 0 := by
      have h0 := congrArg (toRatFuncMat K) (mul_colsSuffix_eq_zero_of_mul_mul_eq hrk hrm hSNF)
      simpa only [toRatFuncMat_mul, toRatFuncMat_colsSuffix, toRatFuncMat_zero] using h0
    have hproj : (colsPrefix hrk (toRatFuncMat K (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])) *
        rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X]))) *ᵥ y = y :=
      (mem_range_toRatFuncMat_iff_proj hrk hrm hd hSNF y).mp
        ((mem_range_toRatFuncMat_iff_rowsSuffix hrk hrm hd hSNF y).mpr hy)
    rw [mulVec_add, mulVec_mulVec, toRatFuncMat_mul_smithRightInverseMat hrk hrm hd hSNF,
      mulVec_mulVec, hann, zero_mulVec, add_zero, hproj]

/-- When `r = m` (full column rank), `smithRightInverseMat` is an exact left inverse of
`toRatFuncMat K A`. -/
theorem smithRightInverseMat_mul_toRatFuncMat_eq_one {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (hrm_eq : r = m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) :
    smithRightInverseMat hrk hrm U V d * toRatFuncMat K A = 1 := by
  subst hrm_eq
  rw [smithRightInverseMat_mul_toRatFuncMat hrk hrm hd hSNF]
  have hcp : colsPrefix (le_refl r) (toRatFuncMat K (V : Matrix (Fin r) (Fin r) K[X])) =
      toRatFuncMat K (V : Matrix (Fin r) (Fin r) K[X]) := by ext i j; simp [colsPrefix_apply]
  have hrp : rowsPrefix (le_refl r) (toRatFuncMat K (↑V⁻¹ : Matrix (Fin r) (Fin r) K[X])) =
      toRatFuncMat K (↑V⁻¹ : Matrix (Fin r) (Fin r) K[X]) := by ext i j; simp [rowsPrefix_apply]
  rw [hcp, hrp, ← toRatFuncMat_mul, Units.mul_inv, toRatFuncMat_one]

/-- **Uniqueness of left-inverse action on the column space.** Any left inverse
`L : Matrix (Fin m) (Fin k) (RatFunc K)` satisfying `L * toRatFuncMat K A = 1` agrees with
`smithRightInverseMat hrk hrm U V d` on every vector `y` in the column range of
`toRatFuncMat K A`. -/
theorem leftInverse_mulVec_eq_smithRightInverseMat {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) {L : Matrix (Fin m) (Fin k) (RatFunc K)}
    (hL : L * toRatFuncMat K A = 1) {y : Fin k → RatFunc K}
    (hy : y ∈ LinearMap.range (toRatFuncMat K A).mulVecLin) :
    L *ᵥ y = smithRightInverseMat hrk hrm U V d *ᵥ y := by
  have hy_ann := (mem_range_toRatFuncMat_iff_rowsSuffix hrk hrm hd hSNF y).mp hy
  have hsol : toRatFuncMat K A *ᵥ (smithRightInverseMat hrk hrm U V d *ᵥ y) = y :=
    (mulVec_toRatFuncMat_eq_iff_smith hrk hrm hd hSNF _ y).mpr ⟨hy_ann, 0, by simp⟩
  calc L *ᵥ y = L *ᵥ (toRatFuncMat K A *ᵥ (smithRightInverseMat hrk hrm U V d *ᵥ y)) := by rw [hsol]
    _ = (L * toRatFuncMat K A) *ᵥ (smithRightInverseMat hrk hrm U V d *ᵥ y) := by rw [mulVec_mulVec]
    _ = smithRightInverseMat hrk hrm U V d *ᵥ y := by rw [hL, one_mulVec]

private lemma mulVec_mem_subring {K : Type*} [Field K] {p q : ℕ}
    {S : Subring (RatFunc K)} (M : Matrix (Fin p) (Fin q) (RatFunc K)) (hM : ∀ i j, M i j ∈ S)
    (v : Fin q → RatFunc K) (hv : ∀ j, v j ∈ S) (i : Fin p) : (M *ᵥ v) i ∈ S := by
  rw [mulVec, dotProduct]
  exact S.sum_mem fun j _ ↦ S.mul_mem (hM i j) (hv j)

/-- **Subring-regular solution parametrization.** For any subring `S : Subring (RatFunc K)`
containing `K[X]`, `u` has all entries in `S` and solves `toRatFuncMat K A *ᵥ u = y` if and only
if `U_{≥r, *} *ᵥ y = 0`, every invariant-factor quotient `(d i)⁻¹ * (U_{<r, *} *ᵥ y) i` lies in
`S`, and `u = smithRightInverseMat hrk hrm U V d *ᵥ y + V_{*, ≥r} *ᵥ κ` for some `κ` with
entries in `S`. -/
theorem mem_subring_mulVec_toRatFuncMat_eq_iff {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d)
    (S : Subring (RatFunc K)) (hS : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ S)
    (u : Fin m → RatFunc K) (y : Fin k → RatFunc K) :
    ((∀ j : Fin m, u j ∈ S) ∧ toRatFuncMat K A *ᵥ u = y) ↔
      rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y = 0 ∧
        (∀ i : Fin r, (algebraMap K[X] (RatFunc K) (d i))⁻¹ *
          (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y) i ∈ S) ∧
        ∃ κ : Fin (m - r) → RatFunc K, (∀ j : Fin (m - r), κ j ∈ S) ∧
          u = smithRightInverseMat hrk hrm U V d *ᵥ y +
            colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ κ := by
  let w : Fin r → RatFunc K := fun i ↦
    (algebraMap K[X] (RatFunc K) (d i))⁻¹ *
      (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y) i
  have hu0 : smithRightInverseMat hrk hrm U V d *ᵥ y =
      colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) *ᵥ w := by
    rw [smithRightInverseMat_def, Matrix.mul_assoc, ← mulVec_mulVec]
    congr 1; ext i; rw [← mulVec_mulVec, mulVec_diagonal]
  constructor
  · rintro ⟨huS, huy⟩
    obtain ⟨hy_ann, κ, hκ⟩ := (mulVec_toRatFuncMat_eq_iff_smith hrk hrm hd hSNF u y).mp huy
    have hV11 := toRatFunc_rowsPrefix_inv_mul_colsPrefix hrm V
    have hV12 : rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
        colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) = 0 := by
      simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
        rowsPrefix_inv_mul_colsSuffix hrm (toRatFuncGL K m V)
    have hV21 : rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
        colsPrefix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) = 0 := by
      simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
        rowsSuffix_inv_mul_colsPrefix hrm (toRatFuncGL K m V)
    have hV22 : rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *
        colsSuffix hrm (toRatFuncMat K (V : Matrix (Fin m) (Fin m) K[X])) = 1 := by
      simpa only [coe_toRatFuncGL, coe_inv_toRatFuncGL] using
        rowsSuffix_inv_mul_colsSuffix hrm (toRatFuncGL K m V)
    have hw_eq : w = rowsPrefix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *ᵥ u := by
      rw [hκ, hu0, mulVec_add, mulVec_mulVec, mulVec_mulVec, hV11, hV12]; simp
    have hκ_eq : κ = rowsSuffix hrm (toRatFuncMat K (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) *ᵥ u := by
      rw [hκ, hu0, mulVec_add, mulVec_mulVec, mulVec_mulVec, hV21, hV22]; simp
    refine ⟨hy_ann, fun i ↦ ?_, κ, fun j ↦ ?_, hκ⟩
    · change w i ∈ S
      rw [hw_eq]
      exact mulVec_mem_subring _ (fun _ _ ↦ hS _) u huS i
    · rw [hκ_eq]
      exact mulVec_mem_subring _ (fun _ _ ↦ hS _) u huS j
  · rintro ⟨hy_ann, hwS, κ, hκS, rfl⟩
    refine ⟨fun j ↦ ?_, (mulVec_toRatFuncMat_eq_iff_smith hrk hrm hd hSNF _ y).mpr
      ⟨hy_ann, κ, rfl⟩⟩
    rw [Pi.add_apply, hu0]
    exact S.add_mem (mulVec_mem_subring _ (fun _ _ ↦ hS _) w hwS j)
      (mulVec_mem_subring _ (fun _ _ ↦ hS _) κ hκS j)

/-- **Subring-regular solvability criterion.** For any subring `S : Subring (RatFunc K)`
containing `K[X]`, `toRatFuncMat K A *ᵥ u = y` admits a solution `u ∈ S^m` if and only if
`U_{≥r, *} *ᵥ y = 0` and `(d i)⁻¹ * (U_{<r, *} *ᵥ y) i ∈ S` for every `i : Fin r`. -/
theorem exists_mem_subring_mulVec_toRatFuncMat_eq_iff {K : Type*} [Field K] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) {A : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, d i ≠ 0)
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d)
    (S : Subring (RatFunc K)) (hS : ∀ p : K[X], algebraMap K[X] (RatFunc K) p ∈ S)
    (y : Fin k → RatFunc K) :
    (∃ u : Fin m → RatFunc K, (∀ j : Fin m, u j ∈ S) ∧ toRatFuncMat K A *ᵥ u = y) ↔
      rowsSuffix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y = 0 ∧
        ∀ i : Fin r, (algebraMap K[X] (RatFunc K) (d i))⁻¹ *
          (rowsPrefix hrk (toRatFuncMat K (U : Matrix (Fin k) (Fin k) K[X])) *ᵥ y) i ∈ S := by
  constructor
  · rintro ⟨u, huS, huy⟩
    exact ((mem_subring_mulVec_toRatFuncMat_eq_iff hrk hrm hd hSNF S hS u y).mp
      ⟨huS, huy⟩).elim fun h1 h2 ↦ ⟨h1, h2.1⟩
  · rintro ⟨hy_ann, hwS⟩
    exact ⟨smithRightInverseMat hrk hrm U V d *ᵥ y,
      (mem_subring_mulVec_toRatFuncMat_eq_iff hrk hrm hd hSNF S hS _ y).mpr
        ⟨hy_ann, hwS, 0, fun _ ↦ S.zero_mem, by simp⟩⟩

/-- A full-row-rank rectangular matrix over a commutative ring whose Smith diagonal entries are all
units admits an explicit polynomial right inverse. -/
theorem exists_mul_eq_one_of_rect_snf_isUnit {R : Type*} [CommRing R] {k m : ℕ}
    (hkm : k ≤ m) {P : Matrix (Fin k) (Fin m) R}
    {U : GL (Fin k) R} {V : GL (Fin m) R} {d : Fin k → R}
    (hd : ∀ i : Fin k, IsUnit (d i))
    (hSNF : (U : Matrix (Fin k) (Fin k) R) * P * (V : Matrix (Fin m) (Fin m) R) =
      rectDiagonal k m d) :
    ∃ Q : Matrix (Fin m) (Fin k) R, P * Q = 1 := by
  let dInv : Fin k → R := fun i ↦ (↑(hd i).unit⁻¹ : R)
  refine ⟨colsPrefix hkm (V : Matrix (Fin m) (Fin m) R) * diagonal dInv *
    (U : Matrix (Fin k) (Fin k) R), ?_⟩
  have hP := eq_colsPrefix_mul_diagonal_mul_rowsPrefix (le_refl k) hkm hSNF
  have hcp : colsPrefix (le_refl k) (↑U⁻¹ : Matrix (Fin k) (Fin k) R) =
      (↑U⁻¹ : Matrix (Fin k) (Fin k) R) := by ext i j; simp [colsPrefix_apply]
  have hd_mul : diagonal d * diagonal dInv = 1 := by
    rw [diagonal_mul_diagonal, diagonal_eq_one]; funext i; exact (hd i).mul_val_inv
  calc P * (colsPrefix hkm (V : Matrix (Fin m) (Fin m) R) * diagonal dInv *
          (U : Matrix (Fin k) (Fin k) R))
      = (↑U⁻¹ : Matrix (Fin k) (Fin k) R) *
          (diagonal d * (rowsPrefix hkm (↑V⁻¹ : Matrix (Fin m) (Fin m) R) *
            colsPrefix hkm (V : Matrix (Fin m) (Fin m) R)) * diagonal dInv) *
          (U : Matrix (Fin k) (Fin k) R) := by rw [hP, hcp]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [rowsPrefix_inv_mul_colsPrefix hkm V, Matrix.mul_one, hd_mul, Matrix.mul_one,
          Units.inv_mul]

/-- A polynomial matrix `P : Matrix (Fin k) (Fin m) K[X]` admits a polynomial right inverse if and
only if `k ≤ m` and `P` is unimodularly equivalent to `rectDiagonal k m (fun _ ↦ 1)`. -/
theorem exists_mul_eq_one_iff_rect_snf_ones {K : Type*} [Field K] {k m : ℕ}
    (P : Matrix (Fin k) (Fin m) K[X]) :
    (∃ Q : Matrix (Fin m) (Fin k) K[X], P * Q = 1) ↔
      k ≤ m ∧ ∃ (U : GL (Fin k) K[X]) (V : GL (Fin m) K[X]),
        (U : Matrix (Fin k) (Fin k) K[X]) * P * (V : Matrix (Fin m) (Fin m) K[X]) =
          rectDiagonal k m (fun _ : Fin k ↦ (1 : K[X])) := by
  constructor
  · rintro ⟨Q, hPQ⟩
    obtain ⟨r, hrk, hrm, U, V, d, hd_monic, _, hSNF⟩ :=
      exists_rect_smith_normal_form_polynomial P
    let W : Matrix (Fin m) (Fin k) K[X] :=
      (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X]) * Q * (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X])
    have hDW : rectDiagonal k m d * W = 1 := by
      calc rectDiagonal k m d * W
          = (U : Matrix (Fin k) (Fin k) K[X]) * (P * ((V : Matrix (Fin m) (Fin m) K[X]) *
              (↑V⁻¹ : Matrix (Fin m) (Fin m) K[X])) * Q) *
              (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X]) := by
            rw [← hSNF]; simp only [W, Matrix.mul_assoc]
        _ = 1 := by simp [hPQ]
    have hr_eq : r = k := by
      by_contra hne
      let i0 : Fin k := ⟨r, lt_of_le_of_ne hrk hne⟩
      have hrow := congrFun (congrFun hDW i0) i0
      have hzero : (rectDiagonal k m d * W) i0 i0 = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun t _ ↦ by
          rw [rectDiagonal_apply_of_ge k m d le_rfl, zero_mul]
      rw [hzero, Matrix.one_apply_eq] at hrow
      exact zero_ne_one hrow
    subst hr_eq
    have hd_unit : ∀ i : Fin r, IsUnit (d i) := fun i ↦ by
      have hi := congrFun (congrFun hDW i) i
      rw [Matrix.mul_apply] at hi
      have hsum : ∑ t : Fin m, rectDiagonal r m d i t * W t i =
          d i * W (Fin.castLE hrm i) i := by
        refine (Finset.sum_eq_single (Fin.castLE hrm i) ?_ ?_).trans ?_
        · intro t _ ht
          rw [rectDiagonal_apply_ne r m d (fun heq ↦ ht (Fin.ext heq.symm)), zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · rw [rectDiagonal_apply_same r m d i (Fin.castLE hrm i) rfl i.isLt]
      rw [hsum, Matrix.one_apply_eq] at hi
      exact isUnit_iff_exists_inv.mpr ⟨W (Fin.castLE hrm i) i, hi⟩
    have hd_one : d = fun _ ↦ 1 := funext fun i ↦ (hd_monic i).eq_one_of_isUnit (hd_unit i)
    rw [hd_one] at hSNF
    exact ⟨hrm, U, V, hSNF⟩
  · rintro ⟨hkm, U, V, hSNF⟩
    exact exists_mul_eq_one_of_rect_snf_isUnit hkm (fun _ ↦ isUnit_one) hSNF

/-- **Adapted Forney's theorem (right-inverse form).** If `P : Matrix (Fin k) (Fin m) K[X]` has a
polynomial right inverse (`∃ Q, P * Q = 1`) and `u : Fin k → RatFunc K` satisfies that every
entry of `u ᵥ* toRatFuncMat K P` is polynomial (lies in `(algebraMap K[X] (RatFunc K)).range`),
then every entry of `u` is polynomial. -/
theorem adapted_forney_theorem {K : Type*} [Field K] {k m : ℕ} {P : Matrix (Fin k) (Fin m) K[X]}
    (hPR : ∃ Q : Matrix (Fin m) (Fin k) K[X], P * Q = 1) {u : Fin k → RatFunc K}
    (huP : ∀ j : Fin m, (u ᵥ* toRatFuncMat K P) j ∈ (algebraMap K[X] (RatFunc K)).range)
    (i : Fin k) :
    u i ∈ (algebraMap K[X] (RatFunc K)).range := by
  obtain ⟨Q, hPQ⟩ := hPR
  let S := (algebraMap K[X] (RatFunc K)).range
  have hu_eq : u = (u ᵥ* toRatFuncMat K P) ᵥ* toRatFuncMat K Q := by
    calc u = u ᵥ* (1 : Matrix (Fin k) (Fin k) (RatFunc K)) := (vecMul_one u).symm
      _ = u ᵥ* toRatFuncMat K (P * Q) := by rw [hPQ, toRatFuncMat_one]
      _ = (u ᵥ* toRatFuncMat K P) ᵥ* toRatFuncMat K Q := by rw [toRatFuncMat_mul, vecMul_vecMul]
  rw [hu_eq, vecMul, dotProduct]
  exact S.sum_mem fun j _ ↦ S.mul_mem (huP j) ⟨Q j i, rfl⟩

/-- **Adapted Forney's theorem (Smith normal form form).** If `P : Matrix (Fin k) (Fin m) K[X]` has
full-row-rank Smith normal form (`r = k`) with unit invariant factors (`∀ i, IsUnit (d i)`), and
every entry of `u ᵥ* toRatFuncMat K P` is polynomial, then every entry of `u` is polynomial. -/
theorem adapted_forney_theorem_of_smith {K : Type*} [Field K] {k m r : ℕ}
    (hrm : r ≤ m) (hr_eq : r = k) {P : Matrix (Fin k) (Fin m) K[X]}
    {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]} {d : Fin r → K[X]}
    (hd : ∀ i : Fin r, IsUnit (d i))
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * P * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d)
    {u : Fin k → RatFunc K}
    (huP : ∀ j : Fin m, (u ᵥ* toRatFuncMat K P) j ∈ (algebraMap K[X] (RatFunc K)).range)
    (i : Fin k) :
    u i ∈ (algebraMap K[X] (RatFunc K)).range := by
  subst hr_eq
  exact adapted_forney_theorem (exists_mul_eq_one_of_rect_snf_isUnit hrm hd hSNF) huP i

/-- **Adapted Forney's theorem (left-inverse column form).** If `P : Matrix (Fin k) (Fin m) K[X]`
admits a polynomial left inverse (`∃ L, L * P = 1`) and every entry of `toRatFuncMat K P *ᵥ u` is
polynomial, then every entry of `u` is polynomial. -/
theorem adapted_forney_theorem_mulVec {K : Type*} [Field K] {k m : ℕ}
    {P : Matrix (Fin k) (Fin m) K[X]}
    (hLP : ∃ L : Matrix (Fin m) (Fin k) K[X], L * P = 1) {u : Fin m → RatFunc K}
    (hPu : ∀ i : Fin k, (toRatFuncMat K P *ᵥ u) i ∈ (algebraMap K[X] (RatFunc K)).range)
    (j : Fin m) :
    u j ∈ (algebraMap K[X] (RatFunc K)).range := by
  obtain ⟨L, hLP'⟩ := hLP
  have hu_eq : u = toRatFuncMat K L *ᵥ (toRatFuncMat K P *ᵥ u) := by
    rw [mulVec_mulVec, ← toRatFuncMat_mul, hLP', toRatFuncMat_one, one_mulVec]
  rw [hu_eq]
  exact mulVec_mem_subring _ (fun p q ↦ by rw [toRatFuncMat_apply]; exact ⟨L p q, rfl⟩) _ hPu j

end SmithParametrization

/-! ### Polynomial matrix evaluation, rank drop, and invariant zeros -/

section EvalPolyMat

section EvalRing

variable {K L : Type*} [Semiring K] [CommSemiring L] (φ : K →+* L)

/-- Point evaluation of a polynomial matrix `A : Matrix (Fin k) (Fin m) K[X]` at `z : L` along
a scalar ring homomorphism `φ : K →+* L`. -/
@[expose] noncomputable def evalPolyMat {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    Matrix (Fin k) (Fin m) L :=
  A.map (fun p ↦ (p.map φ).eval z)

/-- Definitional equation for `PaperLib.Matrix.evalPolyMat`. -/
theorem evalPolyMat_def {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    evalPolyMat φ A z = A.map (fun p ↦ (p.map φ).eval z) := rfl

@[simp, grind =]
theorem evalPolyMat_apply {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (z : L)
    (i : Fin k) (j : Fin m) :
    evalPolyMat φ A z i j = ((A i j).map φ).eval z := rfl

@[simp, grind =]
theorem evalPolyMat_zero (k m : ℕ) (z : L) :
    evalPolyMat φ (0 : Matrix (Fin k) (Fin m) K[X]) z = 0 := by ext i j; simp

@[simp, grind =]
theorem evalPolyMat_one (k : ℕ) (z : L) :
    evalPolyMat φ (1 : Matrix (Fin k) (Fin k) K[X]) z = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp, grind =]
theorem evalPolyMat_add {k m : ℕ} (A B : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    evalPolyMat φ (A + B) z = evalPolyMat φ A z + evalPolyMat φ B z := by ext i j; simp

@[simp, grind =]
theorem evalPolyMat_mul {k n m : ℕ} (A : Matrix (Fin k) (Fin n) K[X])
    (B : Matrix (Fin n) (Fin m) K[X]) (z : L) :
    evalPolyMat φ (A * B) z = evalPolyMat φ A z * evalPolyMat φ B z := by
  ext i j
  simp only [evalPolyMat_apply, Matrix.mul_apply, Polynomial.map_sum, Polynomial.map_mul,
    ← Polynomial.coe_evalRingHom, map_sum, map_mul]

@[simp, grind =]
theorem evalPolyMat_transpose {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    evalPolyMat φ Aᵀ z = (evalPolyMat φ A z)ᵀ := rfl

@[simp, grind =]
theorem evalPolyMat_diagonal {r : ℕ} (d : Fin r → K[X]) (z : L) :
    evalPolyMat φ (diagonal d) z = diagonal (fun i ↦ ((d i).map φ).eval z) := by
  ext i j; by_cases h : i = j <;> simp [h]

@[simp, grind =]
theorem evalPolyMat_rectDiagonal (k m : ℕ) {r : ℕ} (d : Fin r → K[X]) (z : L) :
    evalPolyMat φ (rectDiagonal k m d) z =
      rectDiagonal k m (fun i ↦ ((d i).map φ).eval z) := by
  ext i j
  by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
  · simp [rectDiagonal_apply_same _ _ _ i j h.1 h.2]
  · simp [rectDiagonal_def, h]

end EvalRing

section EvalCommRing

variable {K L : Type*} [Ring K] [CommRing L] (φ : K →+* L)

@[simp, grind =]
theorem evalPolyMat_neg {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    evalPolyMat φ (-A) z = -evalPolyMat φ A z := by ext i j; simp

@[simp, grind =]
theorem evalPolyMat_sub {k m : ℕ} (A B : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    evalPolyMat φ (A - B) z = evalPolyMat φ A z - evalPolyMat φ B z := by ext i j; simp

/-- Point evaluation of a unimodular polynomial matrix `U : GL (Fin k) K[X]` is a unit in
`Matrix (Fin k) (Fin k) L`. -/
theorem evalPolyMat_unit_isUnit {k : ℕ} (U : GL (Fin k) K[X]) (z : L) :
    IsUnit (evalPolyMat φ (U : Matrix (Fin k) (Fin k) K[X]) z) :=
  ⟨⟨evalPolyMat φ (U : Matrix (Fin k) (Fin k) K[X]) z,
    evalPolyMat φ (↑U⁻¹ : Matrix (Fin k) (Fin k) K[X]) z,
    by rw [← evalPolyMat_mul, Units.mul_inv, evalPolyMat_one],
    by rw [← evalPolyMat_mul, Units.inv_mul, evalPolyMat_one]⟩, rfl⟩

end EvalCommRing

section EvalField

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

/-- Left multiplication by a unimodular polynomial matrix preserves the evaluated rank at every
`z : L`. -/
theorem rank_evalPolyMat_mul_GL_left {k m : ℕ} (U : GL (Fin k) K[X])
    (A : Matrix (Fin k) (Fin m) K[X]) (z : L) :
    (evalPolyMat φ ((U : Matrix (Fin k) (Fin k) K[X]) * A) z).rank =
      (evalPolyMat φ A z).rank := by
  rw [evalPolyMat_mul]
  exact rank_mul_eq_right_of_isUnit_det _ _
    ((isUnit_iff_isUnit_det _).mp (evalPolyMat_unit_isUnit φ U z))

/-- Right multiplication by a unimodular polynomial matrix preserves the evaluated rank at every
`z : L`. -/
theorem rank_evalPolyMat_mul_GL_right {k m : ℕ} (A : Matrix (Fin k) (Fin m) K[X])
    (V : GL (Fin m) K[X]) (z : L) :
    (evalPolyMat φ (A * (V : Matrix (Fin m) (Fin m) K[X])) z).rank =
      (evalPolyMat φ A z).rank := by
  rw [evalPolyMat_mul]
  exact rank_mul_eq_left_of_isUnit_det _ _
    ((isUnit_iff_isUnit_det _).mp (evalPolyMat_unit_isUnit φ V z))

private lemma rank_rectDiagonal_field {F : Type*} [Field F] [DecidableEq F] {k m r : ℕ}
    (hrk : r ≤ k) (hrm : r ≤ m) (c : Fin r → F) :
    (rectDiagonal k m c).rank = (Finset.univ.filter fun i : Fin r ↦ c i ≠ 0).card := by
  let s : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ c i ≠ 0
  let b : s → (Fin k → F) := fun i ↦ Pi.single (Fin.castLE hrk i.1) (1 : F)
  have hli : LinearIndependent F b :=
    (Pi.linearIndependent_single_one (Fin k) F).comp
      (fun i : s ↦ Fin.castLE hrk i.1)
      (fun i j h ↦ Subtype.ext (Fin.castLE_injective hrk h))
  have hcol_eq (t : Fin r) : (rectDiagonal k m c).col (Fin.castLE hrm t) =
      c t • Pi.single (Fin.castLE hrk t) (1 : F) := by
    ext i
    simp only [col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hi : i = Fin.castLE hrk t
    · subst hi
      rw [rectDiagonal_apply_same k m c _ _ rfl t.isLt, ite_eq_left rfl, mul_one]; rfl
    · rw [rectDiagonal_apply_ne k m c (fun heq ↦ hi (Fin.ext heq)), ite_eq_right hi, mul_zero]
  have hrange : LinearMap.range (rectDiagonal k m c).mulVecLin =
      Submodule.span F (Set.range b) := by
    rw [Matrix.range_mulVecLin]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      by_cases hj : (j : ℕ) < r
      · have hj_eq : j = Fin.castLE hrm ⟨j, hj⟩ := Fin.ext rfl
        rw [hj_eq, hcol_eq ⟨j, hj⟩]
        by_cases hcj : c ⟨j, hj⟩ = 0
        · simp [hcj]
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩⟩, rfl⟩)
      · have h0 : (rectDiagonal k m c).col j = 0 := by
          ext i
          by_cases hij : (i : ℕ) = (j : ℕ)
          · rw [col_apply, rectDiagonal_apply_of_ge k m c (hij ▸ Nat.le_of_not_lt hj),
              Pi.zero_apply]
          · rw [col_apply, rectDiagonal_apply_ne k m c hij, Pi.zero_apply]
        simp [h0]
    · rintro _ ⟨i, rfl⟩
      have hci : c i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      have hbi : b i = (c i.1)⁻¹ • (rectDiagonal k m c).col (Fin.castLE hrm i.1) := by
        rw [hcol_eq i.1, smul_smul, inv_mul_cancel₀ hci, one_smul]
      rw [hbi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Evaluated rank via Smith invariant factors.** If `U * A * V = rectDiagonal k m d`, then for
every `z : L`, the rank of `evalPolyMat φ A z` equals the number of invariant factors `d i`
whose `φ`-image does not vanish at `z`. -/
theorem rank_evalPolyMat_eq [DecidableEq L] {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) K[X]} {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]}
    {d : Fin r → K[X]}
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (z : L) :
    (evalPolyMat φ A z).rank =
      (Finset.univ.filter fun i : Fin r ↦ ((d i).map φ).eval z ≠ 0).card := by
  calc (evalPolyMat φ A z).rank
      = (evalPolyMat φ ((U : Matrix (Fin k) (Fin k) K[X]) * A *
          (V : Matrix (Fin m) (Fin m) K[X])) z).rank := by
        rw [rank_evalPolyMat_mul_GL_right, rank_evalPolyMat_mul_GL_left]
    _ = (rectDiagonal k m (fun i ↦ ((d i).map φ).eval z)).rank := by
        rw [hSNF, evalPolyMat_rectDiagonal]
    _ = (Finset.univ.filter fun i : Fin r ↦ ((d i).map φ).eval z ≠ 0).card :=
        rank_rectDiagonal_field hrk hrm _

/-- **Invariant-zero rank-drop characterization.** Under `U * A * V = rectDiagonal k m d`, the
evaluated matrix `evalPolyMat φ A z` drops rank below `r` if and only if `z` is a root of at
least one invariant factor `(d i).map φ`. -/
theorem rank_evalPolyMat_lt_iff {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) K[X]} {U : GL (Fin k) K[X]} {V : GL (Fin m) K[X]}
    {d : Fin r → K[X]}
    (hSNF : (U : Matrix (Fin k) (Fin k) K[X]) * A * (V : Matrix (Fin m) (Fin m) K[X]) =
      rectDiagonal k m d) (z : L) :
    (evalPolyMat φ A z).rank < r ↔ ∃ i : Fin r, ((d i).map φ).eval z = 0 := by
  classical
  rw [rank_evalPolyMat_eq φ hrk hrm hSNF z]
  have hcard : r = (Finset.univ : Finset (Fin r)).card := (Fintype.card_fin r).symm
  conv_lhs => rhs; rw [hcard]
  constructor
  · intro hlt
    have hss : (Finset.univ.filter fun i : Fin r ↦ ((d i).map φ).eval z ≠ 0) ⊂
        (Finset.univ : Finset (Fin r)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
        rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : i ∈ Finset.univ.filter (fun j : Fin r ↦ ((d j).map φ).eval z ≠ 0) :=
      heq.symm ▸ Finset.mem_univ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem hi

end EvalField

end EvalPolyMat

/-! ### Concrete rational regularity, Smith solvability, Forney, and rank-drop witnesses -/

section Witnesses

private def mat2W {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private def lowerShear2W {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨mat2W 1 0 x 1, mat2W 1 0 (-x) 1,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2W, Matrix.mul_apply, Fin.sum_univ_two],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2W, Matrix.mul_apply, Fin.sum_univ_two]⟩

private def upperShear2W {R : Type*} [CommRing R] (x : R) : GL (Fin 2) R :=
  ⟨mat2W 1 x 0 1, mat2W 1 (-x) 0 1,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2W, Matrix.mul_apply, Fin.sum_univ_two],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [mat2W, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma X_add_one_ne_zero : (X + 1 : ℝ[X]) ≠ 0 := by
  simpa using (Polynomial.monic_X_add_C (1 : ℝ)).ne_zero

private lemma X_sub_one_ne_zero : (X - 1 : ℝ[X]) ≠ 0 :=
  (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero

private lemma inv_X_add_one_mem_rhp :
    (algebraMap ℝ[X] (RatFunc ℝ) (X + 1))⁻¹ ∈
      avoidPoleSubring Complex.ofRealHom {z : ℂ | 0 ≤ z.re} := by
  rw [inv_algebraMap_mem_avoidPoleSubring_iff _ _ X_add_one_ne_zero]
  intro z hz h0
  have hre_ge : 0 ≤ z.re := hz
  have hre := congrArg Complex.re (by simpa [Polynomial.map_add] using h0 : z + 1 = 0)
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma eval_rank_eq_of_snf {k m r : ℕ} (hrk : r ≤ k) (hrm : r ≤ m)
    {A : Matrix (Fin k) (Fin m) ℝ[X]} {U : GL (Fin k) ℝ[X]} {V : GL (Fin m) ℝ[X]}
    {d : Fin r → ℝ[X]}
    (hSNF : (U : Matrix (Fin k) (Fin k) ℝ[X]) * A * (V : Matrix (Fin m) (Fin m) ℝ[X]) =
      rectDiagonal k m d) (z : ℂ) (s : Finset (Fin r))
    (hs : (Finset.univ.filter fun i : Fin r ↦ ((d i).map Complex.ofRealHom).eval z ≠ 0) = s) :
    (evalPolyMat Complex.ofRealHom A z).rank = s.card := by
  rw [rank_evalPolyMat_eq Complex.ofRealHom hrk hrm hSNF z, hs]

private noncomputable def upperTri3GL (a b c : ℝ[X]) (h : a * b - c = 0) : GL (Fin 3) ℝ[X] :=
  let M : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then a else c)
    else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 else b) else if j = 2 then 1 else 0
  let N : Matrix (Fin 3) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -a else 0)
    else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 else -b) else if j = 2 then 1 else 0
  have hc : c = a * b := (sub_eq_zero.mp h).symm
  ⟨M, N,
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [M, N, hc, Matrix.mul_apply, Fin.sum_univ_three],
    by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [M, N, hc, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Positive and negative membership witnesses for `avoidPoleSubring Complex.ofRealHom` over the
closed right half-plane `Ω = {z : ℂ | 0 ≤ z.re}`: cancellations `(X - 1) / (X - 1)` and
`(X^2 - 1) / (X - 1)` as well as the left-half-plane pole `1 / (X + 1)` belong to the subring,
while `1 / (X - 1)` fails membership because `z = 1 ∈ Ω`. -/
private theorem avoidPoleSubring_rhp_witness :
    let Ω : Set ℂ := {z : ℂ | 0 ≤ z.re}
    let S := avoidPoleSubring Complex.ofRealHom Ω
    (algebraMap ℝ[X] (RatFunc ℝ) (X - 1) / algebraMap ℝ[X] (RatFunc ℝ) (X - 1) ∈ S) ∧
    (algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 - 1) / algebraMap ℝ[X] (RatFunc ℝ) (X - 1) ∈ S) ∧
    (algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) (X + 1) ∈ S) ∧
    (algebraMap ℝ[X] (RatFunc ℝ) 1 / algebraMap ℝ[X] (RatFunc ℝ) (X - 1) ∉ S) := by
  intro Ω S
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_self (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)]; exact S.one_mem
  · have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) := by ring
    rw [hfac, map_mul, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)]
    exact algebraMap_mem_avoidPoleSubring _ _ _
  · rw [map_one, one_div]; exact inv_X_add_one_mem_rhp
  · intro hmem
    have hev := eval_map_eq_zero_of_div_poly_mem_avoidPoleSubring X_sub_one_ne_zero
      (show (1 : ℂ) ∈ Ω by norm_num [Ω]) hmem (by simp [Polynomial.map_sub])
    simp at hev

/-- Closed-RHP admissibility and invariant-zero rank-drop witness on the full-row-rank `2 × 3`
matrix `A` from `PaperLib.LinearAlgebra.Matrix.EuclideanSmith.Basic`: `rank(A) = 2`, a
closed-RHP-admissible `y_pos` admits an `S`-regular solution, a non-admissible `y_neg` is
rationally solvable over `RatFunc ℝ` yet has no `S`-regular solution due to an uncancelled pole at
`z = 1`, and evaluating `A` drops rank at `z = 1` (`0 < 2`) and `z = -1` (`1 < 2`) while preserving
rank `2` at `z = 2`. -/
theorem smith_rational_rhp_witness_two_by_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ[X] :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then X - 1 else if j = 1 then X - 1 else 0)
        else (if j = 0 then X ^ 2 - X else if j = 1 then 2 * X ^ 2 - X - 1 else X ^ 3 - X)
    let Ω : Set ℂ := {z : ℂ | 0 ≤ z.re}
    let S := avoidPoleSubring Complex.ofRealHom Ω
    let yPos : Fin 2 → RatFunc ℝ :=
      ![algebraMap ℝ[X] (RatFunc ℝ) (X - 1), algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 - 1)]
    let yNeg : Fin 2 → RatFunc ℝ := ![algebraMap ℝ[X] (RatFunc ℝ) (X - 1), 1]
    (toRatFuncMat ℝ A).rank = 2 ∧
    (∃ u : Fin 3 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A *ᵥ u = yPos) ∧
    (∃ u : Fin 3 → RatFunc ℝ, toRatFuncMat ℝ A *ᵥ u = yNeg) ∧
    ¬ (∃ u : Fin 3 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A *ᵥ u = yNeg) ∧
    (evalPolyMat Complex.ofRealHom A (1 : ℂ)).rank = 0 ∧
    (evalPolyMat Complex.ofRealHom A (-1 : ℂ)).rank = 1 ∧
    (evalPolyMat Complex.ofRealHom A (2 : ℂ)).rank = 2 := by
  intro A Ω S yPos yNeg
  let U : GL (Fin 2) ℝ[X] := lowerShear2W (-X)
  let V : GL (Fin 3) ℝ[X] := upperTri3GL (-1) (-X) X (by ring)
  let d : Fin 2 → ℝ[X] := fun i ↦ if i = 0 then X - 1 else X ^ 2 - 1
  have hd : ∀ i : Fin 2, d i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact X_sub_one_ne_zero
    · exact (Polynomial.monic_X_pow_sub_C (1 : ℝ) (by decide : 2 ≠ 0)).ne_zero
  have hSNF : (U : Matrix (Fin 2) (Fin 2) ℝ[X]) * A * (V : Matrix (Fin 3) (Fin 3) ℝ[X]) =
      rectDiagonal 2 3 d := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [U, lowerShear2W, mat2W, V, upperTri3GL, A, d, rectDiagonal_def, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  have hS_alg : ∀ p : ℝ[X], algebraMap ℝ[X] (RatFunc ℝ) p ∈ S :=
    fun p ↦ algebraMap_mem_avoidPoleSubring _ _ p
  have hrow1 (y : Fin 2 → RatFunc ℝ) :
      (rowsPrefix (le_refl 2) (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ y) 1 =
        algebraMap ℝ[X] (RatFunc ℝ) (-X) * y 0 + y 1 := by
    simp only [rowsPrefix_apply, U, lowerShear2W, mat2W, mulVec, dotProduct, Fin.sum_univ_two,
      toRatFuncMat_apply, Matrix.of_apply]
    norm_num
  have hpos : ∃ u : Fin 3 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A *ᵥ u = yPos := by
    rw [exists_mem_subring_mulVec_toRatFuncMat_eq_iff (le_refl 2) (by decide : 2 ≤ 3) hd hSNF
      S hS_alg]
    refine ⟨by ext i; exact Fin.elim0 i, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · have h0 : (rowsPrefix (le_refl 2)
          (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ yPos) 0 =
          algebraMap ℝ[X] (RatFunc ℝ) (X - 1) := by
        simp only [rowsPrefix_apply, U, lowerShear2W, mat2W, mulVec, dotProduct, Fin.sum_univ_two,
          toRatFuncMat_apply, Matrix.of_apply, yPos]
        norm_num
      have hmul : (algebraMap ℝ[X] (RatFunc ℝ) (d 0))⁻¹ *
          (rowsPrefix (le_refl 2) (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ
            yPos) 0 = 1 := by
        rw [h0]; exact inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)
      change _ ∈ S; rw [hmul]; exact S.one_mem
    · have hid : (-X * (X - 1) + (X ^ 2 - 1) : ℝ[X]) = X - 1 := by ring
      have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) := by ring
      have hnum : (rowsPrefix (le_refl 2) (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ
          yPos) 1 = algebraMap ℝ[X] (RatFunc ℝ) (X - 1) := by
        rw [hrow1]; dsimp [yPos]; rw [← map_mul, ← map_add, hid]
      have h1 : (algebraMap ℝ[X] (RatFunc ℝ) (d 1))⁻¹ *
          (rowsPrefix (le_refl 2) (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ
            yPos) 1 = (algebraMap ℝ[X] (RatFunc ℝ) (X + 1))⁻¹ := by
        rw [hnum]; dsimp [d]
        rw [hfac, map_mul, mul_inv, mul_comm ((algebraMap ℝ[X] (RatFunc ℝ) (X - 1))⁻¹), mul_assoc,
          inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero), mul_one]
      change _ ∈ S; rw [h1]; exact inv_X_add_one_mem_rhp
  have hrat_neg : ∃ u : Fin 3 → RatFunc ℝ, toRatFuncMat ℝ A *ᵥ u = yNeg := by
    refine ⟨smithRightInverseMat (le_refl 2) (by decide : 2 ≤ 3) U V d *ᵥ yNeg, ?_⟩
    rw [mulVec_toRatFuncMat_eq_iff_smith (le_refl 2) (by decide : 2 ≤ 3) hd hSNF]
    exact ⟨by ext i; exact Fin.elim0 i, 0, by simp⟩
  have hneg : ¬ ∃ u : Fin 3 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A *ᵥ u = yNeg := by
    rw [exists_mem_subring_mulVec_toRatFuncMat_eq_iff (le_refl 2) (by decide : 2 ≤ 3) hd hSNF
      S hS_alg]
    rintro ⟨_, hinv⟩
    have h1 := hinv 1
    have hid : (-X * (X - 1) + 1 : ℝ[X]) = -X ^ 2 + X + 1 := by ring
    have hval : (algebraMap ℝ[X] (RatFunc ℝ) (d 1))⁻¹ *
        (rowsPrefix (le_refl 2) (toRatFuncMat ℝ (U : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ yNeg) 1 =
        algebraMap ℝ[X] (RatFunc ℝ) (-X ^ 2 + X + 1) /
          algebraMap ℝ[X] (RatFunc ℝ) (X ^ 2 - 1) := by
      rw [hrow1]; dsimp [yNeg, d]
      rw [← map_one (algebraMap ℝ[X] (RatFunc ℝ)), ← map_mul, ← map_add, hid, inv_mul_eq_div]
    rw [hval] at h1
    have hev := eval_map_eq_zero_of_div_poly_mem_avoidPoleSubring (hd 1)
      (show (1 : ℂ) ∈ Ω by norm_num [Ω]) h1 (by simp [d, Polynomial.map_sub, Polynomial.map_pow])
    simp only [Polynomial.map_add, Polynomial.map_neg, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hev
    norm_num at hev
  exact ⟨rank_toRatFuncMat_eq (le_refl 2) (by decide : 2 ≤ 3) hd hSNF, hpos, hrat_neg, hneg,
    eval_rank_eq_of_snf (le_refl 2) (by decide : 2 ≤ 3) hSNF 1 ∅
      (by ext i; fin_cases i <;> simp [d]),
    eval_rank_eq_of_snf (le_refl 2) (by decide : 2 ≤ 3) hSNF (-1) {0} (by
      ext i; fin_cases i
      · simp [d]; norm_num
      · simp [d]),
    eval_rank_eq_of_snf (le_refl 2) (by decide : 2 ≤ 3) hSNF 2 Finset.univ (by
      ext i; fin_cases i
      · simp [d]; norm_num
      · simp [d]; norm_num)⟩

/-- Rank-deficient `2 × 2` witness over `ℝ[X]` (`A₀` from
`PaperLib.LinearAlgebra.Matrix.EuclideanSmith.Basic`): `rank(A₀) = 1`, an image-compatible
`y_pos = ![1, X]` admits closed-RHP-regular solutions, an incompatible `y_bad = ![1, 0]` fails the
trailing-row compatibility condition (no rational solution exists), and evaluating at `z = -1` drops
rank to `0 < 1` while `z = 1` gives rank `1`. -/
theorem smith_rational_witness_rank_deficient_two_by_two :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ[X] :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then X + 1 else X ^ 2 - 1)
        else (if j = 0 then X ^ 2 + X else X ^ 3 - X)
    let Ω : Set ℂ := {z : ℂ | 0 ≤ z.re}
    let S := avoidPoleSubring Complex.ofRealHom Ω
    let yPos : Fin 2 → RatFunc ℝ := ![1, algebraMap ℝ[X] (RatFunc ℝ) X]
    let yBad : Fin 2 → RatFunc ℝ := ![1, 0]
    (toRatFuncMat ℝ A₀).rank = 1 ∧
    (∃ u : Fin 2 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A₀ *ᵥ u = yPos) ∧
    ¬ (∃ u : Fin 2 → RatFunc ℝ, toRatFuncMat ℝ A₀ *ᵥ u = yBad) ∧
    (evalPolyMat Complex.ofRealHom A₀ (-1 : ℂ)).rank = 0 ∧
    (evalPolyMat Complex.ofRealHom A₀ (1 : ℂ)).rank = 1 := by
  intro A₀ Ω S yPos yBad
  let U₀ : GL (Fin 2) ℝ[X] := lowerShear2W (-X)
  let V₀ : GL (Fin 2) ℝ[X] := upperShear2W (-(X - 1))
  let d₀ : Fin 1 → ℝ[X] := fun _ ↦ X + 1
  have hd₀ : ∀ i : Fin 1, d₀ i ≠ 0 := fun _ ↦ X_add_one_ne_zero
  have hSNF : (U₀ : Matrix (Fin 2) (Fin 2) ℝ[X]) * A₀ * (V₀ : Matrix (Fin 2) (Fin 2) ℝ[X]) =
      rectDiagonal 2 2 d₀ := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [U₀, lowerShear2W, V₀, upperShear2W, mat2W, A₀, d₀, rectDiagonal_def, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hpos : ∃ u : Fin 2 → RatFunc ℝ, (∀ j, u j ∈ S) ∧ toRatFuncMat ℝ A₀ *ᵥ u = yPos := by
    rw [exists_mem_subring_mulVec_toRatFuncMat_eq_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      hd₀ hSNF S (fun p ↦ algebraMap_mem_avoidPoleSubring _ _ p)]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i; fin_cases i
      simp [rowsSuffix_apply, U₀, lowerShear2W, mat2W, mulVec, dotProduct, yPos]
    · fin_cases i; dsimp
      have hval : (algebraMap ℝ[X] (RatFunc ℝ) (d₀ 0))⁻¹ *
          (rowsPrefix (by decide : 1 ≤ 2) (toRatFuncMat ℝ (U₀ : Matrix (Fin 2) (Fin 2) ℝ[X])) *ᵥ
            yPos) 0 = (algebraMap ℝ[X] (RatFunc ℝ) (X + 1))⁻¹ := by
        simp [d₀, rowsPrefix_apply, U₀, lowerShear2W, mat2W, mulVec, dotProduct, yPos]
      change _ ∈ S; rw [hval]; exact inv_X_add_one_mem_rhp
  have hbad : ¬ ∃ u : Fin 2 → RatFunc ℝ, toRatFuncMat ℝ A₀ *ᵥ u = yBad := by
    rintro ⟨u, hu⟩
    have hcomp := (mulVec_toRatFuncMat_eq_iff_smith (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      hd₀ hSNF u yBad).mp hu
    have h0 := congrFun hcomp.1 0
    simp only [rowsSuffix_apply, U₀, lowerShear2W, mat2W, mulVec, dotProduct, Fin.sum_univ_two,
      yBad, toRatFuncMat_apply, Matrix.of_apply, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨rank_toRatFuncMat_eq (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hd₀ hSNF, hpos, hbad,
    eval_rank_eq_of_snf (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hSNF (-1) ∅
      (by ext i; fin_cases i; simp [d₀]),
    eval_rank_eq_of_snf (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) hSNF 1 Finset.univ
      (by ext i; fin_cases i; simp [d₀])⟩

/-- Adapted Forney and invariant-zero rank-drop witness over `ℝ[X]`:
1. `P_m` has unit invariant factors `(1, 1)` (explicit right inverse `Q`), so any `u` with
   `u ᵥ* toRatFuncMat ℝ P_m` polynomial must itself be polynomial.
2. On the non-right-invertible matrix `A` from
   `PaperLib.LinearAlgebra.Matrix.EuclideanSmith.Basic`, `u_bad = ![(X - 1)⁻¹, 0]` is
   non-polynomial yet `u_bad ᵥ* toRatFuncMat ℝ A = ![1, 1, 0]` is polynomial (hypothesis
   sharpness).
3. `B` has invariant factors `(1, X - 1)`, witnessing `rank(B(1)) = 1 < 2 = rank(B(2))`. -/
private theorem adapted_forney_and_rank_drop_witness :
    let P_m : Matrix (Fin 2) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then X else 0)
      else (if j = 0 then X else if j = 1 then X ^ 2 + 1 else X - 1)
    let A : Matrix (Fin 2) (Fin 3) ℝ[X] :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then X - 1 else if j = 1 then X - 1 else 0)
        else (if j = 0 then X ^ 2 - X else if j = 1 then 2 * X ^ 2 - X - 1 else X ^ 3 - X)
    let uBad : Fin 2 → RatFunc ℝ := ![(algebraMap ℝ[X] (RatFunc ℝ) (X - 1))⁻¹, 0]
    let B : Matrix (Fin 2) (Fin 3) ℝ[X] := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then X else 0)
      else (if j = 0 then X else if j = 1 then X ^ 2 + X - 1 else X ^ 2 - 1)
    (∀ u : Fin 2 → RatFunc ℝ,
      (∀ j : Fin 3, (u ᵥ* toRatFuncMat ℝ P_m) j ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range) →
      ∀ i : Fin 2, u i ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range) ∧
    ((∀ j : Fin 3, (uBad ᵥ* toRatFuncMat ℝ A) j ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range) ∧
      uBad 0 ∉ (algebraMap ℝ[X] (RatFunc ℝ)).range) ∧
    ((evalPolyMat Complex.ofRealHom B (1 : ℂ)).rank = 1 ∧
      (evalPolyMat Complex.ofRealHom B (2 : ℂ)).rank = 2) := by
  intro P_m A uBad B
  have hForney : ∀ u : Fin 2 → RatFunc ℝ,
      (∀ j : Fin 3, (u ᵥ* toRatFuncMat ℝ P_m) j ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range) →
      ∀ i : Fin 2, u i ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range := by
    let Q : Matrix (Fin 3) (Fin 2) ℝ[X] := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then X ^ 2 + 1 else -X)
      else if i = 1 then (if j = 0 then -X else 1) else 0
    have hPQ : P_m * Q = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [P_m, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    exact fun u huP i ↦ adapted_forney_theorem ⟨Q, hPQ⟩ huP i
  have hSharp : (∀ j : Fin 3,
      (uBad ᵥ* toRatFuncMat ℝ A) j ∈ (algebraMap ℝ[X] (RatFunc ℝ)).range) ∧
      uBad 0 ∉ (algebraMap ℝ[X] (RatFunc ℝ)).range := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j
      · refine ⟨1, ?_⟩
        rw [vecMul, dotProduct, Fin.sum_univ_two]
        simp only [uBad, Matrix.cons_val_zero, Matrix.cons_val_one, toRatFuncMat_apply, A,
          Matrix.of_apply, zero_mul, add_zero, Fin.isValue, ↓reduceIte, map_one]
        exact (inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)).symm
      · refine ⟨1, ?_⟩
        rw [vecMul, dotProduct, Fin.sum_univ_two]
        simp only [uBad, Matrix.cons_val_zero, Matrix.cons_val_one, toRatFuncMat_apply, A,
          Matrix.of_apply, zero_mul, add_zero, Fin.isValue, ↓reduceIte, one_ne_zero, map_one]
        exact (inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)).symm
      · exact ⟨0, by simp [uBad, vecMul, dotProduct, Fin.sum_univ_two, A]⟩
    · rintro ⟨p, hp⟩
      have hmul : algebraMap ℝ[X] (RatFunc ℝ) (p * (X - 1)) = 1 := by
        rw [map_mul, hp]; exact inv_mul_cancel₀ (RatFunc.algebraMap_ne_zero X_sub_one_ne_zero)
      rw [← map_one (algebraMap ℝ[X] (RatFunc ℝ))] at hmul
      have hev := congrArg (Polynomial.eval (1 : ℝ)) (RatFunc.algebraMap_injective ℝ hmul)
      simp at hev
  let UB : GL (Fin 2) ℝ[X] := lowerShear2W (-X)
  let VB : GL (Fin 3) ℝ[X] := upperTri3GL (-X) (-(X + 1)) (X ^ 2 + X) (by ring)
  let dB : Fin 2 → ℝ[X] := fun i ↦ if i = 0 then 1 else X - 1
  have hSNFB : (UB : Matrix (Fin 2) (Fin 2) ℝ[X]) * B * (VB : Matrix (Fin 3) (Fin 3) ℝ[X]) =
      rectDiagonal 2 3 dB := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [UB, lowerShear2W, mat2W, VB, upperTri3GL, B, dB, rectDiagonal_def, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  exact ⟨hForney, hSharp,
    eval_rank_eq_of_snf (le_refl 2) (by decide : 2 ≤ 3) hSNFB 1 {0}
      (by ext i; fin_cases i <;> simp [dB]),
    eval_rank_eq_of_snf (le_refl 2) (by decide : 2 ≤ 3) hSNFB 2 Finset.univ
      (by ext i; fin_cases i <;> simp [dB]; norm_num)⟩

end Witnesses

end PaperLib.Matrix
