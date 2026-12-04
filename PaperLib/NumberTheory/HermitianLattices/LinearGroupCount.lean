module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Split-Place Point Counts of General and Special Linear Groups

At any rational prime $p$ splitting in a quadratic extension $E / \mathbb{Q}$ ($\chi_E(p) = +1$),
the unramified unitary group scheme $\mathrm{U}(n)$ over $\mathbb{Z}_p$ splits as $\mathrm{GL}_n$.
Following Artin, Steinberg, and Gross, this module develops the exact finite-field cardinalities of
`Matrix.GeneralLinearGroup (Fin n) F`, `Matrix.SpecialLinearGroup (Fin n) F`, the scalar center
`Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)`, and the projective linear group
`Matrix.ProjGenLinGroup (Fin n) F`, proves Gross's rational motivic point-count density identities
in `ℚ`, evaluates low-rank finite-field witnesses over `ZMod 2` and `ZMod 3`, and establishes the
sharpness of the field hypothesis via the congruence fiber of `GL_n(ZMod 4)` over `GL_n(ZMod 2)`.

## Main declarations

* `NumberTheory.HermitianLattices.glUnipotentDim`,
  `NumberTheory.HermitianLattices.glSteinbergPoly`,
  `NumberTheory.HermitianLattices.slSteinbergPoly`,
  `NumberTheory.HermitianLattices.grossGLDensity`,
  `NumberTheory.HermitianLattices.grossSLDensity`,
  `NumberTheory.HermitianLattices.grossUnitaryLocalDensity`:
  Steinberg order polynomials and Gross split-place motivic densities.
* `NumberTheory.HermitianLattices.glUnipotentDim_succ`,
  `NumberTheory.HermitianLattices.glUnipotentDim_add_sum_Icc`,
  `NumberTheory.HermitianLattices.gross_motive_dim_sum_gl`,
  `NumberTheory.HermitianLattices.glUnipotentDim_add_sum_Icc_two`,
  `NumberTheory.HermitianLattices.gross_motive_dim_sum_sl`,
  `NumberTheory.HermitianLattices.prod_range_sub_pow_succ`,
  `NumberTheory.HermitianLattices.prod_range_sub_pow_eq_glSteinbergPoly`,
  `NumberTheory.HermitianLattices.prod_range_sub_pow_eq_pow_mul_prod_Icc`,
  `NumberTheory.HermitianLattices.glSteinbergPoly_eq_slSteinbergPoly_mul`:
  combinatorial refactoring of Steinberg polynomials and motivic odd-degree sums.
* `NumberTheory.HermitianLattices.card_linearIndependent_fin_space`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin`,
  `NumberTheory.HermitianLattices.fintypeCard_generalLinearGroup_fin`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_steinberg`,
  `NumberTheory.HermitianLattices.fintypeCard_generalLinearGroup_fin_steinberg`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_eq_glSteinbergPoly`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_succ`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_pos`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_zero`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_one`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_two`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_three`:
  exact finite-field orders of `GL_n(F)`.
* `NumberTheory.HermitianLattices.glFirstUnitDiag`,
  `NumberTheory.HermitianLattices.det_glFirstUnitDiag`,
  `NumberTheory.HermitianLattices.det_generalLinearGroup_fin_surjective`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_mul_sub_one`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_all`,
  `NumberTheory.HermitianLattices.fintypeCard_specialLinearGroup_fin`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_eq_slSteinbergPoly`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_one`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_two`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_three`:
  determinant exact sequence and exact finite-field orders of `SL_n(F)`.
* `NumberTheory.HermitianLattices.glScalar_fin_injective`,
  `NumberTheory.HermitianLattices.glCenterMulEquivUnits`,
  `NumberTheory.HermitianLattices.card_center_generalLinearGroup_fin`,
  `NumberTheory.HermitianLattices.card_projGenLinGroup_mul_sub_one`,
  `NumberTheory.HermitianLattices.card_projGenLinGroup_fin`,
  `NumberTheory.HermitianLattices.fintypeCard_projGenLinGroup_fin`,
  `NumberTheory.HermitianLattices.card_projGenLinGroup_eq_card_specialLinearGroup`:
  scalar center isomorphism and exact finite-field orders of `PGL_n(F)`.
* `NumberTheory.HermitianLattices.gross_pointCount_density_generalLinearGroup`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_specialLinearGroup`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_projGenLinGroup`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_gl_eq_mul_sl`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_gl_pos`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_gl_le_one`,
  `NumberTheory.HermitianLattices.gross_pointCount_density_gl_eq_unitary_split`:
  Gross's unramified split-place motivic point-count density identities in `ℚ`.
* `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_two_zmod_two`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_two_zmod_two`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_two_zmod_three`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_two_zmod_three`,
  `NumberTheory.HermitianLattices.card_projGenLinGroup_fin_two_zmod_three`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_three_zmod_two`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_three_zmod_two`,
  `NumberTheory.HermitianLattices.gross_density_gl_two_zmod_two`,
  `NumberTheory.HermitianLattices.gross_density_gl_two_zmod_three`,
  `NumberTheory.HermitianLattices.gross_density_sl_two_zmod_three`,
  `NumberTheory.HermitianLattices.gross_density_gl_three_zmod_two`:
  explicit low-rank prime-field witnesses.
* `NumberTheory.HermitianLattices.glIsUnitLiftMatrixZModFour`,
  `NumberTheory.HermitianLattices.glZModFourEquiv`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_zmod_four`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_one_zmod_four`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_one_zmod_four_ne_steinberg`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_two_zmod_four`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_fin_two_zmod_four_ne_steinberg`,
  `NumberTheory.HermitianLattices.card_specialLinearGroup_fin_two_zmod_four`,
  `NumberTheory.HermitianLattices.card_generalLinearGroup_zmod_four_lt_steinberg`:
  congruence decomposition over `ZMod 4` and sharpness of the field hypothesis.

## References

* B. H. Gross, *On the motive of a reductive group*, Invent. Math. 130 (1997), 287--313, §1--2.
* E. Artin, *Geometric Algebra*, Interscience, New York, 1957.
* R. Steinberg, *Endomorphisms of Linear Algebraic Groups*, Mem. Amer. Math. Soc. 80 (1968).
-/

@[expose] public section

namespace NumberTheory.HermitianLattices

/-! ### Steinberg Order Polynomials and Gross Motivic Densities -/

section OrderPolynomialsAndDensities

/-- Positive-root unipotent dimension $N_n = n(n - 1)/2$ of $\mathrm{GL}_n$ and $\mathrm{SL}_n$
(\label{def:hl-lgc-order-polynomials}). -/
def glUnipotentDim (n : ℕ) : ℕ :=
  n * (n - 1) / 2

/-- Unipotent dimension at rank $0$ vanishes (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem glUnipotentDim_zero : glUnipotentDim 0 = 0 :=
  rfl

/-- Unipotent dimension at rank $1$ vanishes (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem glUnipotentDim_one : glUnipotentDim 1 = 0 :=
  rfl

/-- Steinberg order polynomial $P_{\mathrm{GL}_n}(q) = q^{n(n-1)/2} \prod_{j=1}^n (q^j - 1)$
(\label{def:hl-lgc-order-polynomials}). -/
def glSteinbergPoly (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, (q ^ j - 1)

/-- At rank $0$, $P_{\mathrm{GL}_0}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem glSteinbergPoly_zero (q : ℕ) : glSteinbergPoly 0 q = 1 := by
  simp [glSteinbergPoly]

/-- At rank $1$, $P_{\mathrm{GL}_1}(q) = q - 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem glSteinbergPoly_one (q : ℕ) : glSteinbergPoly 1 q = q - 1 := by
  simp [glSteinbergPoly]

/-- Reduced Steinberg order polynomial
$P_{\mathrm{SL}_n}(q) = q^{n(n-1)/2} \prod_{j=2}^n (q^j - 1)$ for $\mathrm{SL}_n$ and
$\mathrm{PGL}_n$ (\label{def:hl-lgc-order-polynomials}). -/
def slSteinbergPoly (n q : ℕ) : ℕ :=
  q ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 2 n, (q ^ j - 1)

/-- At rank $0$, $P_{\mathrm{SL}_0}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem slSteinbergPoly_zero (q : ℕ) : slSteinbergPoly 0 q = 1 := by
  simp [slSteinbergPoly]

/-- At rank $1$, $P_{\mathrm{SL}_1}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem slSteinbergPoly_one (q : ℕ) : slSteinbergPoly 1 q = 1 := by
  simp [slSteinbergPoly]

/-- Gross's rational motivic point-count density
$\delta_{\mathrm{GL}_n}(q) = \prod_{j=1}^n (1 - q^{-j})$ for $\mathrm{GL}_n$
(\label{def:hl-lgc-order-polynomials}). -/
def grossGLDensity (n : ℕ) (q : ℚ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - q ^ (-(j : ℤ)))

/-- At rank $0$, $\delta_{\mathrm{GL}_0}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem grossGLDensity_zero (q : ℚ) : grossGLDensity 0 q = 1 := by
  simp [grossGLDensity]

/-- Gross's rational motivic point-count density
$\delta_{\mathrm{SL}_n}(q) = \prod_{j=2}^n (1 - q^{-j})$ for $\mathrm{SL}_n$ and $\mathrm{PGL}_n$
(\label{def:hl-lgc-order-polynomials}). -/
def grossSLDensity (n : ℕ) (q : ℚ) : ℚ :=
  ∏ j ∈ Finset.Icc 2 n, (1 - q ^ (-(j : ℤ)))

/-- At rank $0$, $\delta_{\mathrm{SL}_0}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem grossSLDensity_zero (q : ℚ) : grossSLDensity 0 q = 1 := by
  simp [grossSLDensity]

/-- At rank $1$, $\delta_{\mathrm{SL}_1}(q) = 1$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem grossSLDensity_one (q : ℚ) : grossSLDensity 1 q = 1 := by
  simp [grossSLDensity]

/-- Twisted local Euler density
$\delta_{\mathrm{U}_n}(q, \varepsilon) = \prod_{j=1}^n (1 - \varepsilon^j q^{-j})$ of a rank-$n$
unramified unitary group with quadratic character sign $\varepsilon$
(\label{def:hl-lgc-order-polynomials}). -/
def grossUnitaryLocalDensity (n : ℕ) (q eps : ℚ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - eps ^ j * q ^ (-(j : ℤ)))

/-- At rank $0$, $\delta_{\mathrm{U}_0}(q, \varepsilon) = 1$
(\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem grossUnitaryLocalDensity_zero (q eps : ℚ) : grossUnitaryLocalDensity 0 q eps = 1 := by
  simp [grossUnitaryLocalDensity]

/-- At a split prime ($\varepsilon = 1$), the unitary local density specializes to
$\delta_{\mathrm{GL}_n}(q)$ (\label{def:hl-lgc-order-polynomials}). -/
@[simp]
theorem grossUnitaryLocalDensity_one_right (n : ℕ) (q : ℚ) :
    grossUnitaryLocalDensity n q 1 = grossGLDensity n q := by
  simp [grossUnitaryLocalDensity, grossGLDensity]

end OrderPolynomialsAndDensities

/-! ### Combinatorial Refactoring and Motivic Dimension Identities -/

section CombinatorialRefactoring

private lemma linearGroup_add_choose_two (n : ℕ) :
    n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + k * (k + 1) := by ring
    have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
    simp only [Nat.add_sub_cancel]
    rw [hstep, Nat.mul_add_div (by norm_num : 0 < 2), hcomm]

private lemma linearGroup_sum_Icc_one_id (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, j = (n + 1) * n / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    rw [ih]
    have hprev := linearGroup_add_choose_two (k + 1)
    simp only [Nat.add_sub_cancel] at hprev
    have hcomm : (k + 1) * k = (k + 1) * k := rfl
    omega

/-- Step recursion $N_{n+1} = n + N_n$ for the positive-root unipotent dimension
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem glUnipotentDim_succ (n : ℕ) :
    glUnipotentDim (n + 1) = n + glUnipotentDim n := by
  simp only [glUnipotentDim, Nat.add_sub_cancel]
  exact (linearGroup_add_choose_two n).symm

/-- Sum of positive roots and fundamental invariant degrees equals $\dim \mathrm{GL}_n = n^2$:
$n(n - 1)/2 + \sum_{j=1}^n j = n^2$ (\label{lem:hl-lgc-steinberg-refactor}). -/
theorem glUnipotentDim_add_sum_Icc (n : ℕ) :
    glUnipotentDim n + ∑ j ∈ Finset.Icc 1 n, j = n ^ 2 := by
  rw [glUnipotentDim, linearGroup_sum_Icc_one_id]
  induction n with
  | zero => simp
  | succ k ih =>
    have hprev := linearGroup_add_choose_two k
    have hnext := linearGroup_add_choose_two (k + 1)
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    simp only [Nat.add_sub_cancel] at hnext ⊢
    omega

/-- Gross's motivic dimension identity $\sum_{j=1}^n (2j - 1) = n^2$ matching
$M_{\mathrm{GL}_n} = \bigoplus_{j=1}^n \mathbb{Q}(1 - j)$
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem gross_motive_dim_sum_gl (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (2 * j - 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), ih]
    omega

private lemma linearGroup_Icc_one_eq_insert {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma linearGroup_one_notMem_Icc_two (n : ℕ) :
    (1 : ℕ) ∉ Finset.Icc 2 n := by
  simp

/-- For $n \ge 1$, the unipotent dimension plus semisimple invariant degrees $2, \dots, n$ equals
$\dim \mathrm{SL}_n = n^2 - 1$ (\label{lem:hl-lgc-steinberg-refactor}). -/
theorem glUnipotentDim_add_sum_Icc_two {n : ℕ} (hn : 1 ≤ n) :
    glUnipotentDim n + ∑ j ∈ Finset.Icc 2 n, j = n ^ 2 - 1 := by
  have hfull := glUnipotentDim_add_sum_Icc n
  rw [linearGroup_Icc_one_eq_insert hn] at hfull
  rw [Finset.sum_insert (linearGroup_one_notMem_Icc_two n)] at hfull
  omega

/-- Gross's motivic dimension identity $\sum_{j=2}^n (2j - 1) = n^2 - 1$ for $n \ge 1$, matching
$M_{\mathrm{SL}_n} = \bigoplus_{j=2}^n \mathbb{Q}(1 - j)$
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem gross_motive_dim_sum_sl {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 n, (2 * j - 1) = n ^ 2 - 1 := by
  have hfull := gross_motive_dim_sum_gl n
  rw [linearGroup_Icc_one_eq_insert hn] at hfull
  rw [Finset.sum_insert (linearGroup_one_notMem_Icc_two n)] at hfull
  omega

/-- Multiplicative step recurrence for the column-complement product
$\prod_{j=0}^n (q^{n+1} - q^j) = q^n (q^{n+1} - 1) \prod_{j=0}^{n-1} (q^n - q^j)$ in `ℕ`
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem prod_range_sub_pow_succ (n q : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (q ^ (n + 1) - q ^ j) =
      q ^ n * (q ^ (n + 1) - 1) * ∏ j ∈ Finset.range n, (q ^ n - q ^ j) := by
  rw [Finset.prod_range_succ']
  simp only [pow_zero]
  have hterm : ∀ i : ℕ, q ^ (n + 1) - q ^ (i + 1) = q * (q ^ n - q ^ i) := by
    intro i
    rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

/-- Unconditional refactoring of the column-complement product into the Steinberg polynomial
$P_{\mathrm{GL}_n}(q)$ (\label{lem:hl-lgc-steinberg-refactor}). -/
theorem prod_range_sub_pow_eq_glSteinbergPoly (n q : ℕ) :
    ∏ j ∈ Finset.range n, (q ^ n - q ^ j) = glSteinbergPoly n q := by
  induction n with
  | zero => simp [glSteinbergPoly]
  | succ k ih =>
    rw [prod_range_sub_pow_succ, ih]
    simp only [glSteinbergPoly, Nat.add_sub_cancel]
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]
    have hexp : k + k * (k - 1) / 2 = (k + 1) * k / 2 := linearGroup_add_choose_two k
    calc
      q ^ k * (q ^ (k + 1) - 1) * (q ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.Icc 1 k, (q ^ j - 1))
        = (q ^ k * q ^ (k * (k - 1) / 2)) *
            ((∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)) * (q ^ (k + 1) - 1)) := by ring
      _ = q ^ (k + k * (k - 1) / 2) *
            ((∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)) * (q ^ (k + 1) - 1)) := by rw [← pow_add]
      _ = q ^ ((k + 1) * k / 2) *
            ((∏ j ∈ Finset.Icc 1 k, (q ^ j - 1)) * (q ^ (k + 1) - 1)) := by rw [hexp]

/-- Explicit Steinberg product refactoring
$\prod_{j=0}^{n-1} (q^n - q^j) = q^{n(n-1)/2} \prod_{j=1}^n (q^j - 1)$
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem prod_range_sub_pow_eq_pow_mul_prod_Icc (n q : ℕ) :
    ∏ j ∈ Finset.range n, (q ^ n - q ^ j) =
      q ^ (n * (n - 1) / 2) * ∏ j ∈ Finset.Icc 1 n, (q ^ j - 1) :=
  prod_range_sub_pow_eq_glSteinbergPoly n q

/-- For $n \ge 1$, the Steinberg polynomial of $\mathrm{GL}_n$ factors as
$P_{\mathrm{GL}_n}(q) = P_{\mathrm{SL}_n}(q) \cdot (q - 1)$
(\label{lem:hl-lgc-steinberg-refactor}). -/
theorem glSteinbergPoly_eq_slSteinbergPoly_mul {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    glSteinbergPoly n q = slSteinbergPoly n q * (q - 1) := by
  simp only [glSteinbergPoly, slSteinbergPoly]
  rw [linearGroup_Icc_one_eq_insert hn, Finset.prod_insert (linearGroup_one_notMem_Icc_two n)]
  rw [pow_one]
  ring

end CombinatorialRefactoring

/-! ### Exact Cardinality of $\mathrm{GL}_n(F)$ over Any Finite Field -/

section GeneralLinearGroupCount

/-- For $0 \le k \le n$ over a finite field $F$, the number of $F$-linearly independent $k$-tuples
in $F^n$ equals $\prod_{j=0}^{k-1} (|F|^n - |F|^j)$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_linearIndependent_fin_space (F : Type*) [Field F] [Fintype F] {n k : ℕ}
    (hk : k ≤ n) :
    Nat.card { s : Fin k → Fin n → F // LinearIndependent F s } =
      ∏ j ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ j) := by
  have hrank : k ≤ Module.finrank F (Fin n → F) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hk
  rw [card_linearIndependent hrank]
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card F ^ n - Fintype.card F ^ j) k

/-- Exact cardinality of $\mathrm{GL}_n(F)$ over any finite field $F$:
$|\mathrm{GL}_n(F)| = \prod_{j=0}^{n-1} (|F|^n - |F|^j)$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      ∏ j ∈ Finset.range n, (Fintype.card F ^ n - Fintype.card F ^ j) := by
  rw [Matrix.card_GL_field]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ Fintype.card F ^ n - Fintype.card F ^ j) n

/-- `Fintype.card` form of the order of $\mathrm{GL}_n(F)$ over any finite field $F$
(\label{thm:hl-lgc-card-gl}). -/
theorem fintypeCard_generalLinearGroup_fin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) =
      ∏ j ∈ Finset.range n, (Fintype.card F ^ n - Fintype.card F ^ j) := by
  rw [← Nat.card_eq_fintype_card, card_generalLinearGroup_fin]

/-- Steinberg factored cardinality of $\mathrm{GL}_n(F)$ over any finite field $F$:
$|\mathrm{GL}_n(F)| = |F|^{n(n-1)/2} \prod_{j=1}^n (|F|^j - 1)$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_steinberg (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 1 n, (Fintype.card F ^ j - 1) := by
  rw [card_generalLinearGroup_fin, prod_range_sub_pow_eq_pow_mul_prod_Icc]

/-- `Fintype.card` Steinberg factored cardinality of $\mathrm{GL}_n(F)$ over any finite field $F$
(\label{thm:hl-lgc-card-gl}). -/
theorem fintypeCard_generalLinearGroup_fin_steinberg (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) :
    Fintype.card (Matrix.GeneralLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 1 n, (Fintype.card F ^ j - 1) := by
  rw [← Nat.card_eq_fintype_card, card_generalLinearGroup_fin_steinberg]

/-- Order of $\mathrm{GL}_n(F)$ expressed via `glSteinbergPoly`
(\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_eq_glSteinbergPoly (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) F) = glSteinbergPoly n (Fintype.card F) :=
  card_generalLinearGroup_fin_steinberg F n

/-- Inductive rank-step identity
$|\mathrm{GL}_{n+1}(F)| = |F|^n (|F|^{n+1} - 1) |\mathrm{GL}_n(F)|$
(\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_succ (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin (n + 1)) F) =
      Fintype.card F ^ n * (Fintype.card F ^ (n + 1) - 1) *
        Nat.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  rw [card_generalLinearGroup_fin F (n + 1), card_generalLinearGroup_fin F n]
  exact prod_range_sub_pow_succ n (Fintype.card F)

/-- Positivity of $|\mathrm{GL}_n(F)|$ over any finite field $F$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_pos (F : Type*) [Field F] [Finite F] (n : ℕ) :
    0 < Nat.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_generalLinearGroup_fin_steinberg]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hpow : 0 < Fintype.card F ^ (n * (n - 1) / 2) :=
    Nat.pow_pos (Nat.zero_lt_of_lt hq)
  have hprod : 0 < ∏ j ∈ Finset.Icc 1 n, (Fintype.card F ^ j - 1) := by
    refine Finset.prod_pos ?_
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hqj : 1 < Fintype.card F ^ j := one_lt_pow₀ hq (by omega)
    omega
  exact Nat.mul_pos hpow hprod

/-- At rank $0$, $|\mathrm{GL}_0(F)| = 1$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_zero (F : Type*) [Field F] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 0) F) = 1 := by
  have huniq : Unique (Matrix.GeneralLinearGroup (Fin 0) F) :=
    { default := 1
      uniq := fun g ↦ by
        ext i j
        exact Fin.elim0 i }
  exact Nat.card_unique

/-- At rank $1$, $|\mathrm{GL}_1(F)| = |F| - 1$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_one (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 1) F) = Fintype.card F - 1 := by
  simp [card_generalLinearGroup_fin]

/-- At rank $2$, $|\mathrm{GL}_2(F)| = (|F|^2 - 1)(|F|^2 - |F|)$ (\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_two (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) F) =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  rw [card_generalLinearGroup_fin]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
  simp

/-- At rank $3$, $|\mathrm{GL}_3(F)| = (|F|^3 - 1)(|F|^3 - |F|)(|F|^3 - |F|^2)$
(\label{thm:hl-lgc-card-gl}). -/
theorem card_generalLinearGroup_fin_three (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) F) =
      (Fintype.card F ^ 3 - 1) * (Fintype.card F ^ 3 - Fintype.card F) *
        (Fintype.card F ^ 3 - Fintype.card F ^ 2) := by
  rw [card_generalLinearGroup_fin]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero]
  simp

end GeneralLinearGroupCount

/-! ### Determinant Section and Exact Cardinality of $\mathrm{SL}_n(F)$ -/

section SpecialLinearGroupCount

/-- Diagonal matrix $\mathrm{diag}(u, 1, \dots, 1) \in \mathrm{GL}_n(R)$ placing a unit
$u \in R^\times$ at index $0$ and $1$ elsewhere (\label{thm:hl-lgc-card-sl}). -/
def glFirstUnitDiag {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.diagonal fun i : Fin n ↦ if i = ⟨0, hn⟩ then u.val else 1
  inv := Matrix.diagonal fun i : Fin n ↦ if i = ⟨0, hn⟩ then (u⁻¹ : Rˣ).val else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs with hi
    · exact u.val_inv
    · exact mul_one 1
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs with hi
    · exact u.inv_val
    · exact mul_one 1

/-- The diagonal matrix `glFirstUnitDiag hn u` has determinant $u$
(\label{thm:hl-lgc-card-sl}). -/
@[scoped simp]
theorem det_glFirstUnitDiag {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    Matrix.GeneralLinearGroup.det (glFirstUnitDiag hn u) = u := by
  ext
  simp only [Matrix.GeneralLinearGroup.val_det_apply, glFirstUnitDiag, Matrix.det_diagonal]
  let i0 : Fin n := ⟨0, hn⟩
  rw [Finset.prod_eq_single i0]
  · simp [i0]
  · intro b _ hb
    simp [i0, hb]
  · intro hi0
    exact False.elim (hi0 (Finset.mem_univ i0))

/-- Surjectivity of $\det : \mathrm{GL}_n(R) \to R^\times$ for $n \ge 1$, proved via the explicit
diagonal section `glFirstUnitDiag` (\label{thm:hl-lgc-card-sl}). -/
theorem det_generalLinearGroup_fin_surjective (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) R → Rˣ) := by
  intro u
  exact ⟨glFirstUnitDiag hn u, det_glFirstUnitDiag hn u⟩

/-- Exact index relation $|\mathrm{SL}_n(F)| \cdot (|F| - 1) = |\mathrm{GL}_n(F)|$ for $n \ge 1$
over any finite field $F$ (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_mul_sub_one (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) * (Fintype.card F - 1) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmul := Matrix.card_SL_mul_card_units (n := Fin n) (R := F)
  rw [Nat.card_units, Nat.card_eq_fintype_card (α := F)] at hmul
  exact hmul

/-- Steinberg factored cardinality of $\mathrm{SL}_n(F)$ for $n \ge 1$ over any finite field $F$:
$|\mathrm{SL}_n(F)| = |F|^{n(n-1)/2} \prod_{j=2}^n (|F|^j - 1)$ (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_fin (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (Fintype.card F ^ j - 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqpos : 0 < Fintype.card F - 1 := by omega
  have hmul := card_specialLinearGroup_mul_sub_one F hn
  rw [card_generalLinearGroup_eq_glSteinbergPoly, glSteinbergPoly_eq_slSteinbergPoly_mul hn]
    at hmul
  exact Nat.eq_of_mul_eq_mul_right hqpos hmul

/-- Unconditional Steinberg factored cardinality of $\mathrm{SL}_n(F)$ valid for all
$n \in \mathbb{N}$ (including $n = 0$) (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_fin_all (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (Fintype.card F ^ j - 1) := by
  cases n with
  | zero =>
    have huniq : Unique (Matrix.SpecialLinearGroup (Fin 0) F) :=
      { default := 1
        uniq := fun g ↦ by
          ext i j
          exact Fin.elim0 i }
    rw [Nat.card_unique]
    simp
  | succ k =>
    exact card_specialLinearGroup_fin F (Nat.le_add_left 1 k)

/-- `Fintype.card` version of the order of $\mathrm{SL}_n(F)$ for $n \ge 1$
(\label{thm:hl-lgc-card-sl}). -/
theorem fintypeCard_specialLinearGroup_fin (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Matrix.SpecialLinearGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (Fintype.card F ^ j - 1) := by
  rw [← Nat.card_eq_fintype_card, card_specialLinearGroup_fin F hn]

/-- Order of $\mathrm{SL}_n(F)$ expressed via `slSteinbergPoly` (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_eq_slSteinbergPoly (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) = slSteinbergPoly n (Fintype.card F) :=
  card_specialLinearGroup_fin_all F n

/-- At rank $1$, $|\mathrm{SL}_1(F)| = 1$ (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_fin_one (F : Type*) [Field F] [Finite F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 1) F) = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_specialLinearGroup_eq_slSteinbergPoly, slSteinbergPoly_one]

/-- At rank $2$, $|\mathrm{SL}_2(F)| = |F| (|F|^2 - 1)$ (\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_fin_two (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [card_specialLinearGroup_fin F (by norm_num : 1 ≤ 2)]
  simp

/-- At rank $3$, $|\mathrm{SL}_3(F)| = |F|^3 (|F|^2 - 1) (|F|^3 - 1)$
(\label{thm:hl-lgc-card-sl}). -/
theorem card_specialLinearGroup_fin_three (F : Type*) [Field F] [Fintype F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 3) F) =
      Fintype.card F ^ 3 * ((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 3 - 1)) := by
  rw [card_specialLinearGroup_fin F (by norm_num : 1 ≤ 3)]
  have hset : Finset.Icc (2 : ℕ) 3 = insert 2 {3} := by decide
  rw [hset, Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton]

end SpecialLinearGroupCount

/-! ### Scalar Center $Z(\mathrm{GL}_n(F))$ and Projective Linear Group $\mathrm{PGL}_n(F)$ -/

section CenterAndProjectiveLinearGroup

/-- For $n \ge 1$ over any commutative ring $R$, the scalar matrix embedding
$R^\times \to \mathrm{GL}_n(R)$ is injective (\label{prop:hl-lgc-center-pgl}). -/
theorem glScalar_fin_injective (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin n) : Rˣ →* Matrix.GeneralLinearGroup (Fin n) R) := by
  intro u v huv
  let i0 : Fin n := ⟨0, hn⟩
  have hentry :
      ((Matrix.GeneralLinearGroup.scalar (Fin n) u : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R) i0 i0 =
        ((Matrix.GeneralLinearGroup.scalar (Fin n) v : Matrix.GeneralLinearGroup (Fin n) R) :
          Matrix (Fin n) (Fin n) R) i0 i0 := by
    rw [huv]
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    at hentry
  exact Units.ext hentry

/-- Multiplicative isomorphism $R^\times \simeq^* Z(\mathrm{GL}_n(R))$ for $n \ge 1$ over any
commutative ring $R$ (\label{prop:hl-lgc-center-pgl}). -/
noncomputable def glCenterMulEquivUnits (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Rˣ ≃* Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) :=
  (MulEquiv.ofBijective
      (Matrix.GeneralLinearGroup.scalar (Fin n) :
          Rˣ →* Matrix.GeneralLinearGroup (Fin n) R).rangeRestrict
      ⟨fun _ _ huv ↦ glScalar_fin_injective R hn (congrArg Subtype.val huv),
        (Matrix.GeneralLinearGroup.scalar (Fin n)).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr Matrix.GeneralLinearGroup.center_eq_range_scalar.symm)

/-- For $n \ge 1$ over any finite field $F$, $|Z(\mathrm{GL}_n(F))| = |F| - 1$
(\label{prop:hl-lgc-center-pgl}). -/
theorem card_center_generalLinearGroup_fin (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    Nat.card (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F)) = Fintype.card F - 1 := by
  rw [← Nat.card_congr (glCenterMulEquivUnits F hn).toEquiv]
  rw [Nat.card_units, Nat.card_eq_fintype_card (α := F)]

/-- Quotient cardinality relation $|\mathrm{PGL}_n(F)| \cdot (|F| - 1) = |\mathrm{GL}_n(F)|$
for $n \ge 1$ over any finite field $F$ (\label{prop:hl-lgc-center-pgl}). -/
theorem card_projGenLinGroup_mul_sub_one (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    Nat.card (Matrix.ProjGenLinGroup (Fin n) F) * (Fintype.card F - 1) =
      Nat.card (Matrix.GeneralLinearGroup (Fin n) F) := by
  rw [← card_center_generalLinearGroup_fin F hn]
  have hlag :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F))
  exact hlag.symm

/-- Exact Steinberg cardinality of $\mathrm{PGL}_n(F)$ for $n \ge 1$ over any finite field $F$:
$|\mathrm{PGL}_n(F)| = |F|^{n(n-1)/2} \prod_{j=2}^n (|F|^j - 1)$
(\label{prop:hl-lgc-center-pgl}). -/
theorem card_projGenLinGroup_fin (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Matrix.ProjGenLinGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (Fintype.card F ^ j - 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqpos : 0 < Fintype.card F - 1 := by omega
  have hmul := card_projGenLinGroup_mul_sub_one F hn
  rw [card_generalLinearGroup_eq_glSteinbergPoly, glSteinbergPoly_eq_slSteinbergPoly_mul hn]
    at hmul
  exact Nat.eq_of_mul_eq_mul_right hqpos hmul

/-- `Fintype.card` version of the order of $\mathrm{PGL}_n(F)$ for $n \ge 1$
(\label{prop:hl-lgc-center-pgl}). -/
theorem fintypeCard_projGenLinGroup_fin (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    [Fintype (Matrix.ProjGenLinGroup (Fin n) F)] :
    Fintype.card (Matrix.ProjGenLinGroup (Fin n) F) =
      Fintype.card F ^ (n * (n - 1) / 2) *
        ∏ j ∈ Finset.Icc 2 n, (Fintype.card F ^ j - 1) := by
  rw [← Nat.card_eq_fintype_card, card_projGenLinGroup_fin F hn]

/-- Isogeny invariance of finite point counts between the adjoint group $\mathrm{PGL}_n(F)$ and
the simply connected group $\mathrm{SL}_n(F)$ for $n \ge 1$ (\label{prop:hl-lgc-center-pgl}). -/
theorem card_projGenLinGroup_eq_card_specialLinearGroup (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 1 ≤ n) :
    Nat.card (Matrix.ProjGenLinGroup (Fin n) F) =
      Nat.card (Matrix.SpecialLinearGroup (Fin n) F) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [card_projGenLinGroup_fin F hn, card_specialLinearGroup_fin F hn]

end CenterAndProjectiveLinearGroup

/-! ### Gross's Unramified Split-Place Motivic Point-Count Identities in `ℚ` -/

section GrossMotivicDensity

private lemma linearGroup_rat_sub_one_eq_pow_mul {q : ℚ} (hq : q ≠ 0) (j : ℕ) :
    q ^ j - 1 = q ^ j * (1 - q ^ (-(j : ℤ))) := by
  rw [mul_sub, mul_one]
  congr 1
  rw [← zpow_natCast q j, ← zpow_add₀ hq, add_neg_cancel, zpow_zero]

private lemma linearGroup_prod_cast_sub_one_eq {q : ℕ} (hq1 : 1 ≤ q) (a b : ℕ) :
    ((∏ j ∈ Finset.Icc a b, (q ^ j - 1) : ℕ) : ℚ) =
      (q : ℚ) ^ (∑ j ∈ Finset.Icc a b, j) *
        ∏ j ∈ Finset.Icc a b, (1 - (q : ℚ) ^ (-(j : ℤ))) := by
  have hq0 : (q : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : q ≠ 0)
  rw [Nat.cast_prod]
  have hcast :
      ∀ j ∈ Finset.Icc a b,
        ((q ^ j - 1 : ℕ) : ℚ) = (q : ℚ) ^ j * (1 - (q : ℚ) ^ (-(j : ℤ))) := by
    intro j _
    have hpow1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq1
    rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one]
    exact linearGroup_rat_sub_one_eq_pow_mul hq0 j
  rw [Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Gross's unramified split-place motivic point-count density for $\mathrm{GL}_n(F)$ in `ℚ`:
$|\mathrm{GL}_n(F)| / |F|^{n^2} = \prod_{j=1}^n (1 - |F|^{-j})$, matching Gross's reductive motive
$M_{\mathrm{GL}_n} = \bigoplus_{j=1}^n \mathbb{Q}(1 - j)$ of dimension $n^2$
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_generalLinearGroup (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ((Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2)) =
      ∏ j ∈ Finset.Icc 1 n, (1 - (Fintype.card F : ℚ) ^ (-(j : ℤ))) := by
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt hq_gt
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card F ≠ 0)
  rw [card_generalLinearGroup_fin_steinberg, Nat.cast_mul, Nat.cast_pow]
  rw [linearGroup_prod_cast_sub_one_eq hq1 1 n]
  rw [← mul_assoc, ← pow_add]
  have hexp : n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 1 n, j = n ^ 2 :=
    glUnipotentDim_add_sum_Icc n
  rw [hexp]
  exact mul_div_cancel_left₀ _ (pow_ne_zero (n ^ 2) hq_ne)

/-- Gross's unramified split-place motivic point-count density for $\mathrm{SL}_n(F)$ ($n \ge 1$)
in `ℚ`: $|\mathrm{SL}_n(F)| / |F|^{n^2 - 1} = \prod_{j=2}^n (1 - |F|^{-j})$, matching
$M_{\mathrm{SL}_n} = \bigoplus_{j=2}^n \mathbb{Q}(1 - j)$ of dimension $n^2 - 1$
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_specialLinearGroup (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    ((Nat.card (Matrix.SpecialLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2 - 1)) =
      ∏ j ∈ Finset.Icc 2 n, (1 - (Fintype.card F : ℚ) ^ (-(j : ℤ))) := by
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt hq_gt
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card F ≠ 0)
  rw [card_specialLinearGroup_fin F hn, Nat.cast_mul, Nat.cast_pow]
  rw [linearGroup_prod_cast_sub_one_eq hq1 2 n]
  rw [← mul_assoc, ← pow_add]
  have hexp : n * (n - 1) / 2 + ∑ j ∈ Finset.Icc 2 n, j = n ^ 2 - 1 :=
    glUnipotentDim_add_sum_Icc_two hn
  rw [hexp]
  exact mul_div_cancel_left₀ _ (pow_ne_zero (n ^ 2 - 1) hq_ne)

/-- Gross's motivic point-count density for the adjoint split group $\mathrm{PGL}_n(F)$ ($n \ge 1$)
in `ℚ`, coinciding with that of $\mathrm{SL}_n(F)$ (\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_projGenLinGroup (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    ((Nat.card (Matrix.ProjGenLinGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2 - 1)) =
      ∏ j ∈ Finset.Icc 2 n, (1 - (Fintype.card F : ℚ) ^ (-(j : ℤ))) := by
  rw [card_projGenLinGroup_eq_card_specialLinearGroup F hn]
  exact gross_pointCount_density_specialLinearGroup F hn

/-- Multiplicative splitting of Gross point-count densities
$\delta_{\mathrm{GL}_n}(|F|) = (1 - |F|^{-1}) \cdot \delta_{\mathrm{SL}_n}(|F|)$ for $n \ge 1$,
corresponding to $M_{\mathrm{GL}_n} = \mathbb{Q}(0) \oplus M_{\mathrm{SL}_n}$
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_gl_eq_mul_sl (F : Type*) [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) :
    ((Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2)) =
      (1 - (Fintype.card F : ℚ) ^ (-1 : ℤ)) *
        ((Nat.card (Matrix.SpecialLinearGroup (Fin n) F) : ℚ) /
          (Fintype.card F : ℚ) ^ (n ^ 2 - 1)) := by
  rw [gross_pointCount_density_generalLinearGroup,
    gross_pointCount_density_specialLinearGroup F hn]
  rw [linearGroup_Icc_one_eq_insert hn, Finset.prod_insert (linearGroup_one_notMem_Icc_two n)]
  simp

/-- Strict positivity $0 < |\mathrm{GL}_n(F)| / |F|^{n^2}$ of Gross's split-place density in `ℚ`
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_gl_pos (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (0 : ℚ) <
      (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2) := by
  have hnum : (0 : ℚ) < (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) := by
    exact_mod_cast card_generalLinearGroup_fin_pos F n
  have hq : (0 : ℚ) < (Fintype.card F : ℚ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (Fintype.one_lt_card (α := F)))
  exact div_pos hnum (pow_pos hq (n ^ 2))

/-- Upper bound $|\mathrm{GL}_n(F)| / |F|^{n^2} \le 1$ of Gross's split-place density in `ℚ`
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_gl_le_one (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2) ≤ 1 := by
  rw [gross_pointCount_density_generalLinearGroup]
  have hq_gt : (1 : ℚ) < (Fintype.card F : ℚ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  refine Finset.prod_le_one₀ ?_ ?_
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow_gt : (1 : ℚ) < (Fintype.card F : ℚ) ^ j := one_lt_pow₀ hq_gt (by omega)
    have hzpow : (Fintype.card F : ℚ) ^ (-(j : ℤ)) = ((Fintype.card F : ℚ) ^ j)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hzpow]
    have hinv_le : ((Fintype.card F : ℚ) ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hpow_gt)
    linarith
  · intro j _
    have hpow_pos : (0 : ℚ) < (Fintype.card F : ℚ) ^ (-(j : ℤ)) :=
      zpow_pos (by linarith) (-(j : ℤ))
    linarith

/-- Specialization of the unramified unitary local density $\delta_{\mathrm{U}_n}(|F|, \varepsilon)$
at a split place $\varepsilon = 1$ to the rational point-count density of $\mathrm{GL}_n(F)$
(\label{thm:hl-lgc-gross-density}). -/
theorem gross_pointCount_density_gl_eq_unitary_split (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    ((Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℚ) /
        (Fintype.card F : ℚ) ^ (n ^ 2)) =
      grossUnitaryLocalDensity n (Fintype.card F : ℚ) 1 := by
  rw [grossUnitaryLocalDensity_one_right, grossGLDensity]
  exact gross_pointCount_density_generalLinearGroup F n

end GrossMotivicDensity

/-! ### Explicit Low-Rank Finite-Field Evaluations -/

section ExplicitEvaluations

/-- Verified prime-field order $|\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})| = 6$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_generalLinearGroup_fin_two_zmod_two :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_generalLinearGroup_fin_two (ZMod 2), ZMod.card 2]
  norm_num

/-- Verified prime-field order $|\mathrm{SL}_2(\mathbb{Z}/2\mathbb{Z})| = 6$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_specialLinearGroup_fin_two_zmod_two :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_specialLinearGroup_fin_two (ZMod 2), ZMod.card 2]
  norm_num

/-- Verified prime-field order $|\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})| = 48$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_generalLinearGroup_fin_two_zmod_three :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 := by
  have instPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_generalLinearGroup_fin_two (ZMod 3), ZMod.card 3]
  norm_num

/-- Verified prime-field order $|\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z})| = 24$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_specialLinearGroup_fin_two_zmod_three :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  have instPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_specialLinearGroup_fin_two (ZMod 3), ZMod.card 3]
  norm_num

/-- Verified prime-field order $|\mathrm{PGL}_2(\mathbb{Z}/3\mathbb{Z})| = 24$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_projGenLinGroup_fin_two_zmod_three :
    Nat.card (Matrix.ProjGenLinGroup (Fin 2) (ZMod 3)) = 24 := by
  have instPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [card_projGenLinGroup_eq_card_specialLinearGroup (ZMod 3) (by norm_num : 1 ≤ 2)]
  exact card_specialLinearGroup_fin_two_zmod_three

/-- Verified prime-field order $|\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})| = 168$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_generalLinearGroup_fin_three_zmod_two :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_generalLinearGroup_fin_three (ZMod 2), ZMod.card 2]
  norm_num

/-- Verified prime-field order $|\mathrm{SL}_3(\mathbb{Z}/2\mathbb{Z})| = 168$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem card_specialLinearGroup_fin_three_zmod_two :
    Nat.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)) = 168 := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_specialLinearGroup_fin_three (ZMod 2), ZMod.card 2]
  norm_num

/-- Verified Gross rational point-count density
$|\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})| / 2^4 = 3 / 8$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem gross_density_gl_two_zmod_two :
    (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) : ℚ) /
        (Fintype.card (ZMod 2) : ℚ) ^ (2 ^ 2) = 3 / 8 := by
  rw [card_generalLinearGroup_fin_two_zmod_two, ZMod.card 2]
  norm_num

/-- Verified Gross rational point-count density
$|\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})| / 3^4 = 16 / 27$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem gross_density_gl_two_zmod_three :
    (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) : ℚ) /
        (Fintype.card (ZMod 3) : ℚ) ^ (2 ^ 2) = 16 / 27 := by
  rw [card_generalLinearGroup_fin_two_zmod_three, ZMod.card 3]
  norm_num

/-- Verified Gross rational point-count density
$|\mathrm{SL}_2(\mathbb{Z}/3\mathbb{Z})| / 3^3 = 8 / 9$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem gross_density_sl_two_zmod_three :
    (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) : ℚ) /
        (Fintype.card (ZMod 3) : ℚ) ^ (2 ^ 2 - 1) = 8 / 9 := by
  rw [card_specialLinearGroup_fin_two_zmod_three, ZMod.card 3]
  norm_num

/-- Verified Gross rational point-count density
$|\mathrm{GL}_3(\mathbb{Z}/2\mathbb{Z})| / 2^9 = 21 / 64$
(\label{cor:hl-lgc-explicit-evaluations}). -/
theorem gross_density_gl_three_zmod_two :
    (Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) : ℚ) /
        (Fintype.card (ZMod 2) : ℚ) ^ (3 ^ 2) = 21 / 64 := by
  rw [card_generalLinearGroup_fin_three_zmod_two, ZMod.card 2]
  norm_num

end ExplicitEvaluations

/-! ### Congruence Fiber over `ZMod 4` and Sharpness of the Field Hypothesis -/

section ZModFourSharpness

private lemma linearGroup_zmod_four_cases (x : ZMod 4) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hall : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  exact hall x

private lemma linearGroup_isUnit_zmod_four_iff (x : ZMod 4) :
    IsUnit (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x) → IsUnit x := by
  intro hx
  rcases linearGroup_zmod_four_cases x with rfl | rfl | rfl | rfl
  · rcases hx with ⟨u, hu⟩
    have hm : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 0 = 0 := by decide
    rw [hm] at hu
    exact False.elim (u.ne_zero hu)
  · exact isUnit_one
  · rcases hx with ⟨u, hu⟩
    have hm : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
    rw [hm] at hu
    exact False.elim (u.ne_zero hu)
  · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

private lemma linearGroup_digit_reconstruct (x : ZMod 4) :
    (((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x).val : ZMod 4) +
        2 * ((if x.val < 2 then (0 : ZMod 2) else 1).val : ZMod 4)) = x := by
  have hall :
      ∀ y : ZMod 4,
        (((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y).val : ZMod 4) +
            2 * ((if y.val < 2 then (0 : ZMod 2) else 1).val : ZMod 4)) = y := by
    decide
  exact hall x

private lemma linearGroup_digit_fst (a b : ZMod 2) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((a.val : ZMod 4) + 2 * (b.val : ZMod 4)) = a := by
  have hall :
      ∀ u v : ZMod 2,
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
            ((u.val : ZMod 4) + 2 * (v.val : ZMod 4)) = u := by
    decide
  exact hall a b

private lemma linearGroup_digit_snd (a b : ZMod 2) :
    (if (((a.val : ZMod 4) + 2 * (b.val : ZMod 4)).val < 2) then (0 : ZMod 2) else 1) = b := by
  have hall :
      ∀ u v : ZMod 2,
        (if (((u.val : ZMod 4) + 2 * (v.val : ZMod 4)).val < 2)
          then (0 : ZMod 2) else 1) = v := by
    decide
  exact hall a b

/-- Every $2$-adic lift $A + 2 B \in M_n(\mathbb{Z}/4\mathbb{Z})$ of an invertible matrix
$A \in \mathrm{GL}_n(\mathbb{Z}/2\mathbb{Z})$ is invertible in $M_n(\mathbb{Z}/4\mathbb{Z})$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem glIsUnitLiftMatrixZModFour (n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
    (B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    IsUnit
      (Matrix.of fun i j : Fin n ↦
        ((A.val i j).val : ZMod 4) + 2 * ((B i j).val : ZMod 4)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply linearGroup_isUnit_zmod_four_iff
  rw [RingHom.map_det (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))]
  have hmap :
      (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).mapMatrix
          (Matrix.of fun i j : Fin n ↦
            ((A.val i j).val : ZMod 4) + 2 * ((B i j).val : ZMod 4)) =
        A.val := by
    ext i j
    exact linearGroup_digit_fst (A.val i j) (B i j)
  rw [hmap, ← Matrix.isUnit_iff_isUnit_det]
  exact A.isUnit

/-- Explicit $2$-adic congruence fiber equivalence
$\mathrm{GL}_n(\mathbb{Z}/4\mathbb{Z}) \simeq \mathrm{GL}_n(\mathbb{Z}/2\mathbb{Z}) \times
M_n(\mathbb{Z}/2\mathbb{Z})$ (\label{prop:hl-lgc-zmod-four-sharpness}). -/
noncomputable def glZModFourEquiv (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 4) ≃
      Matrix.GeneralLinearGroup (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun g :=
    (Matrix.GeneralLinearGroup.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) g,
      Matrix.of fun i j ↦ if (g.val i j).val < 2 then 0 else 1)
  invFun P := (glIsUnitLiftMatrixZModFour n P.1 P.2).unit
  left_inv g := by
    ext i j
    have hval :=
      congrFun
        (congrFun
          (IsUnit.unit_spec
            (glIsUnitLiftMatrixZModFour n
              (Matrix.GeneralLinearGroup.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) g)
              (Matrix.of fun r s ↦ if (g.val r s).val < 2 then 0 else 1)))
          i)
        j
    rw [hval]
    exact linearGroup_digit_reconstruct (g.val i j)
  right_inv P := by
    rcases P with ⟨A, B⟩
    have hspec := IsUnit.unit_spec (glIsUnitLiftMatrixZModFour n A B)
    refine Prod.ext ?_ ?_
    · ext i j
      have hentry := congrFun (congrFun hspec i) j
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
          (((glIsUnitLiftMatrixZModFour n A B).unit : Matrix (Fin n) (Fin n) (ZMod 4)) i j) =
        A.val i j
      rw [hentry]
      exact linearGroup_digit_fst (A.val i j) (B i j)
    · ext i j
      have hentry := congrFun (congrFun hspec i) j
      change (if (((glIsUnitLiftMatrixZModFour n A B).unit :
            Matrix (Fin n) (Fin n) (ZMod 4)) i j).val < 2 then (0 : ZMod 2) else 1) =
        B i j
      rw [hentry]
      exact linearGroup_digit_snd (A.val i j) (B i j)

/-- Exact cardinality of $\mathrm{GL}_n(\mathbb{Z}/4\mathbb{Z})$ for every $n \in \mathbb{N}$:
$|\mathrm{GL}_n(\mathbb{Z}/4\mathbb{Z})| = 2^{n^2} |\mathrm{GL}_n(\mathbb{Z}/2\mathbb{Z})|$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_zmod_four (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) =
      2 ^ (n ^ 2) * Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) := by
  rw [Nat.card_congr (glZModFourEquiv n), Nat.card_prod]
  rw [Matrix.card_matrix]
  simp only [Nat.card_eq_fintype_card, ZMod.card 2, Fintype.card_fin]
  rw [← sq]
  exact Nat.mul_comm _ _

/-- Over the non-field ring $\mathbb{Z}/4\mathbb{Z}$, $|\mathrm{GL}_1(\mathbb{Z}/4\mathbb{Z})| = 2$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_fin_one_zmod_four :
    Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 4)) = 2 := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_generalLinearGroup_zmod_four 1, card_generalLinearGroup_fin_one (ZMod 2), ZMod.card 2]
  norm_num

/-- Sharpness of the field hypothesis at rank $1$: over $\mathbb{Z}/4\mathbb{Z}$ ($q = 4$),
$|\mathrm{GL}_1(\mathbb{Z}/4\mathbb{Z})| = 2 \neq 4 - 1 = 3$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_fin_one_zmod_four_ne_steinberg :
    Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod 4)) ≠ Fintype.card (ZMod 4) - 1 := by
  rw [card_generalLinearGroup_fin_one_zmod_four, ZMod.card 4]
  decide

/-- Over the non-field ring $\mathbb{Z}/4\mathbb{Z}$,
$|\mathrm{GL}_2(\mathbb{Z}/4\mathbb{Z})| = 96$ (\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_fin_two_zmod_four :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) = 96 := by
  rw [card_generalLinearGroup_zmod_four 2, card_generalLinearGroup_fin_two_zmod_two]
  norm_num

/-- Sharpness of the field hypothesis at rank $2$: over $\mathbb{Z}/4\mathbb{Z}$ ($q = 4$),
$|\mathrm{GL}_2(\mathbb{Z}/4\mathbb{Z})| = 96 \neq (16 - 1)(16 - 4) = 180$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_fin_two_zmod_four_ne_steinberg :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) ≠
      (Fintype.card (ZMod 4) ^ 2 - 1) * (Fintype.card (ZMod 4) ^ 2 - Fintype.card (ZMod 4)) := by
  rw [card_generalLinearGroup_fin_two_zmod_four, ZMod.card 4]
  norm_num

private lemma linearGroup_card_units_zmod_four : Nat.card (ZMod 4)ˣ = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- Over the non-field ring $\mathbb{Z}/4\mathbb{Z}$,
$|\mathrm{SL}_2(\mathbb{Z}/4\mathbb{Z})| = 48$ (\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_specialLinearGroup_fin_two_zmod_four :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 4)) = 48 := by
  rw [Matrix.card_SL, card_generalLinearGroup_fin_two_zmod_four, linearGroup_card_units_zmod_four]

private lemma linearGroup_prod_lt_prod_range :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (f g : ℕ → ℕ),
      (∀ j < m, 0 < f j) → (∀ j < m, f j < g j) →
      ∏ j ∈ Finset.range m, f j < ∏ j ∈ Finset.range m, g j
  | 0, hm, _, _, _, _ => by omega
  | 1, _, f, g, _, hlt => by
    simp only [Finset.range_one, Finset.prod_singleton]
    exact hlt 0 (by omega)
  | k + 2, _, f, g, hpos, hlt => by
    rw [Finset.prod_range_succ f (k + 1), Finset.prod_range_succ g (k + 1)]
    have hih :=
      linearGroup_prod_lt_prod_range (Nat.le_add_left 1 k) f g
        (fun j hj ↦ hpos j (by omega))
        (fun j hj ↦ hlt j (by omega))
    have hlast_pos : 0 < f (k + 1) := hpos (k + 1) (by omega)
    have hlast_lt : f (k + 1) < g (k + 1) := hlt (k + 1) (by omega)
    have hg_prod_pos : 0 < ∏ j ∈ Finset.range (k + 1), g j :=
      Nat.zero_lt_of_lt hih
    exact
      lt_trans
        (Nat.mul_lt_mul_of_pos_right hih hlast_pos)
        (Nat.mul_lt_mul_of_pos_left hlast_lt hg_prod_pos)

private lemma linearGroup_two_pow_mul_prod_lt_four_pow_prod {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n ^ 2) * ∏ j ∈ Finset.range n, (2 ^ n - 2 ^ j) <
      ∏ j ∈ Finset.range n, (4 ^ n - 4 ^ j) := by
  have hpow : (2 : ℕ) ^ (n ^ 2) = ∏ _j ∈ Finset.range n, 2 ^ n := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine linearGroup_prod_lt_prod_range hn _ _ ?_ ?_
  · intro j hjlt
    have hpow_lt : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hjlt
    have h2n_pos : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
    exact Nat.mul_pos h2n_pos (by omega)
  · intro j hjlt
    have hpow_lt : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hjlt
    have hsub_pos : 0 < 2 ^ n - 2 ^ j := by omega
    have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by norm_num)
    have hfactor : 4 ^ n - 4 ^ j = (2 ^ n + 2 ^ j) * (2 ^ n - 2 ^ j) := by
      have h4n : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
        calc
          (4 : ℕ) ^ n = (2 ^ 2) ^ n := by norm_num
          _ = 2 ^ (2 * n) := (pow_mul 2 2 n).symm
          _ = 2 ^ (n * 2) := by rw [Nat.mul_comm]
          _ = (2 ^ n) ^ 2 := pow_mul 2 n 2
      have h4j : (4 : ℕ) ^ j = (2 ^ j) ^ 2 := by
        calc
          (4 : ℕ) ^ j = (2 ^ 2) ^ j := by norm_num
          _ = 2 ^ (2 * j) := (pow_mul 2 2 j).symm
          _ = 2 ^ (j * 2) := by rw [Nat.mul_comm]
          _ = (2 ^ j) ^ 2 := pow_mul 2 j 2
      rw [h4n, h4j]
      exact Nat.sq_sub_sq (2 ^ n) (2 ^ j)
    rw [hfactor]
    exact Nat.mul_lt_mul_of_pos_right (by omega : 2 ^ n < 2 ^ n + 2 ^ j) hsub_pos

/-- Sharpness of the field hypothesis in every positive rank $n \ge 1$: over the non-field ring
$\mathbb{Z}/4\mathbb{Z}$, $|\mathrm{GL}_n(\mathbb{Z}/4\mathbb{Z})|$ is strictly smaller than the
Steinberg polynomial $\prod_{j=0}^{n-1} (4^n - 4^j)$
(\label{prop:hl-lgc-zmod-four-sharpness}). -/
theorem card_generalLinearGroup_zmod_four_lt_steinberg {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 4)) <
      ∏ j ∈ Finset.range n, (Fintype.card (ZMod 4) ^ n - Fintype.card (ZMod 4) ^ j) := by
  have instPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [card_generalLinearGroup_zmod_four n, card_generalLinearGroup_fin (ZMod 2) n]
  rw [ZMod.card 2, ZMod.card 4]
  exact linearGroup_two_pow_mul_prod_lt_four_pow_prod hn

end ZModFourSharpness

end NumberTheory.HermitianLattices
