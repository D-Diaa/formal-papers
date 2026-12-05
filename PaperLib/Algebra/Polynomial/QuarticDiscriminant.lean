module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.Basic

/-!
# Quartic Polynomial Discriminants, Invariants, and Root-Multiplicity Partitions

This module develops the classical invariant theory, discriminant identities, and root-multiplicity
partitions of degree-$4$ polynomials over commutative rings and fields. We define the homogeneous
degree-$6$ quartic discriminant `Polynomial.quarticDisc`, the classical $\mathrm{SL}_2$-invariants
`Polynomial.quarticI` and `Polynomial.quarticJ`, and their polynomial wrappers
`Polynomial.quarticPoly`, `Polynomial.quarticPolyDisc`, `Polynomial.quarticPolyI`, and
`Polynomial.quarticPolyJ`, and prove the fundamental syzygy $27 \Delta = 4 I^3 - J^2$, scaling
homogeneity, reversal symmetry, invariance under affine translations $X \mapsto X + c$, the
Vandermonde squared root-difference identity, the separability criterion over arbitrary fields, the
syzygy criterion for monic quartics that are squares of monic quadratics, and the five-type
root-multiplicity partition classification of split quartics.

## Main declarations

- `Polynomial.quarticDisc`, `Polynomial.quarticI`, `Polynomial.quarticJ`,
  `Polynomial.twenty_seven_mul_quarticDisc`
- `Polynomial.quarticPoly`, `Polynomial.quarticPolyDisc`, `Polynomial.quarticPolyI`,
  `Polynomial.quarticPolyJ`, `Polynomial.quarticPolyDisc_comp_X_add_C`,
  `Polynomial.quarticDisc_swap`, `Polynomial.quarticPolyDisc_reverse`
- `Polynomial.quarticPolyDisc_C_mul_prod_X_sub_C`,
  `Polynomial.quarticPolyDisc_ne_zero_tfae_of_splits`,
  `Polynomial.quarticPolyDisc_ne_zero_iff_separable`,
  `Polynomial.quarticPolyDisc_ne_zero_iff_nodup_roots`,
  `Polynomial.quarticPolyDisc_ne_zero_iff_card_roots_toFinset`
- `Polynomial.monic_quartic_eq_sq_quadratic_iff`, `Polynomial.exists_eq_sq_monic_quadratic_iff`,
  `Polynomial.two_double_roots_iff_eq_C_mul_sq_quadratic_of_splits`,
  `Polynomial.two_double_roots_iff_eq_C_mul_sq_quadratic`,
  `Polynomial.quartic_root_partition_of_splits`,
  `Polynomial.quartic_root_partition_pairwise_not_and`,
  `Polynomial.existsUnique_quartic_root_partition_of_splits`,
  `Polynomial.separable_or_two_double_roots_of_quarticPolyDisc_eq_zero_imp`
-/

@[expose] public section

namespace Polynomial

section QuarticDefs

variable {R : Type*} [Ring R]

/-- The classical homogeneous degree-$6$ discriminant of a quartic polynomial $a_4 X^4 + a_3 X^3 +
a_2 X^2 + a_1 X + a_0$ over a ring $R$. -/
def quarticDisc (a₄ a₃ a₂ a₁ a₀ : R) : R :=
  256 * a₄ ^ 3 * a₀ ^ 3 - 192 * a₄ ^ 2 * a₃ * a₁ * a₀ ^ 2 -
    128 * a₄ ^ 2 * a₂ ^ 2 * a₀ ^ 2 + 144 * a₄ ^ 2 * a₂ * a₁ ^ 2 * a₀ -
    27 * a₄ ^ 2 * a₁ ^ 4 + 144 * a₄ * a₃ ^ 2 * a₂ * a₀ ^ 2 -
    6 * a₄ * a₃ ^ 2 * a₁ ^ 2 * a₀ - 80 * a₄ * a₃ * a₂ ^ 2 * a₁ * a₀ +
    18 * a₄ * a₃ * a₂ * a₁ ^ 3 + 16 * a₄ * a₂ ^ 4 * a₀ -
    4 * a₄ * a₂ ^ 3 * a₁ ^ 2 - 27 * a₃ ^ 4 * a₀ ^ 2 +
    18 * a₃ ^ 3 * a₂ * a₁ * a₀ - 4 * a₃ ^ 3 * a₁ ^ 3 -
    4 * a₃ ^ 2 * a₂ ^ 3 * a₀ + a₃ ^ 2 * a₂ ^ 2 * a₁ ^ 2

/-- Definitional unfolding of `Polynomial.quarticDisc`. -/
lemma quarticDisc_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc a₄ a₃ a₂ a₁ a₀ =
      256 * a₄ ^ 3 * a₀ ^ 3 - 192 * a₄ ^ 2 * a₃ * a₁ * a₀ ^ 2 -
        128 * a₄ ^ 2 * a₂ ^ 2 * a₀ ^ 2 + 144 * a₄ ^ 2 * a₂ * a₁ ^ 2 * a₀ -
        27 * a₄ ^ 2 * a₁ ^ 4 + 144 * a₄ * a₃ ^ 2 * a₂ * a₀ ^ 2 -
        6 * a₄ * a₃ ^ 2 * a₁ ^ 2 * a₀ - 80 * a₄ * a₃ * a₂ ^ 2 * a₁ * a₀ +
        18 * a₄ * a₃ * a₂ * a₁ ^ 3 + 16 * a₄ * a₂ ^ 4 * a₀ -
        4 * a₄ * a₂ ^ 3 * a₁ ^ 2 - 27 * a₃ ^ 4 * a₀ ^ 2 +
        18 * a₃ ^ 3 * a₂ * a₁ * a₀ - 4 * a₃ ^ 3 * a₁ ^ 3 -
        4 * a₃ ^ 2 * a₂ ^ 3 * a₀ + a₃ ^ 2 * a₂ ^ 2 * a₁ ^ 2 := rfl

/-- The classical degree-$2$, weight-$4$ $\mathrm{SL}_2$-invariant $I = 12 a_4 a_0 - 3 a_3 a_1 +
a_2^2$ of $a_4 X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
def quarticI (a₄ a₃ a₂ a₁ a₀ : R) : R := 12 * a₄ * a₀ - 3 * a₃ * a₁ + a₂ ^ 2

/-- Definitional unfolding of `Polynomial.quarticI`. -/
lemma quarticI_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI a₄ a₃ a₂ a₁ a₀ = 12 * a₄ * a₀ - 3 * a₃ * a₁ + a₂ ^ 2 := rfl

/-- The classical degree-$3$, weight-$6$ $\mathrm{SL}_2$-invariant $J = 72 a_4 a_2 a_0 + 9 a_3 a_2
a_1 - 27 a_4 a_1^2 - 27 a_3^2 a_0 - 2 a_2^3$ of $a_4 X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
def quarticJ (a₄ a₃ a₂ a₁ a₀ : R) : R :=
  72 * a₄ * a₂ * a₀ + 9 * a₃ * a₂ * a₁ - 27 * a₄ * a₁ ^ 2 - 27 * a₃ ^ 2 * a₀ - 2 * a₂ ^ 3

/-- Definitional unfolding of `Polynomial.quarticJ`. -/
lemma quarticJ_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ a₄ a₃ a₂ a₁ a₀ =
      72 * a₄ * a₂ * a₀ + 9 * a₃ * a₂ * a₁ - 27 * a₄ * a₁ ^ 2 - 27 * a₃ ^ 2 * a₀ - 2 * a₂ ^ 3 := rfl

/-- The degree-at-most-$4$ polynomial $a_4 X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0 \in R[X]$
constructed from its five coefficients over a ring $R$. -/
noncomputable def quarticPoly (a₄ a₃ a₂ a₁ a₀ : R) : R[X] :=
  C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

/-- Definitional unfolding of `Polynomial.quarticPoly`. -/
lemma quarticPoly_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticPoly a₄ a₃ a₂ a₁ a₀ =
      C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := rfl

/-- The classical quartic discriminant of $p \in R[X]$, applying `Polynomial.quarticDisc` to the
coefficients of $p$ in degrees $4, 3, 2, 1, 0$. -/
def quarticPolyDisc (p : R[X]) : R :=
  quarticDisc (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0)

/-- Definitional unfolding of `Polynomial.quarticPolyDisc`. -/
lemma quarticPolyDisc_def (p : R[X]) :
    p.quarticPolyDisc =
      quarticDisc (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := rfl

/-- The weight-$4$ quartic invariant $I$ of $p \in R[X]$, applying `Polynomial.quarticI` to the
coefficients of $p$ in degrees $4, 3, 2, 1, 0$. -/
def quarticPolyI (p : R[X]) : R :=
  quarticI (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0)

/-- Definitional unfolding of `Polynomial.quarticPolyI`. -/
lemma quarticPolyI_def (p : R[X]) :
    p.quarticPolyI = quarticI (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := rfl

/-- The weight-$6$ quartic invariant $J$ of $p \in R[X]$, applying `Polynomial.quarticJ` to the
coefficients of $p$ in degrees $4, 3, 2, 1, 0$. -/
def quarticPolyJ (p : R[X]) : R :=
  quarticJ (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0)

/-- Definitional unfolding of `Polynomial.quarticPolyJ`. -/
lemma quarticPolyJ_def (p : R[X]) :
    p.quarticPolyJ = quarticJ (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := rfl

/-- The degree-$4$ coefficient of `Polynomial.quarticPoly`. -/
@[simp, grind =] theorem coeff_quarticPoly_four (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by simp [quarticPoly]

/-- The degree-$3$ coefficient of `Polynomial.quarticPoly`. -/
@[simp, grind =] theorem coeff_quarticPoly_three (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ := by simp [quarticPoly]

/-- The degree-$2$ coefficient of `Polynomial.quarticPoly`. -/
@[simp, grind =] theorem coeff_quarticPoly_two (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 2 = a₂ := by simp [quarticPoly]

/-- The degree-$1$ coefficient of `Polynomial.quarticPoly`. -/
@[simp, grind =] theorem coeff_quarticPoly_one (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 1 = a₁ := by simp [quarticPoly]

/-- The constant (degree-$0$) coefficient of `Polynomial.quarticPoly`. -/
@[simp, grind =] theorem coeff_quarticPoly_zero (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 0 = a₀ := by simp [quarticPoly]

/-- All coefficients of `Polynomial.quarticPoly` in degrees strictly greater than $4$ vanish. -/
theorem coeff_quarticPoly_of_gt {n : ℕ} (hn : 4 < n) (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff n = 0 := by
  simp only [quarticPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  grind [mul_zero, add_zero]

/-- Two `Polynomial.quarticPoly` expressions are equal if and only if all five corresponding
coefficients are equal. -/
theorem quarticPoly_eq_iff (a₄ a₃ a₂ a₁ a₀ d₄ d₃ d₂ d₁ d₀ : R) :
    quarticPoly a₄ a₃ a₂ a₁ a₀ = quarticPoly d₄ d₃ d₂ d₁ d₀ ↔
      a₄ = d₄ ∧ a₃ = d₃ ∧ a₂ = d₂ ∧ a₁ = d₁ ∧ a₀ = d₀ :=
  ⟨fun h ↦ ⟨by simpa using congr_arg (·.coeff 4) h, by simpa using congr_arg (·.coeff 3) h,
    by simpa using congr_arg (·.coeff 2) h, by simpa using congr_arg (·.coeff 1) h,
    by simpa using congr_arg (·.coeff 0) h⟩,
    by rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

/-- Every polynomial $p \in R[X]$ of natural degree at most $4$ equals the explicit quartic
polynomial formed by its coefficients in degrees $4, 3, 2, 1, 0$. -/
theorem eq_quarticPoly_of_natDegree_le_four {p : R[X]} (hp : p.natDegree ≤ 4) :
    p = quarticPoly (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  ext n
  rcases le_or_gt n 4 with hn | hn
  · interval_cases n <;> simp
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn), coeff_quarticPoly_of_gt hn]

/-- The natural degree of `Polynomial.quarticPoly` is at most $4$. -/
theorem natDegree_quarticPoly_le (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).natDegree ≤ 4 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_quarticPoly_of_gt hn a₄ a₃ a₂ a₁ a₀

/-- Over any ring $R$, if $a_4 \neq 0$, then `Polynomial.quarticPoly` has natural degree $4$. -/
theorem natDegree_quarticPoly_of_ne_zero {a₄ : R} (ha₄ : a₄ ≠ 0) (a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).natDegree = 4 :=
  le_antisymm (natDegree_quarticPoly_le a₄ a₃ a₂ a₁ a₀) (le_natDegree_of_ne_zero (by simpa))

/-- Over any ring $R$, `Polynomial.quarticPoly` with leading parameter $1$ is monic. -/
theorem monic_quarticPoly_one (b₃ b₂ b₁ b₀ : R) :
    (quarticPoly (1 : R) b₃ b₂ b₁ b₀).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_quarticPoly_of_ne_zero one_ne_zero, coeff_quarticPoly_four]

/-- `Polynomial.quarticPolyDisc` evaluated on `Polynomial.quarticPoly` recovers
`Polynomial.quarticDisc`. -/
@[simp, grind =] lemma quarticPolyDisc_quarticPoly (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).quarticPolyDisc = quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  simp [quarticPolyDisc]

/-- `Polynomial.quarticPolyI` evaluated on `Polynomial.quarticPoly` recovers
`Polynomial.quarticI`. -/
@[simp, grind =] lemma quarticPolyI_quarticPoly (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).quarticPolyI = quarticI a₄ a₃ a₂ a₁ a₀ := by simp [quarticPolyI]

/-- `Polynomial.quarticPolyJ` evaluated on `Polynomial.quarticPoly` recovers
`Polynomial.quarticJ`. -/
@[simp, grind =] lemma quarticPolyJ_quarticPoly (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).quarticPolyJ = quarticJ a₄ a₃ a₂ a₁ a₀ := by simp [quarticPolyJ]

end QuarticDefs

section QuarticSyzygyAndSymmetries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Over any commutative ring $R$, the quartic discriminant and the classical invariants
`Polynomial.quarticI` and `Polynomial.quarticJ` satisfy $27 \Delta = 4 I^3 - J^2$. -/
theorem twenty_seven_mul_quarticDisc (a₄ a₃ a₂ a₁ a₀ : R) :
    27 * quarticDisc a₄ a₃ a₂ a₁ a₀ =
      4 * quarticI a₄ a₃ a₂ a₁ a₀ ^ 3 - quarticJ a₄ a₃ a₂ a₁ a₀ ^ 2 := by
  simp only [quarticDisc_def, quarticI_def, quarticJ_def]; ring1

/-- Any ring homomorphism $f : R \to+* S$ commutes with `Polynomial.quarticI`. -/
@[simp] theorem map_quarticI (f : R →+* S) (a₄ a₃ a₂ a₁ a₀ : R) :
    f (quarticI a₄ a₃ a₂ a₁ a₀) = quarticI (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  simp only [quarticI, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Any ring homomorphism $f : R \to+* S$ commutes with `Polynomial.quarticJ`. -/
@[simp] theorem map_quarticJ (f : R →+* S) (a₄ a₃ a₂ a₁ a₀ : R) :
    f (quarticJ a₄ a₃ a₂ a₁ a₀) = quarticJ (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  simp only [quarticJ, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Any ring homomorphism $f : R \to+* S$ commutes with `Polynomial.quarticDisc`. -/
@[simp] theorem map_quarticDisc (f : R →+* S) (a₄ a₃ a₂ a₁ a₀ : R) :
    f (quarticDisc a₄ a₃ a₂ a₁ a₀) = quarticDisc (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  simp only [quarticDisc, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- Degree-$2$ scaling homogeneity of `Polynomial.quarticI`. -/
theorem quarticI_mul_left (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI (c * a₄) (c * a₃) (c * a₂) (c * a₁) (c * a₀) =
      c ^ 2 * quarticI a₄ a₃ a₂ a₁ a₀ := by simp only [quarticI_def]; ring1

/-- Degree-$3$ scaling homogeneity of `Polynomial.quarticJ`. -/
theorem quarticJ_mul_left (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ (c * a₄) (c * a₃) (c * a₂) (c * a₁) (c * a₀) =
      c ^ 3 * quarticJ a₄ a₃ a₂ a₁ a₀ := by simp only [quarticJ_def]; ring1

/-- Degree-$6$ scaling homogeneity of `Polynomial.quarticDisc`. -/
theorem quarticDisc_mul_left (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc (c * a₄) (c * a₃) (c * a₂) (c * a₁) (c * a₀) =
      c ^ 6 * quarticDisc a₄ a₃ a₂ a₁ a₀ := by simp only [quarticDisc_def]; ring1

/-- Negating all five coefficients leaves `Polynomial.quarticI` unchanged. -/
theorem quarticI_neg (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI (-a₄) (-a₃) (-a₂) (-a₁) (-a₀) = quarticI a₄ a₃ a₂ a₁ a₀ := by
  simp only [quarticI_def]; ring1

/-- Negating all five coefficients negates `Polynomial.quarticJ`. -/
theorem quarticJ_neg (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ (-a₄) (-a₃) (-a₂) (-a₁) (-a₀) = -quarticJ a₄ a₃ a₂ a₁ a₀ := by
  simp only [quarticJ_def]; ring1

/-- Negating all five coefficients leaves `Polynomial.quarticDisc` unchanged. -/
theorem quarticDisc_neg (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc (-a₄) (-a₃) (-a₂) (-a₁) (-a₀) = quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  simp only [quarticDisc_def]; ring1

/-- Reversal symmetry of `Polynomial.quarticI`. -/
theorem quarticI_swap (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI a₀ a₁ a₂ a₃ a₄ = quarticI a₄ a₃ a₂ a₁ a₀ := by simp only [quarticI_def]; ring1

/-- Reversal symmetry of `Polynomial.quarticJ`. -/
theorem quarticJ_swap (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ a₀ a₁ a₂ a₃ a₄ = quarticJ a₄ a₃ a₂ a₁ a₀ := by simp only [quarticJ_def]; ring1

/-- Reversal symmetry of `Polynomial.quarticDisc`. -/
theorem quarticDisc_swap (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc a₀ a₁ a₂ a₃ a₄ = quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  simp only [quarticDisc_def]; ring1

/-- Weight-$4$ homogeneity of `Polynomial.quarticI` under variable scaling $X \mapsto u X$. -/
theorem quarticI_scale_var (u a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI (u ^ 4 * a₄) (u ^ 3 * a₃) (u ^ 2 * a₂) (u * a₁) a₀ =
      u ^ 4 * quarticI a₄ a₃ a₂ a₁ a₀ := by simp only [quarticI_def]; ring1

/-- Weight-$6$ homogeneity of `Polynomial.quarticJ` under variable scaling $X \mapsto u X$. -/
theorem quarticJ_scale_var (u a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ (u ^ 4 * a₄) (u ^ 3 * a₃) (u ^ 2 * a₂) (u * a₁) a₀ =
      u ^ 6 * quarticJ a₄ a₃ a₂ a₁ a₀ := by simp only [quarticJ_def]; ring1

/-- Weight-$12$ homogeneity of `Polynomial.quarticDisc` under variable scaling $X \mapsto u X$. -/
theorem quarticDisc_scale_var (u a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc (u ^ 4 * a₄) (u ^ 3 * a₃) (u ^ 2 * a₂) (u * a₁) a₀ =
      u ^ 12 * quarticDisc a₄ a₃ a₂ a₁ a₀ := by simp only [quarticDisc_def]; ring1

/-- Affine shift invariance of `Polynomial.quarticI` under $X \mapsto X + c$. -/
theorem quarticI_shift (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticI a₄ (4 * a₄ * c + a₃) (6 * a₄ * c ^ 2 + 3 * a₃ * c + a₂)
      (4 * a₄ * c ^ 3 + 3 * a₃ * c ^ 2 + 2 * a₂ * c + a₁)
      (a₄ * c ^ 4 + a₃ * c ^ 3 + a₂ * c ^ 2 + a₁ * c + a₀) =
      quarticI a₄ a₃ a₂ a₁ a₀ := by simp only [quarticI_def]; ring1

/-- Affine shift invariance of `Polynomial.quarticJ` under $X \mapsto X + c$. -/
theorem quarticJ_shift (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticJ a₄ (4 * a₄ * c + a₃) (6 * a₄ * c ^ 2 + 3 * a₃ * c + a₂)
      (4 * a₄ * c ^ 3 + 3 * a₃ * c ^ 2 + 2 * a₂ * c + a₁)
      (a₄ * c ^ 4 + a₃ * c ^ 3 + a₂ * c ^ 2 + a₁ * c + a₀) =
      quarticJ a₄ a₃ a₂ a₁ a₀ := by simp only [quarticJ_def]; ring1

/-- Affine shift invariance of `Polynomial.quarticDisc` under $X \mapsto X + c$. -/
theorem quarticDisc_shift (c a₄ a₃ a₂ a₁ a₀ : R) :
    quarticDisc a₄ (4 * a₄ * c + a₃) (6 * a₄ * c ^ 2 + 3 * a₃ * c + a₂)
      (4 * a₄ * c ^ 3 + 3 * a₃ * c ^ 2 + 2 * a₂ * c + a₁)
      (a₄ * c ^ 4 + a₃ * c ^ 3 + a₂ * c ^ 2 + a₁ * c + a₀) =
      quarticDisc a₄ a₃ a₂ a₁ a₀ := by simp only [quarticDisc_def]; ring1

/-- Specialization of `Polynomial.quarticI` to a depressed monic quartic $X^4 + p X^2 + q X + r$. -/
theorem quarticI_depressed (p q r : R) :
    quarticI 1 0 p q r = 12 * r + p ^ 2 := by rw [quarticI_def]; ring1

/-- Specialization of `Polynomial.quarticJ` to a depressed monic quartic $X^4 + p X^2 + q X + r$. -/
theorem quarticJ_depressed (p q r : R) :
    quarticJ 1 0 p q r = 72 * p * r - 27 * q ^ 2 - 2 * p ^ 3 := by rw [quarticJ_def]; ring1

/-- Specialization of `Polynomial.quarticDisc` to a depressed monic quartic $X^4 + p X^2 + q X +
r$. -/
theorem quarticDisc_depressed (p q r : R) :
    quarticDisc 1 0 p q r =
      256 * r ^ 3 - 128 * p ^ 2 * r ^ 2 + 144 * p * q ^ 2 * r -
        27 * q ^ 4 + 16 * p ^ 4 * r - 4 * p ^ 3 * q ^ 2 := by rw [quarticDisc_def]; ring1

/-- Specialization of `Polynomial.quarticDisc` to a biquadratic polynomial $a_4 X^4 + a_2 X^2 +
a_0$. -/
theorem quarticDisc_biquadratic (a₄ a₂ a₀ : R) :
    quarticDisc a₄ 0 a₂ 0 a₀ = 16 * a₄ * a₀ * (a₂ ^ 2 - 4 * a₄ * a₀) ^ 2 := by
  rw [quarticDisc_def]; ring1

/-- Polynomial-level syzygy $27 \Delta(p) = 4 I(p)^3 - J(p)^2$ for any $p \in R[X]$. -/
theorem twenty_seven_mul_quarticPolyDisc (p : R[X]) :
    27 * p.quarticPolyDisc = 4 * p.quarticPolyI ^ 3 - p.quarticPolyJ ^ 2 :=
  twenty_seven_mul_quarticDisc _ _ _ _ _

/-- Mapping $p \in R[X]$ along $f : R \to+* S$ commutes with `Polynomial.quarticPolyI`. -/
@[simp] theorem quarticPolyI_map (f : R →+* S) (p : R[X]) :
    (p.map f).quarticPolyI = f p.quarticPolyI := by simp [quarticPolyI]

/-- Mapping $p \in R[X]$ along $f : R \to+* S$ commutes with `Polynomial.quarticPolyJ`. -/
@[simp] theorem quarticPolyJ_map (f : R →+* S) (p : R[X]) :
    (p.map f).quarticPolyJ = f p.quarticPolyJ := by simp [quarticPolyJ]

/-- Mapping $p \in R[X]$ along $f : R \to+* S$ commutes with `Polynomial.quarticPolyDisc`. -/
@[simp] theorem quarticPolyDisc_map (f : R →+* S) (p : R[X]) :
    (p.map f).quarticPolyDisc = f p.quarticPolyDisc := by simp [quarticPolyDisc]

/-- Multiplying $p \in R[X]$ by $C c$ scales `Polynomial.quarticPolyI` by $c^2$. -/
theorem quarticPolyI_C_mul (c : R) (p : R[X]) :
    (C c * p).quarticPolyI = c ^ 2 * p.quarticPolyI := by
  simp only [quarticPolyI, coeff_C_mul, quarticI_mul_left]

/-- Multiplying $p \in R[X]$ by $C c$ scales `Polynomial.quarticPolyJ` by $c^3$. -/
theorem quarticPolyJ_C_mul (c : R) (p : R[X]) :
    (C c * p).quarticPolyJ = c ^ 3 * p.quarticPolyJ := by
  simp only [quarticPolyJ, coeff_C_mul, quarticJ_mul_left]

/-- Multiplying $p \in R[X]$ by $C c$ scales `Polynomial.quarticPolyDisc` by $c^6$. -/
theorem quarticPolyDisc_C_mul (c : R) (p : R[X]) :
    (C c * p).quarticPolyDisc = c ^ 6 * p.quarticPolyDisc := by
  simp only [quarticPolyDisc, coeff_C_mul, quarticDisc_mul_left]

/-- Scalar multiplication $c \bullet p$ scales `Polynomial.quarticPolyDisc` by $c^6$. -/
theorem quarticPolyDisc_smul (c : R) (p : R[X]) :
    (c • p).quarticPolyDisc = c ^ 6 * p.quarticPolyDisc := by
  rw [smul_eq_C_mul, quarticPolyDisc_C_mul]

/-- Negating $p \in R[X]$ leaves `Polynomial.quarticPolyDisc` unchanged. -/
theorem quarticPolyDisc_neg (p : R[X]) :
    (-p).quarticPolyDisc = p.quarticPolyDisc := by
  simp only [quarticPolyDisc, coeff_neg, quarticDisc_neg]

/-- Explicit coefficient expansion of `Polynomial.quarticPoly` composed with the affine linear
polynomial `C u * X + C c`. -/
lemma quarticPoly_comp_linear (u c a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).comp (C u * X + C c) =
      quarticPoly (u ^ 4 * a₄) (u ^ 3 * (4 * a₄ * c + a₃))
        (u ^ 2 * (6 * a₄ * c ^ 2 + 3 * a₃ * c + a₂))
        (u * (4 * a₄ * c ^ 3 + 3 * a₃ * c ^ 2 + 2 * a₂ * c + a₁))
        (a₄ * c ^ 4 + a₃ * c ^ 3 + a₂ * c ^ 2 + a₁ * c + a₀) := by
  simp only [quarticPoly, add_comp, mul_comp, pow_comp, C_comp, X_comp, C_add, C_mul, C_pow,
    C_ofNat]; ring1

/-- Explicit Taylor shift expansion of `Polynomial.quarticPoly` under $X \mapsto X + c$. -/
theorem quarticPoly_comp_X_add_C (c a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).comp (X + C c) =
      quarticPoly a₄ (4 * a₄ * c + a₃) (6 * a₄ * c ^ 2 + 3 * a₃ * c + a₂)
        (4 * a₄ * c ^ 3 + 3 * a₃ * c ^ 2 + 2 * a₂ * c + a₁)
        (a₄ * c ^ 4 + a₃ * c ^ 3 + a₂ * c ^ 2 + a₁ * c + a₀) := by
  simpa using quarticPoly_comp_linear 1 c a₄ a₃ a₂ a₁ a₀

/-- For any $p \in R[X]$ with $\deg_{\mathbb{N}} p \le 4$, composing $p$ with $u X + c$ scales
`Polynomial.quarticPolyI` by $u^4$. -/
theorem quarticPolyI_comp_linear {p : R[X]} (hp : p.natDegree ≤ 4) (u c : R) :
    (p.comp (C u * X + C c)).quarticPolyI = u ^ 4 * p.quarticPolyI := by
  conv_lhs => rw [eq_quarticPoly_of_natDegree_le_four hp]
  rw [quarticPoly_comp_linear, quarticPolyI_quarticPoly, quarticI_scale_var, quarticI_shift,
    quarticPolyI]

/-- For any $p \in R[X]$ with $\deg_{\mathbb{N}} p \le 4$, composing $p$ with $u X + c$ scales
`Polynomial.quarticPolyJ` by $u^6$. -/
theorem quarticPolyJ_comp_linear {p : R[X]} (hp : p.natDegree ≤ 4) (u c : R) :
    (p.comp (C u * X + C c)).quarticPolyJ = u ^ 6 * p.quarticPolyJ := by
  conv_lhs => rw [eq_quarticPoly_of_natDegree_le_four hp]
  rw [quarticPoly_comp_linear, quarticPolyJ_quarticPoly, quarticJ_scale_var, quarticJ_shift,
    quarticPolyJ]

/-- For any $p \in R[X]$ with $\deg_{\mathbb{N}} p \le 4$, composing $p$ with $u X + c$ scales
`Polynomial.quarticPolyDisc` by $u^{12}$. -/
theorem quarticPolyDisc_comp_linear {p : R[X]} (hp : p.natDegree ≤ 4) (u c : R) :
    (p.comp (C u * X + C c)).quarticPolyDisc = u ^ 12 * p.quarticPolyDisc := by
  conv_lhs => rw [eq_quarticPoly_of_natDegree_le_four hp]
  rw [quarticPoly_comp_linear, quarticPolyDisc_quarticPoly, quarticDisc_scale_var,
    quarticDisc_shift, quarticPolyDisc]

/-- Translation invariance of `Polynomial.quarticPolyI` under $X \mapsto X + c$. -/
theorem quarticPolyI_comp_X_add_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X + C c)).quarticPolyI = p.quarticPolyI := by
  simpa using quarticPolyI_comp_linear hp 1 c

/-- Translation invariance of `Polynomial.quarticPolyJ` under $X \mapsto X + c$. -/
theorem quarticPolyJ_comp_X_add_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X + C c)).quarticPolyJ = p.quarticPolyJ := by
  simpa using quarticPolyJ_comp_linear hp 1 c

/-- Translation invariance of `Polynomial.quarticPolyDisc` under $X \mapsto X + c$. -/
theorem quarticPolyDisc_comp_X_add_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X + C c)).quarticPolyDisc = p.quarticPolyDisc := by
  simpa using quarticPolyDisc_comp_linear hp 1 c

/-- Translation invariance of `Polynomial.quarticPolyI` under $X \mapsto X - c$. -/
theorem quarticPolyI_comp_X_sub_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X - C c)).quarticPolyI = p.quarticPolyI := by
  rw [sub_eq_add_neg, ← C_neg, quarticPolyI_comp_X_add_C hp]

/-- Translation invariance of `Polynomial.quarticPolyJ` under $X \mapsto X - c$. -/
theorem quarticPolyJ_comp_X_sub_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X - C c)).quarticPolyJ = p.quarticPolyJ := by
  rw [sub_eq_add_neg, ← C_neg, quarticPolyJ_comp_X_add_C hp]

/-- Translation invariance of `Polynomial.quarticPolyDisc` under $X \mapsto X - c$. -/
theorem quarticPolyDisc_comp_X_sub_C {p : R[X]} (hp : p.natDegree ≤ 4) (c : R) :
    (p.comp (X - C c)).quarticPolyDisc = p.quarticPolyDisc := by
  rw [sub_eq_add_neg, ← C_neg, quarticPolyDisc_comp_X_add_C hp]

/-- Reversal symmetry of `Polynomial.quarticPolyDisc` for $p \in R[X]$ of natural degree $4$. -/
theorem quarticPolyDisc_reverse {p : R[X]} (hp : p.natDegree = 4) :
    p.reverse.quarticPolyDisc = p.quarticPolyDisc := by
  simp only [quarticPolyDisc, coeff_reverse, hp, revAt_le (by omega : 0 ≤ 4),
    revAt_le (by omega : 1 ≤ 4), revAt_le (by omega : 2 ≤ 4), revAt_le (by omega : 3 ≤ 4),
    revAt_le (by omega : 4 ≤ 4)]
  exact quarticDisc_swap (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0)

/-- Expansion of $a_4 (X - r_1)(X - r_2)(X - r_3)(X - r_4)$ into `Polynomial.quarticPoly` via
elementary symmetric polynomials. -/
theorem C_mul_prod_four_X_sub_C_eq (a₄ r₁ r₂ r₃ r₄ : R) :
    C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly a₄ (-a₄ * (r₁ + r₂ + r₃ + r₄))
        (a₄ * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄))
        (-a₄ * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
        (a₄ * (r₁ * r₂ * r₃ * r₄)) := by simp only [quarticPoly, C_neg, C_add, C_mul]; ring1

/-- Expansion of $(X - r_1)(X - r_2)(X - r_3)(X - r_4)$ into `Polynomial.quarticPoly`. -/
theorem prod_four_X_sub_C_eq (r₁ r₂ r₃ r₄ : R) :
    (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly 1 (-(r₁ + r₂ + r₃ + r₄))
        (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
        (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
        (r₁ * r₂ * r₃ * r₄) := by simpa using C_mul_prod_four_X_sub_C_eq 1 r₁ r₂ r₃ r₄

/-- Vandermonde root-difference formula for `Polynomial.quarticPolyDisc`: the quartic discriminant
of $a_4 (X - r_1)(X - r_2)(X - r_3)(X - r_4)$ equals $a_4^6 \prod_{1 \le i < j \le 4} (r_i -
r_j)^2$. -/
theorem quarticPolyDisc_C_mul_prod_X_sub_C (a₄ r₁ r₂ r₃ r₄ : R) :
    (C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).quarticPolyDisc =
      a₄ ^ 6 * ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by
  rw [C_mul_prod_four_X_sub_C_eq, quarticPolyDisc_quarticPoly, quarticDisc_def]; ring1

/-- Monic Vandermonde root-difference formula for `Polynomial.quarticPolyDisc`. -/
theorem quarticPolyDisc_prod_X_sub_C (r₁ r₂ r₃ r₄ : R) :
    ((X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).quarticPolyDisc =
      ((r₁ - r₂) * (r₁ - r₃) * (r₁ - r₄) * (r₂ - r₃) * (r₂ - r₄) * (r₃ - r₄)) ^ 2 := by
  simpa using quarticPolyDisc_C_mul_prod_X_sub_C 1 r₁ r₂ r₃ r₄

/-- Over any commutative ring $R$, $(X^2 + c_1 X + c_0)^2$ expands via `Polynomial.quarticPoly` with
coefficients $(1, 2 c_1, c_1^2 + 2 c_0, 2 c_1 c_0, c_0^2)$. -/
theorem sq_monic_quadratic_eq_quarticPoly (c₁ c₀ : R) :
    (X ^ 2 + C c₁ * X + C c₀) ^ 2 =
      quarticPoly 1 (2 * c₁) (c₁ ^ 2 + 2 * c₀) (2 * c₁ * c₀) (c₀ ^ 2) := by
  simp only [quarticPoly, C_1, C_add, C_mul, C_pow, C_ofNat]; ring1

/-- `Polynomial.quarticPolyI` of $(X^2 + c_1 X + c_0)^2$ equals $(c_1^2 - 4 c_0)^2$. -/
theorem quarticPolyI_sq_monic_quadratic (c₁ c₀ : R) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).quarticPolyI = (c₁ ^ 2 - 4 * c₀) ^ 2 := by
  rw [sq_monic_quadratic_eq_quarticPoly, quarticPolyI_quarticPoly, quarticI_def]; ring1

/-- The invariant `Polynomial.quarticPolyJ` of $(X^2 + c_1 X + c_0)^2$ equals $-2 (c_1^2 - 4
c_0)^3$. -/
theorem quarticPolyJ_sq_monic_quadratic (c₁ c₀ : R) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).quarticPolyJ = -2 * (c₁ ^ 2 - 4 * c₀) ^ 3 := by
  rw [sq_monic_quadratic_eq_quarticPoly, quarticPolyJ_quarticPoly, quarticJ_def]; ring1

/-- Over any commutative ring $R$, the quartic discriminant of $(X^2 + c_1 X + c_0)^2$ is $0$. -/
theorem quarticPolyDisc_sq_monic_quadratic (c₁ c₀ : R) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).quarticPolyDisc = 0 := by
  rw [sq_monic_quadratic_eq_quarticPoly, quarticPolyDisc_quarticPoly, quarticDisc_def]; ring1

/-- Over any commutative ring $R$, the quartic discriminant of $a_4 (X^2 + c_1 X + c_0)^2$ vanishes
identically. -/
theorem quarticPolyDisc_C_mul_sq_monic_quadratic (a₄ c₁ c₀ : R) :
    (C a₄ * (X ^ 2 + C c₁ * X + C c₀) ^ 2).quarticPolyDisc = 0 := by
  rw [quarticPolyDisc_C_mul, quarticPolyDisc_sq_monic_quadratic, mul_zero]

end QuarticSyzygyAndSymmetries

section QuarticSquareOfQuadraticField

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, a monic quartic $X^4 + b_3 X^3 + b_2 X^2 + b_1
X + b_0$ equals $(X^2 + c_1 X + c_0)^2$ if and only if $c_1 = b_3 / 2$, $c_0 = (4 b_2 - b_3^2) / 8$,
$8 b_1 = b_3 (4 b_2 - b_3^2)$, and $64 b_0 = (4 b_2 - b_3^2)^2$. -/
theorem monic_quartic_eq_sq_quadratic_iff (b₃ b₂ b₁ b₀ c₁ c₀ : K) :
    X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
      (X ^ 2 + C c₁ * X + C c₀) ^ 2 ↔
      c₁ = b₃ / 2 ∧ c₀ = (4 * b₂ - b₃ ^ 2) / 8 ∧
        8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2) ∧ 64 * b₀ = (4 * b₂ - b₃ ^ 2) ^ 2 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h8 : (8 : K) ≠ 0 := by have h := pow_ne_zero 3 h2; norm_num at h; exact h
  have h64 : (64 : K) ≠ 0 := by have h := pow_ne_zero 6 h2; norm_num at h; exact h
  rw [show X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ = quarticPoly 1 b₃ b₂ b₁ b₀ by
      simp [quarticPoly], sq_monic_quadratic_eq_quarticPoly, quarticPoly_eq_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, rfl, rfl, rfl, rfl⟩
    exact ⟨by field_simp, by field_simp; ring1, by ring1, by ring1⟩
  · rintro ⟨rfl, rfl, h₁, h₀⟩
    exact ⟨rfl, by field_simp, by field_simp; ring1, by field_simp; linear_combination h₁,
      by field_simp; linear_combination h₀⟩

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, if $8 b_1 = b_3 (4 b_2 - b_3^2)$ and $64 b_0 =
(4 b_2 - b_3^2)^2$, then $X^4 + b_3 X^3 + b_2 X^2 + b_1 X + b_0$ equals $(X^2 + (b_3 / 2) X + (4 b_2
- b_3^2) / 8)^2$. -/
theorem monic_quartic_eq_sq_of_syzygies {b₃ b₂ b₁ b₀ : K}
    (h₁ : 8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2)) (h₀ : 64 * b₀ = (4 * b₂ - b₃ ^ 2) ^ 2) :
    X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
      (X ^ 2 + C (b₃ / 2) * X + C ((4 * b₂ - b₃ ^ 2) / 8)) ^ 2 :=
  (monic_quartic_eq_sq_quadratic_iff b₃ b₂ b₁ b₀ _ _).mpr ⟨rfl, rfl, h₁, h₀⟩

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, a monic quartic $X^4 + b_3 X^3 + b_2 X^2 + b_1
X + b_0$ is the square of a monic quadratic in $K[X]$ if and only if $8 b_1 = b_3 (4 b_2 - b_3^2)$
and $64 b_0 = (4 b_2 - b_3^2)^2$. -/
theorem exists_eq_sq_monic_quadratic_iff (b₃ b₂ b₁ b₀ : K) :
    (∃ c₁ c₀ : K,
      X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
        (X ^ 2 + C c₁ * X + C c₀) ^ 2) ↔
      8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2) ∧ 64 * b₀ = (4 * b₂ - b₃ ^ 2) ^ 2 :=
  ⟨fun ⟨c₁, c₀, h⟩ ↦
    let ⟨_, _, h₁, h₀⟩ := (monic_quartic_eq_sq_quadratic_iff b₃ b₂ b₁ b₀ c₁ c₀).mp h; ⟨h₁, h₀⟩,
   fun ⟨h₁, h₀⟩ ↦ ⟨_, _, monic_quartic_eq_sq_of_syzygies h₁ h₀⟩⟩

end QuarticSquareOfQuadraticField

section QuarticSeparabilityAndPartitions

variable {F K : Type*} [Field F] [Field K]

private lemma ne_zero_of_natDegree_eq_four {p : K[X]} (hp : p.natDegree = 4) : p ≠ 0 := by
  rintro rfl; simp at hp

private lemma coeff_four_ne_zero_of_natDegree_eq_four {p : K[X]} (hp : p.natDegree = 4) :
    p.coeff 4 ≠ 0 := by
  have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_eq_four hp)
  rwa [leadingCoeff, hp] at hlead

private lemma roots_C_mul_prod_four_X_sub_C {a₄ : K} (ha₄ : a₄ ≠ 0) (r₁ r₂ r₃ r₄ : K) :
    (C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).roots = {r₁, r₂, r₃, r₄} := by
  have h0 : C a₄ ≠ 0 := C_ne_zero.mpr ha₄
  have h1 := X_sub_C_ne_zero r₁
  have h2 := X_sub_C_ne_zero r₂
  have h3 := X_sub_C_ne_zero r₃
  have h4 := X_sub_C_ne_zero r₄
  rw [roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4),
    roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3),
    roots_mul (mul_ne_zero (mul_ne_zero h0 h1) h2),
    roots_C_mul _ ha₄, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

private lemma roots_C_mul_sq_mul_sq {a₄ : K} (ha₄ : a₄ ≠ 0) (r₁ r₂ : K) :
    (C a₄ * (X - C r₁) ^ 2 * (X - C r₂) ^ 2).roots = {r₁, r₁, r₂, r₂} := by
  rw [show C a₄ * (X - C r₁) ^ 2 * (X - C r₂) ^ 2 =
      C a₄ * (X - C r₁) * (X - C r₁) * (X - C r₂) * (X - C r₂) by ring1,
    roots_C_mul_prod_four_X_sub_C ha₄]

/-- Every split degree-$4$ polynomial $p \in K[X]$ factors into $p_4 \prod_{i=1}^4 (X - r_i)$ over
its four roots in $K$. -/
theorem exists_eq_C_mul_prod_four_roots_of_splits {p : K[X]} (hp : p.natDegree = 4)
    (hs : p.Splits) :
    ∃ r₁ r₂ r₃ r₄ : K,
      p.roots = {r₁, r₂, r₃, r₄} ∧
        p = C (p.coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
  obtain ⟨r₁, r₂, r₃, r₄, hroots⟩ := Multiset.card_eq_four.mp
    (by rw [← hs.natDegree_eq_card_roots, hp])
  refine ⟨r₁, r₂, r₃, r₄, hroots, ?_⟩
  have hprod := hs.eq_prod_roots
  rw [leadingCoeff, hp, hroots] at hprod
  simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_singleton, Multiset.prod_singleton, mul_assoc] using hprod

/-- For a split polynomial $p \in K[X]$ of natural degree $4$, `Polynomial.quarticPolyDisc` is
nonzero on $p$ if and only if `p.roots` has no duplicates. -/
theorem quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits {p : K[X]} (hp : p.natDegree = 4)
    (hs : p.Splits) :
    p.quarticPolyDisc ≠ 0 ↔ p.roots.Nodup := by
  have ha₄ : p.coeff 4 ≠ 0 := coeff_four_ne_zero_of_natDegree_eq_four hp
  obtain ⟨r₁, r₂, r₃, r₄, hroots, hp_eq⟩ := exists_eq_C_mul_prod_four_roots_of_splits hp hs
  rw [hroots, hp_eq, quarticPolyDisc_C_mul_prod_X_sub_C]
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true,
    and_true, ha₄, false_or, sub_eq_zero, Multiset.insert_eq_cons, Multiset.nodup_cons,
    Multiset.mem_cons, Multiset.mem_singleton, Multiset.nodup_singleton, not_or]
  tauto

/-- For a split polynomial $p \in K[X]$ of natural degree $4$, `Polynomial.quarticPolyDisc` is
nonzero on $p$ if and only if $p$ has $4$ distinct roots in $K$. -/
theorem quarticPolyDisc_ne_zero_iff_card_roots_toFinset_of_splits [DecidableEq K] {p : K[X]}
    (hp : p.natDegree = 4) (hs : p.Splits) :
    p.quarticPolyDisc ≠ 0 ↔ p.roots.toFinset.card = 4 := by
  have hcard : p.roots.card = 4 := by rw [← hs.natDegree_eq_card_roots, hp]
  rw [quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits hp hs,
    ← Multiset.toFinset_card_eq_card_iff_nodup, hcard]

/-- For a split polynomial $p \in K[X]$ of natural degree $4$, `Polynomial.quarticPolyDisc` is
nonzero on $p$ if and only if every root of $p$ has multiplicity $1$. -/
theorem quarticPolyDisc_ne_zero_iff_forall_rootMultiplicity_eq_one_of_splits {p : K[X]}
    (hp : p.natDegree = 4) (hs : p.Splits) :
    p.quarticPolyDisc ≠ 0 ↔ ∀ r ∈ p.roots, p.rootMultiplicity r = 1 := by
  classical
  rw [quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits hp hs, Multiset.nodup_iff_count_eq_one]
  simp only [Polynomial.count_roots]

/-- For a split polynomial $p \in K[X]$ of natural degree $4$, the following are equivalent:
`Polynomial.quarticPolyDisc` is nonzero on $p$, `p.roots` has no duplicates, $p$ has $4$ distinct
roots in $K$, and every root of $p$ in $K$ has multiplicity $1$. -/
theorem quarticPolyDisc_ne_zero_tfae_of_splits [DecidableEq K] {p : K[X]}
    (hp : p.natDegree = 4) (hs : p.Splits) :
    [p.quarticPolyDisc ≠ 0,
      p.roots.Nodup,
      p.roots.toFinset.card = 4,
      ∀ r ∈ p.roots, p.rootMultiplicity r = 1].TFAE := by
  rw [← quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits hp hs,
    ← quarticPolyDisc_ne_zero_iff_card_roots_toFinset_of_splits hp hs,
    ← quarticPolyDisc_ne_zero_iff_forall_rootMultiplicity_eq_one_of_splits hp hs]
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  tauto

/-- Over any field $F$, a polynomial $p \in F[X]$ of natural degree $4$ has nonvanishing quartic
discriminant if and only if $p$ is separable. -/
theorem quarticPolyDisc_ne_zero_iff_separable {p : F[X]} (hp : p.natDegree = 4) :
    p.quarticPolyDisc ≠ 0 ↔ p.Separable := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_four hp
  let φ : F →+* p.SplittingField := algebraMap F p.SplittingField
  have hdeg : (p.map φ).natDegree = 4 := by rw [natDegree_map, hp]
  have hsp : (p.map φ).Splits := SplittingField.splits p
  rw [← show (p.map φ).quarticPolyDisc ≠ 0 ↔ p.quarticPolyDisc ≠ 0 by
      rw [quarticPolyDisc_map, map_ne_zero_iff φ φ.injective],
    quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits hdeg hsp,
    nodup_roots_iff_of_splits (Polynomial.map_ne_zero hp0) hsp, separable_map]

/-- Over any field $F$, a polynomial $p \in F[X]$ of natural degree $4$ has vanishing quartic
discriminant if and only if $p$ is not separable. -/
theorem quarticPolyDisc_eq_zero_iff_not_separable {p : F[X]} (hp : p.natDegree = 4) :
    p.quarticPolyDisc = 0 ↔ ¬ p.Separable :=
  (not_iff_comm.mp (quarticPolyDisc_ne_zero_iff_separable hp)).symm

/-- Over an algebraically closed field $K$, $p \in K[X]$ of natural degree $4$ has nonzero
`Polynomial.quarticPolyDisc` if and only if `p.roots` has no duplicates. -/
theorem quarticPolyDisc_ne_zero_iff_nodup_roots [IsAlgClosed K] {p : K[X]}
    (hp : p.natDegree = 4) :
    p.quarticPolyDisc ≠ 0 ↔ p.roots.Nodup :=
  quarticPolyDisc_ne_zero_iff_nodup_roots_of_splits hp (IsAlgClosed.splits p)

/-- Over an algebraically closed field $K$, $p \in K[X]$ of natural degree $4$ has nonzero
`Polynomial.quarticPolyDisc` if and only if $p$ has $4$ distinct roots in $K$. -/
theorem quarticPolyDisc_ne_zero_iff_card_roots_toFinset [IsAlgClosed K] [DecidableEq K]
    {p : K[X]} (hp : p.natDegree = 4) :
    p.quarticPolyDisc ≠ 0 ↔ p.roots.toFinset.card = 4 :=
  quarticPolyDisc_ne_zero_iff_card_roots_toFinset_of_splits hp (IsAlgClosed.splits p)

/-- Over an algebraically closed field $K$, $p \in K[X]$ of natural degree $4$ has vanishing
`Polynomial.quarticPolyDisc` if and only if $p$ has a root of multiplicity at least $2$ in $K$. -/
theorem quarticPolyDisc_eq_zero_iff_exists_two_le_rootMultiplicity [IsAlgClosed K] {p : K[X]}
    (hp : p.natDegree = 4) :
    p.quarticPolyDisc = 0 ↔ ∃ r : K, 2 ≤ p.rootMultiplicity r := by
  classical
  rw [← not_iff_not, ← ne_eq, quarticPolyDisc_ne_zero_iff_nodup_roots hp,
    Multiset.nodup_iff_count_le_one]
  push Not; simp only [Polynomial.count_roots]; grind

private lemma exists_two_roots_monic_quadratic_of_splits {c₁ c₀ : K}
    (hq : (X ^ 2 + C c₁ * X + C c₀).Splits) :
    ∃ r₁ r₂ : K,
      X ^ 2 + C c₁ * X + C c₀ = (X - C r₁) * (X - C r₂) ∧
        c₁ = -(r₁ + r₂) ∧ c₀ = r₁ * r₂ := by
  set q : K[X] := X ^ 2 + C c₁ * X + C c₀
  have hq_cubic : (Cubic.toPoly ⟨0, 1, c₁, c₀⟩ : K[X]) = q := by simp [Cubic.of_a_eq_zero', q]
  have hmonic : q.Monic := hq_cubic ▸ Cubic.monic_of_b_eq_one'
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp (by
    rw [← hq.natDegree_eq_card_roots, ← hq_cubic]
    exact Cubic.natDegree_of_b_ne_zero' one_ne_zero)
  have hprod := hq.eq_prod_roots
  rw [hmonic.leadingCoeff, C_1, one_mul, hroots] at hprod
  have hq_eq : q = (X - C r₁) * (X - C r₂) := by
    simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton] using hprod
  have hmatch : quarticPoly 0 0 1 c₁ c₀ = quarticPoly 0 0 1 (-(r₁ + r₂)) (r₁ * r₂) := by
    calc quarticPoly 0 0 1 c₁ c₀ = q := by simp only [quarticPoly, q, C_0, C_1]; ring1
      _ = (X - C r₁) * (X - C r₂) := hq_eq
      _ = quarticPoly 0 0 1 (-(r₁ + r₂)) (r₁ * r₂) := by
        simp only [quarticPoly, C_0, C_1, C_neg, C_add, C_mul]; ring1
  obtain ⟨_, _, _, hc₁, hc₀⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  exact ⟨r₁, r₂, hq_eq, hc₁, hc₀⟩

/-- Over an algebraically closed field $K$, if $c_1^2 - 4 c_0 \neq 0$, then $(X^2 + c_1 X + c_0)^2$
factors as $(X - r_1)^2 (X - r_2)^2$ for distinct $r_1 \neq r_2$ in $K$. -/
theorem exists_two_double_roots_sq_monic_quadratic [IsAlgClosed K] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ ≠ 0) :
    ∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      (X ^ 2 + C c₁ * X + C c₀) ^ 2 = (X - C r₁) ^ 2 * (X - C r₂) ^ 2 := by
  obtain ⟨r₁, r₂, hq, rfl, rfl⟩ :=
    exists_two_roots_monic_quadratic_of_splits (IsAlgClosed.splits (X ^ 2 + C c₁ * X + C c₀))
  exact ⟨r₁, r₂, fun heq ↦ hdisc (by rw [heq]; ring1), by rw [hq, mul_pow]⟩

/-- Over an algebraically closed field $K$, if $c_1^2 - 4 c_0 \neq 0$, then $(X^2 + c_1 X + c_0)^2$
has exactly two distinct roots in $K$. -/
theorem card_roots_toFinset_sq_monic_quadratic_of_disc_ne_zero [IsAlgClosed K] [DecidableEq K]
    {c₁ c₀ : K} (hdisc : c₁ ^ 2 - 4 * c₀ ≠ 0) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).roots.toFinset.card = 2 := by
  obtain ⟨r₁, r₂, hne, hfac⟩ := exists_two_double_roots_sq_monic_quadratic hdisc
  rw [hfac, show (X - C r₁) ^ 2 * (X - C r₂) ^ 2 = C (1 : K) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2 by
      simp, roots_C_mul_sq_mul_sq one_ne_zero,
    show ({r₁, r₁, r₂, r₂} : Multiset K).toFinset = {r₁, r₂} by ext x; simp, Finset.card_pair hne]

/-- Over an algebraically closed field $K$, if $c_1^2 - 4 c_0 \neq 0$, then every root of $(X^2 +
c_1 X + c_0)^2$ has multiplicity $2$. -/
theorem rootMultiplicity_sq_monic_quadratic_of_disc_ne_zero [IsAlgClosed K] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ ≠ 0) {r : K}
    (hr : r ∈ ((X ^ 2 + C c₁ * X + C c₀) ^ 2).roots) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).rootMultiplicity r = 2 := by
  classical
  obtain ⟨r₁, r₂, hne, hfac⟩ := exists_two_double_roots_sq_monic_quadratic hdisc
  rw [← Polynomial.count_roots]
  rw [hfac, show (X - C r₁) ^ 2 * (X - C r₂) ^ 2 = C (1 : K) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2 by
      simp, roots_C_mul_sq_mul_sq one_ne_zero] at hr ⊢
  simp only [Multiset.mem_cons, Multiset.insert_eq_cons, Multiset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Multiset.insert_eq_cons, hne, Ne.symm hne]

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, if $c_1^2 - 4 c_0 = 0$, then $(X^2 + c_1 X +
c_0)^2 = (X - (-c_1 / 2))^4$. -/
theorem sq_monic_quadratic_eq_pow_four_of_disc_eq_zero [NeZero (2 : K)] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ = 0) :
    (X ^ 2 + C c₁ * X + C c₀) ^ 2 = (X - C (-c₁ / 2)) ^ 4 := by
  set u : K := -c₁ / 2
  have hc₁ : c₁ = -2 * u := by simp only [u]; field_simp
  have hc₀ : c₀ = u ^ 2 := by simp only [u]; field_simp; linear_combination -hdisc
  rw [show X ^ 2 + C c₁ * X + C c₀ = (X - C u) ^ 2 by
      rw [hc₁, hc₀]; simp only [C_neg, C_mul, C_pow, C_ofNat]; ring1, ← pow_mul]

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, if $c_1^2 - 4 c_0 = 0$, then the root multiset
of $(X^2 + c_1 X + c_0)^2$ equals `Multiset.replicate 4 (-c₁ / 2)`. -/
theorem roots_sq_monic_quadratic_of_disc_eq_zero [NeZero (2 : K)] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ = 0) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).roots = Multiset.replicate 4 (-c₁ / 2) := by
  rw [sq_monic_quadratic_eq_pow_four_of_disc_eq_zero hdisc, roots_pow, roots_X_sub_C]; rfl

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, if $c_1^2 - 4 c_0 = 0$, then $-c_1 / 2$ has
root multiplicity $4$ in $(X^2 + c_1 X + c_0)^2$. -/
theorem rootMultiplicity_sq_monic_quadratic_of_disc_eq_zero [NeZero (2 : K)] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ = 0) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).rootMultiplicity (-c₁ / 2) = 4 := by
  classical
  rw [← Polynomial.count_roots, roots_sq_monic_quadratic_of_disc_eq_zero hdisc,
    Multiset.count_replicate_self]

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, if $c_1^2 - 4 c_0 = 0$, then $r \in K$ is a
root of $(X^2 + c_1 X + c_0)^2$ if and only if $r = -c_1 / 2$. -/
theorem isRoot_sq_monic_quadratic_iff_of_disc_eq_zero [NeZero (2 : K)] {c₁ c₀ : K}
    (hdisc : c₁ ^ 2 - 4 * c₀ = 0) (r : K) :
    ((X ^ 2 + C c₁ * X + C c₀) ^ 2).IsRoot r ↔ r = -c₁ / 2 := by
  rw [sq_monic_quadratic_eq_pow_four_of_disc_eq_zero hdisc, IsRoot.def, eval_pow, eval_sub,
    eval_X, eval_C, pow_eq_zero_iff (by decide : 4 ≠ 0), sub_eq_zero]

private lemma prod_two_eq_partition_cases (a₄ u v w : K) :
    (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      C a₄ * (X - C u) ^ 2 * (X - C v) * (X - C w) =
        C a₄ * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)) ∨
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      C a₄ * (X - C u) ^ 2 * (X - C v) * (X - C w) =
        C a₄ * (X - C r₁) ^ 2 * (X - C r₂) ^ 2) ∨
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      C a₄ * (X - C u) ^ 2 * (X - C v) * (X - C w) =
        C a₄ * (X - C r₁) ^ 3 * (X - C r₂)) ∨
    (∃ r₁ : K,
      C a₄ * (X - C u) ^ 2 * (X - C v) * (X - C w) = C a₄ * (X - C r₁) ^ 4) := by
  by_cases huv : u = v
  · subst huv
    by_cases huw : u = w
    · subst huw; exact Or.inr (Or.inr (Or.inr ⟨u, by ring1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨u, w, huw, by ring1⟩))
  · by_cases huw : u = w
    · subst huw; exact Or.inr (Or.inr (Or.inl ⟨u, v, huv, by ring1⟩))
    · by_cases hvw : v = w
      · subst hvw; exact Or.inr (Or.inl ⟨u, v, huv, by ring1⟩)
      · exact Or.inl ⟨u, v, w, huv, huw, hvw, rfl⟩

/-- Complete five-way root-multiplicity partition classification for any split polynomial $p \in
K[X]$ of natural degree $4$, corresponding to $1+1+1+1$, $2+1+1$, $2+2$, $3+1$, and $4$. -/
theorem quartic_root_partition_of_splits {p : K[X]} (hp : p.natDegree = 4) (hs : p.Splits) :
    (∃ r₁ r₂ r₃ r₄ : K,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
        p = C (p.coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) ∨
    (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)) ∨
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2) ∨
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      p = C (p.coeff 4) * (X - C r₁) ^ 3 * (X - C r₂)) ∨
    (∃ r₁ : K, p = C (p.coeff 4) * (X - C r₁) ^ 4) := by
  obtain ⟨r₁, r₂, r₃, r₄, -, hp_eq⟩ := exists_eq_C_mul_prod_four_roots_of_splits hp hs
  set a₄ : K := p.coeff 4
  have hred (u v w : K) (h : p = C a₄ * (X - C u) ^ 2 * (X - C v) * (X - C w)) :=
    h ▸ prod_two_eq_partition_cases a₄ u v w
  by_cases h12 : r₁ = r₂; · subst h12; exact Or.inr (hred r₁ r₃ r₄ (by rw [hp_eq]; ring1))
  by_cases h13 : r₁ = r₃; · subst h13; exact Or.inr (hred r₁ r₂ r₄ (by rw [hp_eq]; ring1))
  by_cases h14 : r₁ = r₄; · subst h14; exact Or.inr (hred r₁ r₂ r₃ (by rw [hp_eq]; ring1))
  by_cases h23 : r₂ = r₃; · subst h23; exact Or.inr (hred r₂ r₁ r₄ (by rw [hp_eq]; ring1))
  by_cases h24 : r₂ = r₄; · subst h24; exact Or.inr (hred r₂ r₁ r₃ (by rw [hp_eq]; ring1))
  by_cases h34 : r₃ = r₄; · subst h34; exact Or.inr (hred r₃ r₁ r₂ (by rw [hp_eq]; ring1))
  exact Or.inl ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, hp_eq⟩

private lemma roots_eq_of_C_mul_prod_four {p : K[X]} {a₄ r₁ r₂ r₃ r₄ : K} (ha₄ : a₄ ≠ 0)
    (hp : p = C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) :
    p.roots = {r₁, r₂, r₃, r₄} := by rw [hp, roots_C_mul_prod_four_X_sub_C ha₄]

/-- Mutual exclusivity of the five root-multiplicity partition types $1+1+1+1$, $2+1+1$, $2+2$,
$3+1$, and $4$ for any polynomial $p \in K[X]$ of natural degree $4$. -/
theorem quartic_root_partition_pairwise_not_and {p : K[X]} (hp : p.natDegree = 4) :
    [(∃ r₁ r₂ r₃ r₄ : K,
        r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
          p = C (p.coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)),
      (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
        p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)),
      (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
        p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2),
      (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
        p = C (p.coeff 4) * (X - C r₁) ^ 3 * (X - C r₂)),
      (∃ r₁ : K, p = C (p.coeff 4) * (X - C r₁) ^ 4)].Pairwise
      (fun q₁ q₂ ↦ ¬ (q₁ ∧ q₂)) := by
  classical
  set a₄ : K := p.coeff 4
  have ha₄ : a₄ ≠ 0 := coeff_four_ne_zero_of_natDegree_eq_four hp
  set N : ℕ := (p.roots.map p.roots.count).sum
  have h₀ : (∃ r₁ r₂ r₃ r₄ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
      p = C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) → N = 4 := by
    rintro ⟨r₁, r₂, r₃, r₄, h12, h13, h14, h23, h24, h34, hp_eq⟩
    simp [N, roots_eq_of_C_mul_prod_four ha₄ hp_eq, Multiset.insert_eq_cons,
      h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14,
      Ne.symm h23, Ne.symm h24, Ne.symm h34]
  have h₁ : (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      p = C a₄ * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)) → N = 6 := by
    rintro ⟨r₁, r₂, r₃, h12, h13, h23, hp_eq⟩
    simp [N, roots_eq_of_C_mul_prod_four ha₄ (by rw [hp_eq]; ring1 :
      p = C a₄ * (X - C r₁) * (X - C r₁) * (X - C r₂) * (X - C r₃)),
      Multiset.insert_eq_cons, h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  have h₂ : (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      p = C a₄ * (X - C r₁) ^ 2 * (X - C r₂) ^ 2) → N = 8 := by
    rintro ⟨r₁, r₂, h12, hp_eq⟩
    simp [N, hp_eq, roots_C_mul_sq_mul_sq ha₄, Multiset.insert_eq_cons, h12, Ne.symm h12]
  have h₃ : (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
      p = C a₄ * (X - C r₁) ^ 3 * (X - C r₂)) → N = 10 := by
    rintro ⟨r₁, r₂, h12, hp_eq⟩
    simp [N, roots_eq_of_C_mul_prod_four ha₄ (by rw [hp_eq]; ring1 :
      p = C a₄ * (X - C r₁) * (X - C r₁) * (X - C r₁) * (X - C r₂)),
      Multiset.insert_eq_cons, h12, Ne.symm h12]
  have h₄ : (∃ r₁ : K, p = C a₄ * (X - C r₁) ^ 4) → N = 16 := by
    rintro ⟨r₁, hp_eq⟩
    simp [N, roots_eq_of_C_mul_prod_four ha₄ (by rw [hp_eq]; ring1 :
      p = C a₄ * (X - C r₁) * (X - C r₁) * (X - C r₁) * (X - C r₁)), Multiset.insert_eq_cons]
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨fun ⟨a, b⟩ ↦ by have := h₀ a; have := h₁ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₀ a; have := h₂ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₀ a; have := h₃ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₀ a; have := h₄ b; omega⟩,
    ⟨fun ⟨a, b⟩ ↦ by have := h₁ a; have := h₂ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₁ a; have := h₃ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₁ a; have := h₄ b; omega⟩,
    ⟨fun ⟨a, b⟩ ↦ by have := h₂ a; have := h₃ b; omega,
      fun ⟨a, b⟩ ↦ by have := h₂ a; have := h₄ b; omega⟩,
    ⟨fun ⟨a, b⟩ ↦ by have := h₃ a; have := h₄ b; omega, fun _ h ↦ h.elim⟩⟩

/-- Every split polynomial $p \in K[X]$ of natural degree $4$ belongs to a unique one of the five
root-multiplicity partition types $1+1+1+1$, $2+1+1$, $2+2$, $3+1$, and $4$. -/
theorem existsUnique_quartic_root_partition_of_splits {p : K[X]} (hp : p.natDegree = 4)
    (hs : p.Splits) :
    ∃! i : Fin 5,
      ![(∃ r₁ r₂ r₃ r₄ : K,
          r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
            p = C (p.coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)),
        (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
          p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)),
        (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
          p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2),
        (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧
          p = C (p.coeff 4) * (X - C r₁) ^ 3 * (X - C r₂)),
        (∃ r₁ : K, p = C (p.coeff 4) * (X - C r₁) ^ 4)] i := by
  have hor := quartic_root_partition_of_splits hp hs
  have hpw := quartic_root_partition_pairwise_not_and hp
  generalize
    (∃ r₁ r₂ r₃ r₄ : K,
      r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₁ ≠ r₄ ∧ r₂ ≠ r₃ ∧ r₂ ≠ r₄ ∧ r₃ ≠ r₄ ∧
        p = C (p.coeff 4) * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)) = q₀,
    (∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) * (X - C r₃)) = q₁,
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ p = C (p.coeff 4) * (X - C r₁) ^ 2 * (X - C r₂) ^ 2) = q₂,
    (∃ r₁ r₂ : K, r₁ ≠ r₂ ∧ p = C (p.coeff 4) * (X - C r₁) ^ 3 * (X - C r₂)) = q₃,
    (∃ r₁ : K, p = C (p.coeff 4) * (X - C r₁) ^ 4) = q₄ at hor hpw ⊢
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  rcases hor with h | h | h | h | h
  · refine ⟨0, h, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · refine ⟨1, h, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · refine ⟨2, h, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · refine ⟨3, h, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · refine ⟨4, h, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all

/-- For a split polynomial $p \in K[X]$ of natural degree $4$, $p$ has two distinct roots in $K$
both of multiplicity $2$ if and only if $p = a_4 (X^2 + c_1 X + c_0)^2$ for some $a_4 \neq 0$ and
$c_1, c_0 \in K$ with $c_1^2 - 4 c_0 \neq 0$. -/
theorem two_double_roots_iff_eq_C_mul_sq_quadratic_of_splits [DecidableEq K] {p : K[X]}
    (hp : p.natDegree = 4) (hs : p.Splits) :
    (p.roots.toFinset.card = 2 ∧ ∀ r ∈ p.roots, p.rootMultiplicity r = 2) ↔
      ∃ a₄ c₁ c₀ : K, a₄ ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ ≠ 0 ∧
        p = C a₄ * (X ^ 2 + C c₁ * X + C c₀) ^ 2 := by
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_eq_four hp
  have ha₄_orig : p.coeff 4 ≠ 0 := coeff_four_ne_zero_of_natDegree_eq_four hp
  refine ⟨?_, ?_⟩
  · rintro ⟨-, hmult2⟩
    have hpart := quartic_root_partition_of_splits hp hs
    set a₄ : K := p.coeff 4
    have ha₄ : a₄ ≠ 0 := ha₄_orig
    have hcount (r₁ r₂ r₃ r₄ x : K)
        (hf : p = C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄))
        (hx : x ∈ ({r₁, r₂, r₃, r₄} : Multiset K)) :
        Multiset.count x ({r₁, r₂, r₃, r₄} : Multiset K) = 2 := by
      have hr := roots_eq_of_C_mul_prod_four ha₄ hf
      simpa [← Polynomial.count_roots, hr] using hmult2 x (hr.symm ▸ hx)
    rcases hpart with
      ⟨r₁, r₂, r₃, r₄, h12, h13, h14, _, _, _, hp_eq⟩ |
      ⟨r₁, r₂, r₃, h12, _, h23, hp_eq⟩ |
      ⟨r₁, r₂, h12, hp_eq⟩ |
      ⟨r₁, r₂, h12, hp_eq⟩ |
      ⟨r₁, hp_eq⟩
    · have hm := hcount r₁ r₂ r₃ r₄ r₁ hp_eq (by simp)
      simp [Multiset.insert_eq_cons, h12, h13, h14] at hm
    · have hm := hcount r₁ r₁ r₂ r₃ r₂ (by rw [hp_eq]; ring1) (by simp)
      simp [Multiset.insert_eq_cons, Ne.symm h12, h23] at hm
    · refine ⟨a₄, -(r₁ + r₂), r₁ * r₂, ha₄, fun hzero ↦ h12 (sub_eq_zero.mp
        ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linear_combination hzero))), ?_⟩
      rw [hp_eq]; simp only [C_neg, C_add, C_mul]; ring1
    · have hm := hcount r₁ r₁ r₁ r₂ r₁ (by rw [hp_eq]; ring1) (by simp)
      simp [Multiset.insert_eq_cons, h12] at hm
    · have hm := hcount r₁ r₁ r₁ r₁ r₁ (by rw [hp_eq]; ring1) (by simp)
      simp [Multiset.insert_eq_cons] at hm
  · rintro ⟨a₄, c₁, c₀, ha₄_ne, hdisc, hp_eq⟩
    have hdvd : X ^ 2 + C c₁ * X + C c₀ ∣ p :=
      ⟨C a₄ * (X ^ 2 + C c₁ * X + C c₀), by rw [hp_eq]; ring1⟩
    obtain ⟨r₁, r₂, hq_eq, rfl, rfl⟩ := exists_two_roots_monic_quadratic_of_splits
      (hs.of_dvd hp0 hdvd)
    have hne : r₁ ≠ r₂ := fun heq ↦ hdisc (by rw [heq]; ring1)
    have hroots : p.roots = {r₁, r₁, r₂, r₂} := by
      rw [show p = C a₄ * (X - C r₁) ^ 2 * (X - C r₂) ^ 2 by rw [hp_eq, hq_eq]; ring1,
        roots_C_mul_sq_mul_sq ha₄_ne]
    refine ⟨by rw [hroots, show ({r₁, r₁, r₂, r₂} : Multiset K).toFinset = {r₁, r₂} by ext x; simp,
      Finset.card_pair hne], fun r hr ↦ ?_⟩
    rw [← Polynomial.count_roots]; rw [hroots] at hr ⊢
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Multiset.insert_eq_cons, hne, Ne.symm hne]

/-- Over an algebraically closed field $K$, $p \in K[X]$ of natural degree $4$ has two distinct
roots in $K$ each of multiplicity $2$ if and only if $p = a_4 (X^2 + c_1 X + c_0)^2$ with $a_4 \neq
0$ and $c_1^2 - 4 c_0 \neq 0$. -/
theorem two_double_roots_iff_eq_C_mul_sq_quadratic [IsAlgClosed K] [DecidableEq K] {p : K[X]}
    (hp : p.natDegree = 4) :
    (p.roots.toFinset.card = 2 ∧ ∀ r ∈ p.roots, p.rootMultiplicity r = 2) ↔
      ∃ a₄ c₁ c₀ : K, a₄ ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ ≠ 0 ∧
        p = C a₄ * (X ^ 2 + C c₁ * X + C c₀) ^ 2 :=
  two_double_roots_iff_eq_C_mul_sq_quadratic_of_splits hp (IsAlgClosed.splits p)

/-- Dichotomy between $4$ simple roots ($1+1+1+1$) and $2$ distinct double roots ($2+2$) for any
split quartic $p \in K[X]$ whose vanishing discriminant forces $p$ to be a scalar multiple of the
square of a separable monic quadratic. -/
theorem separable_or_two_double_roots_of_quarticPolyDisc_eq_zero_imp [DecidableEq K] {p : K[X]}
    (hp : p.natDegree = 4) (hs : p.Splits)
    (hsq : p.quarticPolyDisc = 0 →
      ∃ a₄ c₁ c₀ : K, a₄ ≠ 0 ∧ c₁ ^ 2 - 4 * c₀ ≠ 0 ∧
        p = C a₄ * (X ^ 2 + C c₁ * X + C c₀) ^ 2) :
    (p.roots.toFinset.card = 4 ∧ ∀ r ∈ p.roots, p.rootMultiplicity r = 1) ∨
      (p.roots.toFinset.card = 2 ∧ ∀ r ∈ p.roots, p.rootMultiplicity r = 2) := by
  by_cases hdisc : p.quarticPolyDisc = 0
  · exact Or.inr ((two_double_roots_iff_eq_C_mul_sq_quadratic_of_splits hp hs).mpr (hsq hdisc))
  · exact Or.inl ⟨(quarticPolyDisc_ne_zero_iff_card_roots_toFinset_of_splits hp hs).mp hdisc,
      (quarticPolyDisc_ne_zero_iff_forall_rootMultiplicity_eq_one_of_splits hp hs).mp hdisc⟩

end QuarticSeparabilityAndPartitions

end Polynomial
