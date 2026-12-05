/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
public import TauCeti.AlgebraicGeometry.Curves.Node.LocalNormalForm
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Base
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Chart
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Neg
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Kaehler.Hypersurface
public import TauCeti.RingTheory.Syntomic.StandardSyntomic

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.Node.Basic

/-!
# Nodal Projective Weierstrass Models over General Commutative Rings

Over an arbitrary commutative ring `R` (with no characteristic restriction, covering residue
characteristics `p = 2` and `p = 3`, and with no DVR or Dedekind base hypothesis), this module
develops the scheme-theoretic geometry of a projective Weierstrass model `W.projModel ⟶ Spec R`:

1. **Canonical nodal-shift variable change (`nodalShiftVarChange`, `nodalShiftCurve`)**:
   Whenever `IsUnit W.c₄`, an explicit translation `(1, r, 0, t) : VariableChange R` transforms
   `W` into `W'` satisfying the three universal identities over `ℤ` (paired with the universal
   discriminant relation `c₆_sq_eq_c₄_cube_sub_Δ`):
   `W'.a₃ = 0`, `W'.a₄ = -36 · c₄⁻² · W.Δ`, and `W'.a₆ = c₄⁻³ · W.c₆ · W.Δ`.
2. **Flatness and syntomicity of arbitrary projective Weierstrass models**:
   Every projective Weierstrass model `W.projModel` is covered by the two standard affine charts
   `D₊(Y)` (free of rank `3` over `R[Z]`) and `D₊(Z)` (free of rank `2` over `R[X]`), hence is
   flat, locally of finite presentation, and syntomic of relative dimension `1` over `Spec R`.
3. **Nodality and exact singular subscheme (`IsUnit W.c₄`)**:
   When `IsUnit W.c₄`, `D₊(Y)` of `nodalShiftCurve W hc₄` is smooth over `Spec R`, the Jacobian
   ideal on `D₊(Z)` is globally `(x, y, W.Δ)`, `W.projModelOver` is
   `AtWorstNodalOfRelativeDimensionOne`, and `(W.projModel.singularLocus R).subscheme` is
   canonically isomorphic over `Spec R` to `Spec (R ⧸ Ideal.span {W.Δ})`.
4. **Affine chart `D₊(Z)` negation pullback and nodal branch swap**:
   `chartTwoNegHom W` realizes `W.projModelNeg` on the affine chart `W.chartι 2`
   (`SpecMap_chartTwoNegHom_chartι`), and on any model with `a₃ = 0` (such as
   `nodalShiftCurve W hc₄`), swaps the two nodal tangent linear forms `y - α x` and
   `-(y - β x)` in `W.toProjective.ChartRing 2` (`chartTwoNegHom_exchanges_nodal_branches`).

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* P. Deligne, *Courbes elliptiques: formulaire d'après J. Tate*, Lecture Notes in Math. **476**,
  Springer (1975), 53–73.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §2.2.
* The Stacks Project, Tag 0C58 (Families of nodal curves).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential Limits MvPolynomial Opposite Polynomial
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve
open scoped TensorProduct

namespace PaperLib.NumberTheory.EllipticCurve.MinimalNeronCurve

universe u

/-! ### 1. Canonical Nodal-Shift Variable Change when `IsUnit W.c₄` -/

section NodalShift

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- Canonical `r`-translation `c₄⁻¹ · (18 b₆ - b₂ b₄)` centering the nodal singularity at
`x = 0` modulo `W.Δ`, valid in all characteristics including `2` and `3`. -/
@[expose] def nodalShiftR (hc₄ : IsUnit W.c₄) : R :=
  ↑hc₄.unit⁻¹ * (18 * W.b₆ - W.b₂ * W.b₄)

theorem nodalShiftR_def (hc₄ : IsUnit W.c₄) :
    nodalShiftR W hc₄ = ↑hc₄.unit⁻¹ * (18 * W.b₆ - W.b₂ * W.b₄) := rfl

/-- Canonical `t`-translation centering the nodal singularity at `y = 0` modulo `W.Δ`, valid in
all characteristics including `2` and `3`. -/
@[expose] def nodalShiftT (hc₄ : IsUnit W.c₄) : R :=
  ↑hc₄.unit⁻¹ *
    (W.a₁ ^ 3 * W.a₄ - 2 * W.a₁ ^ 2 * W.a₂ * W.a₃ + 4 * W.a₁ * W.a₂ * W.a₄ -
      8 * W.a₂ ^ 2 * W.a₃ + 3 * W.a₁ * W.a₃ ^ 2 + 24 * W.a₃ * W.a₄ - 36 * W.a₁ * W.a₆)

theorem nodalShiftT_def (hc₄ : IsUnit W.c₄) :
    nodalShiftT W hc₄ = ↑hc₄.unit⁻¹ *
      (W.a₁ ^ 3 * W.a₄ - 2 * W.a₁ ^ 2 * W.a₂ * W.a₃ + 4 * W.a₁ * W.a₂ * W.a₄ -
        8 * W.a₂ ^ 2 * W.a₃ + 3 * W.a₁ * W.a₃ ^ 2 + 24 * W.a₃ * W.a₄ - 36 * W.a₁ * W.a₆) := rfl

/-- The canonical nodal-shift variable change `(1, nodalShiftR, 0, nodalShiftT)`. -/
@[expose] def nodalShiftVarChange (hc₄ : IsUnit W.c₄) : VariableChange R :=
  ⟨1, nodalShiftR W hc₄, 0, nodalShiftT W hc₄⟩

@[simp] theorem nodalShiftVarChange_u (hc₄ : IsUnit W.c₄) :
    (nodalShiftVarChange W hc₄).u = 1 := rfl

@[simp] theorem nodalShiftVarChange_r (hc₄ : IsUnit W.c₄) :
    (nodalShiftVarChange W hc₄).r = nodalShiftR W hc₄ := rfl

@[simp] theorem nodalShiftVarChange_s (hc₄ : IsUnit W.c₄) :
    (nodalShiftVarChange W hc₄).s = 0 := rfl

@[simp] theorem nodalShiftVarChange_t (hc₄ : IsUnit W.c₄) :
    (nodalShiftVarChange W hc₄).t = nodalShiftT W hc₄ := rfl

/-- The Weierstrass curve obtained by translating the nodal locus to `(0, 0)`. -/
@[expose] def nodalShiftCurve (hc₄ : IsUnit W.c₄) : WeierstrassCurve R :=
  nodalShiftVarChange W hc₄ • W

theorem nodalShiftCurve_eq_smul (hc₄ : IsUnit W.c₄) :
    nodalShiftCurve W hc₄ = nodalShiftVarChange W hc₄ • W := rfl

/-- `a₁` is preserved by the canonical nodal shift. -/
@[simp] theorem nodalShiftCurve_a₁ (hc₄ : IsUnit W.c₄) : (nodalShiftCurve W hc₄).a₁ = W.a₁ := by
  simp [nodalShiftCurve, nodalShiftVarChange, variableChange_a₁]

/-- `c₄` is preserved by the canonical nodal shift. -/
@[simp] theorem nodalShiftCurve_c₄ (hc₄ : IsUnit W.c₄) : (nodalShiftCurve W hc₄).c₄ = W.c₄ := by
  simp [nodalShiftCurve, nodalShiftVarChange, variableChange_c₄]

/-- `c₆` is preserved by the canonical nodal shift. -/
@[simp] theorem nodalShiftCurve_c₆ (hc₄ : IsUnit W.c₄) : (nodalShiftCurve W hc₄).c₆ = W.c₆ := by
  simp [nodalShiftCurve, nodalShiftVarChange, variableChange_c₆]

/-- `Δ` is preserved by the canonical nodal shift. -/
@[simp] theorem nodalShiftCurve_Δ (hc₄ : IsUnit W.c₄) : (nodalShiftCurve W hc₄).Δ = W.Δ := by
  simp [nodalShiftCurve, nodalShiftVarChange, variableChange_Δ]

/-- Universal identity: `a₃ = 0` identically after the canonical nodal shift. -/
theorem nodalShiftCurve_a₃ (hc₄ : IsUnit W.c₄) : (nodalShiftCurve W hc₄).a₃ = 0 := by
  have hinv : (↑hc₄.unit⁻¹ : R) * W.c₄ = 1 := by simp
  have hnum : W.a₃ * W.c₄ + (18 * W.b₆ - W.b₂ * W.b₄) * W.a₁ +
      2 * (W.a₁ ^ 3 * W.a₄ - 2 * W.a₁ ^ 2 * W.a₂ * W.a₃ + 4 * W.a₁ * W.a₂ * W.a₄ -
        8 * W.a₂ ^ 2 * W.a₃ + 3 * W.a₁ * W.a₃ ^ 2 + 24 * W.a₃ * W.a₄ - 36 * W.a₁ * W.a₆) = 0 := by
    simp only [c₄, b₂, b₄, b₆]; ring
  simp only [nodalShiftCurve, nodalShiftVarChange, variableChange_a₃, Units.val_one, one_pow,
    inv_one, one_mul, nodalShiftR, nodalShiftT]
  linear_combination (↑hc₄.unit⁻¹ : R) * hnum - W.a₃ * hinv

/-- Universal identity: `a₄ = -36 · c₄⁻² · W.Δ` identically after the canonical nodal shift. -/
theorem nodalShiftCurve_a₄ (hc₄ : IsUnit W.c₄) :
    (nodalShiftCurve W hc₄).a₄ = -36 * (↑hc₄.unit⁻¹ : R) ^ 2 * W.Δ := by
  have hinv : (↑hc₄.unit⁻¹ : R) * W.c₄ = 1 := by simp
  set u : R := ↑hc₄.unit⁻¹; set rN : R := 18 * W.b₆ - W.b₂ * W.b₄
  set tN : R := W.a₁ ^ 3 * W.a₄ - 2 * W.a₁ ^ 2 * W.a₂ * W.a₃ + 4 * W.a₁ * W.a₂ * W.a₄ -
    8 * W.a₂ ^ 2 * W.a₃ + 3 * W.a₁ * W.a₃ ^ 2 + 24 * W.a₃ * W.a₄ - 36 * W.a₁ * W.a₆
  have hu2 : u ^ 2 * W.c₄ ^ 2 = 1 := by linear_combination (u * W.c₄ + 1) * hinv
  have hnum : W.a₄ * W.c₄ ^ 2 + 2 * rN * W.a₂ * W.c₄ - tN * W.a₁ * W.c₄ + 3 * rN ^ 2 =
      -36 * W.Δ := by simp only [rN, tN, c₄, Δ, b₂, b₄, b₆, b₈]; ring
  simp only [nodalShiftCurve, nodalShiftVarChange, variableChange_a₄, Units.val_one, one_pow,
    inv_one, one_mul, zero_mul, mul_zero, sub_zero, add_zero, nodalShiftR, nodalShiftT]
  change W.a₄ + 2 * (u * rN) * W.a₂ - (u * tN) * W.a₁ + 3 * (u * rN) ^ 2 = -36 * u ^ 2 * W.Δ
  linear_combination u ^ 2 * hnum - W.a₄ * hu2 - (2 * u * rN * W.a₂ - u * tN * W.a₁) * hinv

/-- Universal identity: `a₆ = c₄⁻³ · W.c₆ · W.Δ` identically after the canonical nodal shift. -/
theorem nodalShiftCurve_a₆ (hc₄ : IsUnit W.c₄) :
    (nodalShiftCurve W hc₄).a₆ = (↑hc₄.unit⁻¹ : R) ^ 3 * W.c₆ * W.Δ := by
  have hinv : (↑hc₄.unit⁻¹ : R) * W.c₄ = 1 := by simp
  set u : R := ↑hc₄.unit⁻¹; set rN : R := 18 * W.b₆ - W.b₂ * W.b₄
  set tN : R := W.a₁ ^ 3 * W.a₄ - 2 * W.a₁ ^ 2 * W.a₂ * W.a₃ + 4 * W.a₁ * W.a₂ * W.a₄ -
    8 * W.a₂ ^ 2 * W.a₃ + 3 * W.a₁ * W.a₃ ^ 2 + 24 * W.a₃ * W.a₄ - 36 * W.a₁ * W.a₆
  have hu2 : u ^ 2 * W.c₄ ^ 2 = 1 := by linear_combination (u * W.c₄ + 1) * hinv
  have hu3 : u ^ 3 * W.c₄ ^ 3 = 1 := by
    linear_combination (u ^ 2 * W.c₄ ^ 2 + u * W.c₄ + 1) * hinv
  have hnum : W.a₆ * W.c₄ ^ 3 + rN * W.a₄ * W.c₄ ^ 2 + rN ^ 2 * W.a₂ * W.c₄ + rN ^ 3 -
      tN * W.a₃ * W.c₄ ^ 2 - tN ^ 2 * W.c₄ - rN * tN * W.a₁ * W.c₄ = W.c₆ * W.Δ := by
    simp only [rN, tN, c₄, c₆, Δ, b₂, b₄, b₆, b₈]; ring
  simp only [nodalShiftCurve, nodalShiftVarChange, variableChange_a₆, Units.val_one, one_pow,
    inv_one, one_mul, nodalShiftR, nodalShiftT]
  change W.a₆ + (u * rN) * W.a₄ + (u * rN) ^ 2 * W.a₂ + (u * rN) ^ 3 -
      (u * tN) * W.a₃ - (u * tN) ^ 2 - (u * rN) * (u * tN) * W.a₁ = u ^ 3 * W.c₆ * W.Δ
  linear_combination u ^ 3 * hnum - W.a₆ * hu3 - (u * rN * W.a₄ - u * tN * W.a₃) * hu2 -
    (u ^ 2 * rN ^ 2 * W.a₂ - u ^ 2 * tN ^ 2 - u ^ 2 * rN * tN * W.a₁) * hinv

/-- Universal discriminant relation `c₆² = c₄³ - 1728 Δ`. -/
theorem c₆_sq_eq_c₄_cube_sub_Δ : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by
  simp only [c₄, c₆, Δ, b₂, b₄, b₆, b₈]; ring

/-- Universal `b₂²` relation for `nodalShiftCurve W hc₄`:
`(nodalShiftCurve W hc₄).b₂² = W.c₄ - 1728 · c₄⁻² · W.Δ`. -/
theorem nodalShiftCurve_b₂_sq (hc₄ : IsUnit W.c₄) :
    (nodalShiftCurve W hc₄).b₂ ^ 2 = W.c₄ - 1728 * (↑hc₄.unit⁻¹ : R) ^ 2 * W.Δ := by
  have hc4eq := nodalShiftCurve_c₄ W hc₄
  have hb4 : (nodalShiftCurve W hc₄).b₄ = -72 * (↑hc₄.unit⁻¹ : R) ^ 2 * W.Δ := by
    simp only [b₄, nodalShiftCurve_a₃ W hc₄, nodalShiftCurve_a₄ W hc₄, mul_zero, add_zero]; ring
  rw [c₄, hb4] at hc4eq; linear_combination hc4eq

/-- Universal Jacobian identities in `R[x, y]` for a Weierstrass curve with `a₃ = a₄ = a₆ = 0`:
both `b₂² · x` and `b₂² · y` belong to the ideal `(F, F_x, F_y)`. -/
theorem b₂_sq_mul_X_and_Y_mem_jacobian {a₁ a₂ : R} (x y : R) :
    let F := y ^ 2 + a₁ * x * y - x ^ 3 - a₂ * x ^ 2
    let Fx := a₁ * y - 3 * x ^ 2 - 2 * a₂ * x
    let Fy := 2 * y + a₁ * x
    let b₂ := a₁ ^ 2 + 4 * a₂
    b₂ ^ 2 * x =
      b₂ * (a₁ * Fy - 2 * Fx) + 6 * (12 * F - 3 * Fy ^ 2 + 2 * x * (a₁ * Fy - 2 * Fx)) ∧
    b₂ ^ 2 * y =
      b₂ * (2 * a₂ * Fy + a₁ * Fx) -
        3 * a₁ * (12 * F - 3 * Fy ^ 2 + 2 * x * (a₁ * Fy - 2 * Fx)) := by
  dsimp only
  constructor <;> ring

/-- **Nodal branch-exchange identity for `[-1]`**: when `T² + a₁ T - a₂ = (T - α)(T - β)`
(so `α + β = -a₁`), the fiberwise negation `(x, y) ↦ (x, -y - a₁ x)` exchanges the two nodal
tangent linear forms `y - α x` and `-(y - β x)` in all characteristics (including `2` and `3`). -/
theorem neg_exchanges_nodal_tangent_forms {a₁ α β : R} (hsum : α + β = -a₁) (x y : R) :
    (-y - a₁ * x) - α * x = -(y - β * x) ∧ (-y - a₁ * x) - β * x = -(y - α * x) := by
  constructor <;> linear_combination -x * hsum

end NodalShift

/-! ### 2. Flatness and Syntomicity of Arbitrary Projective Weierstrass Models -/

section FlatSyntomic

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- Dehomogenized cubic `y² + (a₁ x + a₃) y - (x³ + a₂ x² + a₄ x + a₆)` as a monic quadratic
in `y` over `R[x]`. -/
private def chartTwoPoly : R[X][X] :=
  Polynomial.X ^ 2 +
    Polynomial.C (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃) * Polynomial.X -
    Polynomial.C (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
      Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆)

private theorem monic_chartTwoPoly : (chartTwoPoly W).Monic := by unfold chartTwoPoly; monicity!

private theorem natDegree_chartTwoPoly [Nontrivial R] : (chartTwoPoly W).natDegree = 2 := by
  unfold chartTwoPoly; compute_degree!

private def chartOnePoly : R[X][X] :=
  Polynomial.X ^ 3 + Polynomial.C (Polynomial.C W.a₂ * Polynomial.X) * Polynomial.X ^ 2 +
    Polynomial.C (Polynomial.C W.a₄ * Polynomial.X ^ 2 - Polynomial.C W.a₁ * Polynomial.X) *
      Polynomial.X +
    Polynomial.C (Polynomial.C W.a₆ * Polynomial.X ^ 3 - Polynomial.C W.a₃ * Polynomial.X ^ 2 -
      Polynomial.X)

private theorem monic_chartOnePoly : (chartOnePoly W).Monic := by unfold chartOnePoly; monicity!

private theorem natDegree_chartOnePoly [Nontrivial R] : (chartOnePoly W).natDegree = 3 := by
  unfold chartOnePoly; compute_degree!

private def chartTwoFwd : W.toProjective.ChartRing 2 →ₐ[R] AdjoinRoot (chartTwoPoly W) :=
  let S := AdjoinRoot (chartTwoPoly W)
  let xS : S := AdjoinRoot.of (chartTwoPoly W) Polynomial.X
  let yS : S := AdjoinRoot.root (chartTwoPoly W)
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![xS, yS, 1]) fun p hp ↦ by
    have hC (r : R) : AdjoinRoot.of (chartTwoPoly W) (Polynomial.C r) = algebraMap R S r := by
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
    have hrelS : yS ^ 2 + algebraMap R S W.a₁ * xS * yS + algebraMap R S W.a₃ * yS -
        (xS ^ 3 + algebraMap R S W.a₂ * xS ^ 2 + algebraMap R S W.a₄ * xS +
          algebraMap R S W.a₆) = 0 := by
      have hr : AdjoinRoot.mk (chartTwoPoly W) (chartTwoPoly W) = 0 := AdjoinRoot.mk_self
      conv_lhs at hr => arg 2; unfold chartTwoPoly
      simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hC] at hr
      linear_combination hr
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩; fin_cases k
    · change MvPolynomial.aeval ![xS, yS, 1] (W.toProjective.chartRelation 2 0) = 0
      rw [WeierstrassCurve.Projective.chartRelation_zero]
      simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]; exact hrelS
    · change MvPolynomial.aeval ![xS, yS, 1] (W.toProjective.chartRelation 2 1) = 0
      rw [WeierstrassCurve.Projective.chartRelation_one]; simp

private theorem chartTwoFwd_mk (p : MvPolynomial (Fin 3) R) :
    chartTwoFwd W (Ideal.Quotient.mk _ p) = MvPolynomial.aeval
      ![AdjoinRoot.of (chartTwoPoly W) Polynomial.X, AdjoinRoot.root (chartTwoPoly W), 1] p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

private def chartTwoBwd : AdjoinRoot (chartTwoPoly W) →ₐ[R] W.toProjective.ChartRing 2 :=
  let mkC : MvPolynomial (Fin 3) R →ₐ[R] W.toProjective.ChartRing 2 := Ideal.Quotient.mkₐ R _
  AdjoinRoot.liftAlgHom (chartTwoPoly W) (Polynomial.aeval (mkC (MvPolynomial.X 0)))
    (mkC (MvPolynomial.X 1)) (by
      have hzC : mkC (MvPolynomial.X 2) = 1 := W.toProjective.chartRing_mk_X_self 2
      have hW0 : mkC W.toProjective.polynomial = 0 := by
        rw [← W.toProjective.chartRelation_zero 2]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
      have hCm (r : R) : mkC (MvPolynomial.C r) = algebraMap R (W.toProjective.ChartRing 2) r := rfl
      simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
        hzC, one_pow, mul_one, hCm] at hW0
      unfold chartTwoPoly
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe,
        map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; linear_combination hW0)

private def chartRingTwoEquivAdjoinRoot :
    W.toProjective.ChartRing 2 ≃ₐ[R] AdjoinRoot (chartTwoPoly W) := by
  have hbX : chartTwoBwd W (AdjoinRoot.of _ Polynomial.X) =
      Ideal.Quotient.mk _ (MvPolynomial.X 0) := by
    unfold chartTwoBwd; rw [AdjoinRoot.liftAlgHom_of]; simp
  have hbR : chartTwoBwd W (AdjoinRoot.root _) = Ideal.Quotient.mk _ (MvPolynomial.X 1) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom (chartTwoFwd W) (chartTwoBwd W) ?_ ?_
  · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
    · ext r
      · change chartTwoFwd W (chartTwoBwd W (algebraMap R _ r)) = algebraMap R _ r
        rw [AlgHom.commutes, AlgHom.commutes]
      · change chartTwoFwd W (chartTwoBwd W (AdjoinRoot.of _ Polynomial.X)) = _
        rw [hbX, chartTwoFwd_mk]; simp
    · change chartTwoFwd W (chartTwoBwd W (AdjoinRoot.root _)) = _; rw [hbR, chartTwoFwd_mk]; simp
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    change chartTwoBwd W (chartTwoFwd W (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.X i)
    rw [chartTwoFwd_mk]; fin_cases i
    · simpa only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero] using hbX
    · simpa only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        using hbR
    · simp only [Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_one]; exact (W.toProjective.chartRing_mk_X_self 2).symm

private def chartOneFwd : W.toProjective.ChartRing 1 →ₐ[R] AdjoinRoot (chartOnePoly W) :=
  let S := AdjoinRoot (chartOnePoly W)
  let zS : S := AdjoinRoot.of (chartOnePoly W) Polynomial.X
  let xS : S := AdjoinRoot.root (chartOnePoly W)
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![xS, 1, zS]) fun p hp ↦ by
    have hC (r : R) : AdjoinRoot.of (chartOnePoly W) (Polynomial.C r) = algebraMap R S r := by
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply, Polynomial.algebraMap_eq]
    have hrelS : zS + algebraMap R S W.a₁ * xS * zS + algebraMap R S W.a₃ * zS ^ 2 -
        (xS ^ 3 + algebraMap R S W.a₂ * xS ^ 2 * zS + algebraMap R S W.a₄ * xS * zS ^ 2 +
          algebraMap R S W.a₆ * zS ^ 3) = 0 := by
      have hr : AdjoinRoot.mk (chartOnePoly W) (chartOnePoly W) = 0 := AdjoinRoot.mk_self
      conv_lhs at hr => arg 2; unfold chartOnePoly
      simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hC] at hr
      linear_combination -hr
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩; fin_cases k
    · change MvPolynomial.aeval ![xS, 1, zS] (W.toProjective.chartRelation 1 0) = 0
      rw [WeierstrassCurve.Projective.chartRelation_zero]
      simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, mul_one]
      exact hrelS
    · change MvPolynomial.aeval ![xS, 1, zS] (W.toProjective.chartRelation 1 1) = 0
      rw [WeierstrassCurve.Projective.chartRelation_one]; simp

private theorem chartOneFwd_mk (p : MvPolynomial (Fin 3) R) :
    chartOneFwd W (Ideal.Quotient.mk _ p) = MvPolynomial.aeval
      ![AdjoinRoot.root (chartOnePoly W), 1, AdjoinRoot.of (chartOnePoly W) Polynomial.X] p :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

private def chartOneBwd : AdjoinRoot (chartOnePoly W) →ₐ[R] W.toProjective.ChartRing 1 :=
  let mkC : MvPolynomial (Fin 3) R →ₐ[R] W.toProjective.ChartRing 1 := Ideal.Quotient.mkₐ R _
  AdjoinRoot.liftAlgHom (chartOnePoly W) (Polynomial.aeval (mkC (MvPolynomial.X 2)))
    (mkC (MvPolynomial.X 0)) (by
      have hyC : mkC (MvPolynomial.X 1) = 1 := W.toProjective.chartRing_mk_X_self 1
      have hW0 : mkC W.toProjective.polynomial = 0 := by
        rw [← W.toProjective.chartRelation_zero 1]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
      have hCm (r : R) : mkC (MvPolynomial.C r) = algebraMap R (W.toProjective.ChartRing 1) r := rfl
      simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
        hyC, one_pow, one_mul, mul_one, hCm] at hW0
      unfold chartOnePoly
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.coe_coe,
        map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination -hW0)

private def chartRingOneEquivAdjoinRoot :
    W.toProjective.ChartRing 1 ≃ₐ[R] AdjoinRoot (chartOnePoly W) := by
  have hbZ : chartOneBwd W (AdjoinRoot.of _ Polynomial.X) =
      Ideal.Quotient.mk _ (MvPolynomial.X 2) := by
    unfold chartOneBwd; rw [AdjoinRoot.liftAlgHom_of]; simp
  have hbR : chartOneBwd W (AdjoinRoot.root _) = Ideal.Quotient.mk _ (MvPolynomial.X 0) :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom (chartOneFwd W) (chartOneBwd W) ?_ ?_
  · apply AlgHom.toRingHom_injective; apply AdjoinRoot.ringHom_ext
    · ext r
      · change chartOneFwd W (chartOneBwd W (algebraMap R _ r)) = algebraMap R _ r
        rw [AlgHom.commutes, AlgHom.commutes]
      · change chartOneFwd W (chartOneBwd W (AdjoinRoot.of _ Polynomial.X)) = _
        rw [hbZ, chartOneFwd_mk]; simp
    · change chartOneFwd W (chartOneBwd W (AdjoinRoot.root _)) = _; rw [hbR, chartOneFwd_mk]; simp
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    change chartOneBwd W (chartOneFwd W (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.X i)
    rw [chartOneFwd_mk]; fin_cases i
    · simpa only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero] using hbR
    · simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_one]; exact (W.toProjective.chartRing_mk_X_self 1).symm
    · simpa only [Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] using hbZ

/-- Helper: `AdjoinRoot f` of a monic polynomial `f : R[X][X]` is free over `R`, hence flat. -/
private theorem moduleFree_adjoinRoot_of_monic {f : R[X][X]} (hf : f.Monic) :
    Module.Free R (AdjoinRoot f) :=
  have _ := hf.free_adjoinRoot
  Module.Free.trans (S := R[X])

private theorem ringKrullDim_adjoinRoot_field {K : Type*} [Field K] {f : K[X][X]}
    (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    ringKrullDim (AdjoinRoot f) = 1 := by
  have _ := hf.free_adjoinRoot
  have _ := hf.finite_adjoinRoot
  have _ : Nontrivial (AdjoinRoot f) :=
    (AdjoinRoot.nontrivial_iff_of_monic hf).2 (by rwa [← natDegree_pos_iff_degree_pos])
  rw [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := K[X]),
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

/-- Base change of a projective Weierstrass chart ring along `R → S`:
`S ⊗[R] W.toProjective.ChartRing i ≃ₐ[S] (W.map (algebraMap R S)).toProjective.ChartRing i`. -/
private def tensorChartRingEquiv {S : Type*} [CommRing S] [Algebra R S] (i : Fin 3) :
    S ⊗[R] W.toProjective.ChartRing i ≃ₐ[S]
      (W.map (algebraMap R S)).toProjective.ChartRing i := by
  let WS := W.map (algebraMap R S)
  let mkS : MvPolynomial (Fin 3) S →ₐ[S] WS.toProjective.ChartRing i := Ideal.Quotient.mkₐ S _
  have hmap (k : Fin 2) : MvPolynomial.map (algebraMap R S) (W.toProjective.chartRelation i k) =
      WS.toProjective.chartRelation i k := by
    fin_cases k
    · simp [WeierstrassCurve.Projective.chartRelation_zero,
        WeierstrassCurve.Projective.map_polynomial, WS]
    · simp [WeierstrassCurve.Projective.chartRelation_one]
  let toWS : W.toProjective.ChartRing i →ₐ[R] WS.toProjective.ChartRing i :=
    Ideal.Quotient.liftₐ _
      ((mkS.restrictScalars R).comp (MvPolynomial.mapAlgHom (Algebra.ofId R S))) fun p hp ↦ by
        refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩
        change mkS (MvPolynomial.map (algebraMap R S) (W.toProjective.chartRelation i k)) = 0
        rw [hmap k]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
  let fwd : S ⊗[R] W.toProjective.ChartRing i →ₐ[S] WS.toProjective.ChartRing i :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) toWS fun _ _ ↦ Commute.all _ _
  let bwd : WS.toProjective.ChartRing i →ₐ[S] S ⊗[R] W.toProjective.ChartRing i :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun j ↦
        (1 : S) ⊗ₜ[R] (Ideal.Quotient.mk _ (MvPolynomial.X j) : W.toProjective.ChartRing i))
      fun p hp ↦ by
        refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩
        change MvPolynomial.aeval (fun j ↦ (1 : S) ⊗ₜ[R]
            (Ideal.Quotient.mk _ (MvPolynomial.X j) : W.toProjective.ChartRing i))
            (WS.toProjective.chartRelation i k) = 0
        rw [← hmap k, MvPolynomial.aeval_map_algebraMap]
        have hinc : MvPolynomial.aeval (R := R) (fun j ↦ (1 : S) ⊗ₜ[R]
            (Ideal.Quotient.mk _ (MvPolynomial.X j) : W.toProjective.ChartRing i)) =
            (Algebra.TensorProduct.includeRight (R := R) (A := S)
              (B := W.toProjective.ChartRing i)).comp (Ideal.Quotient.mkₐ R _) :=
          MvPolynomial.algHom_ext fun j ↦ by simp
        rw [hinc, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        have h0 : (Ideal.Quotient.mk _ (W.toProjective.chartRelation i k) :
            W.toProjective.ChartRing i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
        rw [h0, map_zero]
  have hbwdX (j : Fin 3) : bwd (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      (1 : S) ⊗ₜ[R] (Ideal.Quotient.mk _ (MvPolynomial.X j) : W.toProjective.ChartRing i) :=
    (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (MvPolynomial.aeval_X _ j)
  have htoWSX (j : Fin 3) : toWS (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      (Ideal.Quotient.mk _ (MvPolynomial.X j) : WS.toProjective.ChartRing i) := by
    change mkS (MvPolynomial.map (algebraMap R S) (MvPolynomial.X j)) = _; simp [mkS]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · refine Ideal.Quotient.algHom_ext S (MvPolynomial.algHom_ext fun j ↦ ?_)
    change fwd (bwd (Ideal.Quotient.mk _ (MvPolynomial.X j))) =
      Ideal.Quotient.mk _ (MvPolynomial.X j)
    rw [hbwdX j]
    change Algebra.TensorProduct.lift (Algebra.ofId S _) toWS _ _ = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, htoWSX j]
  · refine Algebra.TensorProduct.ext' fun s c ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    induction p using MvPolynomial.induction_on with
    | C r =>
      have hC : (Ideal.Quotient.mk _ (MvPolynomial.C r) : W.toProjective.ChartRing i) =
          algebraMap R _ r := rfl
      rw [AlgHom.comp_apply, AlgHom.id_apply, hC]
      have h1 : s ⊗ₜ[R] algebraMap R (W.toProjective.ChartRing i) r =
          (s * algebraMap R S r) ⊗ₜ[R] (1 : W.toProjective.ChartRing i) := by
        rw [← mul_one (algebraMap R (W.toProjective.ChartRing i) r), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm (algebraMap R S r)]
      rw [h1]
      change bwd (Algebra.TensorProduct.lift (Algebra.ofId S _) toWS _
        ((s * algebraMap R S r) ⊗ₜ[R] (1 : W.toProjective.ChartRing i))) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.ofId_apply, bwd.commutes]
      rfl
    | add p₁ p₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
    | mul_X p j hp =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul] at hp ⊢
      let mkP : W.toProjective.ChartRing i := Ideal.Quotient.mk _ p
      let mkX : W.toProjective.ChartRing i := Ideal.Quotient.mk _ (MvPolynomial.X j)
      have hm : s ⊗ₜ[R] (mkP * mkX) = (s ⊗ₜ[R] mkP) * ((1 : S) ⊗ₜ[R] mkX) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm, map_mul, map_mul, hp]; congr 1
      change bwd (Algebra.TensorProduct.lift (Algebra.ofId S _) toWS _ _) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, htoWSX j, hbwdX j]

/-- Chart `D₊(Z)` of any Weierstrass curve `W` is standard syntomic of relative dimension `1`. -/
theorem isStandardSyntomicOfRelativeDimension_chartRing_two :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R (W.toProjective.ChartRing 2) := by
  have _ := moduleFree_adjoinRoot_of_monic (monic_chartTwoPoly W)
  have _ : Module.Free R (W.toProjective.ChartRing 2) :=
    Module.Free.of_equiv (chartRingTwoEquivAdjoinRoot W).symm.toLinearEquiv
  refine (_root_.Algebra.Presentation.naive : _root_.Algebra.Presentation R
    (W.toProjective.ChartRing 2) (Fin 3) (Fin 2)).isStandardSyntomicOfRelativeDimension
    (by simp) fun p _ _ ↦ ?_
  rw [ringKrullDim_eq_of_ringEquiv ((tensorChartRingEquiv W (S := p.ResidueField) 2).trans
    (chartRingTwoEquivAdjoinRoot (W.map (algebraMap R p.ResidueField)))).toRingEquiv]
  exact ringKrullDim_adjoinRoot_field (monic_chartTwoPoly _)
    (by rw [natDegree_chartTwoPoly]; norm_num)

/-- Chart `D₊(Y)` of any Weierstrass curve `W` is standard syntomic of relative dimension `1`. -/
theorem isStandardSyntomicOfRelativeDimension_chartRing_one :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R (W.toProjective.ChartRing 1) := by
  have _ := moduleFree_adjoinRoot_of_monic (monic_chartOnePoly W)
  have _ : Module.Free R (W.toProjective.ChartRing 1) :=
    Module.Free.of_equiv (chartRingOneEquivAdjoinRoot W).symm.toLinearEquiv
  refine (_root_.Algebra.Presentation.naive : _root_.Algebra.Presentation R
    (W.toProjective.ChartRing 1) (Fin 3) (Fin 2)).isStandardSyntomicOfRelativeDimension
    (by simp) fun p _ _ ↦ ?_
  rw [ringKrullDim_eq_of_ringEquiv
    ((tensorChartRingEquiv W (S := p.ResidueField) 1).trans
      (chartRingOneEquivAdjoinRoot (W.map (algebraMap R p.ResidueField)))).toRingEquiv]
  exact ringKrullDim_adjoinRoot_field (monic_chartOnePoly _)
    (by rw [natDegree_chartOnePoly]; norm_num)

/-- The two standard affine charts `D₊(Y)` and `D₊(Z)` cover the entire projective Weierstrass
model `W.projModel`, because `X³ ∈ (Y, Z)` in the homogeneous coordinate ring. -/
theorem opensRange_chartι_one_sup_two :
    (W.chartι 1).opensRange ⊔ (W.chartι 2).opensRange = ⊤ := by
  refine top_le_iff.mp fun y _ ↦ ?_
  obtain ⟨i, x, rfl⟩ := W.exists_mem_range_chartι y
  fin_cases i
  · by_contra hnot
    rw [TopologicalSpace.Opens.mem_sup, not_or] at hnot
    have hZ : W.toProjective.coord 2 ∈ (W.chartι 0 x).asHomogeneousIdeal :=
      by_contra fun h ↦ hnot.2 (by rw [W.opensRange_chartι 2]; exact h)
    have hX : W.toProjective.coord 0 ∉ (W.chartι 0 x).asHomogeneousIdeal := by
      have h0 : W.chartι 0 x ∈ (W.chartι 0).opensRange := ⟨x, rfl⟩
      rwa [W.opensRange_chartι 0] at h0
    let P := (W.chartι 0 x).asHomogeneousIdeal.toIdeal
    have heq : (W.toProjective.coord 0) ^ 3 =
        (W.toProjective.coord 1 ^ 2 +
          algebraMap R _ W.a₁ * W.toProjective.coord 0 * W.toProjective.coord 1 +
          algebraMap R _ W.a₃ * W.toProjective.coord 1 * W.toProjective.coord 2 -
          algebraMap R _ W.a₂ * W.toProjective.coord 0 ^ 2 -
          algebraMap R _ W.a₄ * W.toProjective.coord 0 * W.toProjective.coord 2 -
          algebraMap R _ W.a₆ * W.toProjective.coord 2 ^ 2) * W.toProjective.coord 2 := by
      have hW0 := W.toProjective.equation_coord
      rw [WeierstrassCurve.Projective.equation_iff] at hW0
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at hW0
      linear_combination -hW0
    exact hX ((W.chartι 0 x).isPrime.mem_of_pow_mem 3 (heq ▸ P.mul_mem_left _ hZ))
  · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inl ⟨x, rfl⟩)
  · exact TopologicalSpace.Opens.mem_sup.mpr (Or.inr ⟨x, rfl⟩)

private lemma syntomicOfRelativeDimension_one_chartSpec (i : Fin 3)
    (hi : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R
      (W.toProjective.ChartRing i)) :
    SyntomicOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (W.toProjective.ChartRing i)))) := by
  refine ⟨fun _ ↦ ⟨⟨⊤, isAffineOpen_top _⟩, ⟨⊤, isAffineOpen_top _⟩, trivial, by simp, ?_⟩⟩
  have hstd := TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr hi
  have hEq : (Spec.map (CommRingCat.ofHom (algebraMap R (W.toProjective.ChartRing i)))).appLE
        ⊤ ⊤ (by simp) = (Scheme.ΓSpecIso (.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (W.toProjective.ChartRing i)) ≫
        (Scheme.ΓSpecIso (.of (W.toProjective.ChartRing i))).inv := by
    change (Spec.map _).appTop = _
    rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hEq, CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_assoc]
  exact (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 1).right _
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    ((TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 1).left _
      (Scheme.ΓSpecIso (.of (W.toProjective.ChartRing i))).symm.commRingCatIsoToRingEquiv hstd)

/-- Every projective Weierstrass model `W.projModel ⟶ Spec R` is syntomic of relative dimension
`1`, with no ellipticity or characteristic hypothesis on `W` or `R`. -/
instance syntomicOfRelativeDimension_one_projModelOver :
    SyntomicOfRelativeDimension 1 W.projModelOver := by
  let U1 : W.projModel.Opens := (W.chartι 1).opensRange
  let U2 : W.projModel.Opens := (W.chartι 2).opensRange
  have hopen (i : Fin 3) (hi : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R
      (W.toProjective.ChartRing i)) :
      SyntomicOfRelativeDimension 1 ((W.chartι i).opensRange.ι ≫ W.projModelOver) := by
    let e := IsOpenImmersion.isoOfRangeEq (W.chartι i) (W.chartι i).opensRange.ι
      (by rw [Scheme.Opens.range_ι]; rfl)
    have hEq : (W.chartι i).opensRange.ι ≫ W.projModelOver =
        e.inv ≫ (W.chartι i ≫ W.projModelOver) := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_inv_fac]
    rw [hEq, W.chartι_projModelOver i]
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @SyntomicOfRelativeDimension 1)
      e.inv _).mpr (syntomicOfRelativeDimension_one_chartSpec W i hi)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SyntomicOfRelativeDimension 1)
    (fun b : Bool ↦ cond b U2 U1)
    (by rw [iSup_bool_eq, sup_comm]; exact opensRange_chartι_one_sup_two W) fun b ↦ ?_
  cases b
  · exact hopen 1 (isStandardSyntomicOfRelativeDimension_chartRing_one W)
  · exact hopen 2 (isStandardSyntomicOfRelativeDimension_chartRing_two W)

/-- Every projective Weierstrass model `W.projModel ⟶ Spec R` is flat. -/
instance flat_projModelOver : Flat W.projModelOver :=
  SyntomicOfRelativeDimension.flat 1 W.projModelOver

/-- Every projective Weierstrass model `W.projModel ⟶ Spec R` is locally of finite presentation. -/
instance locallyOfFinitePresentation_projModelOver :
    LocallyOfFinitePresentation W.projModelOver :=
  SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 W.projModelOver

/-- Every projective Weierstrass model `W.projModel ⟶ Spec R` has pure relative dimension `1`. -/
instance pureRelativeDimension_one_projModelOver :
    PureRelativeDimension 1 W.projModelOver :=
  PureRelativeDimension.of_syntomicOfRelativeDimension W.projModelOver

/-- `Over`-form syntomicity instance for `W.projModel ↘ Spec (.of R)`. -/
instance syntomicOfRelativeDimension_one_over_projModel :
    SyntomicOfRelativeDimension 1 (W.projModel ↘ Spec (.of R)) :=
  W.over_projModel.symm ▸ syntomicOfRelativeDimension_one_projModelOver W

/-- `Over`-form flatness instance for `W.projModel ↘ Spec (.of R)`. -/
instance flat_over_projModel : Flat (W.projModel ↘ Spec (.of R)) :=
  W.over_projModel.symm ▸ flat_projModelOver W

/-- `Over`-form finite-presentation instance for `W.projModel ↘ Spec (.of R)`. -/
instance locallyOfFinitePresentation_over_projModel :
    LocallyOfFinitePresentation (W.projModel ↘ Spec (.of R)) :=
  W.over_projModel.symm ▸ locallyOfFinitePresentation_projModelOver W

/-- `Over`-form pure relative dimension `1` instance for `W.projModel ↘ Spec (.of R)`. -/
instance pureRelativeDimension_one_over_projModel :
    PureRelativeDimension 1 (W.projModel ↘ Spec (.of R)) :=
  W.over_projModel.symm ▸ pureRelativeDimension_one_projModelOver W
end FlatSyntomic

/-! ### 3. Plane-Curve Fitting Ideal, Nodality, and Exact Singular Subscheme -/

section NodalSingularLocus

variable {R : Type u} [CommRing R]

/-- Coordinate ring `R[x, y] ⧸ (F)` of a plane curve over `R`. -/
private abbrev PlaneQuot (F : MvPolynomial (Fin 2) R) : Type u :=
  MvPolynomial (Fin 2) R ⧸ Ideal.span {F}

/-- **Preimage of the first Fitting ideal of a plane curve `R[x, y] ⧸ (F)`**:
the preimage of `Fitt₁(Ω[(R[x, y] ⧸ (F))⁄R])` in `R[x, y]` is `(F, ∂F/∂x, ∂F/∂y)`. -/
theorem comap_fittingIdeal_one_planeQuot (F : MvPolynomial (Fin 2) R) :
    (fittingIdeal (MvPolynomial (Fin 2) R ⧸ Ideal.span {F})
        (KaehlerDifferential R (MvPolynomial (Fin 2) R ⧸ Ideal.span {F})) 1).comap
        (Ideal.Quotient.mk (Ideal.span {F})) =
      Ideal.span {F, pderiv 0 F, pderiv 1 F} := by
  have h := TauCeti.comap_fittingIdeal_kaehlerDifferential_quotient_span_singleton (K := R)
    F (KaehlerDifferential.mvPolynomialBasis R (Fin 2))
  simp only [Fintype.card_fin, Nat.reduceSub] at h
  rw [h]; congr 1; ext g
  simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff, Module.Basis.coord_apply,
    KaehlerDifferential.mvPolynomialBasis_repr_apply, Fin.exists_fin_two, eq_comm]

/-- The dehomogenized affine Weierstrass polynomial `y² + a₁ x y + a₃ y - (x³ + a₂ x² + a₄ x + a₆)`
in `MvPolynomial (Fin 2) R`. -/
@[expose] def weierstrassAffinePoly (W : WeierstrassCurve R) : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.C W.a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C W.a₃ * MvPolynomial.X 1 - (MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C W.a₂ * MvPolynomial.X 0 ^ 2 + MvPolynomial.C W.a₄ * MvPolynomial.X 0 +
      MvPolynomial.C W.a₆)

theorem weierstrassAffinePoly_def (W : WeierstrassCurve R) :
    weierstrassAffinePoly W =
      MvPolynomial.X 1 ^ 2 + MvPolynomial.C W.a₁ * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C W.a₃ * MvPolynomial.X 1 - (MvPolynomial.X 0 ^ 3 +
          MvPolynomial.C W.a₂ * MvPolynomial.X 0 ^ 2 + MvPolynomial.C W.a₄ * MvPolynomial.X 0 +
          MvPolynomial.C W.a₆) := rfl

theorem pderiv_zero_weierstrassAffinePoly (W : WeierstrassCurve R) :
    pderiv 0 (weierstrassAffinePoly W) = MvPolynomial.C W.a₁ * MvPolynomial.X 1 -
      (3 * MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.C W.a₂ * MvPolynomial.X 0 +
        MvPolynomial.C W.a₄) := by
  unfold weierstrassAffinePoly
  simp only [map_sub, map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; ring

theorem pderiv_one_weierstrassAffinePoly (W : WeierstrassCurve R) :
    pderiv 1 (weierstrassAffinePoly W) =
      2 * MvPolynomial.X 1 + MvPolynomial.C W.a₁ * MvPolynomial.X 0 + MvPolynomial.C W.a₃ := by
  unfold weierstrassAffinePoly
  simp only [map_sub, map_add, pderiv_mul, pderiv_pow, pderiv_C, pderiv_X, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring

private def chartTwoToPlaneQuot (W : WeierstrassCurve R) :
    W.toProjective.ChartRing 2 →ₐ[R] PlaneQuot (weierstrassAffinePoly W) :=
  let mkP : MvPolynomial (Fin 2) R →ₐ[R] PlaneQuot (weierstrassAffinePoly W) :=
    Ideal.Quotient.mkₐ R _
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![mkP (MvPolynomial.X 0), mkP (MvPolynomial.X 1), 1])
    fun p hp ↦ by
      refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩; fin_cases k
      · change MvPolynomial.aeval ![mkP (MvPolynomial.X 0), mkP (MvPolynomial.X 1), 1]
          (W.toProjective.chartRelation 2 0) = 0
        rw [WeierstrassCurve.Projective.chartRelation_zero]
        have hF0 : mkP (weierstrassAffinePoly W) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        unfold weierstrassAffinePoly at hF0
        simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one] at hF0 ⊢
        exact hF0
      · change MvPolynomial.aeval ![mkP (MvPolynomial.X 0), mkP (MvPolynomial.X 1), 1]
          (W.toProjective.chartRelation 2 1) = 0
        rw [WeierstrassCurve.Projective.chartRelation_one]; simp

private def planeQuotToChartTwo (W : WeierstrassCurve R) :
    PlaneQuot (weierstrassAffinePoly W) →ₐ[R] W.toProjective.ChartRing 2 :=
  let mkC : MvPolynomial (Fin 3) R →ₐ[R] W.toProjective.ChartRing 2 := Ideal.Quotient.mkₐ R _
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![mkC (MvPolynomial.X 0), mkC (MvPolynomial.X 1)])
    fun p hp ↦ by
      refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ rfl
      change MvPolynomial.aeval ![mkC (MvPolynomial.X 0), mkC (MvPolynomial.X 1)]
        (weierstrassAffinePoly W) = 0
      have hzC : mkC (MvPolynomial.X 2) = 1 := W.toProjective.chartRing_mk_X_self 2
      have hW0 : mkC W.toProjective.polynomial = 0 := by
        rw [← W.toProjective.chartRelation_zero 2]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)
      unfold weierstrassAffinePoly
      simp only [WeierstrassCurve.Projective.polynomial, map_sub, map_add, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        hzC, one_pow, mul_one] at hW0 ⊢
      exact hW0

/-- Algebra isomorphism `W.toProjective.ChartRing 2 ≃ₐ[R] R[x, y] ⧸ (weierstrassAffinePoly W)`. -/
private def chartRingTwoEquivPlaneQuot (W : WeierstrassCurve R) :
    W.toProjective.ChartRing 2 ≃ₐ[R] PlaneQuot (weierstrassAffinePoly W) := by
  have hcp (p : MvPolynomial (Fin 3) R) : chartTwoToPlaneQuot W (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval ![Ideal.Quotient.mk (Ideal.span {weierstrassAffinePoly W})
          (MvPolynomial.X 0),
        Ideal.Quotient.mk (Ideal.span {weierstrassAffinePoly W}) (MvPolynomial.X 1), 1] p := rfl
  have hpc (p : MvPolynomial (Fin 2) R) : planeQuotToChartTwo W (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval ![Ideal.Quotient.mk
          (Ideal.span (Set.range (W.toProjective.chartRelation 2))) (MvPolynomial.X 0),
        Ideal.Quotient.mk
          (Ideal.span (Set.range (W.toProjective.chartRelation 2))) (MvPolynomial.X 1)] p := rfl
  refine AlgEquiv.ofAlgHom (chartTwoToPlaneQuot W) (planeQuotToChartTwo W) ?_ ?_
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    change chartTwoToPlaneQuot W (planeQuotToChartTwo W (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.X i)
    rw [hpc]; fin_cases i
    · simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]; rw [hcp]; simp
    · simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hcp]; simp
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ ?_)
    change planeQuotToChartTwo W (chartTwoToPlaneQuot W (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (MvPolynomial.X i)
    rw [hcp]; fin_cases i
    · simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]; rw [hpc]; simp
    · simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hpc]; simp
    · simp only [Fin.reduceFinMk, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_one]
      exact (W.toProjective.chartRing_mk_X_self 2).symm

/-- **Exact global Jacobian ideal on `D₊(Z)`**: for `W' = nodalShiftCurve W hc₄`, the ideal
generated by `F, ∂F/∂x, ∂F/∂y` in `R[x, y]` equals `(x, y, W.Δ)` globally over any commutative
ring `R` (including characteristics `2` and `3`). -/
theorem span_nodalShift_jacobian_eq_span_X_Y_Δ (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    let W' := nodalShiftCurve W hc₄
    let F := weierstrassAffinePoly W'
    Ideal.span {F, pderiv 0 F, pderiv 1 F} =
      Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C W.Δ} := by
  dsimp only
  set W' := nodalShiftCurve W hc₄
  set F := weierstrassAffinePoly W'
  set J : Ideal (MvPolynomial (Fin 2) R) := Ideal.span {F, pderiv 0 F, pderiv 1 F}
  set K : Ideal (MvPolynomial (Fin 2) R) :=
    Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C W.Δ}
  have ha3 : W'.a₃ = 0 := nodalShiftCurve_a₃ W hc₄
  have ha4 : W'.a₄ = -36 * (↑hc₄.unit⁻¹ : R) ^ 2 * W.Δ := nodalShiftCurve_a₄ W hc₄
  have ha6 : W'.a₆ = (↑hc₄.unit⁻¹ : R) ^ 3 * W.c₆ * W.Δ := nodalShiftCurve_a₆ W hc₄
  have hJK : J ≤ K := by
    refine Ideal.span_le.mpr ?_
    have hX0 : MvPolynomial.X 0 ∈ K := Ideal.subset_span (by simp)
    have hX1 : MvPolynomial.X 1 ∈ K := Ideal.subset_span (by simp)
    have hΔ : MvPolynomial.C W.Δ ∈ K := Ideal.subset_span (by simp)
    rintro g (rfl | rfl | rfl)
    · have hF : F = MvPolynomial.X 1 ^ 2 + MvPolynomial.C W'.a₁ * MvPolynomial.X 0 *
          MvPolynomial.X 1 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C W'.a₂ * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (-36 * (↑hc₄.unit⁻¹ : R) ^ 2) * MvPolynomial.C W.Δ * MvPolynomial.X 0 +
          MvPolynomial.C ((↑hc₄.unit⁻¹ : R) ^ 3 * W.c₆) * MvPolynomial.C W.Δ) := by
        simp only [F, weierstrassAffinePoly, ha3, ha4, ha6, map_zero, zero_mul, add_zero, map_mul]
      rw [hF]
      refine K.sub_mem (K.add_mem (K.pow_mem_of_mem hX1 2 (by norm_num)) (K.mul_mem_left _ hX1))
        (K.add_mem (K.add_mem (K.add_mem (K.pow_mem_of_mem hX0 3 (by norm_num))
          (K.mul_mem_left _ (K.pow_mem_of_mem hX0 2 (by norm_num))))
          (K.mul_mem_left _ hX0)) (K.mul_mem_left _ hΔ))
    · rw [pderiv_zero_weierstrassAffinePoly, ha4, map_mul]
      refine K.sub_mem (K.mul_mem_left _ hX1)
        (K.add_mem (K.add_mem (K.mul_mem_left _ (K.pow_mem_of_mem hX0 2 (by norm_num)))
          (K.mul_mem_left _ hX0)) (K.mul_mem_left _ hΔ))
    · rw [pderiv_one_weierstrassAffinePoly, ha3, map_zero, add_zero]
      exact K.add_mem (K.mul_mem_left _ hX1) (K.mul_mem_left _ hX0)
  refine le_antisymm hJK ?_
  by_contra hnot
  have hcol : J.colon K ≠ ⊤ := fun htop ↦ hnot fun x hx ↦ by
    have h1 : (1 : MvPolynomial (Fin 2) R) ∈ J.colon K := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon.mp h1 x hx
  obtain ⟨𝔪, h𝔪_max, hcol_le⟩ := Ideal.exists_le_maximal (J.colon K) hcol
  have _ : 𝔪.IsPrime := h𝔪_max.isPrime
  have hJ_le : J ≤ 𝔪 := fun x hx ↦ hcol_le (Submodule.mem_colon.mpr fun _ _ ↦ J.mul_mem_right _ hx)
  let k := 𝔪.ResidueField
  let φ : MvPolynomial (Fin 2) R →+* k := algebraMap (MvPolynomial (Fin 2) R) k
  let φR : R →+* k := φ.comp MvPolynomial.C
  have hφC (r : R) : φ (MvPolynomial.C r) = φR r := rfl
  have hF_zero : φ F = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hJ_le (Ideal.subset_span (by simp)))
  have hFx_zero : φ (pderiv 0 F) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hJ_le (Ideal.subset_span (by simp)))
  have hFy_zero : φ (pderiv 1 F) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr (hJ_le (Ideal.subset_span (by simp)))
  have hΔ_mem : MvPolynomial.C W.Δ ∈ 𝔪 := by
    by_contra hΔn
    have hΔk : φR W.Δ ≠ 0 := fun h0 ↦ hΔn (Ideal.algebraMap_residueField_eq_zero.mp h0)
    let Wk : WeierstrassCurve k := W'.map φR
    have hWkΔ : Wk.Δ ≠ 0 := by
      simpa [Wk, WeierstrassCurve.map_Δ, W', nodalShiftCurve_Δ] using hΔk
    have _ : Wk.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hWkΔ⟩
    have heq : Wk.toAffine.Equation (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [Wk, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
      have hF' := hF_zero
      simp only [F, weierstrassAffinePoly, map_sub, map_add, map_mul, map_pow, hφC] at hF'
      linear_combination hF'
    rcases ((WeierstrassCurve.Affine.equation_iff_nonsingular (W := Wk.toAffine)).mp heq).2 with
      hx0 | hy0
    · apply hx0; rw [WeierstrassCurve.Affine.evalEval_polynomialX]
      have hFx' := hFx_zero; rw [pderiv_zero_weierstrassAffinePoly] at hFx'
      simp only [Wk, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄,
        map_sub, map_add, map_mul, map_pow, map_ofNat, hφC] at hFx' ⊢
      linear_combination hFx'
    · apply hy0; rw [WeierstrassCurve.Affine.evalEval_polynomialY]
      have hFy' := hFy_zero; rw [pderiv_one_weierstrassAffinePoly] at hFy'
      simp only [Wk, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
        map_add, map_mul, map_ofNat, hφC] at hFy' ⊢
      linear_combination hFy'
  have hΔk0 : φR W.Δ = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hΔ_mem
  have hXY_mem : MvPolynomial.X 0 ∈ 𝔪 ∧ MvPolynomial.X 1 ∈ 𝔪 := by
    have hb2k : (φR W'.a₁ ^ 2 + 4 * φR W'.a₂) ^ 2 = φR W.c₄ := by
      have h := congrArg φR (nodalShiftCurve_b₂_sq W hc₄)
      simp only [b₂, map_pow, map_sub, map_add, map_mul, map_ofNat, hΔk0, mul_zero, sub_zero] at h
      exact h
    have hc4k : φR W.c₄ ≠ 0 := (hc₄.map φR).ne_zero
    have hjac := b₂_sq_mul_X_and_Y_mem_jacobian (a₁ := φR W'.a₁) (a₂ := φR W'.a₂)
      (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1))
    have hF0' : φ (MvPolynomial.X 1) ^ 2 + φR W'.a₁ * φ (MvPolynomial.X 0) * φ (MvPolynomial.X 1) -
        φ (MvPolynomial.X 0) ^ 3 - φR W'.a₂ * φ (MvPolynomial.X 0) ^ 2 = 0 := by
      have h1 := hF_zero
      simp only [F, weierstrassAffinePoly, ha3, ha4, ha6, map_sub, map_add, map_mul, map_pow,
        map_zero, zero_mul, add_zero, hφC, hΔk0, mul_zero] at h1
      linear_combination h1
    have hFx0' : φR W'.a₁ * φ (MvPolynomial.X 1) - 3 * φ (MvPolynomial.X 0) ^ 2 -
        2 * φR W'.a₂ * φ (MvPolynomial.X 0) = 0 := by
      have h1 := hFx_zero; rw [pderiv_zero_weierstrassAffinePoly, ha4] at h1
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, hφC, hΔk0, mul_zero, add_zero] at h1
      linear_combination h1
    have hFy0' : 2 * φ (MvPolynomial.X 1) + φR W'.a₁ * φ (MvPolynomial.X 0) = 0 := by
      have h1 := hFy_zero; rw [pderiv_one_weierstrassAffinePoly, ha3] at h1
      simp only [map_add, map_mul, map_zero, map_ofNat, add_zero, hφC] at h1; exact h1
    have hx0 : φR W.c₄ * φ (MvPolynomial.X 0) = 0 := by
      rw [← hb2k, hjac.1, hF0', hFx0', hFy0']; ring
    have hy0 : φR W.c₄ * φ (MvPolynomial.X 1) = 0 := by
      rw [← hb2k, hjac.2, hF0', hFx0', hFy0']; ring
    exact ⟨Ideal.algebraMap_residueField_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hc4k),
      Ideal.algebraMap_residueField_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left hc4k)⟩
  let A := Localization.AtPrime 𝔪
  let ι : MvPolynomial (Fin 2) R →+* A := algebraMap (MvPolynomial (Fin 2) R) A
  let ιR : R →+* A := ι.comp MvPolynomial.C
  have hιC (r : R) : ι (MvPolynomial.C r) = ιR r := rfl
  let JA : Ideal A := J.map ι
  have hmem_mA {z : MvPolynomial (Fin 2) R} (hz : z ∈ 𝔪) : ι z ∈ IsLocalRing.maximalIdeal A := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem ι hz
  have hxA : ι (MvPolynomial.X 0) ∈ IsLocalRing.maximalIdeal A := hmem_mA hXY_mem.1
  have hΔA : ιR W.Δ ∈ IsLocalRing.maximalIdeal A := hmem_mA hΔ_mem
  have hnot_mA {a : A} (ha : IsUnit a) : a ∉ IsLocalRing.maximalIdeal A :=
    fun h ↦ (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ h ha)
  have hisUnit {a : A} (ha : a ∉ IsLocalRing.maximalIdeal A) : IsUnit a :=
    by_contra fun hnu ↦ ha (IsLocalRing.le_maximalIdeal (Ideal.span_singleton_ne_top hnu)
      (Ideal.mem_span_singleton_self a))
  have hb2_unit : IsUnit (ιR W'.b₂) := hisUnit fun hm ↦ hnot_mA (hc₄.map ιR) <| by
    have hrel := congrArg ιR (nodalShiftCurve_b₂_sq W hc₄)
    simp only [map_pow, map_sub, map_mul, map_ofNat] at hrel
    have hs : ιR W.c₄ = ιR W'.b₂ ^ 2 + 1728 * ιR (↑hc₄.unit⁻¹ : R) ^ 2 * ιR W.Δ := by
      linear_combination -hrel
    rw [hs]; exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hm 2 (by norm_num))
      (Ideal.mul_mem_left _ _ hΔA)
  have hc6_unit : IsUnit (ιR W.c₆) := hisUnit fun hm ↦ hnot_mA ((hc₄.map ιR).pow 3) <| by
    have hrel := congrArg ιR (c₆_sq_eq_c₄_cube_sub_Δ W)
    simp only [map_pow, map_sub, map_mul, map_ofNat] at hrel
    have hs : ιR W.c₄ ^ 3 = ιR W.c₆ ^ 2 + 1728 * ιR W.Δ := by linear_combination -hrel
    rw [hs]; exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ hm 2 (by norm_num))
      (Ideal.mul_mem_left _ _ hΔA)
  have hFA : ι F ∈ JA := Ideal.mem_map_of_mem ι (Ideal.subset_span (by simp))
  have hFxA : ι (pderiv 0 F) ∈ JA := Ideal.mem_map_of_mem ι (Ideal.subset_span (by simp))
  have hFyA : ι (pderiv 1 F) ∈ JA := Ideal.mem_map_of_mem ι (Ideal.subset_span (by simp))
  set xA : A := ι (MvPolynomial.X 0); set yA : A := ι (MvPolynomial.X 1)
  set ΔA : A := ιR W.Δ; set uA : A := ιR (↑hc₄.unit⁻¹ : R)
  have hFxEq : ι (pderiv 0 F) = ιR W'.a₁ * yA -
      (3 * xA ^ 2 + 2 * ιR W'.a₂ * xA + (-36 * uA ^ 2 * ΔA)) := by
    have h1 := congrArg ι (pderiv_zero_weierstrassAffinePoly W'); rw [ha4] at h1
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg, hιC] at h1; exact h1
  have hFyEq : ι (pderiv 1 F) = 2 * yA + ιR W'.a₁ * xA := by
    have h2 := congrArg ι (pderiv_one_weierstrassAffinePoly W'); rw [ha3] at h2
    simp only [map_add, map_mul, map_ofNat, map_zero, add_zero, hιC] at h2; exact h2
  have hb2def : ιR W'.b₂ = ιR W'.a₁ ^ 2 + 4 * ιR W'.a₂ := by simp [b₂, ιR, map_ofNat]
  have hlin1 : (ιR W'.b₂ + 6 * xA) * xA =
      ιR W'.a₁ * ι (pderiv 1 F) - 2 * ι (pderiv 0 F) + 72 * uA ^ 2 * ΔA := by
    linear_combination -ιR W'.a₁ * hFyEq + 2 * hFxEq + xA * hb2def
  have hunit1 : IsUnit (ιR W'.b₂ + 6 * xA) := hisUnit fun hm ↦ hnot_mA hb2_unit <| by
    have hs : ιR W'.b₂ = (ιR W'.b₂ + 6 * xA) - 6 * xA := by ring
    rw [hs]; exact Ideal.sub_mem _ hm (Ideal.mul_mem_left _ _ hxA)
  have hx_decomp : ∃ j₁ ∈ JA, ∃ g₁ : A, xA = j₁ + g₁ * ΔA := by
    refine ⟨↑hunit1.unit⁻¹ * (ιR W'.a₁ * ι (pderiv 1 F) - 2 * ι (pderiv 0 F)),
      JA.mul_mem_left _ (JA.sub_mem (JA.mul_mem_left _ hFyA) (JA.mul_mem_left _ hFxA)),
      ↑hunit1.unit⁻¹ * (72 * uA ^ 2), ?_⟩
    have hu : (↑hunit1.unit⁻¹ : A) * (ιR W'.b₂ + 6 * xA) = 1 := by simp
    linear_combination (↑hunit1.unit⁻¹ : A) * hlin1 - xA * hu
  have hlin2 : ιR W'.b₂ * yA = 2 * ιR W'.a₂ * ι (pderiv 1 F) + ιR W'.a₁ * ι (pderiv 0 F) +
      3 * ιR W'.a₁ * xA ^ 2 - 36 * ιR W'.a₁ * uA ^ 2 * ΔA := by
    linear_combination -2 * ιR W'.a₂ * hFyEq - ιR W'.a₁ * hFxEq + yA * hb2def
  obtain ⟨j₁, hj₁, g₁, hxEq⟩ := hx_decomp
  have hy_decomp : ∃ j₂ ∈ JA, ∃ g₂ : A, yA = j₂ + g₂ * ΔA := by
    have hxsq : xA ^ 2 = (j₁ ^ 2 + 2 * j₁ * g₁ * ΔA) + (g₁ ^ 2 * ΔA) * ΔA := by rw [hxEq]; ring
    refine ⟨↑hb2_unit.unit⁻¹ * (2 * ιR W'.a₂ * ι (pderiv 1 F) + ιR W'.a₁ * ι (pderiv 0 F) +
        3 * ιR W'.a₁ * (j₁ ^ 2 + 2 * j₁ * g₁ * ΔA)),
      JA.mul_mem_left _ (JA.add_mem (JA.add_mem (JA.mul_mem_left _ hFyA)
        (JA.mul_mem_left _ hFxA)) (JA.mul_mem_left _ (JA.add_mem
        (JA.pow_mem_of_mem hj₁ 2 (by norm_num))
        (JA.mul_mem_right _ (JA.mul_mem_right _ (JA.mul_mem_left _ hj₁)))))),
      ↑hb2_unit.unit⁻¹ * (3 * ιR W'.a₁ * (g₁ ^ 2 * ΔA) - 36 * ιR W'.a₁ * uA ^ 2), ?_⟩
    have hu : (↑hb2_unit.unit⁻¹ : A) * ιR W'.b₂ = 1 := by simp
    linear_combination (↑hb2_unit.unit⁻¹ : A) * (hlin2 + 3 * ιR W'.a₁ * hxsq) - yA * hu
  obtain ⟨j₂, hj₂, g₂, hyEq⟩ := hy_decomp
  have hΔ_mem_JA : ΔA ∈ JA := by
    have hFexpr : ι F = yA ^ 2 + ιR W'.a₁ * xA * yA - xA ^ 3 - ιR W'.a₂ * xA ^ 2 +
        36 * uA ^ 2 * ΔA * xA - uA ^ 3 * ιR W.c₆ * ΔA := by
      have h1 : ι F = ι (weierstrassAffinePoly W') := rfl
      simp only [weierstrassAffinePoly, ha3, ha4, ha6, map_sub, map_add, map_mul, map_pow,
        map_zero, map_neg, map_ofNat, zero_mul, add_zero, hιC] at h1
      linear_combination h1
    set H : A := g₂ ^ 2 + ιR W'.a₁ * g₁ * g₂ - g₁ ^ 3 * ΔA - ιR W'.a₂ * g₁ ^ 2 + 36 * uA ^ 2 * g₁
    have hcoeff_mem : (uA ^ 3 * ιR W.c₆ - H * ΔA) * ΔA ∈ JA := by
      have hrem : (uA ^ 3 * ιR W.c₆ - H * ΔA) * ΔA =
          -ι F + ((j₂ + 2 * g₂ * ΔA) * j₂ + ιR W'.a₁ * ((j₂ + g₂ * ΔA) * j₁ + g₁ * ΔA * j₂) -
            (j₁ ^ 2 + 3 * j₁ * g₁ * ΔA + 3 * g₁ ^ 2 * ΔA ^ 2) * j₁ -
            ιR W'.a₂ * (j₁ + 2 * g₁ * ΔA) * j₁ + 36 * uA ^ 2 * ΔA * j₁) := by
        rw [hFexpr, hxEq, hyEq]; ring
      rw [hrem]
      exact JA.add_mem (JA.neg_mem hFA) (JA.add_mem (JA.sub_mem (JA.sub_mem (JA.add_mem
        (JA.mul_mem_left _ hj₂) (JA.mul_mem_left _ (JA.add_mem (JA.mul_mem_left _ hj₁)
          (JA.mul_mem_left _ hj₂)))) (JA.mul_mem_left _ hj₁)) (JA.mul_mem_left _ hj₁))
        (JA.mul_mem_left _ hj₁))
    have hunit2 : IsUnit (uA ^ 3 * ιR W.c₆ - H * ΔA) := hisUnit fun hm ↦
      hnot_mA ((((hc₄.unit⁻¹.isUnit).map ιR).pow 3).mul hc6_unit) <| by
        have hs : uA ^ 3 * ιR W.c₆ = (uA ^ 3 * ιR W.c₆ - H * ΔA) + H * ΔA := by ring
        rw [hs]; exact Ideal.add_mem _ hm (Ideal.mul_mem_left _ _ hΔA)
    have hinv : (↑hunit2.unit⁻¹ : A) * (uA ^ 3 * ιR W.c₆ - H * ΔA) = 1 := by simp
    rw [← one_mul ΔA, ← hinv, mul_assoc]
    exact JA.mul_mem_left _ hcoeff_mem
  have hx_mem_JA : xA ∈ JA := by rw [hxEq]; exact JA.add_mem hj₁ (JA.mul_mem_left _ hΔ_mem_JA)
  have hy_mem_JA : yA ∈ JA := by rw [hyEq]; exact JA.add_mem hj₂ (JA.mul_mem_left _ hΔ_mem_JA)
  have hclear (g : MvPolynomial (Fin 2) R) (hg : ι g ∈ JA) : ∃ t ∉ 𝔪, t * g ∈ J := by
    obtain ⟨⟨z, u⟩, hz⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl A).mp hg
    obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists 𝔪.primeCompl A).mp
      (by simpa [ι, ← map_mul] using hz)
    refine ⟨v.1 * u.1, 𝔪.primeCompl.mul_mem v.2 u.2, ?_⟩
    have heq : v.1 * u.1 * g = v.1 * z.1 := by linear_combination hv
    rw [heq]; exact J.mul_mem_left _ z.2
  obtain ⟨t₁, ht₁, hz₁⟩ := hclear (MvPolynomial.X 0) hx_mem_JA
  obtain ⟨t₂, ht₂, hz₂⟩ := hclear (MvPolynomial.X 1) hy_mem_JA
  obtain ⟨t₃, ht₃, hz₃⟩ := hclear (MvPolynomial.C W.Δ) hΔ_mem_JA
  have hs_col : t₁ * t₂ * t₃ ∈ J.colon K := Submodule.mem_colon.mpr fun a ha ↦ by
    induction ha using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | rfl | rfl
      · simpa [smul_eq_mul, mul_assoc, mul_left_comm] using J.mul_mem_left (t₂ * t₃) hz₁
      · simpa [smul_eq_mul, mul_assoc, mul_left_comm] using J.mul_mem_left (t₁ * t₃) hz₂
      · simpa [smul_eq_mul, mul_assoc, mul_left_comm] using J.mul_mem_left (t₁ * t₂) hz₃
    | zero => simp
    | add a b _ _ ha hb => rw [smul_eq_mul, mul_add]; exact J.add_mem ha hb
    | smul c a _ ha => rw [smul_eq_mul, smul_eq_mul, mul_left_comm]; exact J.mul_mem_left c ha
  exact (𝔪.primeCompl.mul_mem (𝔪.primeCompl.mul_mem ht₁ ht₂) ht₃) (hcol_le hs_col)

/-- On the chart `D₊(Y)` of `nodalShiftCurve W hc₄`, the partial derivatives `∂W'/∂X` and
`∂W'/∂Z` generate the unit ideal, so `D₊(Y)` is smooth of relative dimension `1` over `Spec R`. -/
theorem smoothOfRelativeDimension_one_chartι_one_nodalShift (W : WeierstrassCurve R)
    (hc₄ : IsUnit W.c₄) :
    SmoothOfRelativeDimension 1
      ((nodalShiftCurve W hc₄).chartι 1 ≫ (nodalShiftCurve W hc₄).projModelOver) := by
  set W' := nodalShiftCurve W hc₄
  have htop : Ideal.span (Set.range fun j : {j : Fin 3 // j ≠ 1} ↦
      Ideal.Quotient.mk (Ideal.span (Set.range (W'.toProjective.chartRelation 1)))
        (pderiv j.1 W'.toProjective.polynomial)) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    have _ := hm.isPrime
    let π : MvPolynomial (Fin 3) R →+* m.ResidueField :=
      (algebraMap _ m.ResidueField).comp
        (Ideal.Quotient.mk (Ideal.span (Set.range (W'.toProjective.chartRelation 1))))
    let P : Fin 3 → m.ResidueField := fun k ↦ π (MvPolynomial.X k)
    have hπ (p : MvPolynomial (Fin 3) R) : π p = MvPolynomial.eval P (p.map (π.comp C)) := by
      conv_lhs => rw [← MvPolynomial.eval₂_eta p, MvPolynomial.eval₂_comp_left]
      rw [MvPolynomial.eval_map]; rfl
    have hrel (k : Fin 2) : π (W'.toProjective.chartRelation 1 k) = 0 := by
      have hk : W'.toProjective.chartRelation 1 k ∈
          Ideal.span (Set.range (W'.toProjective.chartRelation 1)) := Ideal.subset_span ⟨k, rfl⟩
      simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr hk]
    have hP1 : P 1 = 1 := by
      have h1 := hrel 1
      rwa [WeierstrassCurve.Projective.chartRelation_one, map_sub, map_one, sub_eq_zero] at h1
    have hpd (j : Fin 3) (hj : j ≠ 1) : π (pderiv j W'.toProjective.polynomial) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr (hle (Ideal.subset_span ⟨⟨j, hj⟩, rfl⟩))
    let Wk : WeierstrassCurve m.ResidueField := W'.map (π.comp C)
    have heq : Wk.toProjective.Equation P := by
      rw [WeierstrassCurve.Projective.Equation, WeierstrassCurve.Projective.map_polynomial, ← hπ]
      simpa using hrel 0
    have hX : MvPolynomial.eval P Wk.toProjective.polynomialX =
        π (pderiv 0 W'.toProjective.polynomial) := by
      rw [WeierstrassCurve.Projective.map_polynomialX, ← hπ,
        WeierstrassCurve.Projective.polynomialX]
    have hY : MvPolynomial.eval P Wk.toProjective.polynomialY =
        π (pderiv 1 W'.toProjective.polynomial) := by
      rw [WeierstrassCurve.Projective.map_polynomialY, ← hπ,
        WeierstrassCurve.Projective.polynomialY]
    have hZ : MvPolynomial.eval P Wk.toProjective.polynomialZ =
        π (pderiv 2 W'.toProjective.polynomial) := by
      rw [WeierstrassCurve.Projective.map_polynomialZ, ← hπ,
        WeierstrassCurve.Projective.polynomialZ]
    have hpd1 : π (pderiv 1 W'.toProjective.polynomial) = 0 := by
      have heuler := Wk.toProjective.polynomial_relation P
      rw [heq, hX, hY, hZ, hP1, hpd 0 (by decide), hpd 2 (by decide)] at heuler
      linear_combination -heuler
    by_cases hP2 : P 2 = 0
    · rw [WeierstrassCurve.Projective.equation_iff, hP1, hP2] at heq
      have hP0 : P 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -heq : P 0 ^ 3 = 0)
      have hZ1 : MvPolynomial.eval P Wk.toProjective.polynomialZ = 1 := by
        rw [WeierstrassCurve.Projective.eval_polynomialZ, hP0, hP1, hP2]; ring
      exact zero_ne_one (by rwa [hZ, hpd 2 (by decide)] at hZ1)
    · by_cases hΔk : Wk.Δ = 0
      · have hΔ' : (π.comp C) W.Δ = 0 := by
          simpa [Wk, WeierstrassCurve.map_Δ, W', nodalShiftCurve_Δ] using hΔk
        have ha3k : Wk.a₃ = 0 := by simp [Wk, W', nodalShiftCurve_a₃]
        have ha4k : Wk.a₄ = 0 := by
          simp only [Wk, WeierstrassCurve.map_a₄, W', nodalShiftCurve_a₄, map_mul, hΔ', mul_zero]
        have ha6k : Wk.a₆ = 0 := by
          simp only [Wk, WeierstrassCurve.map_a₆, W', nodalShiftCurve_a₆, map_mul, hΔ', mul_zero]
        let x := P 0 * (P 2)⁻¹; let y := (P 2)⁻¹
        have hF0 : y ^ 2 + Wk.a₁ * x * y - x ^ 3 - Wk.a₂ * x ^ 2 = 0 := by
          rw [WeierstrassCurve.Projective.equation_iff, hP1, ha3k, ha4k, ha6k] at heq
          have h2 : y ^ 2 + Wk.a₁ * x * y - x ^ 3 - Wk.a₂ * x ^ 2 =
              (P 2)⁻¹ ^ 3 * (P 2 + Wk.a₁ * P 0 * P 2 - (P 0 ^ 3 + Wk.a₂ * P 0 ^ 2 * P 2)) := by
            dsimp only [x, y]; field_simp [hP2]; ring
          rw [h2]; linear_combination (P 2)⁻¹ ^ 3 * heq
        have hFx0 : Wk.a₁ * y - 3 * x ^ 2 - 2 * Wk.a₂ * x = 0 := by
          have hx' := hX.trans (hpd 0 (by decide))
          rw [WeierstrassCurve.Projective.eval_polynomialX, hP1, ha4k] at hx'
          have h2 : Wk.a₁ * y - 3 * x ^ 2 - 2 * Wk.a₂ * x =
              (P 2)⁻¹ ^ 2 * (Wk.a₁ * P 2 - (3 * P 0 ^ 2 + 2 * Wk.a₂ * P 0 * P 2)) := by
            dsimp only [x, y]; field_simp [hP2]; ring
          rw [h2]; linear_combination (P 2)⁻¹ ^ 2 * hx'
        have hFy0 : 2 * y + Wk.a₁ * x = 0 := by
          have hy' := hY.trans hpd1
          rw [WeierstrassCurve.Projective.eval_polynomialY, hP1, ha3k] at hy'
          have h2 : 2 * y + Wk.a₁ * x = (P 2)⁻¹ ^ 2 * (2 * P 2 + Wk.a₁ * P 0 * P 2) := by
            dsimp only [x, y]; field_simp [hP2]
          rw [h2]; linear_combination (P 2)⁻¹ ^ 2 * hy'
        have hjac := b₂_sq_mul_X_and_Y_mem_jacobian (a₁ := Wk.a₁) (a₂ := Wk.a₂) x y
        have hb2k : (Wk.a₁ ^ 2 + 4 * Wk.a₂) ^ 2 = Wk.c₄ := by
          simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha3k, ha4k]
        have hc4k : Wk.c₄ ≠ 0 := by
          rw [show Wk.c₄ = (π.comp C) W.c₄ by
            simp [Wk, WeierstrassCurve.map_c₄, W', nodalShiftCurve_c₄]]
          exact (hc₄.map (π.comp C)).ne_zero
        have hy0 : Wk.c₄ * y = 0 := by rw [← hb2k, hjac.2, hF0, hFx0, hFy0]; ring
        exact inv_ne_zero hP2 ((mul_eq_zero.mp hy0).resolve_left hc4k)
      · have _ : Wk.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔk⟩
        obtain ⟨-, hns⟩ := (WeierstrassCurve.Projective.equation_iff_nonsingular_of_ne_zero
          (W := Wk.toProjective) (fun h0 ↦ one_ne_zero (hP1.symm.trans (congrFun h0 1)))).mp heq
        rcases hns with h0 | h1 | h2
        · exact h0 (hX.trans (hpd 0 (by decide)))
        · exact h1 (hY.trans hpd1)
        · exact h2 (hZ.trans (hpd 2 (by decide)))
  rw [W'.chartι_projModelOver 1, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1),
    CommRingCat.hom_ofHom]
  refine RingHom.locally_of_exists RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ _
    htop (fun j ↦ Localization.Away (Ideal.Quotient.mk
      (Ideal.span (Set.range (W'.toProjective.chartRelation 1)))
      (pderiv j.1 W'.toProjective.polynomial))) fun j ↦ ?_
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact W'.toProjective.isStandardSmoothOfRelativeDimension_localizationAway_pderiv j.2

local instance chartSpecOver_syntomic_one (W : WeierstrassCurve R) :
    SyntomicOfRelativeDimension 1 (Spec (.of (W.toProjective.ChartRing 1)) ↘ Spec (.of R)) :=
  syntomicOfRelativeDimension_one_chartSpec W 1
    (isStandardSyntomicOfRelativeDimension_chartRing_one W)

local instance chartSpecOver_syntomic_two (W : WeierstrassCurve R) :
    SyntomicOfRelativeDimension 1 (Spec (.of (W.toProjective.ChartRing 2)) ↘ Spec (.of R)) :=
  syntomicOfRelativeDimension_one_chartSpec W 2
    (isStandardSyntomicOfRelativeDimension_chartRing_two W)

local instance chartSpecOver_flat_two (W : WeierstrassCurve R) :
    Flat (Spec (.of (W.toProjective.ChartRing 2)) ↘ Spec (.of R)) :=
  SyntomicOfRelativeDimension.flat 1 _

local instance chartSpecOver_lfp_two (W : WeierstrassCurve R) :
    LocallyOfFinitePresentation (Spec (.of (W.toProjective.ChartRing 2)) ↘ Spec (.of R)) :=
  SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 _

local instance chartSpecOver_dim_two (W : WeierstrassCurve R) :
    PureRelativeDimension 1 (Spec (.of (W.toProjective.ChartRing 2)) ↘ Spec (.of R)) :=
  PureRelativeDimension.of_syntomicOfRelativeDimension _

/-- Algebra isomorphism identifying `ChartRing 2 ⧸ Fitt₁(Ω[ChartRing 2⁄R])` of
`nodalShiftCurve W hc₄` with `R ⧸ (W.Δ)`. -/
private def nodalShiftChartTwoFittingQuotEquiv (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    let W' := nodalShiftCurve W hc₄
    (W'.toProjective.ChartRing 2 ⧸
      fittingIdeal (W'.toProjective.ChartRing 2)
        (KaehlerDifferential R (W'.toProjective.ChartRing 2)) 1) ≃ₐ[R]
      R ⧸ Ideal.span {W.Δ} := by
  dsimp only
  set W' := nodalShiftCurve W hc₄
  set F := weierstrassAffinePoly W'
  let e2 := chartRingTwoEquivPlaneQuot W'
  let fittC := fittingIdeal (W'.toProjective.ChartRing 2)
    (KaehlerDifferential R (W'.toProjective.ChartRing 2)) 1
  let fittP := fittingIdeal (PlaneQuot F) (KaehlerDifferential R (PlaneQuot F)) 1
  have hfitt : fittP = fittC.map e2 :=
    TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv e2 1
  let ev0 : MvPolynomial (Fin 2) R →ₐ[R] R ⧸ Ideal.span {W.Δ} :=
    (Ideal.Quotient.mkₐ R (Ideal.span {W.Δ})).comp (MvPolynomial.aeval ![0, 0])
  have hF_ker : Ideal.span {F} ≤ RingHom.ker ev0.toRingHom := by
    refine Ideal.span_le.mpr ?_; rintro _ rfl
    have hev : MvPolynomial.aeval ![0, 0] F = -W'.a₆ := by unfold F weierstrassAffinePoly; simp
    change Ideal.Quotient.mk (Ideal.span {W.Δ}) (MvPolynomial.aeval ![0, 0] F) = 0
    rw [hev, map_neg, neg_eq_zero, nodalShiftCurve_a₆, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self W.Δ)
  let evP : PlaneQuot F →ₐ[R] R ⧸ Ideal.span {W.Δ} := Ideal.Quotient.liftₐ _ ev0 hF_ker
  have hevP_surj : Function.Surjective evP := fun z ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨algebraMap R _ r, evP.commutes r⟩
  have hker_ev0 : RingHom.ker ev0.toRingHom =
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C W.Δ} := by
    let K : Ideal (MvPolynomial (Fin 2) R) :=
      Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1, MvPolynomial.C W.Δ}
    apply le_antisymm
    · intro p hp
      change Ideal.Quotient.mk (Ideal.span {W.Δ}) (MvPolynomial.aeval ![0, 0] p) = 0 at hp
      rw [Ideal.Quotient.eq_zero_iff_mem] at hp
      have hdiff : ∀ q : MvPolynomial (Fin 2) R, q - MvPolynomial.C (MvPolynomial.aeval ![0, 0] q) ∈
          K := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ h₁ h₂ =>
          convert K.add_mem h₁ h₂ using 1; simp only [map_add]; ring
        | mul_X p₁ i _ =>
          have hi0 : MvPolynomial.aeval ![(0 : R), 0] (MvPolynomial.X i : MvPolynomial (Fin 2) R) =
              0 := by fin_cases i <;> simp
          rw [map_mul, hi0, mul_zero, map_zero, sub_zero]
          fin_cases i <;> exact K.mul_mem_left _ (Ideal.subset_span (by simp))
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hp
      have hmem : MvPolynomial.C (MvPolynomial.aeval ![0, 0] p) ∈ K := by
        rw [hc, map_mul]; exact K.mul_mem_right _ (Ideal.subset_span (by simp))
      convert K.add_mem (hdiff p) hmem using 1; ring
    · refine Ideal.span_le.mpr ?_; rintro g (rfl | rfl | rfl)
      · change ev0 (MvPolynomial.X 0) = 0; simp [ev0]
      · change ev0 (MvPolynomial.X 1) = 0; simp [ev0]
      · change ev0 (MvPolynomial.C W.Δ) = 0
        simp [ev0, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self W.Δ)]
  have hker_evP : fittP = RingHom.ker evP.toRingHom := by
    have hcomap : fittP.comap (Ideal.Quotient.mk (Ideal.span {F})) =
        (RingHom.ker evP.toRingHom).comap (Ideal.Quotient.mk (Ideal.span {F})) := by
      rw [comap_fittingIdeal_one_planeQuot F, span_nodalShift_jacobian_eq_span_X_Y_Δ W hc₄,
        ← hker_ev0]
      ext p; simp [evP, RingHom.mem_ker]; rfl
    ext a; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a; exact SetLike.ext_iff.mp hcomap p
  exact (Ideal.quotientEquivAlg fittC fittP e2 hfitt).trans
    ((Ideal.quotientEquivAlgOfEq R hker_evP).trans
      (Ideal.quotientKerAlgEquivOfSurjective hevP_surj))

private abbrev topAffChart2 (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    (Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

private def nodalShiftChartTwoSecIso (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    let X2 := Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))
    Γ((X2.singularLocus R).subscheme, ⊤) ≅
      CommRingCat.of (Γ(X2, ⊤) ⧸ (X2.singularLocus R).ideal (topAffChart2 W hc₄)) := by
  simpa only [topAffChart2, TopologicalSpace.Opens.map_top] using
    ((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus
      R).subschemeObjIso (topAffChart2 W hc₄)

private lemma nodalShiftChartTwoSecIso_hom_comp (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    let X2 := Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))
    (X2.singularLocus R).subschemeι.appTop ≫ (nodalShiftChartTwoSecIso W hc₄).hom =
      CommRingCat.ofHom
        (Ideal.Quotient.mk ((X2.singularLocus R).ideal (topAffChart2 W hc₄))) := by
  dsimp only [nodalShiftChartTwoSecIso, Scheme.Hom.appTop]
  erw [((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus
    R).subschemeι_app (topAffChart2 W hc₄)]
  dsimp only [id]; erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def nodalShiftChartTwoQuotEquiv (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    let X2 := Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))
    (Γ(X2, ⊤) ⧸ (X2.singularLocus R).ideal (topAffChart2 W hc₄)) ≃+* R ⧸ Ideal.span {W.Δ} :=
  let W' := nodalShiftCurve W hc₄
  (Ideal.quotientEquiv
    (fittingIdeal (W'.toProjective.ChartRing 2)
      (KaehlerDifferential R (W'.toProjective.ChartRing 2)) 1)
    (((Spec (.of (W'.toProjective.ChartRing 2))).singularLocus R).ideal (topAffChart2 W hc₄))
    (Scheme.ΓSpecIso (.of (W'.toProjective.ChartRing 2))).symm.commRingCatIsoToRingEquiv
    (by rw [Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.symm_hom]
        exact Scheme.singularLocus_ideal_top_Spec (R := R)
          (A := .of (W'.toProjective.ChartRing 2)))).symm.trans
    (nodalShiftChartTwoFittingQuotEquiv W hc₄).toRingEquiv

/-- On chart `D₊(Z)` of `nodalShiftCurve W hc₄`, the relative singular subscheme is canonically
isomorphic over `Spec R` to `Spec (R ⧸ (W.Δ))`. -/
private def nodalShiftChartTwoSingularLocusIso (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    ((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus R).subscheme ≅
      Spec (.of (R ⧸ Ideal.span {W.Δ})) :=
  let S2 := (Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus R
  have _ : IsAffine S2.subscheme := isAffine_of_isAffineHom S2.subschemeι
  S2.subscheme.isoSpec ≪≫ Scheme.Spec.mapIso
    (nodalShiftChartTwoSecIso W hc₄ ≪≫ (nodalShiftChartTwoQuotEquiv W hc₄).toCommRingCatIso).symm.op

private lemma nodalShiftChartTwoSingularLocusIso_inv_comp (W : WeierstrassCurve R)
    (hc₄ : IsUnit W.c₄) :
    (nodalShiftChartTwoSingularLocusIso W hc₄).inv ≫
        ((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus R).subschemeι
        ≫ ((nodalShiftCurve W hc₄).chartι 2 ≫ (nodalShiftCurve W hc₄).projModelOver) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {W.Δ}))) := by
  set W' := nodalShiftCurve W hc₄
  let X2 := Spec (.of (W'.toProjective.ChartRing 2))
  let S2 := X2.singularLocus R
  have _ : IsAffine S2.subscheme := isAffine_of_isAffineHom S2.subschemeι
  rw [W'.chartι_projModelOver 2]
  simp only [nodalShiftChartTwoSingularLocusIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
    Iso.symm_inv, Iso.trans_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc]
  rw [← Scheme.isoSpec_inv_naturality_assoc S2.subschemeι]
  simp only [X2, S2, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1
  simp only [Category.assoc]
  rw [← Category.assoc _ (nodalShiftChartTwoSecIso W hc₄).hom,
    nodalShiftChartTwoSecIso_hom_comp W hc₄]
  ext r
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    RingEquiv.toCommRingCatIso_hom, RingEquiv.coe_toRingHom, nodalShiftChartTwoQuotEquiv,
    RingEquiv.trans_apply, Ideal.quotientEquiv_symm_mk]
  rw [← Iso.symm_hom (Scheme.ΓSpecIso (.of (W'.toProjective.ChartRing 2))),
    ← Iso.commRingCatIsoToRingEquiv_toRingHom]
  dsimp only [W']
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  exact (nodalShiftChartTwoFittingQuotEquiv W hc₄).commutes r

private def nodalShiftChartTwoSubschemeMap (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    ((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus R).subscheme ⟶
      ((nodalShiftCurve W hc₄).projModel.singularLocus R).subscheme :=
  let W' := nodalShiftCurve W hc₄
  have _ : (W'.chartι 2).IsOver (Spec (.of R)) :=
    ⟨by rw [W'.over_projModel]; exact W'.chartι_projModelOver 2⟩
  ((Spec (.of (W'.toProjective.ChartRing 2))).singularLocus R).subschemeMap
    (W'.projModel.singularLocus R) (W'.chartι 2)
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr
      (W'.projModel.singularLocus_eq_comap_of_etale (R := R) (W'.chartι 2)).ge)

private lemma isIso_nodalShiftChartTwoSubschemeMap (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    IsIso (nodalShiftChartTwoSubschemeMap W hc₄) := by
  set W' := nodalShiftCurve W hc₄
  have _ : (W'.chartι 2).IsOver (Spec (.of R)) :=
    ⟨by rw [W'.over_projModel]; exact W'.chartι_projModelOver 2⟩
  have hpb2 := W'.projModel.isPullback_singularLocus_subschemeι_of_etale (R := R) (W'.chartι 2)
  have _ : IsOpenImmersion (nodalShiftChartTwoSubschemeMap W hc₄) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb2 inferInstance
  have _ : SmoothOfRelativeDimension 1
      (Spec (.of (W'.toProjective.ChartRing 1)) ↘ Spec (.of R)) := by
    change SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (W'.toProjective.ChartRing 1))))
    rw [← W'.chartι_projModelOver 1]
    exact smoothOfRelativeDimension_one_chartι_one_nodalShift W hc₄
  have _ : (W'.chartι 1).IsOver (Spec (.of R)) :=
    ⟨by rw [W'.over_projModel]; exact W'.chartι_projModelOver 1⟩
  have htop1 : (W'.projModel.singularLocus R).comap (W'.chartι 1) = ⊤ := by
    rw [← W'.projModel.singularLocus_eq_comap_of_etale (R := R) (W'.chartι 1)]
    exact Scheme.singularLocus_eq_top R (Spec (.of (W'.toProjective.ChartRing 1)))
  have hdisj (x1 : Spec (.of (W'.toProjective.ChartRing 1))) :
      W'.chartι 1 x1 ∉ (W'.projModel.singularLocus R).support := by
    have hpre := (Scheme.IdealSheafData.comap_eq_top_iff _ _).mp htop1
    have hx : x1 ∈ W'.chartι 1 ⁻¹ᵁ (W'.projModel.singularLocus R).support.compl :=
      hpre.symm ▸ trivial
    exact hx
  have hsurj : Function.Surjective (nodalShiftChartTwoSubschemeMap W hc₄) := fun p ↦ by
    let ιS' := (W'.projModel.singularLocus R).subschemeι
    have hp_sup : ιS' p ∈ (W'.projModel.singularLocus R).support := by
      rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]; exact ⟨p, rfl⟩
    rcases TopologicalSpace.Opens.mem_sup.mp
        ((congrArg (ιS' p ∈ ·) (opensRange_chartι_one_sup_two W')).mpr trivial) with
      ⟨x1, hx1⟩ | ⟨x2, hx2⟩
    · exact absurd (hx1 ▸ hp_sup) (hdisj x1)
    · have hx2_sup : x2 ∈ ((Spec (.of (W'.toProjective.ChartRing 2))).singularLocus R).support := by
        rw [W'.projModel.singularLocus_eq_comap_of_etale (R := R) (W'.chartι 2)]
        by_contra hnot
        exact ((congrArg (x2 ∈ ·) (Scheme.IdealSheafData.compl_support_comap
          (W'.projModel.singularLocus R) (W'.chartι 2))).mp hnot) (hx2.symm ▸ hp_sup)
      obtain ⟨q, hq⟩ : x2 ∈ Set.range
          ((Spec (.of (W'.toProjective.ChartRing 2))).singularLocus R).subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]; exact hx2_sup
      refine ⟨q, (IsClosedImmersion.isClosedEmbedding ιS').injective ?_⟩
      have hcomm := congrArg (fun f ↦ f q) hpb2.w.symm
      simp only [Scheme.Hom.comp_apply] at hcomm
      exact hcomm.trans (by rw [hq, hx2])
  let e := IsOpenImmersion.isoOfRangeEq (nodalShiftChartTwoSubschemeMap W hc₄) (𝟙 _)
    (by simp [Set.range_eq_univ.mpr hsurj])
  have he : nodalShiftChartTwoSubschemeMap W hc₄ = e.hom := by
    simpa only [Category.comp_id] using
      (IsOpenImmersion.isoOfRangeEq_hom_fac (nodalShiftChartTwoSubschemeMap W hc₄) (𝟙 _)
        (by simp [Set.range_eq_univ.mpr hsurj])).symm
  rw [he]; infer_instance

private def nodalShiftVarChangeSubschemeMap (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    ((nodalShiftCurve W hc₄).projModel.singularLocus R).subscheme ⟶
      (W.projModel.singularLocus R).subscheme :=
  let eW : (nodalShiftCurve W hc₄).projModel ≅ W.projModel :=
    W.projModelVariableChangeIso (nodalShiftVarChange W hc₄)
  have _ : eW.hom.IsOver (Spec (.of R)) :=
    ⟨by rw [W.over_projModel, (nodalShiftCurve W hc₄).over_projModel]
        exact W.projModelVariableChangeIso_hom_projModelOver (nodalShiftVarChange W hc₄)⟩
  ((nodalShiftCurve W hc₄).projModel.singularLocus R).subschemeMap (W.projModel.singularLocus R)
    eW.hom (Scheme.IdealSheafData.le_map_iff_comap_le.mpr
      (W.projModel.singularLocus_eq_comap_of_etale (R := R) eW.hom).ge)

private lemma isIso_nodalShiftVarChangeSubschemeMap (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    IsIso (nodalShiftVarChangeSubschemeMap W hc₄) := by
  let eW : (nodalShiftCurve W hc₄).projModel ≅ W.projModel :=
    W.projModelVariableChangeIso (nodalShiftVarChange W hc₄)
  have _ : eW.hom.IsOver (Spec (.of R)) :=
    ⟨by rw [W.over_projModel, (nodalShiftCurve W hc₄).over_projModel]
        exact W.projModelVariableChangeIso_hom_projModelOver (nodalShiftVarChange W hc₄)⟩
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u})
    (W.projModel.isPullback_singularLocus_subschemeι_of_etale (R := R) eW.hom)
    (inferInstance : IsIso eW.hom)

/-- **Exact singular subscheme of a projective Weierstrass model with unit `c₄`**:
`(W.projModel.singularLocus R).subscheme ≅ Spec (R ⧸ (W.Δ))` canonically over `Spec R`. -/
def singularLocusIsoSpecQuotΔ (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    (W.projModel.singularLocus R).subscheme ≅ Spec (.of (R ⧸ Ideal.span {W.Δ})) :=
  have _ := isIso_nodalShiftVarChangeSubschemeMap W hc₄
  have _ := isIso_nodalShiftChartTwoSubschemeMap W hc₄
  (asIso (nodalShiftVarChangeSubschemeMap W hc₄)).symm ≪≫
    (asIso (nodalShiftChartTwoSubschemeMap W hc₄)).symm ≪≫
    nodalShiftChartTwoSingularLocusIso W hc₄

/-- The inverse of `singularLocusIsoSpecQuotΔ` commutes with the structure morphisms to `Spec R`. -/
theorem singularLocusIsoSpecQuotΔ_inv_comp (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    (singularLocusIsoSpecQuotΔ W hc₄).inv ≫
        (W.projModel.singularLocus R).subschemeι ≫ W.projModelOver =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {W.Δ}))) := by
  have _ := isIso_nodalShiftVarChangeSubschemeMap W hc₄
  have _ := isIso_nodalShiftChartTwoSubschemeMap W hc₄
  rw [singularLocusIsoSpecQuotΔ]
  simp only [Iso.trans_inv, Iso.symm_inv, asIso_hom, Category.assoc]
  have h1 : nodalShiftVarChangeSubschemeMap W hc₄ ≫
      (W.projModel.singularLocus R).subschemeι ≫ W.projModelOver =
      ((nodalShiftCurve W hc₄).projModel.singularLocus R).subschemeι ≫
        (nodalShiftCurve W hc₄).projModelOver := by
    rw [← Category.assoc, nodalShiftVarChangeSubschemeMap,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc]
    exact congrArg _ (W.projModelVariableChangeIso_hom_projModelOver (nodalShiftVarChange W hc₄))
  have h2 : nodalShiftChartTwoSubschemeMap W hc₄ ≫
      ((nodalShiftCurve W hc₄).projModel.singularLocus R).subschemeι ≫
        (nodalShiftCurve W hc₄).projModelOver =
      ((Spec (.of ((nodalShiftCurve W hc₄).toProjective.ChartRing 2))).singularLocus R).subschemeι
        ≫ ((nodalShiftCurve W hc₄).chartι 2 ≫ (nodalShiftCurve W hc₄).projModelOver) := by
    rw [← Category.assoc, nodalShiftChartTwoSubschemeMap,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc]
  rw [h1, h2]; exact nodalShiftChartTwoSingularLocusIso_inv_comp W hc₄

/-- The relative singular subscheme of `W.projModel ⟶ Spec R` (when `IsUnit W.c₄`) maps to
`Spec R` by a closed immersion. -/
theorem isClosedImmersion_singularLocus_projModelOver (W : WeierstrassCurve R)
    (hc₄ : IsUnit W.c₄) :
    IsClosedImmersion ((W.projModel.singularLocus R).subschemeι ≫ W.projModelOver) := by
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (singularLocusIsoSpecQuotΔ W hc₄).inv, singularLocusIsoSpecQuotΔ_inv_comp W hc₄]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- **Nodality of projective Weierstrass models with unit `c₄`**:
for any commutative ring `R` and any Weierstrass curve `W` over `R` with `IsUnit W.c₄`,
`W.projModelOver : W.projModel ⟶ Spec R` is at worst nodal of relative dimension `1`. -/
theorem atWorstNodalOfRelativeDimensionOne_projModelOver_of_isUnit_c₄
    (W : WeierstrassCurve R) (hc₄ : IsUnit W.c₄) :
    AtWorstNodalOfRelativeDimensionOne W.projModelOver := by
  refine (atWorstNodalOfRelativeDimensionOne_iff_of_iso_spec (R := R) W.projModelOver
    (Iso.refl _)).mpr ?_
  simp only [Iso.refl_hom, Category.comp_id]
  refine AffineAtWorstNodalOfRelativeDimensionOne.mk
    (syntomicOfRelativeDimension_one_projModelOver W) ?_
  have _ : IsClosedImmersion ((W.projModel.singularLocus R).subschemeι ≫ W.projModelOver) :=
    isClosedImmersion_singularLocus_projModelOver W hc₄
  simpa only [W.over_projModel] using
    (inferInstance : Unramified ((W.projModel.singularLocus R).subschemeι ≫ W.projModelOver))

/-- Pullback `R`-algebra endomorphism on `W.toProjective.ChartRing 2` induced by `W.projModelNeg`:
sends `(x, y, 1) ↦ (x, -y - a₁ x - a₃, 1)`. -/
def chartTwoNegHom (W : WeierstrassCurve R) :
    W.toProjective.ChartRing 2 →ₐ[R] W.toProjective.ChartRing 2 :=
  let P := (W.toProjective.map (algebraMap R (W.toProjective.ChartRing 2))).neg
    (W.toProjective.chartPoint 2)
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval P) fun p hp ↦ by
    refine RingHom.mem_ker.mp (Ideal.span_le.mpr ?_ hp); rintro _ ⟨k, rfl⟩; fin_cases k
    · change MvPolynomial.aeval P (W.toProjective.chartRelation 2 0) = 0
      rw [WeierstrassCurve.Projective.chartRelation_zero, MvPolynomial.aeval_def,
        MvPolynomial.eval₂_eq_eval_map, ← WeierstrassCurve.Projective.map_polynomial]
      exact ((W.toProjective.map (algebraMap R _)).equation_neg _).mpr
        (by simpa only [Projective.baseChange, WeierstrassCurve.baseChange] using
          W.toProjective.equation_chartPoint 2)
    · change MvPolynomial.aeval P (W.toProjective.chartRelation 2 1) = 0
      rw [WeierstrassCurve.Projective.chartRelation_one, map_sub, MvPolynomial.aeval_X, map_one]
      simp [P, WeierstrassCurve.Projective.neg_Z]

theorem chartTwoNegHom_chartPoint (W : WeierstrassCurve R) (k : Fin 3) :
    chartTwoNegHom W (W.toProjective.chartPoint 2 k) =
      (W.toProjective.map (algebraMap R _)).neg (W.toProjective.chartPoint 2) k := by
  rw [WeierstrassCurve.Projective.chartPoint_apply]; exact MvPolynomial.aeval_X _ k

theorem chartTwoNegHom_chartPoint_zero (W : WeierstrassCurve R) :
    chartTwoNegHom W (W.toProjective.chartPoint 2 0) = W.toProjective.chartPoint 2 0 := by
  rw [chartTwoNegHom_chartPoint, WeierstrassCurve.Projective.neg_X]

theorem chartTwoNegHom_chartPoint_one (W : WeierstrassCurve R) :
    chartTwoNegHom W (W.toProjective.chartPoint 2 1) =
      -W.toProjective.chartPoint 2 1 - algebraMap R _ W.a₁ * W.toProjective.chartPoint 2 0 -
        algebraMap R _ W.a₃ := by
  rw [chartTwoNegHom_chartPoint, WeierstrassCurve.Projective.neg_Y, Projective.negY,
    W.toProjective.chartPoint_self 2, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, mul_one]

/-- `chartTwoNegHom W` realizes `W.projModelNeg` on the affine chart `W.chartι 2`. -/
@[reassoc] theorem SpecMap_chartTwoNegHom_chartι (W : WeierstrassCurve R) :
    Spec.map (CommRingCat.ofHom (chartTwoNegHom W).toRingHom) ≫ W.chartι 2 =
      W.chartι 2 ≫ W.projModelNeg := by
  rw [W.SpecMap_chartι, W.chartι_eq_projModelPoint 2, W.projModelPoint_projModelNeg]
  · congr 1
    · exact (chartTwoNegHom W).comp_algebraMap
    · funext k; exact chartTwoNegHom_chartPoint W k
  · simp [WeierstrassCurve.Projective.neg_Z]

/-- **Chart-level nodal branch exchange for `W.projModelNeg`**: whenever `W.a₃ = 0` (e.g., for
`nodalShiftCurve W₀ hc₄` or any base change of it) and `α + β = -W.a₁`, the pullback ring
endomorphism `chartTwoNegHom W` of `W.projModelNeg` on `W.toProjective.ChartRing 2` exchanges the
two nodal tangent linear forms `y - α x` and `-(y - β x)`. -/
theorem chartTwoNegHom_exchanges_nodal_branches (W : WeierstrassCurve R) (ha₃ : W.a₃ = 0)
    {α β : R} (hsum : α + β = -W.a₁) :
    let x := W.toProjective.chartPoint 2 0
    let y := W.toProjective.chartPoint 2 1
    chartTwoNegHom W (y - algebraMap R _ α * x) = -(y - algebraMap R _ β * x) ∧
    chartTwoNegHom W (y - algebraMap R _ β * x) = -(y - algebraMap R _ α * x) := by
  dsimp only
  simp only [map_sub, map_mul, AlgHom.commutes, chartTwoNegHom_chartPoint_zero,
    chartTwoNegHom_chartPoint_one, ha₃, map_zero, sub_zero]
  exact neg_exchanges_nodal_tangent_forms (R := W.toProjective.ChartRing 2)
    (by rw [← map_add, hsum, map_neg]) _ _
end NodalSingularLocus
end PaperLib.NumberTheory.EllipticCurve.MinimalNeronCurve

