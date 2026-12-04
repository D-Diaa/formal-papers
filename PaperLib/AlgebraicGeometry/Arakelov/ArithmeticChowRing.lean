/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Graded Arithmetic Chow Rings, Numerical Equivalence, and Volume Shift Formulas

In Gillet–Soulé and Burgos–Kramer–Kühn arithmetic intersection theory on a regular projective
arithmetic variety $\mathcal{X}$ of arithmetic dimension $n \ge 1$ over $\mathbb{Z}$ (or a ring of
algebraic integers $\mathcal{O}_K$), the real arithmetic Chow ring
$R = \bigoplus_{d=0}^{n} \widehat{\mathrm{CH}}^d(\mathcal{X},
\mathscr{D}_{\mathrm{pre}})_{\mathbb{R}}$ is a commutative $\mathbb{R}$-algebra equipped with:
- an arithmetic degree functional $\widehat{\deg} : R \to_{\mathbb{R}} \mathbb{R}$ extracting top
  codimension $n$;
- a Chern-form algebra homomorphism $\mathrm{ch} : R \to_{\mathbb{R}\text{-alg}} \Omega$ into the
  commutative $\mathbb{R}$-algebra $\Omega$ of closed $(p, p)$-forms on $\mathcal{X}(\mathbb{C})$
  modulo $\mathrm{im}\,\partial + \mathrm{im}\,\bar\partial$;
- a complex integration functional
  $\int_{\mathcal{X}(\mathbb{C})} : \Omega \to_{\mathbb{R}} \mathbb{R}$ in top degree $n - 1$; and
- an embedding $\iota_{\infty} : \Omega \to_{\mathbb{R}} R$, $\alpha \mapsto (0, \alpha)$, of
  purely archimedean classes attached to closed forms.

Because closed forms satisfy $dd^c \alpha = 0$, purely archimedean closed classes satisfy
$\mathrm{ch}(0, \alpha) = 0$, mutual vanishing $(0, \alpha) \cdot (0, \beta) = 0$, the projection
law $x \cdot (0, \alpha) = (0, \mathrm{ch}(x) \wedge \alpha)$, and the degree evaluation
$\widehat{\deg}(0, \alpha) = \int_{\mathcal{X}(\mathbb{C})} \alpha$.

This module develops the axiomatic algebraic theory of such arithmetic Chow rings
(`AlgebraicGeometry.Arakelov.IsArithmeticChowRing`), including constant-metric shifts $(0, c)$,
complex and arithmetic volumes $\mathrm{vol}_{\mathbb{C}}$ and $\widehat{\mathrm{vol}}$, numerical
equivalence, invariance of Chern forms, arithmetic volumes, and arithmetic height pairings under
numerical equivalence, the binomial constant-metric shift formulas for arithmetic volumes and
intersection degrees, orthogonal self-intersection splitting and exceptional-divisor volume
reductions, and the canonical Faltings–Gillet–Soulé truncated-polynomial dual-number realization
$\bigl(\mathbb{R}[X] / (X^n)\bigr)[\varepsilon]$ for every dimension $n \ge 1$.

## Main declarations

- `AlgebraicGeometry.Arakelov.IsArithmeticChowRing`,
  `AlgebraicGeometry.Arakelov.isArithmeticChowRing_iff`: `Prop` mixin characterizing a commutative
  $\mathbb{R}$-algebra `R` equipped with arithmetic degree `arithDeg`, Chern-form algebra
  homomorphism `chern`, complex integral `complexInt`, and purely archimedean closed-form
  embedding `pureArchClosed`.
- `AlgebraicGeometry.Arakelov.constMetric`, `AlgebraicGeometry.Arakelov.complexVol`,
  `AlgebraicGeometry.Arakelov.arithVol`, `AlgebraicGeometry.Arakelov.IsNumericallyEquiv`:
  constant-metric class $(0, c)$, complex volume $\int \mathrm{ch}(L)^{n-1}$, arithmetic volume
  $\widehat{\deg}(L^n)$, and numerical equivalence of arithmetic divisor classes.
- `AlgebraicGeometry.Arakelov.isNumericallyEquiv_refl`,
  `AlgebraicGeometry.Arakelov.isNumericallyEquiv_symm`,
  `AlgebraicGeometry.Arakelov.isNumericallyEquiv_trans`,
  `AlgebraicGeometry.Arakelov.chern_eq_of_isNumericallyEquiv`,
  `AlgebraicGeometry.Arakelov.arithVol_eq_of_isNumericallyEquiv`,
  `AlgebraicGeometry.Arakelov.arithHeight_eq_of_isNumericallyEquiv`:
  equivalence-relation properties of numerical equivalence and invariance of Chern forms (under
  nondegeneracy of complex integration), arithmetic volumes, and arithmetic height intersections.
- `AlgebraicGeometry.Arakelov.pow_mul_constMetric`,
  `AlgebraicGeometry.Arakelov.add_constMetric_pow`,
  `AlgebraicGeometry.Arakelov.arithVol_add_constMetric`,
  `AlgebraicGeometry.Arakelov.arithDeg_mul_add_constMetric_pow`:
  constant-metric power expansion and volume / intersection degree shift identities.
- `AlgebraicGeometry.Arakelov.arithVol_add_of_mul_eq_zero`,
  `AlgebraicGeometry.Arakelov.two_pow_mul_arithVol_eq_add`,
  `AlgebraicGeometry.Arakelov.exceptional_pow_eq`,
  `AlgebraicGeometry.Arakelov.arithVol_exceptional_eq`:
  orthogonal arithmetic volume additivity and exceptional-divisor volume identity.
- `AlgebraicGeometry.Arakelov.TruncatedFormRing`,
  `AlgebraicGeometry.Arakelov.ProjectiveArithChowRing`,
  `AlgebraicGeometry.Arakelov.truncatedComplexInt`,
  `AlgebraicGeometry.Arakelov.projectiveChern`,
  `AlgebraicGeometry.Arakelov.projectivePureArchClosed`,
  `AlgebraicGeometry.Arakelov.projectiveArithDeg`,
  `AlgebraicGeometry.Arakelov.isArithmeticChowRing_projective`,
  `AlgebraicGeometry.Arakelov.truncatedComplexInt_nondeg`,
  `AlgebraicGeometry.Arakelov.exists_isArithmeticChowRing`,
  `AlgebraicGeometry.Arakelov.exists_not_isArithmeticChowRing`:
  canonical $n$-dimensional projective arithmetic Chow ring model
  $\bigl(\mathbb{R}[X] / (X^n)\bigr)[\varepsilon]$ for all $n \ge 1$, nondegeneracy of its complex
  integral, explicit dimension $2, 3, 4$ witnesses, and a non-tautology counterexample showing that
  vanishing of purely archimedean self-products fails without $\varepsilon^2 = 0$.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov

/-! ### Part 1: Arithmetic Chow Ring Axioms -/

section ClassDefinition

/-- A commutative `ℝ`-algebra `R` (representing the graded real Gillet–Soulé / Burgos–Kramer–Kühn
arithmetic Chow ring
$\bigoplus_{d=0}^n \widehat{\mathrm{CH}}^d(\mathcal{X}, \mathscr{D}_{\mathrm{pre}})_{\mathbb{R}}$
of an arithmetic variety of dimension `dim`), together with a commutative `ℝ`-algebra `Ω` of closed
differential forms, an arithmetic degree functional `arithDeg : R →ₗ[ℝ] ℝ`, a Chern-form algebra
homomorphism `chern : R →ₐ[ℝ] Ω`, a complex integration functional `complexInt : Ω →ₗ[ℝ] ℝ`, and
an embedding `pureArchClosed : Ω →ₗ[ℝ] R` of purely archimedean closed-form classes
$\alpha \mapsto (0, \alpha)$, satisfies `IsArithmeticChowRing` if closed purely archimedean classes
have zero Chern form, vanish mutually under multiplication, satisfy the projection law
`x * pureArchClosed α = pureArchClosed (chern x * α)`, and evaluate to `complexInt α` under
`arithDeg`. -/
class IsArithmeticChowRing
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (dim : outParam ℕ)
    (arithDeg : outParam (R →ₗ[ℝ] ℝ))
    (chern : outParam (R →ₐ[ℝ] Ω))
    (complexInt : outParam (Ω →ₗ[ℝ] ℝ))
    (pureArchClosed : Ω →ₗ[ℝ] R) : Prop where
  /-- Purely archimedean closed-form classes have vanishing Chern form: `chern (0, α) = 0`. -/
  chern_pureArchClosed : ∀ α : Ω, chern (pureArchClosed α) = 0
  /-- Purely archimedean closed-form classes annihilate each other: `(0, α) * (0, β) = 0`. -/
  pureArchClosed_mul_pureArchClosed :
    ∀ α β : Ω, pureArchClosed α * pureArchClosed β = 0
  /-- Archimedean projection formula: `x * (0, α) = (0, chern x * α)`. -/
  mul_pureArchClosed :
    ∀ (x : R) (α : Ω), x * pureArchClosed α = pureArchClosed (chern x * α)
  /-- Arithmetic degree of a purely archimedean closed class equals its complex integral. -/
  arithDeg_pureArchClosed :
    ∀ α : Ω, arithDeg (pureArchClosed α) = complexInt α

/-- Explicit conjunction characterization of `IsArithmeticChowRing`. -/
@[grind =]
theorem isArithmeticChowRing_iff
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (dim : ℕ) (arithDeg : R →ₗ[ℝ] ℝ) (chern : R →ₐ[ℝ] Ω)
    (complexInt : Ω →ₗ[ℝ] ℝ) (pureArchClosed : Ω →ₗ[ℝ] R) :
    IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed ↔
      (∀ α : Ω, chern (pureArchClosed α) = 0) ∧
        (∀ α β : Ω, pureArchClosed α * pureArchClosed β = 0) ∧
        (∀ (x : R) (α : Ω), x * pureArchClosed α = pureArchClosed (chern x * α)) ∧
        ∀ α : Ω, arithDeg (pureArchClosed α) = complexInt α :=
  ⟨fun h ↦ ⟨h.chern_pureArchClosed, h.pureArchClosed_mul_pureArchClosed,
      h.mul_pureArchClosed, h.arithDeg_pureArchClosed⟩,
    fun ⟨hc, hm, hp, hd⟩ ↦ ⟨hc, hm, hp, hd⟩⟩

end ClassDefinition

/-! ### Part 2: Constant-Metric Classes, Volumes, and Numerical Equivalence -/

section CoreDefinitions

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]

/-- The purely archimedean constant-metric arithmetic divisor class
`(0, c) := pureArchClosed (c • 1)` corresponding to rescaling the hermitian metric $\|\cdot\|^2$ by
$e^{-c}$. -/
def constMetric (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) : R :=
  pureArchClosed (c • (1 : Ω))

/-- Definitional unfolding of `constMetric`. -/
theorem constMetric_def (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) :
    constMetric pureArchClosed c = pureArchClosed (c • (1 : Ω)) := rfl

/-- `constMetric` pulls real scalars out of `pureArchClosed`. -/
theorem constMetric_eq_smul (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) :
    constMetric pureArchClosed c = c • pureArchClosed (1 : Ω) :=
  map_smul pureArchClosed c (1 : Ω)

/-- The constant-metric class for `c = 0` is `0`. -/
@[simp, grind =]
theorem constMetric_zero (pureArchClosed : Ω →ₗ[ℝ] R) :
    constMetric pureArchClosed 0 = 0 := by
  simp [constMetric_def]

/-- Additivity of `constMetric` in the constant `c`. -/
@[simp, grind =]
theorem constMetric_add (pureArchClosed : Ω →ₗ[ℝ] R) (c₁ c₂ : ℝ) :
    constMetric pureArchClosed (c₁ + c₂) =
      constMetric pureArchClosed c₁ + constMetric pureArchClosed c₂ := by
  simp [constMetric_def, add_smul]

/-- Negation of `constMetric`. -/
@[simp, grind =]
theorem constMetric_neg (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) :
    constMetric pureArchClosed (-c) = -constMetric pureArchClosed c := by
  simp [constMetric_def]

/-- Complex volume
$\mathrm{vol}_{\mathbb{C}}(L) := \int_{\mathcal{X}(\mathbb{C})} \mathrm{ch}(L)^{n-1}$ of an
arithmetic divisor class `L` in arithmetic dimension `n`. -/
def complexVol (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (n : ℕ) (L : R) : ℝ :=
  complexInt (chern L ^ (n - 1))

/-- Definitional unfolding of `complexVol`. -/
theorem complexVol_def (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (n : ℕ) (L : R) :
    complexVol chern complexInt n L = complexInt (chern L ^ (n - 1)) := rfl

/-- Scaling behavior of `complexVol` under `c • L`: homogeneity of degree `n - 1`. -/
@[simp, grind =]
theorem complexVol_smul (chern : R →ₐ[ℝ] Ω) (complexInt : Ω →ₗ[ℝ] ℝ) (n : ℕ) (c : ℝ) (L : R) :
    complexVol chern complexInt n (c • L) = c ^ (n - 1) * complexVol chern complexInt n L := by
  simp [complexVol_def, smul_pow]

/-- Arithmetic volume $\widehat{\mathrm{vol}}(L) := \widehat{\deg}(L^n)$ of an arithmetic divisor
class `L` in arithmetic dimension `n`. -/
def arithVol (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (L : R) : ℝ :=
  arithDeg (L ^ n)

/-- Definitional unfolding of `arithVol`. -/
theorem arithVol_def (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (L : R) :
    arithVol arithDeg n L = arithDeg (L ^ n) := rfl

/-- Scaling behavior of `arithVol` under `c • L`: homogeneity of degree `n`. -/
@[simp, grind =]
theorem arithVol_smul (arithDeg : R →ₗ[ℝ] ℝ) (n : ℕ) (c : ℝ) (L : R) :
    arithVol arithDeg n (c • L) = c ^ n * arithVol arithDeg n L := by
  simp [arithVol_def, smul_pow]

/-- Numerical equivalence of arithmetic divisor classes `L₁, L₂ : R`: their difference
`L₁ - L₂` pairs to zero under `arithDeg` with every class `Z : R`. -/
def IsNumericallyEquiv (arithDeg : R →ₗ[ℝ] ℝ) (L₁ L₂ : R) : Prop :=
  ∀ Z : R, arithDeg (Z * (L₁ - L₂)) = 0

/-- Definitional characterization of `IsNumericallyEquiv`. -/
@[simp, grind =]
theorem isNumericallyEquiv_iff (arithDeg : R →ₗ[ℝ] ℝ) (L₁ L₂ : R) :
    IsNumericallyEquiv arithDeg L₁ L₂ ↔ ∀ Z : R, arithDeg (Z * (L₁ - L₂)) = 0 := Iff.rfl

end CoreDefinitions

/-! ### Part 3: Axiomatic Consequences and Numerical Equivalence -/

section AxiomaticLemmas

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
variable {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
  {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
  [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]

include dim arithDeg complexInt hA in
/-- Purely archimedean closed-form classes have vanishing Chern form. -/
@[simp, grind =]
theorem IsArithmeticChowRing.chern_pureArchClosed_apply (α : Ω) :
    chern (pureArchClosed α) = 0 :=
  hA.chern_pureArchClosed α

include dim arithDeg chern complexInt hA in
/-- Mutual product vanishing for purely archimedean closed-form classes. -/
@[grind =]
theorem IsArithmeticChowRing.pureArchClosed_mul_apply (α β : Ω) :
    pureArchClosed α * pureArchClosed β = 0 :=
  hA.pureArchClosed_mul_pureArchClosed α β

include dim arithDeg complexInt hA in
/-- Left multiplication of a purely archimedean closed-form class by any `x : R`. -/
@[simp, grind =]
theorem IsArithmeticChowRing.mul_pureArchClosed_apply (x : R) (α : Ω) :
    x * pureArchClosed α = pureArchClosed (chern x * α) :=
  hA.mul_pureArchClosed x α

include dim arithDeg complexInt hA in
/-- Right multiplication of a purely archimedean closed-form class by any `x : R`. -/
@[simp, grind =]
theorem IsArithmeticChowRing.pureArchClosed_mul_right_apply (α : Ω) (x : R) :
    pureArchClosed α * x = pureArchClosed (α * chern x) := by
  rw [mul_comm, hA.mul_pureArchClosed, mul_comm]

include dim chern hA in
/-- Arithmetic degree of a purely archimedean closed-form class equals its complex integral. -/
@[simp, grind =]
theorem IsArithmeticChowRing.arithDeg_pureArchClosed_apply (α : Ω) :
    arithDeg (pureArchClosed α) = complexInt α :=
  hA.arithDeg_pureArchClosed α

include dim arithDeg complexInt hA in
/-- A constant-metric class `(0, c)` has vanishing Chern form. -/
@[simp, grind =]
theorem chern_constMetric (c : ℝ) :
    chern (constMetric pureArchClosed c) = 0 :=
  hA.chern_pureArchClosed (c • (1 : Ω))

include dim arithDeg chern complexInt hA in
/-- Any two constant-metric classes have product zero: `(0, c₁) * (0, c₂) = 0`. -/
@[simp, grind =]
theorem constMetric_mul_constMetric (c₁ c₂ : ℝ) :
    constMetric pureArchClosed c₁ * constMetric pureArchClosed c₂ = 0 :=
  hA.pureArchClosed_mul_pureArchClosed (c₁ • (1 : Ω)) (c₂ • (1 : Ω))

include dim arithDeg chern complexInt hA in
/-- The square of a constant-metric class vanishes: `(0, c)^2 = 0`. -/
@[simp, grind =]
theorem constMetric_sq (c : ℝ) :
    constMetric pureArchClosed c ^ 2 = 0 := by
  rw [sq, constMetric_mul_constMetric (dim := dim) (arithDeg := arithDeg)
    (chern := chern) (complexInt := complexInt)]

include dim arithDeg complexInt hA in
/-- Adding a constant-metric class does not change the Chern form. -/
@[simp, grind =]
theorem chern_add_constMetric (L : R) (c : ℝ) :
    chern (L + constMetric pureArchClosed c) = chern L := by
  rw [map_add, chern_constMetric (dim := dim) (arithDeg := arithDeg)
    (complexInt := complexInt), add_zero]

include dim arithDeg hA in
/-- Adding a constant-metric class does not change the complex volume. -/
@[simp, grind =]
theorem complexVol_add_constMetric (n : ℕ) (L : R) (c : ℝ) :
    complexVol chern complexInt n (L + constMetric pureArchClosed c) =
      complexVol chern complexInt n L := by
  rw [complexVol_def, complexVol_def, chern_add_constMetric (dim := dim) (arithDeg := arithDeg)
    (complexInt := complexInt)]

end AxiomaticLemmas

section NumericalEquivalence

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Reflexivity of numerical equivalence. -/
theorem isNumericallyEquiv_refl (arithDeg : R →ₗ[ℝ] ℝ) (L : R) :
    IsNumericallyEquiv arithDeg L L := fun Z ↦ by
  simp

/-- Symmetry of numerical equivalence. -/
theorem isNumericallyEquiv_symm {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) :
    IsNumericallyEquiv arithDeg L₂ L₁ := fun Z ↦ by
  have hZ := h (-Z)
  have heq : (-Z) * (L₁ - L₂) = Z * (L₂ - L₁) := by ring
  rwa [heq] at hZ

/-- Transitivity of numerical equivalence. -/
theorem isNumericallyEquiv_trans {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ L₃ : R}
    (h₁₂ : IsNumericallyEquiv arithDeg L₁ L₂) (h₂₃ : IsNumericallyEquiv arithDeg L₂ L₃) :
    IsNumericallyEquiv arithDeg L₁ L₃ := fun Z ↦ by
  have hsplit : Z * (L₁ - L₃) = Z * (L₁ - L₂) + Z * (L₂ - L₃) := by ring
  rw [hsplit, map_add, h₁₂ Z, h₂₃ Z, add_zero]

/-- Additive congruence of numerical equivalence. -/
theorem isNumericallyEquiv_add {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ M₁ M₂ : R}
    (hL : IsNumericallyEquiv arithDeg L₁ L₂) (hM : IsNumericallyEquiv arithDeg M₁ M₂) :
    IsNumericallyEquiv arithDeg (L₁ + M₁) (L₂ + M₂) := fun Z ↦ by
  have hsplit : Z * (L₁ + M₁ - (L₂ + M₂)) = Z * (L₁ - L₂) + Z * (M₁ - M₂) := by ring
  rw [hsplit, map_add, hL Z, hM Z, add_zero]

/-- Scalar-multiplication congruence of numerical equivalence. -/
theorem isNumericallyEquiv_smul {arithDeg : R →ₗ[ℝ] ℝ} (c : ℝ) {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) :
    IsNumericallyEquiv arithDeg (c • L₁) (c • L₂) := fun Z ↦ by
  have hsmul : Z * (c • L₁ - c • L₂) = c • (Z * (L₁ - L₂)) := by
    rw [← smul_sub, mul_smul_comm]
  rw [hsmul, map_smul, h Z, smul_zero]

/-- Negation congruence of numerical equivalence. -/
theorem isNumericallyEquiv_neg {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) :
    IsNumericallyEquiv arithDeg (-L₁) (-L₂) := by
  simpa using isNumericallyEquiv_smul (-1 : ℝ) h

/-- Difference characterization: `L₁` and `L₂` are numerically equivalent iff `L₁ - L₂` is
numerically equivalent to `0`. -/
theorem isNumericallyEquiv_iff_sub_zero (arithDeg : R →ₗ[ℝ] ℝ) (L₁ L₂ : R) :
    IsNumericallyEquiv arithDeg L₁ L₂ ↔ IsNumericallyEquiv arithDeg (L₁ - L₂) 0 := by
  simp [IsNumericallyEquiv]

/-- Numerical equivalence implies equality of intersection degrees `arithDeg (Z * L₁ ^ k) =
arithDeg (Z * L₂ ^ k)` for every `Z : R` and every exponent `k : ℕ`. -/
theorem arithDeg_mul_pow_eq_of_isNumericallyEquiv {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) (Z : R) (k : ℕ) :
    arithDeg (Z * L₁ ^ k) = arithDeg (Z * L₂ ^ k) := by
  induction k generalizing Z with
  | zero => simp
  | succ m ih =>
    have hstep : arithDeg (Z * L₁ ^ (m + 1)) - arithDeg (Z * L₁ ^ m * L₂) = 0 := by
      rw [← map_sub]
      have hfac : Z * L₁ ^ (m + 1) - Z * L₁ ^ m * L₂ = (Z * L₁ ^ m) * (L₁ - L₂) := by
        rw [pow_succ]; ring
      rw [hfac]
      exact h (Z * L₁ ^ m)
    have h1 : arithDeg (Z * L₁ ^ (m + 1)) = arithDeg ((Z * L₂) * L₁ ^ m) := by
      have hcomm : Z * L₁ ^ m * L₂ = (Z * L₂) * L₁ ^ m := by ring
      rw [hcomm] at hstep
      exact sub_eq_zero.mp hstep
    rw [h1, ih (Z * L₂)]
    congr 1
    rw [pow_succ]
    ring

/-- Arithmetic volume is invariant under numerical equivalence: if `L₁` and `L₂` are numerically
equivalent, then `arithVol arithDeg n L₁ = arithVol arithDeg n L₂` for every `n : ℕ`. -/
theorem arithVol_eq_of_isNumericallyEquiv {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) (n : ℕ) :
    arithVol arithDeg n L₁ = arithVol arithDeg n L₂ := by
  simpa [arithVol_def] using arithDeg_mul_pow_eq_of_isNumericallyEquiv h 1 n

/-- Arithmetic height pairing invariance under numerical equivalence: for any divisor class `Z : R`
and any dimension `n : ℕ`, `arithDeg (Z * L₁ ^ (n - 1)) = arithDeg (Z * L₂ ^ (n - 1))`. -/
theorem arithHeight_eq_of_isNumericallyEquiv {arithDeg : R →ₗ[ℝ] ℝ} {L₁ L₂ : R}
    (h : IsNumericallyEquiv arithDeg L₁ L₂) (Z : R) (n : ℕ) :
    arithDeg (Z * L₁ ^ (n - 1)) = arithDeg (Z * L₂ ^ (n - 1)) :=
  arithDeg_mul_pow_eq_of_isNumericallyEquiv h Z (n - 1)

end NumericalEquivalence

section NumericalChernInvariance

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
variable {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
  {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
  [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]

include dim pureArchClosed hA in
/-- Under nondegeneracy of the complex integral pairing `(ω, g) ↦ complexInt (ω * g)` on `Ω`,
numerically equivalent arithmetic divisor classes have identical Chern forms. -/
theorem chern_eq_of_isNumericallyEquiv
    (hNondeg : ∀ ω : Ω, (∀ g : Ω, complexInt (ω * g) = 0) → ω = 0)
    {L₁ L₂ : R} (h : IsNumericallyEquiv arithDeg L₁ L₂) :
    chern L₁ = chern L₂ := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hNondeg
  intro g
  have hg := h (pureArchClosed g)
  rw [IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := dim)
      (arithDeg := arithDeg) (complexInt := complexInt),
    IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim)
      (chern := chern),
    mul_comm] at hg
  exact hg

include dim pureArchClosed hA in
/-- Under nondegeneracy of complex integration, numerically equivalent classes have equal complex
volumes in every dimension `n`. -/
theorem complexVol_eq_of_isNumericallyEquiv
    (hNondeg : ∀ ω : Ω, (∀ g : Ω, complexInt (ω * g) = 0) → ω = 0)
    {L₁ L₂ : R} (h : IsNumericallyEquiv arithDeg L₁ L₂) (n : ℕ) :
    complexVol chern complexInt n L₁ = complexVol chern complexInt n L₂ := by
  rw [complexVol_def, complexVol_def,
    chern_eq_of_isNumericallyEquiv (dim := dim) (pureArchClosed := pureArchClosed) hNondeg h]

end NumericalChernInvariance

/-! ### Part 4: Constant-Metric Volume and Height Shift Formulas -/

section ConstantMetricShifts

variable {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
variable {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
  {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
  [hA : IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]

include dim arithDeg complexInt hA in
/-- Iterated product of a power `L ^ k` with a constant-metric class `(0, c)`:
`L ^ k * (0, c) = (0, c • chern L ^ k)`. -/
theorem pow_mul_constMetric (L : R) (c : ℝ) (k : ℕ) :
    L ^ k * constMetric pureArchClosed c = pureArchClosed (c • chern L ^ k) := by
  rw [constMetric_def,
    IsArithmeticChowRing.mul_pureArchClosed_apply (dim := dim)
      (arithDeg := arithDeg) (complexInt := complexInt),
    map_pow, mul_smul_comm, mul_one]

include dim arithDeg complexInt hA in
/-- Binomial expansion of `(L + (0, c)) ^ k` for `1 ≤ k`: because `(0, c)^2 = 0`, all higher
terms vanish and `(L + (0, c)) ^ k = L ^ k + k • (0, c • chern L ^ (k - 1))`. -/
theorem add_constMetric_pow (L : R) (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (L + constMetric pureArchClosed c) ^ k =
      L ^ k + (k : ℝ) • pureArchClosed (c • chern L ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp [constMetric_def]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih, add_mul, mul_add, mul_add, ← pow_succ]
    have hmul_zero : ((m + 1 : ℕ) : ℝ) • pureArchClosed (c • chern L ^ m) *
        constMetric pureArchClosed c = 0 := by
      rw [smul_mul_assoc, constMetric_def,
        IsArithmeticChowRing.pureArchClosed_mul_apply (dim := dim)
          (arithDeg := arithDeg) (chern := chern) (complexInt := complexInt),
        smul_zero]
    have hmul_L : ((m + 1 : ℕ) : ℝ) • pureArchClosed (c • chern L ^ m) * L =
        ((m + 1 : ℕ) : ℝ) • pureArchClosed (c • chern L ^ (m + 1)) := by
      rw [smul_mul_assoc,
        IsArithmeticChowRing.pureArchClosed_mul_right_apply (dim := dim)
          (arithDeg := arithDeg) (complexInt := complexInt),
        smul_mul_assoc, ← pow_succ]
    have hpow_c : L ^ (m + 1) * constMetric pureArchClosed c =
        pureArchClosed (c • chern L ^ (m + 1)) :=
      pow_mul_constMetric (dim := dim) (arithDeg := arithDeg)
        (chern := chern) (complexInt := complexInt) L c (m + 1)
    rw [hmul_zero, add_zero, hmul_L, hpow_c, add_assoc]
    congr 1
    rw [add_comm]
    push_cast
    rw [add_smul, add_smul, one_smul, add_smul, one_smul]

include dim hA in
/-- Constant-metric volume shift formula: for `1 ≤ n`, shifting `L` by `(0, c)` shifts its
arithmetic volume by `n * c * complexVol chern complexInt n L`. -/
theorem arithVol_add_constMetric {n : ℕ} (hn : 1 ≤ n) (L : R) (c : ℝ) :
    arithVol arithDeg n (L + constMetric pureArchClosed c) =
      arithVol arithDeg n L + (n : ℝ) * c * complexVol chern complexInt n L := by
  rw [arithVol_def, arithVol_def, complexVol_def,
    add_constMetric_pow (dim := dim) (arithDeg := arithDeg)
      (chern := chern) (complexInt := complexInt) L c hn,
    map_add, map_smul,
    IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
    map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

include dim hA in
/-- Constant-metric shift of the height intersection degree `arithDeg (Z * (L + (0, c)) ^ (n - 1))`
for `2 ≤ n` and any divisor class `Z : R`. -/
theorem arithDeg_mul_add_constMetric_pow {n : ℕ} (hn : 2 ≤ n) (Z L : R) (c : ℝ) :
    arithDeg (Z * (L + constMetric pureArchClosed c) ^ (n - 1)) =
      arithDeg (Z * L ^ (n - 1)) +
        ((n - 1 : ℕ) : ℝ) * c * complexInt (chern Z * chern L ^ (n - 2)) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [add_constMetric_pow (dim := dim) (arithDeg := arithDeg)
      (chern := chern) (complexInt := complexInt) L c hn1,
    hsub, mul_add, mul_smul_comm,
    IsArithmeticChowRing.mul_pureArchClosed_apply (dim := dim)
      (arithDeg := arithDeg) (complexInt := complexInt),
    map_add, map_smul,
    IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern),
    mul_smul_comm, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end ConstantMetricShifts

/-! ### Part 5: Orthogonal Self-Intersection Splitting and Exceptional Volumes -/

section OrthogonalRing

variable {R : Type*} [CommRing R]

/-- Binomial power splitting for orthogonal classes: if `K * E = 0`, then
`(K + E) ^ n = K ^ n + E ^ n` for every `n ≥ 1`. -/
theorem add_pow_of_mul_eq_zero {K E : R} (hKE : K * E = 0) {n : ℕ} (hn : 1 ≤ n) :
    (K + E) ^ n = K ^ n + E ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, ← pow_succ, ← pow_succ]
    have hKE' : K ^ (m + 1) * E = 0 := by
      rw [pow_succ, mul_assoc, hKE, mul_zero]
    have hEK' : E ^ (m + 1) * K = 0 := by
      rw [pow_succ, mul_assoc, mul_comm E K, hKE, mul_zero]
    rw [hKE', hEK', add_zero, zero_add]

end OrthogonalRing

section OrthogonalIntersection

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Orthogonal arithmetic volume additivity: if `K * E = 0`, then for every `n ≥ 1`,
`arithVol arithDeg n (K + E) = arithVol arithDeg n K + arithVol arithDeg n E`. -/
theorem arithVol_add_of_mul_eq_zero (arithDeg : R →ₗ[ℝ] ℝ) {K E : R}
    (hKE : K * E = 0) {n : ℕ} (hn : 1 ≤ n) :
    arithVol arithDeg n (K + E) = arithVol arithDeg n K + arithVol arithDeg n E := by
  rw [arithVol_def, arithVol_def, arithVol_def, add_pow_of_mul_eq_zero hKE hn, map_add]

/-- Tautological volume comparison: if `K = (2 : ℝ) • L - E` and `K * E = 0`, then for `n ≥ 1`,
`2 ^ n * arithVol arithDeg n L = arithVol arithDeg n K + arithVol arithDeg n E`. -/
theorem two_pow_mul_arithVol_eq_add (arithDeg : R →ₗ[ℝ] ℝ) {K L E : R}
    (hK : K = (2 : ℝ) • L - E) (hKE : K * E = 0) {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n * arithVol arithDeg n L = arithVol arithDeg n K + arithVol arithDeg n E := by
  have hsum : K + E = (2 : ℝ) • L := by rw [hK, sub_add_cancel]
  rw [← arithVol_add_of_mul_eq_zero arithDeg hKE hn, hsum, arithVol_smul]

/-- Iterated self-intersection of an exceptional divisor: if `K = (2 : ℝ) • L - E` and
`K * E = 0` (so `E * E = (2 : ℝ) • L * E`), then for every `n ≥ 1`,
`E ^ n = (2 : ℝ) ^ (n - 1) • (L ^ (n - 1) * E)`. -/
theorem exceptional_pow_eq {K L E : R} (hK : K = (2 : ℝ) • L - E) (hKE : K * E = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    E ^ n = (2 : ℝ) ^ (n - 1) • (L ^ (n - 1) * E) := by
  have hEE : E * E = (2 : ℝ) • (L * E) := by
    have h0 : ((2 : ℝ) • L - E) * E = 0 := hK ▸ hKE
    rw [sub_mul, smul_mul_assoc, sub_eq_zero] at h0
    exact h0.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, hEE, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ, ← pow_succ]

/-- Exceptional-divisor arithmetic volume identity: if `K = (2 : ℝ) • L - E` and `K * E = 0`,
then for every `n ≥ 1`,
`arithVol arithDeg n E = (-2 : ℝ) ^ (n - 1) * arithDeg ((-L) ^ (n - 1) * E)`. -/
theorem arithVol_exceptional_eq (arithDeg : R →ₗ[ℝ] ℝ) {K L E : R}
    (hK : K = (2 : ℝ) • L - E) (hKE : K * E = 0) {n : ℕ} (hn : 1 ≤ n) :
    arithVol arithDeg n E = (-2 : ℝ) ^ (n - 1) * arithDeg ((-L) ^ (n - 1) * E) := by
  rw [arithVol_def, exceptional_pow_eq hK hKE hn, map_smul, smul_eq_mul]
  have hneg : (-L) ^ (n - 1) = (-1 : ℝ) ^ (n - 1) • L ^ (n - 1) := by
    rw [← neg_one_smul ℝ L, smul_pow]
  rw [hneg, smul_mul_assoc, map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow]
  norm_num

end OrthogonalIntersection

/-! ### Part 6: Canonical Projective Dual-Number Model for Every Dimension `n ≥ 1` -/

section ProjectiveModel

open Polynomial

/-- The truncated polynomial ring $\mathbb{R}[X] / (X^n)$ modeling the algebra of closed
$(p, p)$-forms on $\mathbb{P}^{n-1}(\mathbb{C})$ (with generator $X = c_1(\mathcal{O}(1))$). -/
abbrev TruncatedFormRing (n : ℕ) : Type :=
  AdjoinRoot ((X : ℝ[X]) ^ n)

/-- The canonical Faltings–Gillet–Soulé projective arithmetic Chow ring model
$\bigl(\mathbb{R}[X] / (X^n)\bigr)[\varepsilon]$ of arithmetic dimension `n`, built as the dual
numbers (`DualNumber`) over `TruncatedFormRing n`. -/
abbrev ProjectiveArithChowRing (n : ℕ) : Type :=
  DualNumber (TruncatedFormRing n)

/-- The canonical closed-form hyperplane class $H := [X] \in \mathbb{R}[X] / (X^n)$. -/
noncomputable def truncatedHyperplane (n : ℕ) : TruncatedFormRing n :=
  AdjoinRoot.root ((X : ℝ[X]) ^ n)

/-- Definitional unfolding of `truncatedHyperplane`. -/
theorem truncatedHyperplane_def (n : ℕ) :
    truncatedHyperplane n = AdjoinRoot.root ((X : ℝ[X]) ^ n) := rfl

/-- The `n`-th power of the hyperplane class vanishes in `TruncatedFormRing n`. -/
@[simp, grind =]
theorem truncatedHyperplane_pow_self (n : ℕ) :
    truncatedHyperplane n ^ n = 0 := by
  have h := AdjoinRoot.eval₂_root ((X : ℝ[X]) ^ n)
  simpa [truncatedHyperplane_def] using h

/-- Extraction of the `k`-th degree coefficient of an element of `TruncatedFormRing n` via
reduction modulo the monic polynomial $X^n$. -/
noncomputable def truncatedCoeff (n k : ℕ) : TruncatedFormRing n →ₗ[ℝ] ℝ :=
  (Polynomial.lcoeff ℝ k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n))

/-- Definitional unfolding of `truncatedCoeff`. -/
theorem truncatedCoeff_def (n k : ℕ) :
    truncatedCoeff n k =
      (Polynomial.lcoeff ℝ k).comp (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow n)) := rfl

/-- Evaluation of `truncatedCoeff n k` on `AdjoinRoot.mk (X^n) p`. -/
@[simp, grind =]
theorem truncatedCoeff_mk (n k : ℕ) (p : ℝ[X]) :
    truncatedCoeff n k (AdjoinRoot.mk ((X : ℝ[X]) ^ n) p) = (p %ₘ (X : ℝ[X]) ^ n).coeff k := rfl

private theorem modByMonic_X_pow_coeff (n k : ℕ) (p : ℝ[X]) (hk : k < n) :
    (p %ₘ (X : ℝ[X]) ^ n).coeff k = p.coeff k := by
  have hdiv := Polynomial.modByMonic_add_div p (q := (X : ℝ[X]) ^ n)
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff k) hdiv
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul'] at hcoeff
  rw [ite_eq_right (not_le.mpr hk), add_zero] at hcoeff
  exact hcoeff

/-- For `k < n`, `truncatedCoeff n k` recovers the `k`-th polynomial coefficient of any
representative `p : ℝ[X]`. -/
theorem truncatedCoeff_mk_of_lt {n k : ℕ} (hk : k < n) (p : ℝ[X]) :
    truncatedCoeff n k (AdjoinRoot.mk ((X : ℝ[X]) ^ n) p) = p.coeff k :=
  modByMonic_X_pow_coeff n k p hk

/-- Evaluation of `truncatedCoeff n k` on powers of the hyperplane class `truncatedHyperplane n ^ j`
for `k < n`. -/
theorem truncatedCoeff_hyperplane_pow {n k : ℕ} (hk : k < n) (j : ℕ) :
    truncatedCoeff n k (truncatedHyperplane n ^ j) = if j = k then 1 else 0 := by
  have hmk : truncatedHyperplane n ^ j = AdjoinRoot.mk ((X : ℝ[X]) ^ n) ((X : ℝ[X]) ^ j) := by
    rw [truncatedHyperplane_def, ← AdjoinRoot.mk_X, ← map_pow]
  rw [hmk, truncatedCoeff_mk_of_lt hk, Polynomial.coeff_X_pow]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Complex integration functional on `TruncatedFormRing n`: extraction of the top-degree
coefficient $[X^{n-1}]$. -/
noncomputable def truncatedComplexInt (n : ℕ) : TruncatedFormRing n →ₗ[ℝ] ℝ :=
  truncatedCoeff n (n - 1)

/-- Definitional unfolding of `truncatedComplexInt`. -/
theorem truncatedComplexInt_def (n : ℕ) :
    truncatedComplexInt n = truncatedCoeff n (n - 1) := rfl

/-- Evaluation of `truncatedComplexInt n` on a polynomial class when `1 ≤ n`. -/
theorem truncatedComplexInt_mk {n : ℕ} (hn : 1 ≤ n) (p : ℝ[X]) :
    truncatedComplexInt n (AdjoinRoot.mk ((X : ℝ[X]) ^ n) p) = p.coeff (n - 1) :=
  truncatedCoeff_mk_of_lt (by omega) p

/-- The hyperplane class on $\mathbb{P}^{n-1}$ has unit complex top-degree integral:
`truncatedComplexInt n (truncatedHyperplane n ^ (n - 1)) = 1` for every `n ≥ 1`. -/
@[simp, grind =]
theorem truncatedComplexInt_hyperplane_pow {n : ℕ} (hn : 1 ≤ n) :
    truncatedComplexInt n (truncatedHyperplane n ^ (n - 1)) = 1 := by
  rw [truncatedComplexInt_def, truncatedCoeff_hyperplane_pow (by omega)]
  simp

/-- Poincaré-duality nondegeneracy of `truncatedComplexInt n` on `TruncatedFormRing n` for every
`n ≥ 1`: if `truncatedComplexInt n (ω * g) = 0` for all `g`, then `ω = 0`. -/
theorem truncatedComplexInt_nondeg {n : ℕ} (hn : 1 ≤ n) (ω : TruncatedFormRing n)
    (hω : ∀ g : TruncatedFormRing n, truncatedComplexInt n (ω * g) = 0) :
    ω = 0 := by
  induction ω using AdjoinRoot.induction_on with | ih p =>
  have hzero : ∀ k < n, p.coeff k = 0 := by
    intro k hk
    have hmul := hω (AdjoinRoot.mk ((X : ℝ[X]) ^ n) ((X : ℝ[X]) ^ (n - 1 - k)))
    rw [← map_mul, truncatedComplexInt_mk hn] at hmul
    have hdeg : n - 1 - k ≤ n - 1 := Nat.sub_le _ _
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    rw [mul_comm, Polynomial.coeff_X_pow_mul', ite_eq_left hdeg, hidx] at hmul
    exact hmul
  have hmod : p %ₘ (X : ℝ[X]) ^ n = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < n
    · rw [modByMonic_X_pow_coeff n k p hk, hzero k hk]
    · have hlt : (p %ₘ (X : ℝ[X]) ^ n).degree < ((X : ℝ[X]) ^ n).degree :=
        Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow n)
      rw [Polynomial.degree_X_pow] at hlt
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hlt (by exact_mod_cast not_lt.mp hk))
  have hmk := AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow n (R := ℝ))
    (AdjoinRoot.mk ((X : ℝ[X]) ^ n) p)
  rw [AdjoinRoot.modByMonicHom_mk, hmod, map_zero] at hmk
  exact hmk.symm

/-- The Chern-form `ℝ`-algebra homomorphism `ProjectiveArithChowRing n →ₐ[ℝ] TruncatedFormRing n`
projecting `(ω, α) ↦ ω`. -/
noncomputable def projectiveChern (n : ℕ) :
    ProjectiveArithChowRing n →ₐ[ℝ] TruncatedFormRing n :=
  TrivSqZeroExt.fstHom ℝ (TruncatedFormRing n) (TruncatedFormRing n)

/-- Definitional unfolding of `projectiveChern`. -/
theorem projectiveChern_def (n : ℕ) :
    projectiveChern n =
      TrivSqZeroExt.fstHom ℝ (TruncatedFormRing n) (TruncatedFormRing n) := rfl

/-- Evaluation of `projectiveChern n` returns the first dual-number component. -/
@[simp, grind =]
theorem projectiveChern_apply (n : ℕ) (x : ProjectiveArithChowRing n) :
    projectiveChern n x = TrivSqZeroExt.fst x := rfl

/-- Purely archimedean closed-form embedding `TruncatedFormRing n →ₗ[ℝ] ProjectiveArithChowRing n`
sending `α ↦ (0, α) = α • ε`. -/
noncomputable def projectivePureArchClosed (n : ℕ) :
    TruncatedFormRing n →ₗ[ℝ] ProjectiveArithChowRing n :=
  (TrivSqZeroExt.inrHom (TruncatedFormRing n) (TruncatedFormRing n)).restrictScalars ℝ

/-- Definitional unfolding of `projectivePureArchClosed`. -/
theorem projectivePureArchClosed_def (n : ℕ) :
    projectivePureArchClosed n =
      (TrivSqZeroExt.inrHom (TruncatedFormRing n) (TruncatedFormRing n)).restrictScalars ℝ := rfl

/-- Evaluation of `projectivePureArchClosed n` returns `TrivSqZeroExt.inr α`. -/
@[simp, grind =]
theorem projectivePureArchClosed_apply (n : ℕ) (α : TruncatedFormRing n) :
    projectivePureArchClosed n α = TrivSqZeroExt.inr α := rfl

/-- Arithmetic degree functional `ProjectiveArithChowRing n →ₗ[ℝ] ℝ` parameterized by a real
background slope `c₀ : ℝ`, sending
`(ω, α) ↦ c₀ * truncatedComplexInt n ω + truncatedComplexInt n α`. -/
noncomputable def projectiveArithDeg (n : ℕ) (c₀ : ℝ) :
    ProjectiveArithChowRing n →ₗ[ℝ] ℝ :=
  c₀ • (truncatedComplexInt n).comp (projectiveChern n).toLinearMap +
    (truncatedComplexInt n).comp
      ((TrivSqZeroExt.sndHom (TruncatedFormRing n) (TruncatedFormRing n)).restrictScalars ℝ)

/-- Definitional unfolding of `projectiveArithDeg`. -/
theorem projectiveArithDeg_def (n : ℕ) (c₀ : ℝ) :
    projectiveArithDeg n c₀ =
      c₀ • (truncatedComplexInt n).comp (projectiveChern n).toLinearMap +
        (truncatedComplexInt n).comp
          ((TrivSqZeroExt.sndHom (TruncatedFormRing n) (TruncatedFormRing n)).restrictScalars ℝ) :=
  rfl

/-- Evaluation of `projectiveArithDeg n c₀` on an element `x : ProjectiveArithChowRing n`. -/
@[simp, grind =]
theorem projectiveArithDeg_apply (n : ℕ) (c₀ : ℝ) (x : ProjectiveArithChowRing n) :
    projectiveArithDeg n c₀ x =
      c₀ * truncatedComplexInt n (TrivSqZeroExt.fst x) +
        truncatedComplexInt n (TrivSqZeroExt.snd x) := rfl

/-- The canonical projective dual-number model `ProjectiveArithChowRing n` satisfies
`IsArithmeticChowRing` for every dimension `n : ℕ` and every background parameter `c₀ : ℝ`. -/
theorem isArithmeticChowRing_projective (n : ℕ) (c₀ : ℝ) :
    IsArithmeticChowRing n (projectiveArithDeg n c₀) (projectiveChern n)
      (truncatedComplexInt n) (projectivePureArchClosed n) where
  chern_pureArchClosed α := by simp
  pureArchClosed_mul_pureArchClosed α β := by
    rw [projectivePureArchClosed_apply, projectivePureArchClosed_apply, TrivSqZeroExt.inr_mul_inr]
  mul_pureArchClosed x α := by
    ext
    · simp
    · simp [mul_comm]
  arithDeg_pureArchClosed α := by simp

/-- The canonical arithmetic hyperplane class `L̂ := (H, h • 1)` in `ProjectiveArithChowRing n`
with constant-metric shift parameter `h : ℝ`. -/
noncomputable def projectiveHyperplaneClass (n : ℕ) (h : ℝ) : ProjectiveArithChowRing n :=
  TrivSqZeroExt.inl (truncatedHyperplane n) +
    projectivePureArchClosed n (h • (1 : TruncatedFormRing n))

/-- Definitional unfolding of `projectiveHyperplaneClass`. -/
theorem projectiveHyperplaneClass_def (n : ℕ) (h : ℝ) :
    projectiveHyperplaneClass n h =
      TrivSqZeroExt.inl (truncatedHyperplane n) +
        projectivePureArchClosed n (h • (1 : TruncatedFormRing n)) := rfl

/-- The Chern form of `projectiveHyperplaneClass n h` is `truncatedHyperplane n`. -/
@[grind =]
theorem projectiveChern_hyperplaneClass (n : ℕ) (h : ℝ) :
    projectiveChern n (projectiveHyperplaneClass n h) = truncatedHyperplane n := by
  simp [projectiveHyperplaneClass_def]

/-- The complex volume of `projectiveHyperplaneClass n h` is `1` for every `n ≥ 1`. -/
@[simp, grind =]
theorem complexVol_projectiveHyperplaneClass {n : ℕ} (hn : 1 ≤ n) (h : ℝ) :
    complexVol (projectiveChern n) (truncatedComplexInt n) n (projectiveHyperplaneClass n h) =
      1 := by
  rw [complexVol_def, projectiveChern_hyperplaneClass, truncatedComplexInt_hyperplane_pow hn]

/-- The arithmetic volume of `projectiveHyperplaneClass n h` equals `n * h` for every `n ≥ 1`
(since $H^n = 0$ in $\mathbb{R}[X] / (X^n)$ and `constMetric` shifts the volume by `n * h`). -/
theorem arithVol_projectiveHyperplaneClass {n : ℕ} (hn : 1 ≤ n) (c₀ h : ℝ) :
    arithVol (projectiveArithDeg n c₀) n (projectiveHyperplaneClass n h) = (n : ℝ) * h := by
  have hInst := isArithmeticChowRing_projective n c₀
  have hshift := @arithVol_add_constMetric _ _ _ _ _ _ n _ _ _ _ hInst n hn
    (TrivSqZeroExt.inl (truncatedHyperplane n)) h
  have hinl_pow :
      (TrivSqZeroExt.inl (truncatedHyperplane n) : ProjectiveArithChowRing n) ^ n = 0 := by
    rw [← TrivSqZeroExt.inlHom_apply, ← map_pow, truncatedHyperplane_pow_self, map_zero]
  have hvol0 : arithVol (projectiveArithDeg n c₀) n
      (TrivSqZeroExt.inl (truncatedHyperplane n)) = 0 := by
    rw [arithVol_def, hinl_pow, map_zero]
  have hcvol : complexVol (projectiveChern n) (truncatedComplexInt n) n
      (TrivSqZeroExt.inl (truncatedHyperplane n)) = 1 := by
    rw [complexVol_def, projectiveChern_apply, TrivSqZeroExt.fst_inl,
      truncatedComplexInt_hyperplane_pow hn]
  rw [projectiveHyperplaneClass_def]
  change arithVol (projectiveArithDeg n c₀) n
      (TrivSqZeroExt.inl (truncatedHyperplane n) +
        constMetric (projectivePureArchClosed n) h) = (n : ℝ) * h
  rw [hshift, hvol0, hcvol]
  ring

end ProjectiveModel

/-! ### Part 7: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsArithmeticChowRing` in every arithmetic dimension `n ≥ 1`, realized
by the projective dual-number model `ProjectiveArithChowRing n` with nondegenerate complex integral
and an explicit class of complex volume `1` and arithmetic volume `n`. -/
theorem exists_isArithmeticChowRing (n : ℕ) (hn : 1 ≤ n) :
    ∃ (arithDeg : ProjectiveArithChowRing n →ₗ[ℝ] ℝ)
      (chern : ProjectiveArithChowRing n →ₐ[ℝ] TruncatedFormRing n)
      (complexInt : TruncatedFormRing n →ₗ[ℝ] ℝ)
      (pureArchClosed : TruncatedFormRing n →ₗ[ℝ] ProjectiveArithChowRing n)
      (L : ProjectiveArithChowRing n),
      IsArithmeticChowRing n arithDeg chern complexInt pureArchClosed ∧
        (∀ ω : TruncatedFormRing n, (∀ g, complexInt (ω * g) = 0) → ω = 0) ∧
        complexVol chern complexInt n L = 1 ∧
        arithVol arithDeg n L = (n : ℝ) := by
  refine ⟨projectiveArithDeg n 0, projectiveChern n, truncatedComplexInt n,
    projectivePureArchClosed n, projectiveHyperplaneClass n 1,
    isArithmeticChowRing_projective n 0,
    truncatedComplexInt_nondeg hn,
    complexVol_projectiveHyperplaneClass hn 1, ?_⟩
  rw [arithVol_projectiveHyperplaneClass hn 0 1, mul_one]

/-- Explicit dimension-2 positive witness (`n = 2`, arithmetic surface
$\mathbb{P}^1_{\mathbb{Z}}$): the hyperplane class with height parameter `1` has complex volume `1`
and arithmetic volume `2`. -/
theorem exists_isArithmeticChowRing_dimTwo :
    IsArithmeticChowRing 2 (projectiveArithDeg 2 0) (projectiveChern 2)
      (truncatedComplexInt 2) (projectivePureArchClosed 2) ∧
      complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
        (projectiveHyperplaneClass 2 1) = 1 ∧
      arithVol (projectiveArithDeg 2 0) 2 (projectiveHyperplaneClass 2 1) = 2 := by
  refine ⟨isArithmeticChowRing_projective 2 0,
    complexVol_projectiveHyperplaneClass (by norm_num) 1, ?_⟩
  rw [arithVol_projectiveHyperplaneClass (by norm_num) 0 1]
  norm_num

/-- Explicit dimension-3 positive witness (`n = 3`, arithmetic threefolds
$\mathbb{P}^2_{\mathbb{Z}}$): the hyperplane class with height parameter `1` has complex volume `1`
and arithmetic volume `3`. -/
theorem exists_isArithmeticChowRing_dimThree :
    IsArithmeticChowRing 3 (projectiveArithDeg 3 0) (projectiveChern 3)
      (truncatedComplexInt 3) (projectivePureArchClosed 3) ∧
      complexVol (projectiveChern 3) (truncatedComplexInt 3) 3
        (projectiveHyperplaneClass 3 1) = 1 ∧
      arithVol (projectiveArithDeg 3 0) 3 (projectiveHyperplaneClass 3 1) = 3 := by
  refine ⟨isArithmeticChowRing_projective 3 0,
    complexVol_projectiveHyperplaneClass (by norm_num) 1, ?_⟩
  rw [arithVol_projectiveHyperplaneClass (by norm_num) 0 1]
  norm_num

/-- Explicit dimension-4 positive witness (`n = 4`, arithmetic fourfolds
$\mathbb{P}^3_{\mathbb{Z}}$): the hyperplane class with height parameter `1` has complex volume `1`
and arithmetic volume `4`. -/
theorem exists_isArithmeticChowRing_dimFour :
    IsArithmeticChowRing 4 (projectiveArithDeg 4 0) (projectiveChern 4)
      (truncatedComplexInt 4) (projectivePureArchClosed 4) ∧
      complexVol (projectiveChern 4) (truncatedComplexInt 4) 4
        (projectiveHyperplaneClass 4 1) = 1 ∧
      arithVol (projectiveArithDeg 4 0) 4 (projectiveHyperplaneClass 4 1) = 4 := by
  refine ⟨isArithmeticChowRing_projective 4 0,
    complexVol_projectiveHyperplaneClass (by norm_num) 1, ?_⟩
  rw [arithVol_projectiveHyperplaneClass (by norm_num) 0 1]
  norm_num

/-- Non-tautology witness showing that the square-zero law `pureArchClosed α * pureArchClosed β = 0`
is genuinely independent of the remaining axioms: on the product algebra
`TruncatedFormRing n × TruncatedFormRing n` (where `(0, 1) * (0, 1) = (0, 1) ≠ 0` instead of
`ε^2 = 0`), the first projection `chern (ω, α) = ω`, second-factor embedding
`pureArchClosed α = (0, α)`, and degree `arithDeg (ω, α) = complexInt α` satisfy
`chern (pureArchClosed α) = 0` and `arithDeg (pureArchClosed α) = complexInt α`, yet fail
`IsArithmeticChowRing` whenever `n ≥ 1`. -/
theorem exists_not_isArithmeticChowRing (n : ℕ) (hn : 1 ≤ n) :
    ∃ (arithDeg : (TruncatedFormRing n × TruncatedFormRing n) →ₗ[ℝ] ℝ)
      (chern : (TruncatedFormRing n × TruncatedFormRing n) →ₐ[ℝ] TruncatedFormRing n)
      (complexInt : TruncatedFormRing n →ₗ[ℝ] ℝ)
      (pureArchClosed : TruncatedFormRing n →ₗ[ℝ] (TruncatedFormRing n × TruncatedFormRing n)),
      (∀ α, chern (pureArchClosed α) = 0) ∧
        (∀ α, arithDeg (pureArchClosed α) = complexInt α) ∧
        ¬ IsArithmeticChowRing n arithDeg chern complexInt pureArchClosed := by
  let chernBad : (TruncatedFormRing n × TruncatedFormRing n) →ₐ[ℝ] TruncatedFormRing n :=
    AlgHom.fst ℝ (TruncatedFormRing n) (TruncatedFormRing n)
  let pureBad : TruncatedFormRing n →ₗ[ℝ] (TruncatedFormRing n × TruncatedFormRing n) :=
    LinearMap.inr ℝ (TruncatedFormRing n) (TruncatedFormRing n)
  let degBad : (TruncatedFormRing n × TruncatedFormRing n) →ₗ[ℝ] ℝ :=
    (truncatedComplexInt n).comp (LinearMap.snd ℝ (TruncatedFormRing n) (TruncatedFormRing n))
  refine ⟨degBad, chernBad, truncatedComplexInt n, pureBad,
    fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ ?_⟩
  have hmul := h.pureArchClosed_mul_pureArchClosed 1 1
  have hsnd : (pureBad 1 * pureBad 1).2 = (0 : TruncatedFormRing n) :=
    congrArg Prod.snd hmul
  have hone : (1 : TruncatedFormRing n) = 0 := by
    simpa [pureBad] using hsnd
  have h10 : truncatedComplexInt n (truncatedHyperplane n ^ (n - 1)) = 0 := by
    have hpow : truncatedHyperplane n ^ (n - 1) = (0 : TruncatedFormRing n) := by
      calc
        truncatedHyperplane n ^ (n - 1) = truncatedHyperplane n ^ (n - 1) * 1 := (mul_one _).symm
        _ = truncatedHyperplane n ^ (n - 1) * 0 := by rw [hone]
        _ = 0 := mul_zero _
    rw [hpow, map_zero]
  rw [truncatedComplexInt_hyperplane_pow hn] at h10
  norm_num at h10

end Witnesses

end AlgebraicGeometry.Arakelov
