module

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.MonomialBasis
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bivariate Orthogonal Polynomial Systems and Vector Three-Term Relations

This module formalizes orthogonal polynomial systems in two real variables with respect to a
normalized positive-definite bivariate measure $\mu$ on $\Omega \subseteq \mathbb{R}^2$,
following Dunkl--Xu. Representing degree-$n$ blocks as column vectors
$\mathbb{P}_n \in \mathcal{M}_{(n+1) \times 1}(\Pi)$, we construct the unique monic OPS via
block Gram--Schmidt, prove positive definiteness of all Gram matrices $H_n$ and square-root
orthonormalization $\widetilde{\mathbb{P}}_n = H_n^{-1/2}\mathbb{P}_n$, establish the monic and
orthonormal vector three-term relations with sharp subdiagonal ranks, and derive parametric
continuity (`ContinuousOn`) and differentiability (`DifferentiableWithinAt`) from moment regularity.

## Main declarations

* `MeasureTheory.IsPosDefBivMeasure`, `MeasureTheory.bivMoment`, `MeasureTheory.bivPolyInner`,
  `MeasureTheory.bivMatrixInner`: positive-definite measures, moments, scalar/matrix pairings.
* `MeasureTheory.IsBivOrthogonalPolySystem`, `MeasureTheory.IsMutuallyOrthogonalBivPolySystem`,
  `MeasureTheory.IsOrthonormalBivPolySystem`,
  `MeasureTheory.posDef_bivMatrixInner_self_of_isBivPolySystem`: OPS classes & Gram positivity.
* `MeasureTheory.bivMonicOPS`, `MeasureTheory.bivGramMatrix`, `MeasureTheory.bivOrthonormalOPS`,
  `MeasureTheory.existsUnique_monicBivOrthogonalPolySystem`: monic OPS, uniqueness, orthonormal.
* `MeasureTheory.bivMonicRecurrenceD`, `MeasureTheory.bivMonicRecurrenceC`,
  `MeasureTheory.bivMonicRecurrenceDSum`, `MeasureTheory.bivMonicRecurrenceCSum`,
  `MeasureTheory.bivOrthonormalRecurrenceA`, `MeasureTheory.bivOrthonormalRecurrenceB`: monic &
  orthonormal three-term recurrence matrices, rank theorems, and square-root conjugation formulas.
* `MeasureTheory.continuousOn_bivDegreeBlock_bivMonicOPS`,
  `MeasureTheory.continuousOn_bivGramMatrix`, `MeasureTheory.continuousOn_inv_bivGramMatrix`,
  `MeasureTheory.continuousOn_bivMonicRecurrenceD`,
  `MeasureTheory.continuousOn_bivMonicRecurrenceC`,
  `MeasureTheory.differentiableWithinAt_bivDegreeBlock_bivMonicOPS`,
  `MeasureTheory.differentiableWithinAt_bivGramMatrix`,
  `MeasureTheory.differentiableWithinAt_inv_bivGramMatrix`,
  `MeasureTheory.differentiableWithinAt_bivMonicRecurrenceD`,
  `MeasureTheory.differentiableWithinAt_bivMonicRecurrenceC`: parametric moment regularity.
-/

@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace MeasureTheory

open MvPolynomial
section FixedMeasure
variable {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}

/-! ### Part 1: Positive-Definite Bivariate Measures, Moments, and Matrix Pairings -/

/-- Normalized positive-definite bivariate measure on `Ω ⊆ ℝ × ℝ`: every monomial $x^h y^k$ is
`μ`-integrable on `Ω`, $\int_{\Omega} 1\,\mathrm{d}\mu = 1$, and $\int_{\Omega} p^2\,\mathrm{d}\mu
> 0$ for all nonzero $p \in \Pi$. -/
def IsPosDefBivMeasure (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) : Prop :=
  (∀ h k : ℕ, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k) Ω μ) ∧ ∫ _ in Ω, (1 : ℝ) ∂μ = 1 ∧
    ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 → 0 < ∫ z in Ω, (bivEval p z) ^ 2 ∂μ
@[simp, grind =] theorem isPosDefBivMeasure_iff :
    IsPosDefBivMeasure μ Ω ↔ (∀ h k : ℕ, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k) Ω μ) ∧
        ∫ _ in Ω, (1 : ℝ) ∂μ = 1 ∧ ∀ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 →
          0 < ∫ z in Ω, (bivEval p z) ^ 2 ∂μ := Iff.rfl
/-- Monomial integrability on `Ω` extracted from `IsPosDefBivMeasure`. -/
theorem IsPosDefBivMeasure.integrableOn_monomial (hμ : IsPosDefBivMeasure μ Ω) (h k : ℕ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k) Ω μ := hμ.1 h k
/-- Unit normalization $\int_{\Omega} 1\,\mathrm{d}\mu = 1$ extracted from `IsPosDefBivMeasure`. -/
theorem IsPosDefBivMeasure.setIntegral_one
    (hμ : IsPosDefBivMeasure μ Ω) : ∫ _ in Ω, (1 : ℝ) ∂μ = 1 := hμ.2.1
/-- Strict $L^2(\Omega, \mu)$ positivity on nonzero polynomials from `IsPosDefBivMeasure`. -/
theorem IsPosDefBivMeasure.setIntegral_bivEval_sq_pos
    (hμ : IsPosDefBivMeasure μ Ω) {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    0 < ∫ z in Ω, (bivEval p z) ^ 2 ∂μ := hμ.2.2 p hp
/-- The restricted measure `μ.restrict Ω` is finite for any positive-definite measure. -/
theorem IsPosDefBivMeasure.isFiniteMeasure_restrict
    (hμ : IsPosDefBivMeasure μ Ω) : IsFiniteMeasure (μ.restrict Ω) :=
  (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    (by simpa [IntegrableOn] using hμ.integrableOn_monomial 0 0)
/-- The total real mass `(μ.restrict Ω).real Set.univ` equals `1`. -/
theorem IsPosDefBivMeasure.measureReal_restrict_univ
    (hμ : IsPosDefBivMeasure μ Ω) : (μ.restrict Ω).real Set.univ = 1 := by
  simpa [integral_const] using hμ.setIntegral_one
/-- The zero measure on `ℝ × ℝ` is never a normalized positive-definite bivariate measure. -/
theorem not_isPosDefBivMeasure_zero (Ω : Set (ℝ × ℝ)) :
    ¬ IsPosDefBivMeasure (0 : Measure (ℝ × ℝ)) Ω := fun h0 ↦ by
  have h1 := h0.setIntegral_one; simp at h1
/-- Every real bivariate polynomial is integrable on `Ω` under `IsPosDefBivMeasure`. -/
theorem integrableOn_bivEval
    (hμ : IsPosDefBivMeasure μ Ω) (p : MvPolynomial (Fin 2) ℝ) : IntegrableOn (bivEval p) Ω μ := by
  classical
  have heq : bivEval p = fun z : ℝ × ℝ ↦ ∑ d ∈ p.support, p.coeff d * (z.1 ^ d 0 * z.2 ^ d 1) := by
    funext z; conv_lhs => rw [as_sum p]
    rw [bivEval_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmon := congr_arg (fun e ↦ monomial e (p.coeff d)) (eq_bivBideg d)
    rw [hmon, bivEval_monomial_bivBideg, mul_assoc]
  rw [heq]
  exact integrable_finsetSum _ fun d _ ↦ (hμ.integrableOn_monomial (d 0) (d 1)).const_mul _
/-- Pointwise products of bivariate polynomial evaluations are integrable on `Ω`. -/
theorem integrableOn_bivEval_mul (hμ : IsPosDefBivMeasure μ Ω) (p q : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ bivEval p z * bivEval q z) Ω μ := by
  rw [show (fun z ↦ bivEval p z * bivEval q z) =
    bivEval (p * q) from funext fun z ↦ (bivEval_mul p q z).symm]
  exact integrableOn_bivEval hμ (p * q)
/-- Pointwise squares of bivariate polynomial evaluations are integrable on `Ω`. -/
theorem integrableOn_bivEval_sq (hμ : IsPosDefBivMeasure μ Ω) (p : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun z : ℝ × ℝ ↦ (bivEval p z) ^ 2) Ω μ := by
  rw [show (fun z ↦ (bivEval p z) ^ 2) =
    bivEval (p ^ 2) from funext fun z ↦ (bivEval_pow p 2 z).symm]
  exact integrableOn_bivEval hμ (p ^ 2)
/-- Every real bivariate polynomial belongs to $L^2(\Omega, \mu)$ under `IsPosDefBivMeasure`. -/
theorem memLp_two_bivEval (hμ : IsPosDefBivMeasure μ Ω) (p : MvPolynomial (Fin 2) ℝ) :
    MemLp (bivEval p) 2 (μ.restrict Ω) :=
  (memLp_two_iff_integrable_sq (aestronglyMeasurable_bivEval p)).mpr (integrableOn_bivEval_sq hμ p)
/-- The `(h, k)`-th bivariate moment $\omega_{h, k} = \int_{\Omega} x^h y^k\,\mathrm{d}\mu$. -/
noncomputable def bivMoment (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (h k : ℕ) : ℝ :=
  ∫ z in Ω, z.1 ^ h * z.2 ^ k ∂μ
theorem bivMoment_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (h k : ℕ) :
    bivMoment μ Ω h k = ∫ z in Ω, z.1 ^ h * z.2 ^ k ∂μ := rfl
/-- The `(0, 0)` moment equals `1` for a normalized positive-definite measure. -/
theorem bivMoment_zero_zero (hμ : IsPosDefBivMeasure μ Ω) : bivMoment μ Ω 0 0 = 1 := by
  simpa [bivMoment_def] using hμ.setIntegral_one
/-- Scalar polynomial inner product
$\langle p, q \rangle = \int_{\Omega} p(x, y) q(x, y)\,\mathrm{d}\mu(x, y)$. -/
noncomputable def bivPolyInner (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p q : MvPolynomial (Fin 2) ℝ) : ℝ := ∫ z in Ω, bivEval p z * bivEval q z ∂μ
theorem bivPolyInner_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (p q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p q = ∫ z in Ω, bivEval p z * bivEval q z ∂μ := rfl
/-- Symmetry of the scalar polynomial inner product. -/
theorem bivPolyInner_comm (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (p q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p q = bivPolyInner μ Ω q p := by simp only [bivPolyInner_def, mul_comm]
@[simp, grind =] theorem bivPolyInner_zero_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (q : MvPolynomial (Fin 2) ℝ) : bivPolyInner μ Ω 0 q = 0 := by simp [bivPolyInner_def]
@[simp, grind =] theorem bivPolyInner_zero_right (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p : MvPolynomial (Fin 2) ℝ) : bivPolyInner μ Ω p 0 = 0 := by simp [bivPolyInner_def]
@[simp, grind =] theorem bivPolyInner_neg_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p q : MvPolynomial (Fin 2) ℝ) : bivPolyInner μ Ω (-p) q = -bivPolyInner μ Ω p q := by
  simp [bivPolyInner_def, integral_neg]
@[simp, grind =] theorem bivPolyInner_neg_right (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p q : MvPolynomial (Fin 2) ℝ) : bivPolyInner μ Ω p (-q) = -bivPolyInner μ Ω p q := by
  simp [bivPolyInner_def, integral_neg]
@[simp, grind =] theorem bivPolyInner_smul_left (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (r : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω (r • p) q = r * bivPolyInner μ Ω p q := by
  simp [bivPolyInner_def, mul_assoc, integral_const_mul]
@[simp, grind =] theorem bivPolyInner_smul_right (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (r : ℝ) (p q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p (r • q) = r * bivPolyInner μ Ω p q := by
  rw [bivPolyInner_comm, bivPolyInner_smul_left, bivPolyInner_comm]
/-- Left additivity of `bivPolyInner`. -/
theorem bivPolyInner_add_left (hμ : IsPosDefBivMeasure μ Ω) (p₁ p₂ q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω (p₁ + p₂) q = bivPolyInner μ Ω p₁ q + bivPolyInner μ Ω p₂ q := by
  simp only [bivPolyInner_def, bivEval_add, add_mul]
  exact integral_add (integrableOn_bivEval_mul hμ p₁ q) (integrableOn_bivEval_mul hμ p₂ q)
/-- Right additivity of `bivPolyInner`. -/
theorem bivPolyInner_add_right (hμ : IsPosDefBivMeasure μ Ω) (p q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p (q₁ + q₂) = bivPolyInner μ Ω p q₁ + bivPolyInner μ Ω p q₂ := by
  rw [bivPolyInner_comm, bivPolyInner_add_left hμ, bivPolyInner_comm μ Ω q₁ p,
    bivPolyInner_comm μ Ω q₂ p]
/-- Left subtraction linearity of `bivPolyInner`. -/
theorem bivPolyInner_sub_left (hμ : IsPosDefBivMeasure μ Ω) (p₁ p₂ q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω (p₁ - p₂) q = bivPolyInner μ Ω p₁ q - bivPolyInner μ Ω p₂ q := by
  rw [sub_eq_add_neg, bivPolyInner_add_left hμ, bivPolyInner_neg_left, sub_eq_add_neg]
/-- Right subtraction linearity of `bivPolyInner`. -/
theorem bivPolyInner_sub_right (hμ : IsPosDefBivMeasure μ Ω) (p q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p (q₁ - q₂) = bivPolyInner μ Ω p q₁ - bivPolyInner μ Ω p q₂ := by
  rw [sub_eq_add_neg, bivPolyInner_add_right hμ, bivPolyInner_neg_right, sub_eq_add_neg]
/-- Finite-sum linearity in the first argument of `bivPolyInner`. -/
theorem bivPolyInner_sum_left {ι : Type*}
    (hμ : IsPosDefBivMeasure μ Ω) (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℝ)
    (q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω (∑ i ∈ s, f i) q = ∑ i ∈ s, bivPolyInner μ Ω (f i) q := by
  simp only [bivPolyInner_def, bivEval_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ ↦ integrableOn_bivEval_mul hμ (f i) q
/-- Finite-sum linearity in the second argument of `bivPolyInner`. -/
theorem bivPolyInner_sum_right {ι : Type*}
    (hμ : IsPosDefBivMeasure μ Ω) (p : MvPolynomial (Fin 2) ℝ) (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p (∑ i ∈ s, g i) = ∑ i ∈ s, bivPolyInner μ Ω p (g i) := by
  rw [bivPolyInner_comm, bivPolyInner_sum_left hμ]
  exact Finset.sum_congr rfl fun i _ ↦ bivPolyInner_comm μ Ω (g i) p
/-- Nonnegativity of `bivPolyInner p p`. -/
theorem bivPolyInner_self_nonneg (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p : MvPolynomial (Fin 2) ℝ) : 0 ≤ bivPolyInner μ Ω p p :=
  integral_nonneg fun z ↦ mul_self_nonneg (bivEval p z)
/-- Strict positivity of `bivPolyInner p p` for nonzero `p`. -/
theorem bivPolyInner_self_pos
    (hμ : IsPosDefBivMeasure μ Ω) {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    0 < bivPolyInner μ Ω p p := by
  simpa only [bivPolyInner_def, sq] using hμ.setIntegral_bivEval_sq_pos hp
/-- Definiteness of `bivPolyInner`: $\langle p, p \rangle = 0 \iff p = 0$. -/
theorem bivPolyInner_self_eq_zero_iff (hμ : IsPosDefBivMeasure μ Ω) {p : MvPolynomial (Fin 2) ℝ} :
    bivPolyInner μ Ω p p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ (bivPolyInner_self_pos hμ hp).ne' h, fun hp ↦ by simp [hp]⟩
/-- Normalization $\langle 1, 1 \rangle = 1$ under `IsPosDefBivMeasure`. -/
theorem bivPolyInner_one_one (hμ : IsPosDefBivMeasure μ Ω) : bivPolyInner μ Ω 1 1 = 1 := by
  simpa [bivPolyInner_def] using hμ.setIntegral_one
/-- Coordinate multiplication symmetry $\langle X_i p, q \rangle = \langle p, X_i q \rangle$. -/
theorem bivPolyInner_X_mul_comm (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (i : Fin 2) (p q : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω (X i * p) q = bivPolyInner μ Ω p (X i * q) := by
  simp only [bivPolyInner_def, bivEval_mul]; congr 1; ext z; ring
/-- Monomial pairing equals the corresponding bivariate moment $\omega_{a_1+a_2, b_1+b_2}$. -/
theorem bivPolyInner_X_pow_mul_X_pow (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (a₁ b₁ a₂ b₂ : ℕ) :
    bivPolyInner μ Ω (X 0 ^ a₁ * X 1 ^ b₁)
      (X 0 ^ a₂ * X 1 ^ b₂) = bivMoment μ Ω (a₁ + a₂) (b₁ + b₂) := by
  simp only [bivPolyInner_def, bivMoment_def, bivEval_mul, bivEval_pow,
    bivEval_X_zero, bivEval_X_one]
  congr 1; ext z; rw [pow_add, pow_add]; ring
/-- Entrywise polynomial matrix pairing
$\langle A, B \rangle_{r, s} = \int_{\Omega} (A(x, y) B(x, y))_{r, s}\,\mathrm{d}\mu(x, y)$. -/
noncomputable def bivMatrixInner {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) : Matrix h l ℝ :=
  Matrix.of (fun r s ↦ ∫ z in Ω, bivEval ((A * B) r s) z ∂μ)
theorem bivMatrixInner_def {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A B = Matrix.of (fun r s ↦ ∫ z in Ω, bivEval ((A * B) r s) z ∂μ) := rfl
@[simp, grind =] theorem bivMatrixInner_apply {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) (r : h) (s : l) :
    bivMatrixInner μ Ω A B r s = ∫ z in Ω, bivEval ((A * B) r s) z ∂μ := rfl
/-- Entrywise expansion of `bivMatrixInner` as a sum of `bivPolyInner` pairings. -/
theorem bivMatrixInner_apply_eq_sum {h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) (r : h)
    (s : l) : bivMatrixInner μ Ω A B r s = ∑ j : k, bivPolyInner μ Ω (A r j) (B j s) := by
  simp only [bivMatrixInner_apply, Matrix.mul_apply, bivEval_sum, bivEval_mul, bivPolyInner_def]
  exact integral_finsetSum Finset.univ fun j _ ↦ integrableOn_bivEval_mul hμ (A r j) (B j s)
@[simp, grind =] theorem bivMatrixInner_zero_left {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (0 : Matrix h k (MvPolynomial (Fin 2) ℝ)) B = 0 :=
  Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem bivMatrixInner_zero_right {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A (0 : Matrix k l (MvPolynomial (Fin 2) ℝ)) = 0 :=
  Matrix.ext fun _ _ ↦ by simp
@[simp, grind =] theorem bivMatrixInner_neg_left {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (-A) B = -bivMatrixInner μ Ω A B :=
  Matrix.ext fun _ _ ↦ by simp [integral_neg]
@[simp, grind =] theorem bivMatrixInner_neg_right {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A (-B) = -bivMatrixInner μ Ω A B :=
  Matrix.ext fun _ _ ↦ by simp [integral_neg]
/-- Transpose symmetry $\langle A, B \rangle^{\top} = \langle B^{\top}, A^{\top} \rangle$. -/
theorem bivMatrixInner_transpose {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    (bivMatrixInner μ Ω A B)ᵀ = bivMatrixInner μ Ω Bᵀ Aᵀ := Matrix.ext fun _ _ ↦ by
  rw [Matrix.transpose_apply, bivMatrixInner_apply, bivMatrixInner_apply, ← Matrix.transpose_mul,
    Matrix.transpose_apply]
/-- Scalar polynomial multiplication commutes across `bivMatrixInner`. -/
theorem bivMatrixInner_smul_comm {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (p : MvPolynomial (Fin 2) ℝ) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (p • A) B = bivMatrixInner μ Ω A (p • B) := by
  rw [bivMatrixInner_def, bivMatrixInner_def, Matrix.smul_mul, Matrix.mul_smul]
/-- Coordinate multiplication symmetry $\langle X_i A, B \rangle = \langle A, X_i B \rangle$. -/
theorem bivMatrixInner_X_smul_comm {h k l : Type*} [Fintype k] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (i : Fin 2) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • A) B =
    bivMatrixInner μ Ω A ((X i : MvPolynomial (Fin 2) ℝ) • B) := bivMatrixInner_smul_comm _ _ _ _ _
/-- Left constant-matrix linearity $\langle M A, B \rangle = M \langle A, B \rangle$. -/
theorem bivMatrixInner_bivConstMatrix_mul_left {m h k l : Type*} [Fintype h] [Fintype k]
    (hμ : IsPosDefBivMeasure μ Ω) (M : Matrix m h ℝ) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (bivConstMatrix M * A) B = M * bivMatrixInner μ Ω A B := by
  ext r s; rw [bivMatrixInner_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  simp only [bivConstMatrix_apply, bivEval_sum, bivEval_mul, bivEval_C, bivMatrixInner_apply]
  rw [integral_finsetSum _ fun j _ ↦ (integrableOn_bivEval hμ ((A * B) j s)).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (M r j) _
/-- Right constant-matrix linearity $\langle A, B N \rangle = \langle A, B \rangle N$. -/
theorem bivMatrixInner_mul_bivConstMatrix_right {h k l n : Type*} [Fintype k] [Fintype l]
    (hμ : IsPosDefBivMeasure μ Ω) (A : Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) (N : Matrix l n ℝ) :
    bivMatrixInner μ Ω A (B * bivConstMatrix N) = bivMatrixInner μ Ω A B * N := by
  rw [← Matrix.transpose_inj, bivMatrixInner_transpose, Matrix.transpose_mul,
    ← bivConstMatrix_transpose, bivMatrixInner_bivConstMatrix_mul_left hμ,
    ← bivMatrixInner_transpose, Matrix.transpose_mul]
/-- Left additivity of `bivMatrixInner`. -/
theorem bivMatrixInner_add_left {h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A₁ A₂ : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (A₁ + A₂) B = bivMatrixInner μ Ω A₁ B + bivMatrixInner μ Ω A₂ B := by
  ext r s; simp only [bivMatrixInner_apply, Matrix.add_mul, Matrix.add_apply, bivEval_add]
  exact integral_add (integrableOn_bivEval hμ ((A₁ * B) r s))
    (integrableOn_bivEval hμ ((A₂ * B) r s))
/-- Right additivity of `bivMatrixInner`. -/
theorem bivMatrixInner_add_right {h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B₁ B₂ : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A (B₁ + B₂) = bivMatrixInner μ Ω A B₁ + bivMatrixInner μ Ω A B₂ := by
  ext r s; simp only [bivMatrixInner_apply, Matrix.mul_add, Matrix.add_apply, bivEval_add]
  exact integral_add (integrableOn_bivEval hμ ((A * B₁) r s))
    (integrableOn_bivEval hμ ((A * B₂) r s))
/-- Left subtraction linearity of `bivMatrixInner`. -/
theorem bivMatrixInner_sub_left {h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A₁ A₂ : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (A₁ - A₂) B = bivMatrixInner μ Ω A₁ B - bivMatrixInner μ Ω A₂ B := by
  rw [sub_eq_add_neg, bivMatrixInner_add_left hμ, bivMatrixInner_neg_left, sub_eq_add_neg]
/-- Right subtraction linearity of `bivMatrixInner`. -/
theorem bivMatrixInner_sub_right {h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (B₁ B₂ : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A (B₁ - B₂) = bivMatrixInner μ Ω A B₁ - bivMatrixInner μ Ω A B₂ := by
  rw [sub_eq_add_neg, bivMatrixInner_add_right hμ, bivMatrixInner_neg_right, sub_eq_add_neg]
/-- Finite-sum linearity in the first argument of `bivMatrixInner`. -/
theorem bivMatrixInner_sum_left {ι h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (s : Finset ι) (F : ι → Matrix h k (MvPolynomial (Fin 2) ℝ))
    (B : Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω (∑ i ∈ s, F i) B = ∑ i ∈ s, bivMatrixInner μ Ω (F i) B := by
  ext r c; simp only [bivMatrixInner_apply, Matrix.sum_mul, Matrix.sum_apply, bivEval_sum]
  exact integral_finsetSum s fun i _ ↦ integrableOn_bivEval hμ ((F i * B) r c)
/-- Finite-sum linearity in the second argument of `bivMatrixInner`. -/
theorem bivMatrixInner_sum_right {ι h k l : Type*} [Fintype k] (hμ : IsPosDefBivMeasure μ Ω)
    (A : Matrix h k (MvPolynomial (Fin 2) ℝ)) (s : Finset ι)
    (G : ι → Matrix k l (MvPolynomial (Fin 2) ℝ)) :
    bivMatrixInner μ Ω A (∑ i ∈ s, G i) = ∑ i ∈ s, bivMatrixInner μ Ω A (G i) := by
  ext r c; simp only [bivMatrixInner_apply, Matrix.mul_sum, Matrix.sum_apply, bivEval_sum]
  exact integral_finsetSum s fun i _ ↦ integrableOn_bivEval hμ ((A * G i) r c)
/-- Entry `(r, s)` of the matrix pairing of canonical monomial vectors in terms of `bivMoment`. -/
@[grind =] theorem bivMatrixInner_bivMonomialVec_apply (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) (n m : ℕ) (r : Fin (n + 1)) (s : Fin (m + 1)) :
    bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonomialVec ℝ m)ᵀ r s =
      bivMoment μ Ω ((n - r.1) + (m - s.1)) (r.1 + s.1) := by
  rw [bivMatrixInner_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
    bivMonomialVec_apply, bivMonomialVec_apply]
  simp_rw [bivEval_mul (X 0 ^ (n - r.1) * X 1 ^ r.1)]
  rw [← bivPolyInner_def, bivPolyInner_X_pow_mul_X_pow]
/-- Matrix pairing of canonical monomial vectors in terms of `bivMoment`. -/
theorem bivMatrixInner_bivMonomialVec (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n m : ℕ) :
    bivMatrixInner μ Ω (bivMonomialVec ℝ n)
      (bivMonomialVec ℝ m)ᵀ = Matrix.of (fun (r : Fin (n + 1)) (s : Fin (m + 1)) ↦
        bivMoment μ Ω ((n - r.1) + (m - s.1)) (r.1 + s.1)) :=
  Matrix.ext fun r s ↦ bivMatrixInner_bivMonomialVec_apply μ Ω n m r s
/-- A bivariate polynomial system `P` is an *orthogonal polynomial system* on `(Ω, μ)` if
distinct degree blocks are orthogonal and every Gram matrix is symmetric positive definite. -/
def IsBivOrthogonalPolySystem (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)) : Prop :=
  IsBivPolySystem P ∧ (∀ ⦃n m : ℕ⦄, n ≠ m → bivMatrixInner μ Ω (P n) (P m)ᵀ = 0) ∧
    ∀ n : ℕ, (bivMatrixInner μ Ω (P n) (P n)ᵀ).PosDef
@[simp, grind =] theorem isBivOrthogonalPolySystem_iff
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)} :
    IsBivOrthogonalPolySystem μ Ω P ↔ IsBivPolySystem P ∧
      (∀ ⦃n m : ℕ⦄, n ≠ m → bivMatrixInner μ Ω (P n) (P m)ᵀ = 0) ∧
      ∀ n : ℕ, (bivMatrixInner μ Ω (P n) (P n)ᵀ).PosDef := Iff.rfl
/-- An OPS `P` on `(Ω, μ)` is *mutually orthogonal* if every Gram matrix is diagonal. -/
def IsMutuallyOrthogonalBivPolySystem (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)) : Prop :=
  IsBivOrthogonalPolySystem μ Ω P ∧ ∀ n : ℕ, (bivMatrixInner μ Ω (P n) (P n)ᵀ).IsDiag
@[simp, grind =] theorem isMutuallyOrthogonalBivPolySystem_iff
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)} :
    IsMutuallyOrthogonalBivPolySystem μ Ω P ↔ IsBivOrthogonalPolySystem μ Ω P ∧
      ∀ n : ℕ, (bivMatrixInner μ Ω (P n) (P n)ᵀ).IsDiag := Iff.rfl
/-- A bivariate polynomial system `P` is *orthonormal* on `(Ω, μ)` if distinct degree blocks are
orthogonal and $\langle \mathbb{P}_n, \mathbb{P}_n^{\top} \rangle = I_{n+1}$ for every `n`. -/
def IsOrthonormalBivPolySystem (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)) : Prop :=
  IsBivPolySystem P ∧ (∀ ⦃n m : ℕ⦄, n ≠ m → bivMatrixInner μ Ω (P n) (P m)ᵀ = 0) ∧
    ∀ n : ℕ, bivMatrixInner μ Ω (P n) (P n)ᵀ = 1
@[simp, grind =] theorem isOrthonormalBivPolySystem_iff
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)} :
    IsOrthonormalBivPolySystem μ Ω P ↔ IsBivPolySystem P ∧
      (∀ ⦃n m : ℕ⦄, n ≠ m → bivMatrixInner μ Ω (P n) (P m)ᵀ = 0) ∧
      ∀ n : ℕ, bivMatrixInner μ Ω (P n) (P n)ᵀ = 1 := Iff.rfl
/-- Every mutually orthogonal bivariate polynomial system is an OPS. -/
theorem IsMutuallyOrthogonalBivPolySystem.isBivOrthogonalPolySystem
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsMutuallyOrthogonalBivPolySystem μ Ω P) : IsBivOrthogonalPolySystem μ Ω P := hP.1
/-- Every orthonormal bivariate polynomial system is an OPS. -/
theorem IsOrthonormalBivPolySystem.isBivOrthogonalPolySystem
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsOrthonormalBivPolySystem μ Ω P) : IsBivOrthogonalPolySystem μ Ω P :=
  ⟨hP.1, hP.2.1, fun n ↦ by rw [hP.2.2 n]; exact Matrix.PosDef.one⟩
/-- Every orthonormal bivariate polynomial system is mutually orthogonal. -/
theorem IsOrthonormalBivPolySystem.isMutuallyOrthogonalBivPolySystem
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsOrthonormalBivPolySystem μ Ω P) : IsMutuallyOrthogonalBivPolySystem μ Ω P :=
  ⟨hP.isBivOrthogonalPolySystem, fun n ↦ by rw [hP.2.2 n]; exact Matrix.isDiag_one⟩
/-- For any bivariate polynomial system `P` and normalized positive-definite measure `μ` on `Ω`,
every Gram matrix $\langle \mathbb{P}_n, \mathbb{P}_n^{\top} \rangle$ is symmetric positive
definite. -/
theorem posDef_bivMatrixInner_self_of_isBivPolySystem (hμ : IsPosDefBivMeasure μ Ω)
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsBivPolySystem P) (n : ℕ) : (bivMatrixInner μ Ω (P n) (P n)ᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      bivMatrixInner_transpose, Matrix.transpose_transpose]
  · let v : Matrix (Fin (n + 1)) (Fin 1) ℝ := Matrix.of (fun k _ ↦ x k)
    have hv : v ≠ 0 := fun hv0 ↦
      hx (funext fun k ↦ by simpa [v] using congr_arg (fun M ↦ M k 0) hv0)
    have hmat : star x ⬝ᵥ (bivMatrixInner μ Ω (P n) (P n)ᵀ *ᵥ x) =
        ∫ z in Ω, (bivEval ((bivConstMatrix vᵀ * P n) 0 0) z) ^ 2 ∂μ := by
      have hlhs : (vᵀ * bivMatrixInner μ Ω (P n) (P n)ᵀ * v) 0 0 =
          star x ⬝ᵥ (bivMatrixInner μ Ω (P n) (P n)ᵀ *ᵥ x) := by
        rw [Matrix.mul_assoc]; simp [v, Matrix.mul_apply, dotProduct, Matrix.mulVec]
      have hrhs : (vᵀ * bivMatrixInner μ Ω (P n) (P n)ᵀ * v) 0 0 =
          bivMatrixInner μ Ω (bivConstMatrix vᵀ * P n) (bivConstMatrix vᵀ * P n)ᵀ 0 0 := by
        rw [Matrix.transpose_mul, ← bivConstMatrix_transpose,
          Matrix.transpose_transpose, bivMatrixInner_bivConstMatrix_mul_left hμ,
          bivMatrixInner_mul_bivConstMatrix_right hμ, ← Matrix.mul_assoc]
      rw [← hlhs, hrhs, bivMatrixInner_apply, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.transpose_apply]
      simp [sq]
    rw [hmat]; exact hμ.setIntegral_bivEval_sq_pos (hP.transpose_mul_ne_zero_of_ne_zero hv)
/-- Under `IsPosDefBivMeasure`, a bivariate system is an OPS iff distinct blocks are orthogonal. -/
theorem isBivOrthogonalPolySystem_iff_of_isPosDefBivMeasure (hμ : IsPosDefBivMeasure μ Ω)
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)} :
    IsBivOrthogonalPolySystem μ Ω P ↔ IsBivPolySystem P ∧
      ∀ ⦃n m : ℕ⦄, n ≠ m → bivMatrixInner μ Ω (P n) (P m)ᵀ = 0 := ⟨fun h ↦ ⟨h.1, h.2.1⟩,
    fun ⟨hP, horth⟩ ↦ ⟨hP, horth, posDef_bivMatrixInner_self_of_isBivPolySystem hμ hP⟩⟩
/-- Right orthogonality of an OPS `P n` to every polynomial vector of total degree `< n`. -/
theorem IsBivOrthogonalPolySystem.bivMatrixInner_eq_zero_of_totalDegree_lt_right
    (hμ : IsPosDefBivMeasure μ Ω)
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsBivOrthogonalPolySystem μ Ω P) {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ} (hQ : ∀ i, (Q i 0).totalDegree < n) :
    bivMatrixInner μ Ω (P n) Qᵀ = 0 := by
  cases n with
  | zero => exact Matrix.ext fun _ j ↦ absurd (hQ j) (Nat.not_lt_zero _)
  | succ k =>
    obtain ⟨M, hM⟩ := hP.1.exists_vec_expansion (Q := Q) (n := k) fun i ↦ Nat.le_of_lt_succ (hQ i)
    rw [hM, Matrix.transpose_sum, bivMatrixInner_sum_right hμ]
    refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    rw [Matrix.transpose_mul, ← bivConstMatrix_transpose,
      bivMatrixInner_mul_bivConstMatrix_right hμ, hP.2.1 (by omega), Matrix.zero_mul]
/-- Left orthogonality of an OPS `P n` to every polynomial vector of total degree `< n`. -/
theorem IsBivOrthogonalPolySystem.bivMatrixInner_eq_zero_of_totalDegree_lt_left
    (hμ : IsPosDefBivMeasure μ Ω)
    {P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hP : IsBivOrthogonalPolySystem μ Ω P) {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ} (hQ : ∀ i, (Q i 0).totalDegree < n) :
    bivMatrixInner μ Ω Q (P n)ᵀ = 0 := by
  rw [← Matrix.transpose_inj, bivMatrixInner_transpose, Matrix.transpose_transpose,
    Matrix.transpose_zero]; exact hP.bivMatrixInner_eq_zero_of_totalDegree_lt_right hμ hQ

/-! ### Part 2: Existence and Uniqueness of Monic OPS and Orthonormalization -/

/-- Canonical monic bivariate orthogonal polynomial system $\{\mathbb{P}_n\}_{n \ge 0}$
constructed via block Gram--Schmidt orthogonalization of $\{\mathbb{X}_n\}_{n \ge 0}$. -/
noncomputable def bivMonicOPS (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ) :=
  Nat.strongRecOn n fun k ih ↦ bivMonomialVec ℝ k - ∑ m ∈ (Finset.range k).attach, bivConstMatrix
        (bivMatrixInner μ Ω (bivMonomialVec ℝ k) (ih m.1 (Finset.mem_range.mp m.2))ᵀ *
          (bivMatrixInner μ Ω (ih m.1 (Finset.mem_range.mp m.2))
            (ih m.1 (Finset.mem_range.mp m.2))ᵀ)⁻¹) * ih m.1 (Finset.mem_range.mp m.2)
theorem bivMonicOPS_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivMonicOPS μ Ω n = Nat.strongRecOn n fun k ih ↦ bivMonomialVec ℝ k -
      ∑ m ∈ (Finset.range k).attach, bivConstMatrix (bivMatrixInner μ Ω (bivMonomialVec ℝ k)
            (ih m.1 (Finset.mem_range.mp m.2))ᵀ *
            (bivMatrixInner μ Ω (ih m.1 (Finset.mem_range.mp m.2))
              (ih m.1 (Finset.mem_range.mp m.2))ᵀ)⁻¹) * ih m.1 (Finset.mem_range.mp m.2) := rfl
/-- The `n`-th Gram matrix $H_n = \langle \mathbb{P}_n, \mathbb{P}_n^{\top} \rangle$. -/
noncomputable def bivGramMatrix (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivMatrixInner μ Ω (bivMonicOPS μ Ω n) (bivMonicOPS μ Ω n)ᵀ
theorem bivGramMatrix_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivGramMatrix μ Ω n = bivMatrixInner μ Ω (bivMonicOPS μ Ω n) (bivMonicOPS μ Ω n)ᵀ := rfl
/-- Block Gram--Schmidt recursion formula for `bivMonicOPS`. -/
theorem bivMonicOPS_eq (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivMonicOPS μ Ω n = bivMonomialVec ℝ n - ∑ m ∈ Finset.range n, bivConstMatrix
          (bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ *
            (bivGramMatrix μ Ω m)⁻¹) * bivMonicOPS μ Ω m := by
  rw [bivMonicOPS_def, Nat.strongRecOn, WellFounded.fix_eq]
  exact congr_arg (bivMonomialVec ℝ n - ·)
    (Finset.sum_attach (Finset.range n) fun m ↦ bivConstMatrix
      (bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ *
        (bivGramMatrix μ Ω m)⁻¹) * bivMonicOPS μ Ω m)
@[simp] theorem bivMonicOPS_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivMonicOPS μ Ω 0 = bivMonomialVec ℝ 0 := by
  rw [bivMonicOPS_eq, Finset.range_zero, Finset.sum_empty, sub_zero]
@[simp] theorem bivGramMatrix_transpose (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    (bivGramMatrix μ Ω n)ᵀ = bivGramMatrix μ Ω n := by
  rw [bivGramMatrix_def, bivMatrixInner_transpose, Matrix.transpose_transpose]
private lemma totalDegree_bivConstMatrix_mul_le_of_le {s r : Type*} [Fintype r] (A : Matrix s r ℝ)
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ}
    (hQ : ∀ j, (Q j 0).totalDegree ≤ n) (i : s) :
    ((bivConstMatrix A * Q) i 0).totalDegree ≤ n := by
  rw [Matrix.mul_apply]; refine totalDegree_finsetSum_le fun j _ ↦ ?_
  rw [bivConstMatrix_apply]
  exact (totalDegree_mul _ _).trans (by simp [hQ j])
private lemma bivDegreeBlock_eq_zero_of_totalDegree_lt {r : Type*}
    {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {d : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree < d) : bivDegreeBlock Q d = 0 := by
  cases d with
  | zero => exact Matrix.ext fun i _ ↦ absurd (hQ i) (Nat.not_lt_zero _)
  | succ k =>
    let G : (m : ℕ) → Matrix r (Fin (m + 1)) ℝ := fun m ↦ if m ≤ k then bivDegreeBlock Q m else 0
    have hsum' : Q = ∑ m ∈ Finset.range (k + 2), bivConstMatrix (G m) * bivMonomialVec ℝ m := by
      rw [Finset.sum_range_succ, show G (k + 1) = 0 from ite_eq_right (by omega),
        bivConstMatrix_zero, Matrix.zero_mul, add_zero]
      exact (eq_sum_bivDegreeBlock_mul_bivMonomialVec (n := k)
        (fun i ↦ Nat.le_of_lt_succ (hQ i))).trans (Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_range] at hm; simp [G, Nat.le_of_lt_succ hm])
    simpa [G] using (eq_bivDegreeBlock_of_eq_sum_mul_bivMonomialVec hsum' (k + 1) le_rfl).symm
/-- `bivMonicOPS μ Ω` is a monic bivariate polynomial system. -/
theorem isMonicBivPolySystem_bivMonicOPS (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    IsMonicBivPolySystem (bivMonicOPS μ Ω) := by
  have hmono := (isMonicBivPolySystem_iff.1 (isMonicBivPolySystem_bivMonomialVec ℝ))
  have hdeg : ∀ n i, (bivMonicOPS μ Ω n i 0).totalDegree ≤ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i; rw [bivMonicOPS_eq, Matrix.sub_apply]
      refine (totalDegree_sub _ _).trans (max_le (hmono.1 n i) ?_)
      rw [Matrix.sum_apply]; refine totalDegree_finsetSum_le fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      exact (totalDegree_bivConstMatrix_mul_le_of_le _ (ih m hm) i).trans (Nat.le_of_lt hm)
  rw [isMonicBivPolySystem_iff]; refine ⟨hdeg, fun n ↦ ?_⟩
  rw [bivLeadingMatrix_def, bivMonicOPS_eq, bivDegreeBlock_sub, ← bivLeadingMatrix_def, hmono.2 n]
  have hlow : bivDegreeBlock (∑ m ∈ Finset.range n, bivConstMatrix
      (bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ *
        (bivGramMatrix μ Ω m)⁻¹) * bivMonicOPS μ Ω m) n = 0 := by
    cases n with
    | zero => simp
    | succ k =>
      refine bivDegreeBlock_eq_zero_of_totalDegree_lt fun i ↦ ?_; rw [Matrix.sum_apply]
      refine Nat.lt_succ_of_le (totalDegree_finsetSum_le fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      exact (totalDegree_bivConstMatrix_mul_le_of_le _ (hdeg m) i).trans (Nat.le_of_lt_succ hm)
  rw [hlow, sub_zero]
/-- Positive definiteness of every Gram matrix `bivGramMatrix μ Ω n`. -/
theorem posDef_bivGramMatrix
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) : (bivGramMatrix μ Ω n).PosDef :=
  posDef_bivMatrixInner_self_of_isBivPolySystem hμ
    (isMonicBivPolySystem_bivMonicOPS μ Ω).isBivPolySystem n
/-- Invertibility (`IsUnit det`) of every Gram matrix `bivGramMatrix μ Ω n`. -/
theorem isUnit_det_bivGramMatrix
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) : IsUnit (bivGramMatrix μ Ω n).det :=
  isUnit_iff_ne_zero.mpr (posDef_bivGramMatrix hμ n).det_pos.ne'
/-- At degree `0`, `bivGramMatrix μ Ω 0 = 1`. -/
theorem bivGramMatrix_zero (hμ : IsPosDefBivMeasure μ Ω) : bivGramMatrix μ Ω 0 = 1 := by
  ext r s; rw [Fin.eq_zero r, Fin.eq_zero s, bivGramMatrix_def, bivMonicOPS_zero,
    bivMatrixInner_bivMonomialVec_apply]
  simpa using bivMoment_zero_zero hμ
private lemma bivMatrixInner_bivMonicOPS_of_gt (hμ : IsPosDefBivMeasure μ Ω) :
    ∀ n r : ℕ, r < n → bivMatrixInner μ Ω (bivMonicOPS μ Ω n) (bivMonicOPS μ Ω r)ᵀ = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    rw [bivMonicOPS_eq μ Ω n, bivMatrixInner_sub_left hμ, bivMatrixInner_sum_left hμ]
    have hsum : (∑ m ∈ Finset.range n, bivMatrixInner μ Ω (bivConstMatrix
          (bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ *
            (bivGramMatrix μ Ω m)⁻¹) * bivMonicOPS μ Ω m) (bivMonicOPS μ Ω r)ᵀ) =
        bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω r)ᵀ := by
      rw [Finset.sum_eq_single r]
      · rw [bivMatrixInner_bivConstMatrix_mul_left hμ, ← bivGramMatrix_def, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_det_bivGramMatrix hμ r), Matrix.mul_one]
      · intro m hm hmr; rw [bivMatrixInner_bivConstMatrix_mul_left hμ]
        rcases lt_trichotomy r m with hrm | rfl | hmr_lt
        · rw [ih m (Finset.mem_range.mp hm) r hrm, Matrix.mul_zero]
        · exact absurd rfl hmr
        · rw [← bivMatrixInner_transpose_zero (ih r hr m hmr_lt), Matrix.mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
    rw [hsum, sub_self]
  where
    bivMatrixInner_transpose_zero {a b : ℕ}
        (h : bivMatrixInner μ Ω (bivMonicOPS μ Ω a) (bivMonicOPS μ Ω b)ᵀ = 0) :
        (0 : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) =
          bivMatrixInner μ Ω (bivMonicOPS μ Ω b) (bivMonicOPS μ Ω a)ᵀ := by
      rw [← Matrix.transpose_zero, ← h, bivMatrixInner_transpose, Matrix.transpose_transpose]
/-- Pairwise block orthogonality $\langle \mathbb{P}_n, \mathbb{P}_m^{\top} \rangle = 0$ for
$n \neq m$ under `IsPosDefBivMeasure`. -/
theorem bivMatrixInner_bivMonicOPS_of_ne (hμ : IsPosDefBivMeasure μ Ω) {n m : ℕ} (hnm : n ≠ m) :
    bivMatrixInner μ Ω (bivMonicOPS μ Ω n) (bivMonicOPS μ Ω m)ᵀ = 0 := by
  rcases lt_trichotomy m n with hmn | rfl | hnm_lt
  · exact bivMatrixInner_bivMonicOPS_of_gt hμ n m hmn
  · exact absurd rfl hnm
  · rw [← Matrix.transpose_inj, bivMatrixInner_transpose, Matrix.transpose_transpose,
      bivMatrixInner_bivMonicOPS_of_gt hμ m n hnm_lt, Matrix.transpose_zero]
/-- Under `MeasureTheory.IsPosDefBivMeasure`, `bivMonicOPS μ Ω` is a bivariate OPS on `(Ω, μ)`. -/
theorem isBivOrthogonalPolySystem_bivMonicOPS
    (hμ : IsPosDefBivMeasure μ Ω) : IsBivOrthogonalPolySystem μ Ω (bivMonicOPS μ Ω) :=
  ⟨(isMonicBivPolySystem_bivMonicOPS μ Ω).isBivPolySystem,
    fun _ _ hnm ↦ bivMatrixInner_bivMonicOPS_of_ne hμ hnm, posDef_bivGramMatrix hμ⟩
/-- Right orthogonality of `bivMonicOPS μ Ω n` to polynomial vectors of total degree `< n`. -/
theorem bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_right (hμ : IsPosDefBivMeasure μ Ω)
    {r : Type*} {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree < n) : bivMatrixInner μ Ω (bivMonicOPS μ Ω n) Qᵀ = 0 :=
  (isBivOrthogonalPolySystem_bivMonicOPS hμ).bivMatrixInner_eq_zero_of_totalDegree_lt_right hμ hQ
/-- Left orthogonality of `bivMonicOPS μ Ω n` to polynomial vectors of total degree `< n`. -/
theorem bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_left (hμ : IsPosDefBivMeasure μ Ω)
    {r : Type*} {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree < n) : bivMatrixInner μ Ω Q (bivMonicOPS μ Ω n)ᵀ = 0 :=
  (isBivOrthogonalPolySystem_bivMonicOPS hμ).bivMatrixInner_eq_zero_of_totalDegree_lt_left hμ hQ
/-- Two-sided orthogonality of `bivMonicOPS μ Ω n` to polynomial vectors of degree `< n`. -/
theorem orthogonality_to_low_degree (hμ : IsPosDefBivMeasure μ Ω)
    {r : Type*} {Q : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)} {n : ℕ}
    (hQ : ∀ i, (Q i 0).totalDegree < n) : bivMatrixInner μ Ω (bivMonicOPS μ Ω n) Qᵀ = 0 ∧
      bivMatrixInner μ Ω Q (bivMonicOPS μ Ω n)ᵀ = 0 :=
  ⟨bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_right hμ hQ,
    bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_left hμ hQ⟩
/-- Any monic bivariate orthogonal polynomial system on `(Ω, μ)` equals `bivMonicOPS μ Ω`. -/
theorem eq_bivMonicOPS_of_isMonic_of_isOrthogonal (hμ : IsPosDefBivMeasure μ Ω)
    {Q : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hQ_monic : IsMonicBivPolySystem Q)
    (hQ_orth : IsBivOrthogonalPolySystem μ Ω Q) : Q = bivMonicOPS μ Ω := by
  funext n; have hP_monic := isMonicBivPolySystem_bivMonicOPS μ Ω
  cases n with
  | zero => rw [hQ_monic.eq_bivMonomialVec_add_sum 0, bivMonicOPS_zero]; simp
  | succ k =>
    let D := Q (k + 1) - bivMonicOPS μ Ω (k + 1)
    have hD_deg : ∀ i, (D i 0).totalDegree ≤ k := by
      have hsub : D = ∑ m ∈ Finset.range (k + 1), bivConstMatrix (bivDegreeBlock (Q (k + 1)) m -
              bivDegreeBlock (bivMonicOPS μ Ω (k + 1)) m) * bivMonomialVec ℝ m := by
        conv_lhs => dsimp only [D]; rw [hQ_monic.eq_bivMonomialVec_add_sum (k + 1),
          hP_monic.eq_bivMonomialVec_add_sum (k + 1), add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [bivConstMatrix_sub, Matrix.sub_mul]
      intro i; rw [hsub, Matrix.sum_apply]; refine totalDegree_finsetSum_le fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; exact (totalDegree_bivConstMatrix_mul_le_of_le _
        ((isMonicBivPolySystem_bivMonomialVec ℝ).1 m) i).trans (Nat.le_of_lt_succ hm)
    obtain ⟨M, hM⟩ := hP_monic.isBivPolySystem.exists_vec_expansion (Q := D) hD_deg
    have hM_zero : ∀ r < k + 1, M r = 0 := fun r hr ↦ by
      have hD_orth : bivMatrixInner μ Ω D (bivMonicOPS μ Ω r)ᵀ = 0 := by
        dsimp only [D]; rw [bivMatrixInner_sub_left hμ,
          hQ_orth.bivMatrixInner_eq_zero_of_totalDegree_lt_right hμ
            fun i ↦ (hP_monic.1 r i).trans_lt hr,
          bivMatrixInner_bivMonicOPS_of_ne hμ (by omega), sub_zero]
      rw [hM, bivMatrixInner_sum_left hμ, Finset.sum_eq_single r] at hD_orth
      · rw [bivMatrixInner_bivConstMatrix_mul_left hμ, ← bivGramMatrix_def] at hD_orth
        rw [← Matrix.mul_one (M r), ← Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ r),
          ← Matrix.mul_assoc, hD_orth, Matrix.zero_mul]
      · intro m _ hmr; rw [bivMatrixInner_bivConstMatrix_mul_left hμ,
          bivMatrixInner_bivMonicOPS_of_ne hμ hmr, Matrix.mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
    have hD0 : D = 0 := by
      rw [hM]; exact Finset.sum_eq_zero fun m hm ↦ by
        rw [hM_zero m (Finset.mem_range.mp hm), bivConstMatrix_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp hD0
/-- Existence and uniqueness of a monic bivariate orthogonal polynomial system on `(Ω, μ)`. -/
theorem existsUnique_monicBivOrthogonalPolySystem (hμ : IsPosDefBivMeasure μ Ω) :
    ∃! P : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ),
      IsMonicBivPolySystem P ∧ IsBivOrthogonalPolySystem μ Ω P := ⟨bivMonicOPS μ Ω,
    ⟨isMonicBivPolySystem_bivMonicOPS μ Ω, isBivOrthogonalPolySystem_bivMonicOPS hμ⟩,
    fun _ ⟨h₁, h₂⟩ ↦ eq_bivMonicOPS_of_isMonic_of_isOrthogonal hμ h₁ h₂⟩
private lemma cfcSqrt_transpose_of_posDef {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ} :
    (CFC.sqrt H)ᵀ = CFC.sqrt H := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H)).isHermitian.eq]
private lemma isUnit_det_cfcSqrt_of_posDef {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) : IsUnit (CFC.sqrt H).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
  have hpos := hH.det_pos
  rw [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos
private lemma inv_cfcSqrt_mul_posDef {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) : (CFC.sqrt H)⁻¹ * H = CFC.sqrt H := by
  nth_rw 2 [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt_of_posDef hH),
    Matrix.one_mul]
private lemma posDef_mul_inv_cfcSqrt {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) : H * (CFC.sqrt H)⁻¹ = CFC.sqrt H := by
  nth_rw 1 [← CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt_of_posDef hH), Matrix.mul_one]
private lemma inv_posDef_mul_cfcSqrt {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH : H.PosDef) : H⁻¹ * CFC.sqrt H = (CFC.sqrt H)⁻¹ := by
  nth_rw 1 [← posDef_mul_inv_cfcSqrt hH]
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),
    Matrix.one_mul]
/-- Square-root orthonormalization: for any OPS `Q` with Gram matrices $H_n$,
$n \mapsto (H_n^{1/2})^{-1} \mathbb{Q}_n$ is an orthonormal polynomial system on `(Ω, μ)`. -/
theorem IsBivOrthogonalPolySystem.isOrthonormalBivPolySystem_inv_sqrt_mul
    (hμ : IsPosDefBivMeasure μ Ω)
    {Q : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hQ : IsBivOrthogonalPolySystem μ Ω Q) : IsOrthonormalBivPolySystem μ Ω (fun n ↦ bivConstMatrix
        (CFC.sqrt (bivMatrixInner μ Ω (Q n) (Q n)ᵀ))⁻¹ * Q n) := by
  refine ⟨⟨fun n i ↦ totalDegree_bivConstMatrix_mul_le_of_le _ (hQ.1.1 n) i, fun n ↦ ?_⟩,
    fun n m hnm ↦ ?_, fun n ↦ ?_⟩
  · rw [bivLeadingMatrix_def, bivDegreeBlock_bivConstMatrix_mul,
      ← bivLeadingMatrix_def, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact (isUnit_det_cfcSqrt_of_posDef (hQ.2.2 n)).ringInverse.mul (hQ.1.2 n)
  · dsimp only; rw [Matrix.transpose_mul, ← bivConstMatrix_transpose,
      bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_mul_bivConstMatrix_right hμ,
      hQ.2.1 hnm, Matrix.zero_mul, Matrix.mul_zero]
  · dsimp only; set H := bivMatrixInner μ Ω (Q n) (Q n)ᵀ; have hH : H.PosDef := hQ.2.2 n
    rw [Matrix.transpose_mul, ← bivConstMatrix_transpose,
      bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_mul_bivConstMatrix_right hμ,
      Matrix.transpose_nonsing_inv, cfcSqrt_transpose_of_posDef, ← Matrix.mul_assoc,
      inv_cfcSqrt_mul_posDef hH, Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt_of_posDef hH)]
/-- Canonical orthonormal OPS $\widetilde{\mathbb{P}}_n = (H_n^{1/2})^{-1} \mathbb{P}_n$. -/
noncomputable def bivOrthonormalOPS (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ) :=
  bivConstMatrix (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ * bivMonicOPS μ Ω n
theorem bivOrthonormalOPS_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivOrthonormalOPS μ Ω n =
      bivConstMatrix (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ * bivMonicOPS μ Ω n := rfl
/-- Under `IsPosDefBivMeasure`, `bivOrthonormalOPS μ Ω` is an orthonormal OPS on `(Ω, μ)`. -/
theorem isOrthonormalBivPolySystem_bivOrthonormalOPS (hμ : IsPosDefBivMeasure μ Ω) :
    IsOrthonormalBivPolySystem μ Ω (bivOrthonormalOPS μ Ω) :=
  (isBivOrthogonalPolySystem_bivMonicOPS hμ).isOrthonormalBivPolySystem_inv_sqrt_mul hμ
/-- Recovery of the monic OPS: $H_n^{1/2} \widetilde{\mathbb{P}}_n = \mathbb{P}_n$. -/
theorem bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    bivConstMatrix (CFC.sqrt (bivGramMatrix μ Ω n)) * bivOrthonormalOPS μ Ω n =
      bivMonicOPS μ Ω n := by
  rw [bivOrthonormalOPS_def, ← Matrix.mul_assoc, ← bivConstMatrix_mul,
    Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt_of_posDef (posDef_bivGramMatrix hμ n)),
    bivConstMatrix_one, Matrix.one_mul]

/-! ### Part 3: Monic and Orthonormal Vector Three-Term Relations & Rank Conditions -/

/-- Diagonal monic recurrence matrix
$D_{n, i} = \langle X_i \mathbb{P}_n, \mathbb{P}_n^{\top} \rangle H_n^{-1}$. -/
noncomputable def bivMonicRecurrenceD (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (n : ℕ) (i : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n)
    (bivMonicOPS μ Ω n)ᵀ * (bivGramMatrix μ Ω n)⁻¹
theorem bivMonicRecurrenceD_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) (i : Fin 2) :
    bivMonicRecurrenceD μ Ω n i =
      bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n)
        (bivMonicOPS μ Ω n)ᵀ * (bivGramMatrix μ Ω n)⁻¹ := rfl
/-- Subdiagonal monic recurrence matrix $C_{n, i} \in \mathcal{M}_{(n+1) \times n}(\mathbb{R})$,
equal to `0` at `n = 0` and $H_{m+1} L_{m, i}^{\top} H_m^{-1}$ at `n = m + 1`. -/
noncomputable def bivMonicRecurrenceC (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (n : ℕ) → Fin 2 → Matrix (Fin (n + 1)) (Fin n) ℝ
  | 0, _ => 0
  | m + 1, i => bivGramMatrix μ Ω (m + 1) * (bivShift ℝ m i)ᵀ * (bivGramMatrix μ Ω m)⁻¹
@[simp] theorem bivMonicRecurrenceC_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (i : Fin 2) :
    bivMonicRecurrenceC μ Ω 0 i = 0 := rfl
theorem bivMonicRecurrenceC_succ (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (m : ℕ) (i : Fin 2) :
    bivMonicRecurrenceC μ Ω (m + 1) i =
      bivGramMatrix μ Ω (m + 1) * (bivShift ℝ m i)ᵀ * (bivGramMatrix μ Ω m)⁻¹ := rfl
/-- Summed diagonal recurrence matrix $D_{n, 0} + D_{n, 1}$. -/
noncomputable def bivMonicRecurrenceDSum (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivMonicRecurrenceD μ Ω n 0 + bivMonicRecurrenceD μ Ω n 1
theorem bivMonicRecurrenceDSum_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivMonicRecurrenceDSum μ Ω n = bivMonicRecurrenceD μ Ω n 0 + bivMonicRecurrenceD μ Ω n 1 := rfl
/-- Summed subdiagonal recurrence matrix $C_{n, 0} + C_{n, 1}$. -/
noncomputable def bivMonicRecurrenceCSum (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ := bivMonicRecurrenceC μ Ω n 0 + bivMonicRecurrenceC μ Ω n 1
theorem bivMonicRecurrenceCSum_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n : ℕ) :
    bivMonicRecurrenceCSum μ Ω n = bivMonicRecurrenceC μ Ω n 0 + bivMonicRecurrenceC μ Ω n 1 := rfl
private lemma totalDegree_X_smul_le_succ (i : Fin 2) (p : MvPolynomial (Fin 2) ℝ) {m : ℕ}
    (hp : p.totalDegree ≤ m) : ((X i : MvPolynomial (Fin 2) ℝ) * p).totalDegree ≤ m + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  have hX : (X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    rw [X]; exact (totalDegree_monomial_le _ _).trans (by simp)
  omega
/-- Monic vector three-term relation at degree `0`:
$X_i \mathbb{P}_0 = L_{0, i} \mathbb{P}_1 + D_{0, i} \mathbb{P}_0$. -/
theorem X_smul_bivMonicOPS_zero (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω 0 =
      bivConstMatrix (bivShift ℝ 0 i) * bivMonicOPS μ Ω 1 +
        bivConstMatrix (bivMonicRecurrenceD μ Ω 0 i) * bivMonicOPS μ Ω 0 := by
  have hP := isMonicBivPolySystem_bivMonicOPS μ Ω
  let R := (X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω 0 -
    bivConstMatrix (bivShift ℝ 0 i) * bivMonicOPS μ Ω 1
  obtain ⟨M, hM⟩ := hP.isBivPolySystem.exists_vec_expansion (Q := R)
    (hP.totalDegree_X_smul_sub_bivShift_mul_le 0 i)
  rw [Finset.sum_range_one] at hM
  have hM0 : M 0 = bivMonicRecurrenceD μ Ω 0 i := by
    have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (bivMonicOPS μ Ω 0)ᵀ) hM
    rw [bivMatrixInner_bivConstMatrix_mul_left hμ, ← bivGramMatrix_def] at hpair
    dsimp only [R] at hpair
    rw [bivMatrixInner_sub_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
      bivMatrixInner_bivMonicOPS_of_ne hμ (by omega), Matrix.mul_zero, sub_zero] at hpair
    rw [bivMonicRecurrenceD_def, hpair, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ 0), Matrix.mul_one]
  have hres := sub_add_cancel ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω 0)
    (bivConstMatrix (bivShift ℝ 0 i) * bivMonicOPS μ Ω 1)
  change R + bivConstMatrix (bivShift ℝ 0 i) * bivMonicOPS μ Ω 1 = _ at hres
  rw [← hres, hM, hM0]; exact add_comm _ _
/-- Monic vector three-term relation at degree `n + 1`:
$X_i \mathbb{P}_{n+1} = L_{n+1, i} \mathbb{P}_{n+2} + D_{n+1, i} \mathbb{P}_{n+1} +
C_{n+1, i} \mathbb{P}_n$. -/
theorem X_smul_bivMonicOPS_succ (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1) =
      bivConstMatrix (bivShift ℝ (n + 1) i) * bivMonicOPS μ Ω (n + 2) +
        bivConstMatrix (bivMonicRecurrenceD μ Ω (n + 1) i) * bivMonicOPS μ Ω (n + 1) +
        bivConstMatrix (bivMonicRecurrenceC μ Ω (n + 1) i) * bivMonicOPS μ Ω n := by
  have hP := isMonicBivPolySystem_bivMonicOPS μ Ω
  let R := (X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1) -
    bivConstMatrix (bivShift ℝ (n + 1) i) * bivMonicOPS μ Ω (n + 2)
  obtain ⟨M, hM⟩ := hP.isBivPolySystem.exists_vec_expansion (Q := R)
    (hP.totalDegree_X_smul_sub_bivShift_mul_le (n + 1) i)
  have hcoeff : ∀ r ≤ n + 1, M r * bivGramMatrix μ Ω r =
      bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1))
        (bivMonicOPS μ Ω r)ᵀ := fun r hr ↦ by
    have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (bivMonicOPS μ Ω r)ᵀ) hM
    rw [bivMatrixInner_sum_left hμ, Finset.sum_eq_single r] at hpair
    · rw [bivMatrixInner_bivConstMatrix_mul_left hμ, ← bivGramMatrix_def] at hpair
      dsimp only [R] at hpair
      rw [bivMatrixInner_sub_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
        bivMatrixInner_bivMonicOPS_of_ne hμ (by omega), Matrix.mul_zero, sub_zero] at hpair
      exact hpair.symm
    · intro k _ hkr; rw [bivMatrixInner_bivConstMatrix_mul_left hμ,
        bivMatrixInner_bivMonicOPS_of_ne hμ hkr, Matrix.mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hM_lt : ∀ m < n, M m = 0 := fun m hm ↦ by
    have hlow : ∀ j, (((X i : MvPolynomial (Fin 2) ℝ) •
        bivMonicOPS μ Ω m) j 0).totalDegree < n + 1 := fun j ↦ by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (totalDegree_X_smul_le_succ i _ (hP.1 m j)).trans_lt (by omega)
    have hmul := hcoeff m (by omega)
    rw [bivMatrixInner_X_smul_comm, ← Matrix.transpose_smul,
      bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_right hμ hlow] at hmul
    rw [← Matrix.mul_one (M m), ← Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ m),
      ← Matrix.mul_assoc, hmul, Matrix.zero_mul]
  have hM_diag : M (n + 1) = bivMonicRecurrenceD μ Ω (n + 1) i := by
    rw [bivMonicRecurrenceD_def, ← hcoeff (n + 1) le_rfl, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ (n + 1)), Matrix.mul_one]
  have hM_sub : M n = bivMonicRecurrenceC μ Ω (n + 1) i := by
    have hdrop : ∀ j, ((((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n) -
        bivConstMatrix (bivShift ℝ n i) *
          bivMonicOPS μ Ω (n + 1)) j 0).totalDegree < n + 1 := fun j ↦
      Nat.lt_succ_of_le (hP.totalDegree_X_smul_sub_bivShift_mul_le n i j)
    have hX_inner : bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1))
        (bivMonicOPS μ Ω n)ᵀ = bivGramMatrix μ Ω (n + 1) * (bivShift ℝ n i)ᵀ := by
      rw [bivMatrixInner_X_smul_comm, ← Matrix.transpose_smul,
        show ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n)ᵀ =
          (((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n) -
            bivConstMatrix (bivShift ℝ n i) * bivMonicOPS μ Ω (n + 1))ᵀ +
          (bivMonicOPS μ Ω (n + 1))ᵀ * (bivConstMatrix (bivShift ℝ n i))ᵀ by
          rw [Matrix.transpose_sub, Matrix.transpose_mul, sub_add_cancel],
        bivMatrixInner_add_right hμ,
        bivMatrixInner_bivMonicOPS_eq_zero_of_totalDegree_lt_right hμ hdrop,
        zero_add, ← bivConstMatrix_transpose, bivMatrixInner_mul_bivConstMatrix_right hμ,
        ← bivGramMatrix_def]
    rw [bivMonicRecurrenceC_succ, ← hX_inner, ← hcoeff n (by omega), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_bivGramMatrix hμ n), Matrix.mul_one]
  have hsum_split : ∑ m ∈ Finset.range (n + 2), bivConstMatrix (M m) *
      bivMonicOPS μ Ω m = bivConstMatrix (M (n + 1)) * bivMonicOPS μ Ω (n + 1) +
        bivConstMatrix (M n) * bivMonicOPS μ Ω n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
      rw [hM_lt m (Finset.mem_range.mp hm), bivConstMatrix_zero, Matrix.zero_mul],
      zero_add]; exact add_comm _ _
  rw [hsum_split, hM_diag, hM_sub] at hM
  calc
    (X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1) =
        bivConstMatrix (bivShift ℝ (n + 1) i) *
          bivMonicOPS μ Ω (n + 2) + R := (add_sub_cancel _ _).symm
    _ = bivConstMatrix (bivShift ℝ (n + 1) i) * bivMonicOPS μ Ω (n + 2) +
          (bivConstMatrix (bivMonicRecurrenceD μ Ω (n + 1) i) * bivMonicOPS μ Ω (n + 1) +
          bivConstMatrix (bivMonicRecurrenceC μ Ω (n + 1) i) * bivMonicOPS μ Ω n) := by rw [hM]
    _ = _ := (add_assoc _ _ _).symm
/-- Summed monic vector three-term relation at degree `0`. -/
theorem X_add_X_smul_bivMonicOPS_zero
    (hμ : IsPosDefBivMeasure μ Ω) : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω 0 =
      bivConstMatrix (bivShiftSum ℝ 0) * bivMonicOPS μ Ω 1 +
        bivConstMatrix (bivMonicRecurrenceDSum μ Ω 0) * bivMonicOPS μ Ω 0 := by
  rw [add_smul, X_smul_bivMonicOPS_zero hμ 0, X_smul_bivMonicOPS_zero hμ 1,
    bivShiftSum_def, bivShift_zero, bivShift_one,
    bivMonicRecurrenceDSum_def, bivConstMatrix_add, bivConstMatrix_add,
    Matrix.add_mul, Matrix.add_mul]; abel
/-- Summed monic vector three-term relation at degree `n + 1`. -/
theorem X_add_X_smul_bivMonicOPS_succ (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) :
    (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω (n + 1) =
      bivConstMatrix (bivShiftSum ℝ (n + 1)) * bivMonicOPS μ Ω (n + 2) +
        bivConstMatrix (bivMonicRecurrenceDSum μ Ω (n + 1)) * bivMonicOPS μ Ω (n + 1) +
        bivConstMatrix (bivMonicRecurrenceCSum μ Ω (n + 1)) * bivMonicOPS μ Ω n := by
  rw [add_smul, X_smul_bivMonicOPS_succ hμ n 0, X_smul_bivMonicOPS_succ hμ n 1,
    bivShiftSum_def, bivShift_zero, bivShift_one,
    bivMonicRecurrenceDSum_def, bivMonicRecurrenceCSum_def, bivConstMatrix_add,
    bivConstMatrix_add, bivConstMatrix_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]; abel
/-- Gram identity $D_{n, i} H_n = \langle X_i \mathbb{P}_n, \mathbb{P}_n^{\top} \rangle$. -/
theorem bivMonicRecurrenceD_mul_bivGramMatrix (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivMonicRecurrenceD μ Ω n i * bivGramMatrix μ Ω n =
      bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n)
        (bivMonicOPS μ Ω n)ᵀ := by
  rw [bivMonicRecurrenceD_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_bivGramMatrix hμ n), Matrix.mul_one]
/-- Symmetry $(D_{n, i} H_n)^{\top} = D_{n, i} H_n$. -/
theorem transpose_bivMonicRecurrenceD_mul_bivGramMatrix
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    (bivMonicRecurrenceD μ Ω n i * bivGramMatrix μ Ω n)ᵀ =
      bivMonicRecurrenceD μ Ω n i * bivGramMatrix μ Ω n := by
  rw [bivMonicRecurrenceD_mul_bivGramMatrix hμ, bivMatrixInner_transpose,
    Matrix.transpose_transpose, Matrix.transpose_smul, ← bivMatrixInner_X_smul_comm]
/-- Gram identity $C_{n+1, i} H_n = H_{n+1} L_{n, i}^{\top}$. -/
theorem bivMonicRecurrenceC_succ_mul_bivGramMatrix
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivMonicRecurrenceC μ Ω (n + 1) i * bivGramMatrix μ Ω n =
      bivGramMatrix μ Ω (n + 1) * (bivShift ℝ n i)ᵀ := by
  rw [bivMonicRecurrenceC_succ, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_bivGramMatrix hμ n), Matrix.mul_one]
/-- Explicit entry formula $D_{0, 0} = [\omega_{1, 0}]$ and $D_{0, 1} = [\omega_{0, 1}]$. -/
theorem bivMonicRecurrenceD_zero_apply
    (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) : bivMonicRecurrenceD μ Ω 0 i 0 0 =
      if i = 0 then bivMoment μ Ω 1 0 else bivMoment μ Ω 0 1 := by
  rw [bivMonicRecurrenceD_def, bivGramMatrix_zero hμ, inv_one, Matrix.mul_one, bivMatrixInner_apply,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
    bivMonicOPS_zero, bivMonomialVec_zero_apply, mul_one]
  fin_cases i <;> simp [bivMoment_def]
/-- Explicit entry formula $D^{\mathrm{sum}}_0 = [\omega_{1, 0} + \omega_{0, 1}]$. -/
theorem bivMonicRecurrenceDSum_zero_apply (hμ : IsPosDefBivMeasure μ Ω) :
    bivMonicRecurrenceDSum μ Ω 0 0 0 = bivMoment μ Ω 1 0 + bivMoment μ Ω 0 1 := by
  rw [bivMonicRecurrenceDSum_def, Matrix.add_apply, bivMonicRecurrenceD_zero_apply hμ 0,
    bivMonicRecurrenceD_zero_apply hμ 1]; simp
private lemma isUnit_det_inv_bivGramMatrix
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) : IsUnit (bivGramMatrix μ Ω n)⁻¹.det := by
  rw [Matrix.det_nonsing_inv]; exact (isUnit_det_bivGramMatrix hμ n).ringInverse
/-- Sharp rank $\mathrm{rank}\, C_{n, i} = n$ for every `n : ℕ` and `i : Fin 2`. -/
theorem rank_bivMonicRecurrenceC (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    (bivMonicRecurrenceC μ Ω n i).rank = n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bivMonicRecurrenceC_succ,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_inv_bivGramMatrix hμ m),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_bivGramMatrix hμ (m + 1)),
      Matrix.rank_transpose, rank_bivShift]
/-- Sharp joint rank $\mathrm{rank}\,[C_{n+1, 0} \mid C_{n+1, 1}] = n + 2$ for every `n : ℕ`. -/
theorem rank_fromCols_bivMonicRecurrenceC_succ
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) : (Matrix.fromCols (bivMonicRecurrenceC μ Ω (n + 1) 0)
      (bivMonicRecurrenceC μ Ω (n + 1) 1)).rank = n + 2 := by
  have hfac : Matrix.fromCols (bivMonicRecurrenceC μ Ω (n + 1) 0)
      (bivMonicRecurrenceC μ Ω (n + 1) 1) = bivGramMatrix μ Ω (n + 1) *
        Matrix.fromCols (bivShift₁ ℝ n)ᵀ (bivShift₂ ℝ n)ᵀ *
        Matrix.fromBlocks (bivGramMatrix μ Ω n)⁻¹ 0 0 (bivGramMatrix μ Ω n)⁻¹ := by
    rw [Matrix.mul_fromCols]; ext r (s | s)
    · simp only [Matrix.fromCols_apply_inl, bivMonicRecurrenceC_succ, bivShift_zero,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    · simp only [Matrix.fromCols_apply_inr, bivMonicRecurrenceC_succ, bivShift_one,
        Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  have hunit_blk : IsUnit (Matrix.fromBlocks (bivGramMatrix μ Ω n)⁻¹ (0 : Matrix _ _ ℝ)
      0 (bivGramMatrix μ Ω n)⁻¹).det := by
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact (isUnit_det_inv_bivGramMatrix hμ n).mul (isUnit_det_inv_bivGramMatrix hμ n)
  rw [hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit_blk,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_bivGramMatrix hμ (n + 1)),
    rank_fromCols_bivShift_transpose]
/-- At degree `0`, the concatenated subdiagonal block matrix has rank `0`. -/
theorem rank_fromCols_bivMonicRecurrenceC_zero (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    (Matrix.fromCols (bivMonicRecurrenceC μ Ω 0 0) (bivMonicRecurrenceC μ Ω 0 1)).rank = 0 := by
  simp
/-- Superdiagonal orthonormal recurrence matrix
$A_{n, i} = \langle X_i \widetilde{\mathbb{P}}_n, \widetilde{\mathbb{P}}_{n+1}^{\top} \rangle$. -/
noncomputable def bivOrthonormalRecurrenceA (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ))
    (n : ℕ) (i : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ :=
  bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • Ptilde n) (Ptilde (n + 1))ᵀ
theorem bivOrthonormalRecurrenceA_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ))
    (n : ℕ) (i : Fin 2) : bivOrthonormalRecurrenceA μ Ω Ptilde n i =
      bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • Ptilde n) (Ptilde (n + 1))ᵀ := rfl
/-- Diagonal orthonormal recurrence matrix
$B_{n, i} = \langle X_i \widetilde{\mathbb{P}}_n, \widetilde{\mathbb{P}}_n^{\top} \rangle$. -/
noncomputable def bivOrthonormalRecurrenceB (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ))
    (n : ℕ) (i : Fin 2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • Ptilde n) (Ptilde n)ᵀ
theorem bivOrthonormalRecurrenceB_def (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ))
    (n : ℕ) (i : Fin 2) : bivOrthonormalRecurrenceB μ Ω Ptilde n i =
      bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • Ptilde n) (Ptilde n)ᵀ := rfl
/-- Symmetry $B_{n, i}^{\top} = B_{n, i}$ of the diagonal orthonormal recurrence matrix. -/
theorem transpose_bivOrthonormalRecurrenceB (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ))
    (n : ℕ) (i : Fin 2) :
    (bivOrthonormalRecurrenceB μ Ω Ptilde n i)ᵀ = bivOrthonormalRecurrenceB μ Ω Ptilde n i := by
  rw [bivOrthonormalRecurrenceB_def, bivMatrixInner_transpose, Matrix.transpose_transpose,
    Matrix.transpose_smul, ← bivMatrixInner_X_smul_comm]
/-- Orthonormal vector three-term relation at degree `0`. -/
theorem IsOrthonormalBivPolySystem.X_smul_zero (hμ : IsPosDefBivMeasure μ Ω)
    {Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hPtilde : IsOrthonormalBivPolySystem μ Ω Ptilde) (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℝ) • Ptilde 0 =
      bivConstMatrix (bivOrthonormalRecurrenceA μ Ω Ptilde 0 i) * Ptilde 1 +
        bivConstMatrix (bivOrthonormalRecurrenceB μ Ω Ptilde 0 i) * Ptilde 0 := by
  obtain ⟨M, hM⟩ := hPtilde.1.exists_vec_expansion
    (Q := (X i : MvPolynomial (Fin 2) ℝ) • Ptilde 0) fun j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]; exact totalDegree_X_smul_le_succ i _ (hPtilde.1.1 0 j)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hM
  have hM1 : M 1 = bivOrthonormalRecurrenceA μ Ω Ptilde 0 i := by
    have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (Ptilde 1)ᵀ) hM
    rw [bivMatrixInner_add_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
      bivMatrixInner_bivConstMatrix_mul_left hμ, hPtilde.2.1 (Nat.zero_ne_add_one 0)] at hpair
    have h11 : bivMatrixInner μ Ω (Ptilde 1) (Ptilde 1)ᵀ = 1 := hPtilde.2.2 1
    rw [bivOrthonormalRecurrenceA_def]; simpa [h11] using hpair.symm
  have hM0 : M 0 = bivOrthonormalRecurrenceB μ Ω Ptilde 0 i := by
    have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (Ptilde 0)ᵀ) hM
    rw [bivMatrixInner_add_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
      bivMatrixInner_bivConstMatrix_mul_left hμ, hPtilde.2.2 0,
      hPtilde.2.1 (Nat.zero_ne_add_one 0).symm, Matrix.mul_one, Matrix.mul_zero, add_zero] at hpair
    exact hpair.symm
  calc
    (X i : MvPolynomial (Fin 2) ℝ) • Ptilde 0 = bivConstMatrix (M 0) * Ptilde 0 +
          bivConstMatrix (M 1) * Ptilde 1 := hM
    _ = bivConstMatrix (bivOrthonormalRecurrenceA μ Ω Ptilde 0 i) * Ptilde 1 +
          bivConstMatrix (bivOrthonormalRecurrenceB μ Ω Ptilde 0 i) * Ptilde 0 := by
      have t1 := congrArg (fun X ↦ bivConstMatrix X * Ptilde 1) hM1
      have t0 := congrArg (fun X ↦ bivConstMatrix X * Ptilde 0) hM0
      rw [t0, t1]; exact add_comm _ _
/-- Orthonormal vector three-term relation at degree `n + 1`. -/
theorem IsOrthonormalBivPolySystem.X_smul_succ (hμ : IsPosDefBivMeasure μ Ω)
    {Ptilde : (n : ℕ) → Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hPtilde : IsOrthonormalBivPolySystem μ Ω Ptilde) (n : ℕ) (i : Fin 2) :
    (X i : MvPolynomial (Fin 2) ℝ) • Ptilde (n + 1) =
      bivConstMatrix (bivOrthonormalRecurrenceA μ Ω Ptilde (n + 1) i) * Ptilde (n + 2) +
        bivConstMatrix (bivOrthonormalRecurrenceB μ Ω Ptilde (n + 1) i) * Ptilde (n + 1) +
        bivConstMatrix (bivOrthonormalRecurrenceA μ Ω Ptilde n i)ᵀ * Ptilde n := by
  obtain ⟨M, hM⟩ := hPtilde.1.exists_vec_expansion
    (Q := (X i : MvPolynomial (Fin 2) ℝ) • Ptilde (n + 1)) fun j ↦ by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact totalDegree_X_smul_le_succ i _ (hPtilde.1.1 (n + 1) j)
  have hM_coeff : ∀ m ≤ n + 2, M m = bivMatrixInner μ Ω
      ((X i : MvPolynomial (Fin 2) ℝ) • Ptilde (n + 1)) (Ptilde m)ᵀ := fun m hm ↦ by
    have hpair := congr_arg (fun Q ↦ bivMatrixInner μ Ω Q (Ptilde m)ᵀ) hM
    rw [bivMatrixInner_sum_left hμ, Finset.sum_eq_single m] at hpair
    · rw [bivMatrixInner_bivConstMatrix_mul_left hμ, hPtilde.2.2 m, Matrix.mul_one] at hpair
      exact hpair.symm
    · intro k _ hkm
      rw [bivMatrixInner_bivConstMatrix_mul_left hμ, hPtilde.2.1 hkm, Matrix.mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hM_lt : ∀ m < n, M m = 0 := fun m hm ↦ by
    rw [hM_coeff m (by omega), bivMatrixInner_X_smul_comm, ← Matrix.transpose_smul]
    exact hPtilde.isBivOrthogonalPolySystem.bivMatrixInner_eq_zero_of_totalDegree_lt_right hμ
      fun j ↦ by rw [Matrix.smul_apply, smul_eq_mul]; exact
        (totalDegree_X_smul_le_succ i _ (hPtilde.1.1 m j)).trans_lt (by omega)
  have hM_sub : M n = (bivOrthonormalRecurrenceA μ Ω Ptilde n i)ᵀ := by
    rw [hM_coeff n (by omega), bivOrthonormalRecurrenceA_def, bivMatrixInner_transpose,
      Matrix.transpose_transpose, Matrix.transpose_smul, ← bivMatrixInner_X_smul_comm]
  rw [hM, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_eq_zero fun m hm ↦ by
      rw [hM_lt m (Finset.mem_range.mp hm), bivConstMatrix_zero, Matrix.zero_mul],
    zero_add, hM_sub, hM_coeff (n + 1) (by omega), hM_coeff (n + 2) le_rfl,
    ← bivOrthonormalRecurrenceB_def, ← bivOrthonormalRecurrenceA_def]
  abel_nf
/-- Conjugation formula $A_{n, i} = H_n^{-1/2} L_{n, i} H_{n+1}^{1/2}$ for `bivOrthonormalOPS`. -/
theorem bivOrthonormalRecurrenceA_bivOrthonormalOPS
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i =
      (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ * bivShift ℝ n i *
        CFC.sqrt (bivGramMatrix μ Ω (n + 1)) := by
  have hPtilde := isOrthonormalBivPolySystem_bivOrthonormalOPS hμ
  rw [bivOrthonormalRecurrenceA_def, show (X i : MvPolynomial (Fin 2) ℝ) •
      bivOrthonormalOPS μ Ω n = bivConstMatrix (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ *
      ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n) by
    rw [Matrix.mul_smul, bivOrthonormalOPS_def]]
  cases n with
  | zero =>
    rw [X_smul_bivMonicOPS_zero hμ i, Matrix.mul_add, ← Matrix.mul_assoc,
      ← bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS hμ 1,
      ← bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS hμ 0, bivMatrixInner_add_left hμ]
    simp only [← Matrix.mul_assoc, ← bivConstMatrix_mul]
    rw [bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
      hPtilde.2.2 1, hPtilde.2.1 (by omega), Matrix.mul_one, Matrix.mul_zero, add_zero]
  | succ k =>
    rw [X_smul_bivMonicOPS_succ hμ k i, Matrix.mul_add, Matrix.mul_add]
    nth_rw 1 [← bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS hμ (k + 2)]
    nth_rw 1 [← bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS hμ (k + 1)]
    nth_rw 1 [← bivConstMatrix_sqrt_bivGramMatrix_mul_bivOrthonormalOPS hμ k]
    rw [bivMatrixInner_add_left hμ, bivMatrixInner_add_left hμ]
    simp only [← Matrix.mul_assoc, ← bivConstMatrix_mul]
    rw [bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_bivConstMatrix_mul_left hμ,
      bivMatrixInner_bivConstMatrix_mul_left hμ, hPtilde.2.2 (k + 2), hPtilde.2.1 (by omega),
      hPtilde.2.1 (by omega), Matrix.mul_one, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero]
/-- Conjugation formula $B_{n, i} = H_n^{-1/2} D_{n, i} H_n^{1/2}$ for `bivOrthonormalOPS`. -/
theorem bivOrthonormalRecurrenceB_bivOrthonormalOPS
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    bivOrthonormalRecurrenceB μ Ω (bivOrthonormalOPS μ Ω) n i =
      (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ * bivMonicRecurrenceD μ Ω n i *
        CFC.sqrt (bivGramMatrix μ Ω n) := by
  have hH := posDef_bivGramMatrix hμ n
  rw [bivOrthonormalRecurrenceB_def, bivOrthonormalOPS_def, ← Matrix.smul_mul, show
    (X i : MvPolynomial (Fin 2) ℝ) • bivConstMatrix
      (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ * bivMonicOPS μ Ω n =
    bivConstMatrix (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹ *
      ((X i : MvPolynomial (Fin 2) ℝ) • bivMonicOPS μ Ω n) by
    rw [Matrix.smul_mul, Matrix.mul_smul], Matrix.transpose_mul,
    ← bivConstMatrix_transpose, bivMatrixInner_bivConstMatrix_mul_left hμ,
    bivMatrixInner_mul_bivConstMatrix_right hμ, Matrix.transpose_nonsing_inv,
    cfcSqrt_transpose_of_posDef, ← bivMonicRecurrenceD_mul_bivGramMatrix hμ,
    Matrix.mul_assoc _ (bivGramMatrix μ Ω n), posDef_mul_inv_cfcSqrt hH, Matrix.mul_assoc]
/-- Conjugation formula $A_{n, i}^{\top} = H_{n+1}^{-1/2} C_{n+1, i} H_n^{1/2}$ for
`bivOrthonormalOPS`. -/
theorem transpose_bivOrthonormalRecurrenceA_bivOrthonormalOPS
    (hμ : IsPosDefBivMeasure μ Ω) (n : ℕ) (i : Fin 2) :
    (bivOrthonormalRecurrenceA μ Ω (bivOrthonormalOPS μ Ω) n i)ᵀ =
      (CFC.sqrt (bivGramMatrix μ Ω (n + 1)))⁻¹ * bivMonicRecurrenceC μ Ω (n + 1) i *
        CFC.sqrt (bivGramMatrix μ Ω n) := by
  have hH0 := posDef_bivGramMatrix hμ n; have hH1 := posDef_bivGramMatrix hμ (n + 1)
  rw [bivOrthonormalRecurrenceA_bivOrthonormalOPS hμ n i, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_nonsing_inv, cfcSqrt_transpose_of_posDef,
    cfcSqrt_transpose_of_posDef, bivMonicRecurrenceC_succ]
  calc
    CFC.sqrt (bivGramMatrix μ Ω (n + 1)) *
        ((bivShift ℝ n i)ᵀ * (CFC.sqrt (bivGramMatrix μ Ω n))⁻¹) =
      ((CFC.sqrt (bivGramMatrix μ Ω (n + 1)))⁻¹ * bivGramMatrix μ Ω (n + 1)) * (bivShift ℝ n i)ᵀ *
        ((bivGramMatrix μ Ω n)⁻¹ * CFC.sqrt (bivGramMatrix μ Ω n)) := by
          rw [inv_cfcSqrt_mul_posDef hH1, inv_posDef_mul_cfcSqrt hH0, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

end FixedMeasure

/-! ### Part 4: Parametric Moment Regularity -/

private lemma bivMatrixInner_eq_sum_bivDegreeBlock_bivMoment
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω)
    {r s : Type*} {Q₁ : Matrix r (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    {Q₂ : Matrix s (Fin 1) (MvPolynomial (Fin 2) ℝ)} {d₁ d₂ : ℕ}
    (hQ₁ : ∀ i, (Q₁ i 0).totalDegree ≤ d₁) (hQ₂ : ∀ j, (Q₂ j 0).totalDegree ≤ d₂) :
    bivMatrixInner μ Ω Q₁ Q₂ᵀ = ∑ m₁ ∈ Finset.range (d₁ + 1), ∑ m₂ ∈ Finset.range (d₂ + 1),
      bivDegreeBlock Q₁ m₁ * bivMatrixInner μ Ω (bivMonomialVec ℝ m₁)
        (bivMonomialVec ℝ m₂)ᵀ * (bivDegreeBlock Q₂ m₂)ᵀ := by
  conv_lhs => rw [eq_sum_bivDegreeBlock_mul_bivMonomialVec hQ₁,
    eq_sum_bivDegreeBlock_mul_bivMonomialVec hQ₂, Matrix.transpose_sum]
  rw [bivMatrixInner_sum_left hμ]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [bivMatrixInner_sum_right hμ]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [Matrix.transpose_mul, ← bivConstMatrix_transpose,
    bivMatrixInner_bivConstMatrix_mul_left hμ, bivMatrixInner_mul_bivConstMatrix_right hμ,
    Matrix.mul_assoc]
private lemma bivMatrixInner_X_smul_eq_sum_bivDegreeBlock_bivMoment
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) {n : ℕ} (i : Fin 2)
    {Q₁ Q₂ : Matrix (Fin (n + 1)) (Fin 1) (MvPolynomial (Fin 2) ℝ)}
    (hQ₁ : ∀ r, (Q₁ r 0).totalDegree ≤ n) (hQ₂ : ∀ s, (Q₂ s 0).totalDegree ≤ n) :
    bivMatrixInner μ Ω ((X i : MvPolynomial (Fin 2) ℝ) • Q₁) Q₂ᵀ =
      ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1),
        bivDegreeBlock Q₁ m₁ * (bivShift ℝ m₁ i * bivMatrixInner μ Ω (bivMonomialVec ℝ (m₁ + 1))
            (bivMonomialVec ℝ m₂)ᵀ) * (bivDegreeBlock Q₂ m₂)ᵀ := by
  have hXE₁ : (X i : MvPolynomial (Fin 2) ℝ) • Q₁ =
      ∑ m₁ ∈ Finset.range (n + 1), bivConstMatrix (bivDegreeBlock Q₁ m₁ *
        bivShift ℝ m₁ i) * bivMonomialVec ℝ (m₁ + 1) := by
    conv_lhs => rw [eq_sum_bivDegreeBlock_mul_bivMonomialVec hQ₁, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [← Matrix.mul_smul, ← bivConstMatrix_bivShift_mul_bivMonomialVec, ← Matrix.mul_assoc,
      ← bivConstMatrix_mul]
  conv_lhs => rw [hXE₁, eq_sum_bivDegreeBlock_mul_bivMonomialVec hQ₂, Matrix.transpose_sum]
  rw [bivMatrixInner_sum_left hμ]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [bivMatrixInner_sum_right hμ]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  rw [Matrix.transpose_mul, ← bivConstMatrix_transpose, bivMatrixInner_bivConstMatrix_mul_left hμ,
    bivMatrixInner_mul_bivConstMatrix_right hμ]; simp only [Matrix.mul_assoc]
private lemma bivMatrixInner_bivMonomialVec_left_eq_sum
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (n m : ℕ) :
    bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ =
      ∑ k ∈ Finset.range (m + 1), bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonomialVec ℝ k)ᵀ *
        (bivDegreeBlock (bivMonicOPS μ Ω m) k)ᵀ := by
  conv_lhs => rw [eq_sum_bivDegreeBlock_mul_bivMonomialVec
    ((isMonicBivPolySystem_bivMonicOPS μ Ω).1 m), Matrix.transpose_sum]
  rw [bivMatrixInner_sum_right hμ]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_mul, ← bivConstMatrix_transpose, bivMatrixInner_mul_bivConstMatrix_right hμ]
private lemma bivDegreeBlock_bivMonicOPS_eq (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) (n d : ℕ) :
    bivDegreeBlock (bivMonicOPS μ Ω n) d = bivDegreeBlock (bivMonomialVec ℝ n) d -
        ∑ m ∈ Finset.range n, bivMatrixInner μ Ω (bivMonomialVec ℝ n) (bivMonicOPS μ Ω m)ᵀ *
            (bivGramMatrix μ Ω m)⁻¹ * bivDegreeBlock (bivMonicOPS μ Ω m) d := by
  rw [bivMonicOPS_eq, bivDegreeBlock_sub]; congr 1; ext i j
  rw [bivDegreeBlock_apply, Matrix.sum_apply, coeff_sum]
  simp only [Matrix.sum_apply, ← bivDegreeBlock_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [bivDegreeBlock_bivConstMatrix_mul]
private lemma continuousOn_matrix_iff {α m n : Type*} [TopologicalSpace α]
    {F : α → Matrix m n ℝ} {s : Set α} :
    ContinuousOn F s ↔ ∀ i j, ContinuousOn (fun t ↦ F t i j) s :=
  ⟨fun h i j ↦ (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn h),
    fun h ↦ continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ h i j⟩
private lemma continuousOn_matrix_mul {α m k n : Type*} [TopologicalSpace α] [Fintype k]
    {A : α → Matrix m k ℝ} {B : α → Matrix k n ℝ} {s : Set α}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) : ContinuousOn (fun t ↦ A t * B t) s :=
  continuousOn_matrix_iff.2 fun i j ↦ by
    simp_rw [Matrix.mul_apply]; exact continuousOn_finsetSum _ fun r _ ↦
      (continuousOn_matrix_iff.1 hA i r).mul (continuousOn_matrix_iff.1 hB r j)
private lemma continuousOn_matrix_det {α n : Type*} [TopologicalSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℝ} {s : Set α} (hA : ContinuousOn A s) :
    ContinuousOn (fun t ↦ (A t).det) s := by
  simp_rw [Matrix.det_apply]; refine continuousOn_finsetSum _ fun σ _ ↦ ContinuousOn.const_smul ?_ _
  exact continuousOn_finsetProd _ fun j _ ↦ continuousOn_matrix_iff.1 hA (σ j) j
private lemma continuousOn_matrix_inv {α n : Type*} [TopologicalSpace α] [Fintype n]
    [DecidableEq n] {A : α → Matrix n n ℝ} {s : Set α}
    (hA : ContinuousOn A s) (hdet : ∀ t ∈ s, IsUnit (A t).det) :
    ContinuousOn (fun t ↦ (A t)⁻¹) s := by
  have hadj : ContinuousOn (fun t ↦ (A t).adjugate) s := continuousOn_matrix_iff.2 fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine continuousOn_matrix_det (continuousOn_matrix_iff.2 fun r c ↦ ?_)
    by_cases hr : r = j
    · subst hr; simpa using continuousOn_const
    · simpa [Matrix.updateRow_apply, hr] using continuousOn_matrix_iff.1 hA r c
  rw [show (fun t ↦ (A t)⁻¹) = fun t ↦ ((A t).det)⁻¹ • (A t).adjugate from
    funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((continuousOn_matrix_det hA).inv₀ fun t ht ↦ (hdet t ht).ne_zero).smul hadj

section MatrixDiff
open scoped Matrix.Norms.Elementwise
private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    A = ∑ i : m, ∑ j : n, A i j • Matrix.single i j (1 : ℝ) := by
  ext r c; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun i _ hir ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hir])
    (fun h ↦ absurd (Finset.mem_univ r) h),
    Finset.sum_eq_single c (fun _ _ hjc ↦ by simp [hjc]) (fun h ↦ absurd (Finset.mem_univ c) h)]
  simp
private def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_norm A
private lemma differentiableWithinAt_matrix_iff {a b : ℕ}
    {F : ℝ → Matrix (Fin a) (Fin b) ℝ} {s : Set ℝ} {t₀ : ℝ} : DifferentiableWithinAt ℝ F s t₀ ↔
      ∀ i j, DifferentiableWithinAt ℝ (fun t ↦ F t i j) s t₀ := by
  refine ⟨fun hF i j ↦ (matrixEntryCLM i j).differentiableAt.comp_differentiableWithinAt t₀ hF,
    fun hF ↦ ?_⟩
  rw [show F = fun t ↦ ∑ i : Fin a, ∑ j : Fin b, F t i j • Matrix.single i j (1 : ℝ) from
    funext fun t ↦ matrix_eq_sum_single (F t)]
  exact DifferentiableWithinAt.fun_sum fun i _ ↦
    DifferentiableWithinAt.fun_sum fun j _ ↦ (hF i j).smul_const _
private lemma differentiableWithinAt_matrix_mul {a b c : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin b) ℝ} {B : ℝ → Matrix (Fin b) (Fin c) ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hA : DifferentiableWithinAt ℝ A s t₀) (hB : DifferentiableWithinAt ℝ B s t₀) :
    DifferentiableWithinAt ℝ (fun t ↦ A t * B t) s t₀ :=
  differentiableWithinAt_matrix_iff.2 fun i j ↦ by
    simp_rw [Matrix.mul_apply]; exact DifferentiableWithinAt.fun_sum fun r _ ↦
      (differentiableWithinAt_matrix_iff.1 hA i r).mul (differentiableWithinAt_matrix_iff.1 hB r j)
private lemma differentiableWithinAt_matrix_det {a : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin a) ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hA : DifferentiableWithinAt ℝ A s t₀) : DifferentiableWithinAt ℝ (fun t ↦ (A t).det) s t₀ := by
  simp_rw [Matrix.det_apply]; refine DifferentiableWithinAt.fun_sum fun σ _ ↦
    DifferentiableWithinAt.const_smul (𝕜 := ℝ) ?_ ((Equiv.Perm.sign σ : ℤ))
  exact DifferentiableWithinAt.fun_finsetProd fun j _ ↦
    differentiableWithinAt_matrix_iff.1 hA (σ j) j
private lemma differentiableWithinAt_matrix_inv {a : ℕ}
    {A : ℝ → Matrix (Fin a) (Fin a) ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hA : DifferentiableWithinAt ℝ A s t₀) (hdet : IsUnit (A t₀).det) :
    DifferentiableWithinAt ℝ (fun t ↦ (A t)⁻¹) s t₀ := by
  have hadj : DifferentiableWithinAt ℝ (fun t ↦ (A t).adjugate) s t₀ :=
    differentiableWithinAt_matrix_iff.2 fun i j ↦ by
      simp_rw [Matrix.adjugate_apply]
      refine differentiableWithinAt_matrix_det (differentiableWithinAt_matrix_iff.2 fun r c ↦ ?_)
      by_cases hr : r = j
      · subst hr; simpa using differentiableWithinAt_const _
      · simpa [Matrix.updateRow_apply, hr] using differentiableWithinAt_matrix_iff.1 hA r c
  rw [show (fun t ↦ (A t)⁻¹) = fun t ↦ ((A t).det)⁻¹ • (A t).adjugate from
    funext fun t ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((differentiableWithinAt_matrix_det hA).inv hdet.ne_zero).smul hadj
end MatrixDiff

section ParametricCont
variable {μ : ℝ → Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {s : Set ℝ}
private lemma continuousOn_bivMonomialVec_inner
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n m : ℕ) :
    ContinuousOn (fun t ↦ bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n) (bivMonomialVec ℝ m)ᵀ) s :=
  continuousOn_matrix_iff.2 fun r c ↦ by
    rw [show (fun t ↦ bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n) (bivMonomialVec ℝ m)ᵀ r c) =
      fun t ↦ bivMoment (μ t) Ω ((n - r.1) + (m - c.1)) (r.1 + c.1) from
      funext fun t ↦ bivMatrixInner_bivMonomialVec_apply (μ t) Ω n m r c]; exact hmom _ _
private lemma continuousOn_bivDegreeBlock_and_bivGramMatrix
    (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) : ∀ n : ℕ,
      (∀ d : ℕ, ContinuousOn (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s) ∧
        ContinuousOn (fun t ↦ bivGramMatrix (μ t) Ω n) s := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hblk : ∀ d : ℕ,
        ContinuousOn (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s := fun d ↦ by
      rw [show (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) = fun t ↦
          bivDegreeBlock (bivMonomialVec ℝ n) d - ∑ m ∈ Finset.range n,
            bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n) (bivMonicOPS (μ t) Ω m)ᵀ *
              (bivGramMatrix (μ t) Ω m)⁻¹ * bivDegreeBlock (bivMonicOPS (μ t) Ω m) d
        from funext fun t ↦ bivDegreeBlock_bivMonicOPS_eq (μ t) Ω n d]
      refine continuousOn_const.sub (continuousOn_matrix_iff.2 fun r c ↦ ?_)
      simp_rw [Matrix.sum_apply]; refine continuousOn_finsetSum _ fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hinner : ContinuousOn (fun t ↦ bivMatrixInner (μ t) Ω
          (bivMonomialVec ℝ n) (bivMonicOPS (μ t) Ω m)ᵀ) s :=
        ContinuousOn.congr (f := fun t ↦ ∑ k ∈ Finset.range (m + 1), bivMatrixInner (μ t) Ω
            (bivMonomialVec ℝ n) (bivMonomialVec ℝ k)ᵀ *
            (bivDegreeBlock (bivMonicOPS (μ t) Ω m) k)ᵀ)
          (continuousOn_matrix_iff.2 fun i j ↦ by
            simp_rw [Matrix.sum_apply]; exact continuousOn_finsetSum _ fun k _ ↦
              continuousOn_matrix_iff.1 (continuousOn_matrix_mul
                (continuousOn_bivMonomialVec_inner hmom n k) (continuousOn_matrix_iff.2 fun a b ↦
                  continuousOn_matrix_iff.1 ((ih m hm_lt).1 k) b a)) i j)
          fun t ht ↦ bivMatrixInner_bivMonomialVec_left_eq_sum (hμ t ht) n m
      exact continuousOn_matrix_iff.1 (continuousOn_matrix_mul (continuousOn_matrix_mul hinner
        (continuousOn_matrix_inv (ih m hm_lt).2 fun t ht ↦ isUnit_det_bivGramMatrix (hμ t ht) m))
        ((ih m hm_lt).1 d)) r c
    refine ⟨hblk, ContinuousOn.congr (f := fun t ↦ ∑ m₁ ∈ Finset.range (n + 1),
        ∑ m₂ ∈ Finset.range (n + 1), bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₁ *
          bivMatrixInner (μ t) Ω (bivMonomialVec ℝ m₁) (bivMonomialVec ℝ m₂)ᵀ *
          (bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₂)ᵀ)
      (continuousOn_matrix_iff.2 fun i j ↦ by
        simp_rw [Matrix.sum_apply]; exact continuousOn_finsetSum _ fun m₁ _ ↦
          continuousOn_finsetSum _ fun m₂ _ ↦ continuousOn_matrix_iff.1 (continuousOn_matrix_mul
            (continuousOn_matrix_mul (hblk m₁) (continuousOn_bivMonomialVec_inner hmom m₁ m₂))
            (continuousOn_matrix_iff.2 fun r c ↦ continuousOn_matrix_iff.1 (hblk m₂) c r)) i j)
      fun t ht ↦ bivMatrixInner_eq_sum_bivDegreeBlock_bivMoment (hμ t ht)
        ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)
        ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)⟩
/-- Parametric continuity of the homogeneous degree blocks $t \mapsto G_m(\mathbb{P}_n(\mu_t))$. -/
theorem continuousOn_bivDegreeBlock_bivMonicOPS (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n d : ℕ) :
    ContinuousOn (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s :=
  (continuousOn_bivDegreeBlock_and_bivGramMatrix hμ hmom n).1 d
/-- Parametric continuity of the Gram matrices $t \mapsto H_n(\mu_t)$. -/
theorem continuousOn_bivGramMatrix (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n : ℕ) :
    ContinuousOn (fun t ↦ bivGramMatrix (μ t) Ω n) s :=
  (continuousOn_bivDegreeBlock_and_bivGramMatrix hμ hmom n).2
/-- Parametric continuity of the inverse Gram matrices $t \mapsto H_n(\mu_t)^{-1}$. -/
theorem continuousOn_inv_bivGramMatrix (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n : ℕ) :
    ContinuousOn (fun t ↦ (bivGramMatrix (μ t) Ω n)⁻¹) s :=
  continuousOn_matrix_inv (continuousOn_bivGramMatrix hμ hmom n)
    fun t ht ↦ isUnit_det_bivGramMatrix (hμ t ht) n
/-- Parametric continuity of the diagonal recurrence blocks $t \mapsto D_{n, i}(\mu_t)$. -/
theorem continuousOn_bivMonicRecurrenceD (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n : ℕ) (i : Fin 2) :
    ContinuousOn (fun t ↦ bivMonicRecurrenceD (μ t) Ω n i) s := by
  have hX : ContinuousOn (fun t ↦ bivMatrixInner (μ t) Ω ((X i :
      MvPolynomial (Fin 2) ℝ) • bivMonicOPS (μ t) Ω n) (bivMonicOPS (μ t) Ω n)ᵀ) s :=
    ContinuousOn.congr (f := fun t ↦ ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1),
        bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₁ * (bivShift ℝ m₁ i *
          bivMatrixInner (μ t) Ω (bivMonomialVec ℝ (m₁ + 1)) (bivMonomialVec ℝ m₂)ᵀ) *
        (bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₂)ᵀ)
      (continuousOn_matrix_iff.2 fun a b ↦ by
        simp_rw [Matrix.sum_apply]; exact continuousOn_finsetSum _ fun m₁ _ ↦
          continuousOn_finsetSum _ fun m₂ _ ↦ continuousOn_matrix_iff.1 (continuousOn_matrix_mul
            (continuousOn_matrix_mul (continuousOn_bivDegreeBlock_bivMonicOPS hμ hmom n m₁)
              (continuousOn_matrix_mul continuousOn_const
                (continuousOn_bivMonomialVec_inner hmom (m₁ + 1) m₂)))
            (continuousOn_matrix_iff.2 fun r c ↦ continuousOn_matrix_iff.1
              (continuousOn_bivDegreeBlock_bivMonicOPS hμ hmom n m₂) c r)) a b)
      fun t ht ↦ bivMatrixInner_X_smul_eq_sum_bivDegreeBlock_bivMoment (hμ t ht) i
        ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)
        ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)
  exact continuousOn_matrix_mul hX (continuousOn_inv_bivGramMatrix hμ hmom n)
/-- Parametric continuity of the subdiagonal recurrence blocks $t \mapsto C_{n, i}(\mu_t)$. -/
theorem continuousOn_bivMonicRecurrenceC (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (hmom : ∀ h k : ℕ, ContinuousOn (fun t ↦ bivMoment (μ t) Ω h k) s) (n : ℕ) (i : Fin 2) :
    ContinuousOn (fun t ↦ bivMonicRecurrenceC (μ t) Ω n i) s := by
  cases n with
  | zero => simpa using continuousOn_const
  | succ m =>
    exact continuousOn_matrix_mul
      (continuousOn_matrix_mul (continuousOn_bivGramMatrix hμ hmom (m + 1)) continuousOn_const)
      (continuousOn_inv_bivGramMatrix hμ hmom m)

end ParametricCont

section ParametricDiff
open scoped Matrix.Norms.Elementwise
variable {μ : ℝ → Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {s : Set ℝ} {t₀ : ℝ}
private lemma differentiableWithinAt_bivMonomialVec_inner
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n m : ℕ) :
    DifferentiableWithinAt ℝ (fun t ↦ bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n)
      (bivMonomialVec ℝ m)ᵀ) s t₀ :=
  differentiableWithinAt_matrix_iff.2 fun r c ↦ by
    rw [show (fun t ↦ bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n) (bivMonomialVec ℝ m)ᵀ r c) =
      fun t ↦ bivMoment (μ t) Ω ((n - r.1) + (m - c.1)) (r.1 + c.1) from
      funext fun t ↦ bivMatrixInner_bivMonomialVec_apply (μ t) Ω n m r c]; exact hmom _ _
private lemma differentiableWithinAt_bivDegreeBlock_and_bivGramMatrix
    (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω) (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) : ∀ n : ℕ,
      (∀ d : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s t₀) ∧
        DifferentiableWithinAt ℝ (fun t ↦ bivGramMatrix (μ t) Ω n) s t₀ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hblk : ∀ d : ℕ, DifferentiableWithinAt ℝ
        (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s t₀ := fun d ↦ by
      rw [show (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) = fun t ↦
          bivDegreeBlock (bivMonomialVec ℝ n) d - ∑ m ∈ Finset.range n,
            bivMatrixInner (μ t) Ω (bivMonomialVec ℝ n) (bivMonicOPS (μ t) Ω m)ᵀ *
              (bivGramMatrix (μ t) Ω m)⁻¹ * bivDegreeBlock (bivMonicOPS (μ t) Ω m) d
        from funext fun t ↦ bivDegreeBlock_bivMonicOPS_eq (μ t) Ω n d]
      refine (differentiableWithinAt_const _).sub (DifferentiableWithinAt.fun_sum fun m hm ↦ ?_)
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hinner : DifferentiableWithinAt ℝ (fun t ↦ bivMatrixInner (μ t) Ω
          (bivMonomialVec ℝ n) (bivMonicOPS (μ t) Ω m)ᵀ) s t₀ :=
        DifferentiableWithinAt.congr_of_eventuallyEq_of_mem
          (f := fun t ↦ ∑ k ∈ Finset.range (m + 1), bivMatrixInner (μ t) Ω
            (bivMonomialVec ℝ n) (bivMonomialVec ℝ k)ᵀ *
            (bivDegreeBlock (bivMonicOPS (μ t) Ω m) k)ᵀ)
          (DifferentiableWithinAt.fun_sum fun k _ ↦ differentiableWithinAt_matrix_mul
            (differentiableWithinAt_bivMonomialVec_inner hmom n k)
            (differentiableWithinAt_matrix_iff.2 fun r c ↦
              differentiableWithinAt_matrix_iff.1 ((ih m hm_lt).1 k) c r))
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
            bivMatrixInner_bivMonomialVec_left_eq_sum (hμ t ht) n m) ht₀
      exact differentiableWithinAt_matrix_mul (differentiableWithinAt_matrix_mul hinner
        (differentiableWithinAt_matrix_inv (ih m hm_lt).2
          (isUnit_det_bivGramMatrix (hμ t₀ ht₀) m))) ((ih m hm_lt).1 d)
    refine ⟨hblk, DifferentiableWithinAt.congr_of_eventuallyEq_of_mem
      (f := fun t ↦ ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1),
        bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₁ * bivMatrixInner (μ t) Ω
          (bivMonomialVec ℝ m₁) (bivMonomialVec ℝ m₂)ᵀ *
        (bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₂)ᵀ)
      (DifferentiableWithinAt.fun_sum fun m₁ _ ↦ DifferentiableWithinAt.fun_sum fun m₂ _ ↦
        differentiableWithinAt_matrix_mul (differentiableWithinAt_matrix_mul (hblk m₁)
          (differentiableWithinAt_bivMonomialVec_inner hmom m₁ m₂))
          (differentiableWithinAt_matrix_iff.2 fun r c ↦
            differentiableWithinAt_matrix_iff.1 (hblk m₂) c r))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        bivMatrixInner_eq_sum_bivDegreeBlock_bivMoment (hμ t ht)
          ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)
          ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)) ht₀⟩
/-- Parametric differentiability within `s` at `t₀ ∈ s` of $t \mapsto G_m(\mathbb{P}_n(\mu_t))$. -/
theorem differentiableWithinAt_bivDegreeBlock_bivMonicOPS
    (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω) (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n d : ℕ) :
    DifferentiableWithinAt ℝ (fun t ↦ bivDegreeBlock (bivMonicOPS (μ t) Ω n) d) s t₀ :=
  (differentiableWithinAt_bivDegreeBlock_and_bivGramMatrix hμ ht₀ hmom n).1 d
/-- Parametric differentiability within `s` at `t₀ ∈ s` of $t \mapsto H_n(\mu_t)$. -/
theorem differentiableWithinAt_bivGramMatrix (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n : ℕ) :
    DifferentiableWithinAt ℝ (fun t ↦ bivGramMatrix (μ t) Ω n) s t₀ :=
  (differentiableWithinAt_bivDegreeBlock_and_bivGramMatrix hμ ht₀ hmom n).2
/-- Parametric differentiability within `s` at `t₀ ∈ s` of $t \mapsto H_n(\mu_t)^{-1}$. -/
theorem differentiableWithinAt_inv_bivGramMatrix (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n : ℕ) :
    DifferentiableWithinAt ℝ (fun t ↦ (bivGramMatrix (μ t) Ω n)⁻¹) s t₀ :=
  differentiableWithinAt_matrix_inv (differentiableWithinAt_bivGramMatrix hμ ht₀ hmom n)
    (isUnit_det_bivGramMatrix (hμ t₀ ht₀) n)
/-- Parametric differentiability within `s` at `t₀ ∈ s` of $t \mapsto D_{n, i}(\mu_t)$. -/
theorem differentiableWithinAt_bivMonicRecurrenceD (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n : ℕ)
    (i : Fin 2) : DifferentiableWithinAt ℝ (fun t ↦ bivMonicRecurrenceD (μ t) Ω n i) s t₀ := by
  have hX : DifferentiableWithinAt ℝ (fun t ↦ bivMatrixInner (μ t) Ω ((X i :
      MvPolynomial (Fin 2) ℝ) • bivMonicOPS (μ t) Ω n) (bivMonicOPS (μ t) Ω n)ᵀ) s t₀ :=
    DifferentiableWithinAt.congr_of_eventuallyEq_of_mem
      (f := fun t ↦ ∑ m₁ ∈ Finset.range (n + 1), ∑ m₂ ∈ Finset.range (n + 1),
        bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₁ * (bivShift ℝ m₁ i *
          bivMatrixInner (μ t) Ω (bivMonomialVec ℝ (m₁ + 1)) (bivMonomialVec ℝ m₂)ᵀ) *
        (bivDegreeBlock (bivMonicOPS (μ t) Ω n) m₂)ᵀ)
      (DifferentiableWithinAt.fun_sum fun m₁ _ ↦ DifferentiableWithinAt.fun_sum fun m₂ _ ↦
        differentiableWithinAt_matrix_mul (differentiableWithinAt_matrix_mul
          (differentiableWithinAt_bivDegreeBlock_bivMonicOPS hμ ht₀ hmom n m₁)
          (differentiableWithinAt_matrix_mul (differentiableWithinAt_const _)
            (differentiableWithinAt_bivMonomialVec_inner hmom (m₁ + 1) m₂)))
          (differentiableWithinAt_matrix_iff.2 fun r c ↦ differentiableWithinAt_matrix_iff.1
            (differentiableWithinAt_bivDegreeBlock_bivMonicOPS hμ ht₀ hmom n m₂) c r))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        bivMatrixInner_X_smul_eq_sum_bivDegreeBlock_bivMoment (hμ t ht) i
          ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)
          ((isMonicBivPolySystem_bivMonicOPS (μ t) Ω).1 n)) ht₀
  exact differentiableWithinAt_matrix_mul hX
    (differentiableWithinAt_inv_bivGramMatrix hμ ht₀ hmom n)
/-- Parametric differentiability within `s` at `t₀ ∈ s` of $t \mapsto C_{n, i}(\mu_t)$. -/
theorem differentiableWithinAt_bivMonicRecurrenceC (hμ : ∀ t ∈ s, IsPosDefBivMeasure (μ t) Ω)
    (ht₀ : t₀ ∈ s)
    (hmom : ∀ h k : ℕ, DifferentiableWithinAt ℝ (fun t ↦ bivMoment (μ t) Ω h k) s t₀) (n : ℕ)
    (i : Fin 2) : DifferentiableWithinAt ℝ (fun t ↦ bivMonicRecurrenceC (μ t) Ω n i) s t₀ := by
  cases n with
  | zero => simpa using differentiableWithinAt_const _
  | succ m =>
    exact differentiableWithinAt_matrix_mul (differentiableWithinAt_matrix_mul
        (differentiableWithinAt_bivGramMatrix hμ ht₀ hmom (m + 1)) (differentiableWithinAt_const _))
      (differentiableWithinAt_inv_bivGramMatrix hμ ht₀ hmom m)
end ParametricDiff
end MeasureTheory
