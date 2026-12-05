/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Mixed-Type Multiple Orthogonal Polynomials on the Real Line: Core Theory

Foundational algebraic and Hilbert-moment theory of mixed-type multiple orthogonal polynomials on
$\mathbb{R}$ with respect to a positive Borel measure $\mu$ and two families of weights
$w_1 = (w_{1,1}, \dots, w_{1,p_1})$ and $w_2 = (w_{2,1}, \dots, w_{2,p_2})$ (Daems–Kuijlaars,
Álvarez-Fernández–Fidalgo–Mañas, Ariznabarreta–Mañas).

## Main declarations

* Core definitions & moment matrices: `Polynomial.MixedMultiple.multiIndexNorm`,
  `Polynomial.MixedMultiple.linearForm`, `Polynomial.MixedMultiple.HasFiniteMixedMoments`,
  `Polynomial.MixedMultiple.IsMixedOrthogonal`, `Polynomial.MixedMultiple.IsMixedPerfect`,
  `Polynomial.MixedMultiple.mixedMomentMatrix`, `Polynomial.MixedMultiple.coeffVec`,
  `Polynomial.MixedMultiple.polyOfCoeffVec`,
  `Polynomial.MixedMultiple.integral_linearForm_mul_eq_vecMul`,
  `Polynomial.MixedMultiple.integral_linearForm_mul_eq_mulVec`.
* Linear algebra & normalizations:
  `Polynomial.MixedMultiple.exists_nontrivial_isMixedOrthogonal`,
  `Polynomial.MixedMultiple.isMixedPerfect_iff_vecMul_injective`,
  `Polynomial.MixedMultiple.isMixedPerfect_iff_mulVec_injective`,
  `Polynomial.MixedMultiple.isMixedPerfect_iff_det_ne_zero`,
  `Polynomial.MixedMultiple.IsMixedPerfect.symm`,
  `Polynomial.MixedMultiple.IsMixedPerfect.coeff_sub_one_ne_zero`,
  `Polynomial.MixedMultiple.IsMixedPerfect.natDegree_eq_sub_one`,
  `Polynomial.MixedMultiple.IsMixedPerfect.degree_eq_sub_one`,
  `Polynomial.MixedMultiple.IsMixedPerfect.integral_ne_zero`,
  `Polynomial.MixedMultiple.IsMixedPerfect.existsUnique_typeII`,
  `Polynomial.MixedMultiple.IsMixedPerfect.existsUnique_typeI`,
  `Polynomial.MixedMultiple.typeIIPoly`, `Polynomial.MixedMultiple.typeIILinearForm`,
  `Polynomial.MixedMultiple.typeIPoly`, `Polynomial.MixedMultiple.typeILinearForm`.
* Specializations: `Polynomial.MixedMultiple.isMixedOrthogonal_typeII_iff`,
  `Polynomial.MixedMultiple.typeIIPoly_fin_one_monic`,
  `Polynomial.MixedMultiple.isMixedOrthogonal_typeI_iff`,
  `Polynomial.MixedMultiple.typeIPoly_fin_one_unique`,
  `Polynomial.MixedMultiple.isMixedOrthogonal_oprl_iff`,
  `Polynomial.MixedMultiple.typeIIPoly_oprl_monic`,
  `Polynomial.MixedMultiple.typeIIPoly_oprl_orthogonal`,
  `Polynomial.MixedMultiple.typeIIPoly_oprl_sq_integral_pos`.
-/

public section

open Finset MeasureTheory Set
open scoped Matrix

namespace Polynomial.MixedMultiple

/-! ### 1. Multi-index norms, linear forms, moments, and orthogonality -/

section Core

/-- The norm $|\nu| = \sum_a \nu_a$ of a multi-index $\nu : \mathrm{Fin}\, p \to \mathbb{N}$. -/
@[expose] def multiIndexNorm {p : ℕ} (ν : Fin p → ℕ) : ℕ := ∑ a : Fin p, ν a

/-- Unfolding identity for `multiIndexNorm`. -/
theorem multiIndexNorm_def {p : ℕ} (ν : Fin p → ℕ) :
    multiIndexNorm ν = ∑ a : Fin p, ν a := rfl

@[simp, grind =] theorem multiIndexNorm_zero (p : ℕ) :
    multiIndexNorm (0 : Fin p → ℕ) = 0 := by simp [multiIndexNorm_def]

@[simp, grind =] theorem multiIndexNorm_fin_zero (ν : Fin 0 → ℕ) :
    multiIndexNorm ν = 0 := by simp [multiIndexNorm_def]

@[simp, grind =] theorem multiIndexNorm_fin_one (ν : Fin 1 → ℕ) :
    multiIndexNorm ν = ν 0 := by simp [multiIndexNorm_def]

/-- Additivity of `multiIndexNorm`. -/
theorem multiIndexNorm_add {p : ℕ} (ν₁ ν₂ : Fin p → ℕ) :
    multiIndexNorm (ν₁ + ν₂) = multiIndexNorm ν₁ + multiIndexNorm ν₂ := by
  simp [multiIndexNorm_def, Finset.sum_add_distrib]

@[simp] theorem multiIndexNorm_single {p : ℕ} (a : Fin p) (k : ℕ) :
    multiIndexNorm (Pi.single a k) = k := by simp [multiIndexNorm_def]

/-- If any entry of `ν` is strictly positive, then `0 < multiIndexNorm ν`. -/
theorem multiIndexNorm_pos_of_pos {p : ℕ} {ν : Fin p → ℕ} {a : Fin p} (ha : 0 < ν a) :
    0 < multiIndexNorm ν :=
  lt_of_lt_of_le ha (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))

/-- Cardinality of the dependent index type `Σ a : Fin p, Fin (ν a)` equals `multiIndexNorm ν`. -/
theorem card_sigma_fin {p : ℕ} (ν : Fin p → ℕ) :
    Fintype.card (Σ a : Fin p, Fin (ν a)) = multiIndexNorm ν := by
  simp [multiIndexNorm_def, Fintype.card_sigma]

/-- The weighted polynomial linear form $x \mapsto \sum_{a} A_a(x) w_a(x)$. -/
@[expose] def linearForm {p : ℕ} (w : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ a : Fin p, (A a).eval x * w a x

/-- Unfolding identity for `linearForm`. -/
theorem linearForm_def {p : ℕ} (w : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) :
    linearForm w A x = ∑ a : Fin p, (A a).eval x * w a x := rfl

@[simp, grind =] theorem linearForm_zero_dim (w : Fin 0 → ℝ → ℝ) (A : Fin 0 → ℝ[X]) (x : ℝ) :
    linearForm w A x = 0 := by simp [linearForm_def]

@[simp, grind =] theorem linearForm_zero {p : ℕ} (w : Fin p → ℝ → ℝ) (x : ℝ) :
    linearForm w 0 x = 0 := by simp [linearForm_def]

@[simp, grind =] theorem linearForm_add {p : ℕ} (w : Fin p → ℝ → ℝ) (A B : Fin p → ℝ[X])
    (x : ℝ) : linearForm w (A + B) x = linearForm w A x + linearForm w B x := by
  simp only [linearForm_def, Pi.add_apply, eval_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =] theorem linearForm_sub {p : ℕ} (w : Fin p → ℝ → ℝ) (A B : Fin p → ℝ[X])
    (x : ℝ) : linearForm w (A - B) x = linearForm w A x - linearForm w B x := by
  simp only [linearForm_def, Pi.sub_apply, eval_sub, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem linearForm_neg {p : ℕ} (w : Fin p → ℝ → ℝ) (A : Fin p → ℝ[X]) (x : ℝ) :
    linearForm w (-A) x = -linearForm w A x := by
  simp only [linearForm_def, Pi.neg_apply, eval_neg, neg_mul, Finset.sum_neg_distrib]

@[simp, grind =] theorem linearForm_smul {p : ℕ} (w : Fin p → ℝ → ℝ) (c : ℝ)
    (A : Fin p → ℝ[X]) (x : ℝ) : linearForm w (c • A) x = c * linearForm w A x := by
  simp only [linearForm_def, Pi.smul_apply, smul_eq_C_mul, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem linearForm_fin_one (w : Fin 1 → ℝ → ℝ) (A : Fin 1 → ℝ[X]) (x : ℝ) :
    linearForm w A x = (A 0).eval x * w 0 x := by simp [linearForm_def]

section MixedDefs

variable {p₁ p₂ : ℕ}

/-- Finiteness of all mixed polynomial moments $\int x^k w_{1,a}(x) w_{2,b}(x)\,d\mu(x)$. -/
@[expose] def HasFiniteMixedMoments (μ : Measure ℝ)
    (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ) : Prop :=
  ∀ (a : Fin p₁) (b : Fin p₂) (k : ℕ), Integrable (fun x ↦ w₁ a x * w₂ b x * x ^ k) μ

@[simp, grind =]
theorem hasFiniteMixedMoments_iff {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ} :
    HasFiniteMixedMoments μ w₁ w₂ ↔
      ∀ (a : Fin p₁) (b : Fin p₂) (k : ℕ), Integrable (fun x ↦ w₁ a x * w₂ b x * x ^ k) μ :=
  Iff.rfl

/-- Symmetry of finite mixed moments between the two weight families. -/
theorem HasFiniteMixedMoments.symm {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) : HasFiniteMixedMoments μ w₂ w₁ := fun b a k ↦ by
  simpa [mul_left_comm, mul_comm] using hmom a b k

/-- Integrability of a polynomial against a mixed weight product under `HasFiniteMixedMoments`. -/
theorem HasFiniteMixedMoments.integrable_eval_mul {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (P : ℝ[X]) (a : Fin p₁) (b : Fin p₂) (k : ℕ) :
    Integrable (fun x ↦ P.eval x * w₁ a x * w₂ b x * x ^ k) μ := by
  have hfun : (fun x ↦ P.eval x * w₁ a x * w₂ b x * x ^ k) =
      fun x ↦ ∑ d ∈ Finset.range (P.natDegree + 1),
        P.coeff d * (w₁ a x * w₂ b x * x ^ (d + k)) := by
    ext x; rw [P.eval_eq_sum_range, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_add]; ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun d _ ↦ (hmom a b (d + k)).const_mul (P.coeff d)

/-- Integrability of `linearForm w₁ A x * w₂ b x * x ^ j` under `HasFiniteMixedMoments`. -/
theorem HasFiniteMixedMoments.integrable_linearForm_mul {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (A : Fin p₁ → ℝ[X]) (b : Fin p₂) (j : ℕ) :
    Integrable (fun x ↦ linearForm w₁ A x * w₂ b x * x ^ j) μ := by
  have hfun : (fun x ↦ linearForm w₁ A x * w₂ b x * x ^ j) =
      fun x ↦ ∑ a : Fin p₁, (A a).eval x * w₁ a x * w₂ b x * x ^ j := by
    ext x; simp only [linearForm_def, Finset.sum_mul]
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun a _ ↦ hmom.integrable_eval_mul (A a) a b j

/-- Integrability of `linearForm w₁ A x * linearForm w₂ B x` under `HasFiniteMixedMoments`. -/
theorem HasFiniteMixedMoments.integrable_linearForm_mul_linearForm {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (A : Fin p₁ → ℝ[X]) (B : Fin p₂ → ℝ[X]) :
    Integrable (fun x ↦ linearForm w₁ A x * linearForm w₂ B x) μ := by
  have hfun : (fun x ↦ linearForm w₁ A x * linearForm w₂ B x) =
      fun x ↦ ∑ a : Fin p₁, ∑ b : Fin p₂,
        ((A a * B b).eval x * w₁ a x * w₂ b x * x ^ 0) := by
    ext x; simp only [linearForm_def, Finset.sum_mul, eval_mul, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ hmom.integrable_eval_mul (A a * B b) a b 0

/-- Mixed-type multiple orthogonality predicate for a polynomial tuple `A : Fin p₁ → ℝ[X]` with
respect to measure `μ`, weight systems `(w₁, w₂)`, and multi-indices `(ν₁, ν₂)`. -/
@[expose] def IsMixedOrthogonal (μ : Measure ℝ)
    (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (A : Fin p₁ → ℝ[X]) : Prop :=
  (∀ a, (A a).degree < (ν₁ a : WithBot ℕ)) ∧
    ∀ (b : Fin p₂) (j : ℕ), j < ν₂ b → ∫ x, linearForm w₁ A x * w₂ b x * x ^ j ∂μ = 0

@[simp, grind =]
theorem isMixedOrthogonal_iff {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A : Fin p₁ → ℝ[X]} :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A ↔
      (∀ a, (A a).degree < (ν₁ a : WithBot ℕ)) ∧
        ∀ (b : Fin p₂) (j : ℕ), j < ν₂ b → ∫ x, linearForm w₁ A x * w₂ b x * x ^ j ∂μ = 0 :=
  Iff.rfl

/-- The zero polynomial tuple is mixed-orthogonal for arbitrary measures, weights, and indices. -/
theorem isMixedOrthogonal_zero (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ)
    (w₂ : Fin p₂ → ℝ → ℝ) (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ 0 := ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Sum of two mixed-orthogonal polynomial tuples under finite mixed moments. -/
theorem IsMixedOrthogonal.add {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A B : Fin p₁ → ℝ[X]}
    (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A) (hB : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ B) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (A + B) := by
  refine ⟨fun a ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt (hA.1 a) (hB.1 a)), fun b j hj ↦ ?_⟩
  have hfun : (fun x ↦ linearForm w₁ (A + B) x * w₂ b x * x ^ j) =
      fun x ↦ linearForm w₁ A x * w₂ b x * x ^ j + linearForm w₁ B x * w₂ b x * x ^ j := by
    ext x; simp only [linearForm_add]; ring
  rw [hfun, integral_add (hmom.integrable_linearForm_mul A b j)
    (hmom.integrable_linearForm_mul B b j), hA.2 b j hj, hB.2 b j hj, add_zero]

/-- Difference of two mixed-orthogonal polynomial tuples under finite mixed moments. -/
theorem IsMixedOrthogonal.sub {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A B : Fin p₁ → ℝ[X]}
    (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A) (hB : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ B) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (A - B) := by
  refine ⟨fun a ↦ lt_of_le_of_lt (degree_sub_le _ _) (max_lt (hA.1 a) (hB.1 a)), fun b j hj ↦ ?_⟩
  have hfun : (fun x ↦ linearForm w₁ (A - B) x * w₂ b x * x ^ j) =
      fun x ↦ linearForm w₁ A x * w₂ b x * x ^ j - linearForm w₁ B x * w₂ b x * x ^ j := by
    ext x; simp only [linearForm_sub]; ring
  rw [hfun, integral_sub (hmom.integrable_linearForm_mul A b j)
    (hmom.integrable_linearForm_mul B b j), hA.2 b j hj, hB.2 b j hj, sub_zero]

/-- Scalar multiple of a mixed-orthogonal polynomial tuple. -/
theorem IsMixedOrthogonal.smul {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A : Fin p₁ → ℝ[X]}
    (c : ℝ) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (c • A) := by
  refine ⟨fun a ↦ lt_of_le_of_lt (degree_smul_le c (A a)) (hA.1 a), fun b j hj ↦ ?_⟩
  have hfun : (fun x ↦ linearForm w₁ (c • A) x * w₂ b x * x ^ j) =
      fun x ↦ c * (linearForm w₁ A x * w₂ b x * x ^ j) := by
    ext x; simp only [linearForm_smul]; ring
  rw [hfun, integral_const_mul, hA.2 b j hj, mul_zero]

/-- Pairing a mixed-orthogonal linear form against any dual linear form of strictly smaller
multi-index degree gives zero. -/
theorem IsMixedOrthogonal.integral_linearForm_mul_eq_zero {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A : Fin p₁ → ℝ[X]}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    {B : Fin p₂ → ℝ[X]} (hB : ∀ b, (B b).degree < (ν₂ b : WithBot ℕ)) :
    ∫ x, linearForm w₁ A x * linearForm w₂ B x ∂μ = 0 := by
  have hexp : ∀ (b : Fin p₂) (x : ℝ), (B b).eval x =
      ∑ j ∈ Finset.range (ν₂ b), (B b).coeff j * x ^ j := fun b x ↦ by
    rcases eq_or_ne (B b) 0 with hb0 | hb0
    · simp [hb0]
    · exact (B b).eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hb0).mpr (hB b)) x
  have hfun : (fun x ↦ linearForm w₁ A x * linearForm w₂ B x) =
      fun x ↦ ∑ b : Fin p₂, ∑ j ∈ Finset.range (ν₂ b),
        (B b).coeff j * (linearForm w₁ A x * w₂ b x * x ^ j) := by
    ext x; rw [linearForm_def w₂ B x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hexp b x, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum _ fun b _ ↦ MeasureTheory.integrable_finsetSum _
    fun j _ ↦ (hmom.integrable_linearForm_mul A b j).const_mul ((B b).coeff j)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
    (hmom.integrable_linearForm_mul A b j).const_mul ((B b).coeff j)]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [integral_const_mul, hA.2 b j (Finset.mem_range.mp hj), mul_zero]

/-- A system `(μ, w₁, w₂)` is mixed-perfect if every mixed-orthogonal polynomial tuple with
balanced multi-indices `|ν₁| = |ν₂|` vanishes identically. -/
@[expose] def IsMixedPerfect (μ : Measure ℝ)
    (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ) : Prop :=
  ∀ (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ),
    multiIndexNorm ν₁ = multiIndexNorm ν₂ →
    ∀ A : Fin p₁ → ℝ[X], IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A → A = 0

@[simp, grind =]
theorem isMixedPerfect_iff {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ} :
    IsMixedPerfect μ w₁ w₂ ↔
      ∀ (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ),
        multiIndexNorm ν₁ = multiIndexNorm ν₂ →
        ∀ A : Fin p₁ → ℝ[X], IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A → A = 0 :=
  Iff.rfl

/-- The finite mixed moment matrix indexed by `(a, d)` with `d < ν₁ a` and `(b, j)` with
`j < ν₂ b`, with entries $\int w_{1,a}(x) w_{2,b}(x) x^{d+j}\,d\mu(x)$. -/
@[expose] noncomputable def mixedMomentMatrix (μ : Measure ℝ)
    (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ) (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) :
    Matrix (Σ a : Fin p₁, Fin (ν₁ a)) (Σ b : Fin p₂, Fin (ν₂ b)) ℝ :=
  fun ⟨a, d⟩ ⟨b, j⟩ ↦ ∫ x, w₁ a x * w₂ b x * x ^ (d.val + j.val) ∂μ

@[simp, grind =]
theorem mixedMomentMatrix_apply (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ)
    (i : Σ a : Fin p₁, Fin (ν₁ a)) (k : Σ b : Fin p₂, Fin (ν₂ b)) :
    mixedMomentMatrix μ w₁ w₂ ν₁ ν₂ i k =
      ∫ x, w₁ i.1 x * w₂ k.1 x * x ^ (i.2.val + k.2.val) ∂μ := rfl

/-- Transposing the mixed moment matrix swaps the two weight families and multi-indices. -/
@[simp]
theorem mixedMomentMatrix_transpose (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ)
    (w₂ : Fin p₂ → ℝ → ℝ) (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) :
    (mixedMomentMatrix μ w₁ w₂ ν₁ ν₂)ᵀ = mixedMomentMatrix μ w₂ w₁ ν₂ ν₁ := by
  ext ⟨b, j⟩ ⟨a, d⟩; simp only [Matrix.transpose_apply, mixedMomentMatrix_apply]
  congr 1 with x; rw [add_comm]; ring

end MixedDefs

section CoeffVec

variable {p : ℕ}

/-- Coefficient vector extracted from a polynomial tuple `A : Fin p → ℝ[X]` truncated to `ν`. -/
@[expose] def coeffVec (ν : Fin p → ℕ) (A : Fin p → ℝ[X]) :
    (Σ a : Fin p, Fin (ν a)) → ℝ := fun ⟨a, d⟩ ↦ (A a).coeff d.val

@[simp] theorem coeffVec_apply (ν : Fin p → ℕ) (A : Fin p → ℝ[X])
    (i : Σ a : Fin p, Fin (ν a)) : coeffVec ν A i = (A i.1).coeff i.2.val := rfl

@[simp] theorem coeffVec_zero (ν : Fin p → ℕ) : coeffVec ν 0 = 0 := by ext ⟨a, d⟩; simp

@[simp] theorem coeffVec_add (ν : Fin p → ℕ) (A B : Fin p → ℝ[X]) :
    coeffVec ν (A + B) = coeffVec ν A + coeffVec ν B := by ext ⟨a, d⟩; simp

@[simp] theorem coeffVec_sub (ν : Fin p → ℕ) (A B : Fin p → ℝ[X]) :
    coeffVec ν (A - B) = coeffVec ν A - coeffVec ν B := by ext ⟨a, d⟩; simp

@[simp] theorem coeffVec_smul (ν : Fin p → ℕ) (c : ℝ) (A : Fin p → ℝ[X]) :
    coeffVec ν (c • A) = c • coeffVec ν A := by ext ⟨a, d⟩; simp

/-- Polynomial tuple reconstructed from a coefficient vector `v : (Σ a, Fin (ν a)) → ℝ`. -/
@[expose] noncomputable def polyOfCoeffVec (ν : Fin p → ℕ)
    (v : (Σ a : Fin p, Fin (ν a)) → ℝ) : Fin p → ℝ[X] :=
  fun a ↦ ∑ d : Fin (ν a), C (v ⟨a, d⟩) * X ^ d.val

@[simp] theorem polyOfCoeffVec_zero (ν : Fin p → ℕ) : polyOfCoeffVec ν 0 = 0 := by
  ext a k; simp [polyOfCoeffVec]

@[simp] theorem polyOfCoeffVec_add (ν : Fin p → ℕ) (u v : (Σ a : Fin p, Fin (ν a)) → ℝ) :
    polyOfCoeffVec ν (u + v) = polyOfCoeffVec ν u + polyOfCoeffVec ν v := by
  ext a k; simp [polyOfCoeffVec, add_mul, Finset.sum_add_distrib]

@[simp] theorem polyOfCoeffVec_smul (ν : Fin p → ℕ) (c : ℝ)
    (v : (Σ a : Fin p, Fin (ν a)) → ℝ) :
    polyOfCoeffVec ν (c • v) = c • polyOfCoeffVec ν v := by
  ext a k; simp [polyOfCoeffVec, Finset.mul_sum, mul_assoc]

/-- Every component of `polyOfCoeffVec ν v` has degree strictly less than `ν a`. -/
theorem degree_polyOfCoeffVec_lt (ν : Fin p → ℕ) (v : (Σ a : Fin p, Fin (ν a)) → ℝ)
    (a : Fin p) : (polyOfCoeffVec ν v a).degree < (ν a : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro m hm
  simp only [polyOfCoeffVec, finsetSum_coeff]
  exact Finset.sum_eq_zero fun d _ ↦ by
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦
      ((lt_of_lt_of_le d.isLt hm).ne' h).elim, mul_zero]

@[simp] theorem coeffVec_polyOfCoeffVec (ν : Fin p → ℕ) (v : (Σ a : Fin p, Fin (ν a)) → ℝ) :
    coeffVec ν (polyOfCoeffVec ν v) = v := by
  ext ⟨a, d⟩; simp only [coeffVec_apply, polyOfCoeffVec, finsetSum_coeff]
  rw [Finset.sum_eq_single d]
  · simp
  · intro d' _ hne
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦
      (Fin.val_ne_of_ne hne h.symm).elim, mul_zero]
  · simp

/-- Reconstruction of a degree-bounded polynomial tuple from its coefficient vector. -/
theorem polyOfCoeffVec_coeffVec {ν : Fin p → ℕ} {A : Fin p → ℝ[X]}
    (hA : ∀ a, (A a).degree < (ν a : WithBot ℕ)) :
    polyOfCoeffVec ν (coeffVec ν A) = A := by
  ext a k; simp only [polyOfCoeffVec, finsetSum_coeff, coeffVec_apply]
  by_cases hk : k < ν a
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro d _ hne
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦
        (hne (Fin.ext h.symm)).elim, mul_zero]
    · simp
  · rw [(degree_lt_iff_coeff_zero _ _).mp (hA a) k (not_lt.mp hk)]
    exact Finset.sum_eq_zero fun d _ ↦ by
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr fun h ↦
        ((lt_of_lt_of_le d.isLt (not_lt.mp hk)).ne' h).elim, mul_zero]

/-- Vanishing criterion for `polyOfCoeffVec`. -/
theorem polyOfCoeffVec_eq_zero_iff {ν : Fin p → ℕ}
    {v : (Σ a : Fin p, Fin (ν a)) → ℝ} : polyOfCoeffVec ν v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by simpa using congrArg (coeffVec ν) h, fun h ↦ by simp [h]⟩

end CoeffVec

/-- Expansion of the mixed orthogonality integral in terms of `mixedMomentMatrix` and `vecMul`. -/
theorem integral_linearForm_mul_eq_vecMul {p₁ p₂ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A : Fin p₁ → ℝ[X]}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (hA : ∀ a, (A a).degree < (ν₁ a : WithBot ℕ))
    (b : Fin p₂) (j : Fin (ν₂ b)) :
    ∫ x, linearForm w₁ A x * w₂ b x * x ^ j.val ∂μ =
      (coeffVec ν₁ A ᵥ* mixedMomentMatrix μ w₁ w₂ ν₁ ν₂) ⟨b, j⟩ := by
  have hAe : ∀ (a : Fin p₁) (x : ℝ), (A a).eval x =
      ∑ d : Fin (ν₁ a), (A a).coeff d.val * x ^ d.val := fun a x ↦ by
    rcases eq_or_ne (A a) 0 with ha0 | ha0
    · simp [ha0]
    · rw [(A a).eval_eq_sum_range' ((natDegree_lt_iff_degree_lt ha0).mpr (hA a)) x,
        Fin.sum_univ_eq_sum_range (fun d ↦ (A a).coeff d * x ^ d) (ν₁ a)]
  have hfun : (fun x ↦ linearForm w₁ A x * w₂ b x * x ^ j.val) =
      fun x ↦ ∑ i : (Σ a : Fin p₁, Fin (ν₁ a)),
        coeffVec ν₁ A i * (w₁ i.1 x * w₂ b x * x ^ (i.2.val + j.val)) := by
    ext x; rw [Fintype.sum_sigma]; simp only [linearForm_def, Finset.sum_mul, coeffVec_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hAe a x, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [pow_add]; ring
  rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
    (hmom i.1 b (i.2.val + j.val)).const_mul (coeffVec ν₁ A i)]
  simp only [Matrix.vecMul, dotProduct, mixedMomentMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Expansion of the mixed orthogonality integral in terms of `mixedMomentMatrix` and `mulVec`. -/
theorem integral_linearForm_mul_eq_mulVec {p₁ p₂ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} {A : Fin p₁ → ℝ[X]}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (hA : ∀ a, (A a).degree < (ν₁ a : WithBot ℕ))
    (b : Fin p₂) (j : Fin (ν₂ b)) :
    ∫ x, linearForm w₁ A x * w₂ b x * x ^ j.val ∂μ =
      (mixedMomentMatrix μ w₂ w₁ ν₂ ν₁ *ᵥ coeffVec ν₁ A) ⟨b, j⟩ := by
  rw [integral_linearForm_mul_eq_vecMul hmom hA b j, ← mixedMomentMatrix_transpose,
    Matrix.vecMul_transpose]

/-- Characterization of `IsMixedOrthogonal` for `polyOfCoeffVec ν₁ v` via `vecMul`. -/
theorem isMixedOrthogonal_polyOfCoeffVec_iff {p₁ p₂ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ} {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂) (v : (Σ a : Fin p₁, Fin (ν₁ a)) → ℝ) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (polyOfCoeffVec ν₁ v) ↔
      v ᵥ* mixedMomentMatrix μ w₁ w₂ ν₁ ν₂ = 0 := by
  have hdeg := degree_polyOfCoeffVec_lt ν₁ v
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hdeg, fun b j hj ↦ ?_⟩⟩
  · ext ⟨b, j⟩
    have hint := integral_linearForm_mul_eq_vecMul hmom hdeg b j
    rw [coeffVec_polyOfCoeffVec] at hint; rw [← hint, h.2 b j.val j.isLt, Pi.zero_apply]
  · have hint := integral_linearForm_mul_eq_vecMul hmom hdeg b ⟨j, hj⟩
    rwa [coeffVec_polyOfCoeffVec, h, Pi.zero_apply] at hint

end Core

/-! ### 2. Linear algebra of mixed orthogonality, perfectness, and normalizations -/

section LinearAlgebra

private lemma mulVec_injective_iff_det_ne_zero {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℝ) (e : α ≃ β) :
    Function.Injective M.mulVec ↔ (M.submatrix id e).det ≠ 0 := by
  let N : Matrix α α ℝ := M.submatrix id e
  have hinj_iff : Function.Injective M.mulVec ↔ Function.Injective N.mulVec := by
    refine ⟨fun hinj u₁ u₂ heq ↦ ?_, fun hinj u₁ u₂ heq ↦ ?_⟩
    · have hM : M *ᵥ (u₁ ∘ e.symm) = M *ᵥ (u₂ ∘ e.symm) := by
        ext a; have ha := congrFun heq a
        simp only [N, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply] at ha ⊢
        calc ∑ b, M a b * u₁ (e.symm b) = ∑ i, M a (e i) * u₁ (e.symm (e i)) :=
              (e.sum_comp (fun b ↦ M a b * u₁ (e.symm b))).symm
          _ = ∑ i, M a (e i) * u₁ i := by simp
          _ = ∑ i, M a (e i) * u₂ i := ha
          _ = ∑ i, M a (e i) * u₂ (e.symm (e i)) := by simp
          _ = ∑ b, M a b * u₂ (e.symm b) := e.sum_comp (fun b ↦ M a b * u₂ (e.symm b))
      ext a; simpa using congrFun (hinj hM) (e a)
    · have hN : N *ᵥ (u₁ ∘ e) = N *ᵥ (u₂ ∘ e) := by
        ext a; have ha := congrFun heq a
        simp only [N, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply] at ha ⊢
        exact (e.sum_comp (fun b ↦ M a b * u₁ b)).trans
          (ha.trans (e.sum_comp (fun b ↦ M a b * u₂ b)).symm)
      ext b; simpa using congrFun (hinj hN) (e.symm b)
  rw [hinj_iff]
  refine ⟨fun hinj h0 ↦ ?_, fun hne v₁ v₂ heq ↦ ?_⟩
  · obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hvne (hinj (by simpa using hv0))
  · exact sub_eq_zero.mp ((Matrix.mulVec_injective_of_det_ne_zero hne)
      (by rw [Matrix.mulVec_sub, heq, sub_self, Matrix.mulVec_zero]))

private lemma vecMul_injective_iff_det_ne_zero {α β : Type*} [Fintype α]
    [DecidableEq α] (M : Matrix α β ℝ) (e : α ≃ β) :
    Function.Injective (fun v : α → ℝ ↦ v ᵥ* M) ↔ (M.submatrix id e).det ≠ 0 := by
  classical
  let _ : Fintype β := Fintype.ofEquiv α e
  have hfun : (fun v : α → ℝ ↦ v ᵥ* M) = Mᵀ.mulVec :=
    _root_.funext fun v ↦ (Matrix.mulVec_transpose M v).symm
  have hdet : (Mᵀ.submatrix id e.symm).det = (M.submatrix id e).det := by
    have hsub : (M.submatrix id e).submatrix e.symm e.symm = (Mᵀ.submatrix id e.symm)ᵀ := by
      ext i j; simp
    rw [← Matrix.det_submatrix_equiv_self e.symm (M.submatrix id e), hsub, Matrix.det_transpose]
  rw [hfun, mulVec_injective_iff_det_ne_zero Mᵀ e.symm, hdet]

private lemma multiIndexNorm_update {p : ℕ} (ν : Fin p → ℕ) (a : Fin p) (k : ℕ) :
    multiIndexNorm (Function.update ν a k) + ν a = multiIndexNorm ν + k := by
  classical
  simp only [multiIndexNorm_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self,
    ← Finset.add_sum_erase _ ν (Finset.mem_univ a)]
  have hrest : ∑ i ∈ Finset.univ.erase a, Function.update ν a k i =
      ∑ i ∈ Finset.univ.erase a, ν i :=
    Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [hrest]; omega

variable {p₁ p₂ : ℕ} {μ : Measure ℝ} {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}

/-- Whenever `|ν₁| = |ν₂| + 1`, there exists a nontrivial mixed-orthogonal polynomial tuple. -/
theorem exists_nontrivial_isMixedOrthogonal {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) :
    ∃ A : Fin p₁ → ℝ[X], A ≠ 0 ∧ IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A := by
  let L : ((Σ a : Fin p₁, Fin (ν₁ a)) → ℝ) →ₗ[ℝ] ((Σ b : Fin p₂, Fin (ν₂ b)) → ℝ) :=
    Matrix.mulVecLin (mixedMomentMatrix μ w₂ w₁ ν₂ ν₁)
  have hfin : Module.finrank ℝ ((Σ b : Fin p₂, Fin (ν₂ b)) → ℝ) <
      Module.finrank ℝ ((Σ a : Fin p₁, Fin (ν₁ a)) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_sigma_fin, card_sigma_fin, hnorm]; exact Nat.lt_succ_self _
  obtain ⟨v, hvker, hvne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin)
  have hmul : v ᵥ* mixedMomentMatrix μ w₁ w₂ ν₁ ν₂ = 0 := by
    have hvL : mixedMomentMatrix μ w₂ w₁ ν₂ ν₁ *ᵥ v = 0 := by
      change L v = 0; exact hvker
    rwa [← mixedMomentMatrix_transpose, Matrix.mulVec_transpose] at hvL
  exact ⟨polyOfCoeffVec ν₁ v, fun h0 ↦ hvne (polyOfCoeffVec_eq_zero_iff.mp h0),
    (isMixedOrthogonal_polyOfCoeffVec_iff hmom v).mpr hmul⟩

/-- Mixed-perfectness is equivalent to injectivity of `vecMul` on balanced moment matrices. -/
theorem isMixedPerfect_iff_vecMul_injective (hmom : HasFiniteMixedMoments μ w₁ w₂) :
    IsMixedPerfect μ w₁ w₂ ↔
      ∀ (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ), multiIndexNorm ν₁ = multiIndexNorm ν₂ →
        Function.Injective (fun v ↦ v ᵥ* mixedMomentMatrix μ w₁ w₂ ν₁ ν₂) := by
  refine ⟨fun hperf ν₁ ν₂ hnorm v₁ v₂ heq ↦ ?_, fun hinj ν₁ ν₂ hnorm A hA ↦ ?_⟩
  · dsimp only at heq
    have hdiff : (v₁ - v₂) ᵥ* mixedMomentMatrix μ w₁ w₂ ν₁ ν₂ = 0 := by
      rw [Matrix.sub_vecMul, heq, sub_self]
    exact sub_eq_zero.mp (polyOfCoeffVec_eq_zero_iff.mp (hperf ν₁ ν₂ hnorm _
      ((isMixedOrthogonal_polyOfCoeffVec_iff hmom (v₁ - v₂)).mpr hdiff)))
  · have hpoly := polyOfCoeffVec_coeffVec hA.1
    have hA' : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (polyOfCoeffVec ν₁ (coeffVec ν₁ A)) :=
      hpoly.symm ▸ hA
    have hv0 : coeffVec ν₁ A = 0 := hinj ν₁ ν₂ hnorm
      (by simpa using (isMixedOrthogonal_polyOfCoeffVec_iff hmom (coeffVec ν₁ A)).mp hA')
    rw [← hpoly, hv0, polyOfCoeffVec_zero]

/-- Mixed-perfectness is equivalent to nonvanishing determinant of reindexed square moment
matrices. -/
theorem isMixedPerfect_iff_det_ne_zero (hmom : HasFiniteMixedMoments μ w₁ w₂) :
    IsMixedPerfect μ w₁ w₂ ↔
      ∀ (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ), multiIndexNorm ν₁ = multiIndexNorm ν₂ →
        ∀ e : (Σ a : Fin p₁, Fin (ν₁ a)) ≃ (Σ b : Fin p₂, Fin (ν₂ b)),
          ((mixedMomentMatrix μ w₁ w₂ ν₁ ν₂).submatrix id e).det ≠ 0 := by
  rw [isMixedPerfect_iff_vecMul_injective hmom]
  refine ⟨fun h ν₁ ν₂ hnorm e ↦ (vecMul_injective_iff_det_ne_zero _ e).mp (h ν₁ ν₂ hnorm),
    fun h ν₁ ν₂ hnorm ↦ ?_⟩
  have hcard : Fintype.card (Σ a : Fin p₁, Fin (ν₁ a)) =
      Fintype.card (Σ b : Fin p₂, Fin (ν₂ b)) := by rw [card_sigma_fin, card_sigma_fin, hnorm]
  exact (vecMul_injective_iff_det_ne_zero _ (Fintype.equivOfCardEq hcard)).mpr
    (h ν₁ ν₂ hnorm (Fintype.equivOfCardEq hcard))

/-- Mixed-perfectness is equivalent to injectivity of `mulVec` on balanced moment matrices. -/
theorem isMixedPerfect_iff_mulVec_injective (hmom : HasFiniteMixedMoments μ w₁ w₂) :
    IsMixedPerfect μ w₁ w₂ ↔
      ∀ (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ), multiIndexNorm ν₁ = multiIndexNorm ν₂ →
        Function.Injective (mixedMomentMatrix μ w₁ w₂ ν₁ ν₂).mulVec := by
  rw [isMixedPerfect_iff_det_ne_zero hmom]
  refine ⟨fun h ν₁ ν₂ hnorm ↦ ?_, fun h ν₁ ν₂ hnorm e ↦ (mulVec_injective_iff_det_ne_zero _ e).mp
    (h ν₁ ν₂ hnorm)⟩
  have hcard : Fintype.card (Σ a : Fin p₁, Fin (ν₁ a)) =
      Fintype.card (Σ b : Fin p₂, Fin (ν₂ b)) := by rw [card_sigma_fin, card_sigma_fin, hnorm]
  exact (mulVec_injective_iff_det_ne_zero _ (Fintype.equivOfCardEq hcard)).mpr
    (h ν₁ ν₂ hnorm (Fintype.equivOfCardEq hcard))

/-- Symmetry of mixed-perfectness in the two weight families. -/
theorem IsMixedPerfect.symm (hperf : IsMixedPerfect μ w₁ w₂)
    (hmom : HasFiniteMixedMoments μ w₁ w₂) : IsMixedPerfect μ w₂ w₁ := by
  rw [isMixedPerfect_iff_mulVec_injective hmom.symm]
  intro ν₂ ν₁ hnorm v₁ v₂ heq
  change mixedMomentMatrix μ w₂ w₁ ν₂ ν₁ *ᵥ v₁ = mixedMomentMatrix μ w₂ w₁ ν₂ ν₁ *ᵥ v₂ at heq
  apply (isMixedPerfect_iff_vecMul_injective hmom).mp hperf ν₁ ν₂ hnorm.symm
  rw [← mixedMomentMatrix_transpose, Matrix.mulVec_transpose, Matrix.mulVec_transpose] at heq
  exact heq

/-- For a mixed-perfect system and `|ν₁| = |ν₂| + 1`, every nontrivial mixed-orthogonal tuple
`A` has nonzero `(ν₁ a - 1)`-th coefficient whenever `0 < ν₁ a`. -/
theorem IsMixedPerfect.coeff_sub_one_ne_zero (hperf : IsMixedPerfect μ w₁ w₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    {a : Fin p₁} (ha : 0 < ν₁ a) : (A a).coeff (ν₁ a - 1) ≠ 0 := by
  classical
  intro hzero
  let ν₁' : Fin p₁ → ℕ := Function.update ν₁ a (ν₁ a - 1)
  have hnorm' : multiIndexNorm ν₁' = multiIndexNorm ν₂ := by
    have hupd := multiIndexNorm_update ν₁ a (ν₁ a - 1)
    change multiIndexNorm ν₁' + ν₁ a = multiIndexNorm ν₁ + (ν₁ a - 1) at hupd; omega
  have hA' : IsMixedOrthogonal μ w₁ w₂ ν₁' ν₂ A := by
    refine ⟨fun a' ↦ ?_, hA.2⟩
    by_cases ha' : a' = a
    · subst ha'; simp only [ν₁', Function.update_self, degree_lt_iff_coeff_zero]
      intro m hm
      exact (eq_or_lt_of_le hm).elim (· ▸ hzero) fun hgt ↦
        (degree_lt_iff_coeff_zero _ _).mp (hA.1 a') m (by omega)
    · simpa [ν₁', ha'] using hA.1 a'
  exact hAne (hperf ν₁' ν₂ hnorm' A hA')

/-- For a mixed-perfect system and `|ν₁| = |ν₂| + 1`, every nontrivial mixed-orthogonal tuple
`A` satisfies `A a ≠ 0` whenever `0 < ν₁ a`. -/
theorem IsMixedPerfect.apply_ne_zero (hperf : IsMixedPerfect μ w₁ w₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    {a : Fin p₁} (ha : 0 < ν₁ a) : A a ≠ 0 := fun h0 ↦ by
  have hc := hperf.coeff_sub_one_ne_zero hnorm hAne hA ha; simp [h0] at hc

/-- For a mixed-perfect system and `|ν₁| = |ν₂| + 1`, every nontrivial mixed-orthogonal tuple
`A` satisfies `(A a).natDegree = ν₁ a - 1` whenever `0 < ν₁ a`. -/
theorem IsMixedPerfect.natDegree_eq_sub_one (hperf : IsMixedPerfect μ w₁ w₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    {a : Fin p₁} (ha : 0 < ν₁ a) : (A a).natDegree = ν₁ a - 1 := by
  have hlt := (natDegree_lt_iff_degree_lt (hperf.apply_ne_zero hnorm hAne hA ha)).mpr (hA.1 a)
  exact le_antisymm (by omega)
    (le_natDegree_of_ne_zero (hperf.coeff_sub_one_ne_zero hnorm hAne hA ha))

/-- For a mixed-perfect system and `|ν₁| = |ν₂| + 1`, every nontrivial mixed-orthogonal tuple
`A` satisfies `(A a).degree = ((ν₁ a - 1 : ℕ) : WithBot ℕ)` whenever `0 < ν₁ a`. -/
theorem IsMixedPerfect.degree_eq_sub_one (hperf : IsMixedPerfect μ w₁ w₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    {a : Fin p₁} (ha : 0 < ν₁ a) : (A a).degree = ((ν₁ a - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (hperf.apply_ne_zero hnorm hAne hA ha),
    hperf.natDegree_eq_sub_one hnorm hAne hA ha]

/-- For a mixed-perfect system and `|ν₁| = |ν₂| + 1`, the `(ν₂ b)`-th moment of `linearForm w₁ A`
against `w₂ b` is nonzero for every `b : Fin p₂`. -/
theorem IsMixedPerfect.integral_ne_zero (hperf : IsMixedPerfect μ w₁ w₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    (b : Fin p₂) : ∫ x, linearForm w₁ A x * w₂ b x * x ^ (ν₂ b) ∂μ ≠ 0 := by
  classical
  intro hzero
  let ν₂' : Fin p₂ → ℕ := Function.update ν₂ b (ν₂ b + 1)
  have hnorm' : multiIndexNorm ν₁ = multiIndexNorm ν₂' := by
    have hupd := multiIndexNorm_update ν₂ b (ν₂ b + 1)
    change multiIndexNorm ν₂' + ν₂ b = multiIndexNorm ν₂ + (ν₂ b + 1) at hupd; omega
  have hA' : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂' A := by
    refine ⟨hA.1, fun b' j hj ↦ ?_⟩
    by_cases hb' : b' = b
    · subst hb'; simp only [ν₂', Function.update_self] at hj
      exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hA.2 b' j) (· ▸ hzero)
    · exact hA.2 b' j (by simpa [ν₂', hb'] using hj)
  exact hAne (hperf ν₁ ν₂' hnorm' A hA')

/-- Existence and uniqueness of the Type II normalized mixed multiple orthogonal polynomial
tuple with `(A a₁).coeff (ν₁ a₁ - 1) = 1`. -/
theorem IsMixedPerfect.existsUnique_typeII (hperf : IsMixedPerfect μ w₁ w₂)
    (hmom : HasFiniteMixedMoments μ w₁ w₂) {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁) :
    ∃! A : Fin p₁ → ℝ[X],
      IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A ∧ (A a₁).coeff (ν₁ a₁ - 1) = 1 := by
  obtain ⟨A₀, hAne, hA₀⟩ := exists_nontrivial_isMixedOrthogonal hmom hnorm
  have hc0 := hperf.coeff_sub_one_ne_zero hnorm hAne hA₀ ha₁
  let c : ℝ := ((A₀ a₁).coeff (ν₁ a₁ - 1))⁻¹
  refine ⟨c • A₀, ⟨hA₀.smul c, by simp [c, inv_mul_cancel₀ hc0]⟩, fun B ⟨hB, hBc⟩ ↦ ?_⟩
  by_contra hne
  exact hperf.coeff_sub_one_ne_zero hnorm (sub_ne_zero.mpr hne) (hB.sub hmom (hA₀.smul c)) ha₁
    (by simp [hBc, c, inv_mul_cancel₀ hc0])

/-- Existence and uniqueness of the Type I normalized mixed multiple orthogonal polynomial
tuple with `∫ x, linearForm w₁ A x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 1`. -/
theorem IsMixedPerfect.existsUnique_typeI (hperf : IsMixedPerfect μ w₁ w₂)
    (hmom : HasFiniteMixedMoments μ w₁ w₂) {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) (b₀ : Fin p₂) :
    ∃! A : Fin p₁ → ℝ[X], IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A ∧
        ∫ x, linearForm w₁ A x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 1 := by
  obtain ⟨A₀, hAne, hA₀⟩ := exists_nontrivial_isMixedOrthogonal hmom hnorm
  have hi0 := hperf.integral_ne_zero hnorm hAne hA₀ b₀
  let c : ℝ := (∫ x, linearForm w₁ A₀ x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ)⁻¹
  have hint1 : ∫ x, linearForm w₁ (c • A₀) x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 1 := by
    have hfun : (fun x ↦ linearForm w₁ (c • A₀) x * w₂ b₀ x * x ^ (ν₂ b₀)) =
        fun x ↦ c * (linearForm w₁ A₀ x * w₂ b₀ x * x ^ (ν₂ b₀)) := by
      ext x; simp only [linearForm_smul]; ring
    rw [hfun, integral_const_mul]; exact inv_mul_cancel₀ hi0
  refine ⟨c • A₀, ⟨hA₀.smul c, hint1⟩, fun B ⟨hB, hBi⟩ ↦ ?_⟩
  by_contra hne
  have hfun_sub : (fun x ↦ linearForm w₁ (B - c • A₀) x * w₂ b₀ x * x ^ (ν₂ b₀)) =
      fun x ↦ linearForm w₁ B x * w₂ b₀ x * x ^ (ν₂ b₀) -
        linearForm w₁ (c • A₀) x * w₂ b₀ x * x ^ (ν₂ b₀) := by
    ext x; simp only [linearForm_sub]; ring
  have hint_sub : ∫ x, linearForm w₁ (B - c • A₀) x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 0 := by
    rw [hfun_sub, integral_sub (hmom.integrable_linearForm_mul B b₀ _)
      (hmom.integrable_linearForm_mul (c • A₀) b₀ _), hBi, hint1, sub_self]
  exact hperf.integral_ne_zero hnorm (sub_ne_zero.mpr hne) (hB.sub hmom (hA₀.smul c)) b₀ hint_sub

/-- Canonical Type II normalized mixed multiple orthogonal polynomial tuple. -/
noncomputable def typeIIPoly (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (a₁ : Fin p₁) : Fin p₁ → ℝ[X] := by
  classical
  exact if h : IsMixedPerfect μ w₁ w₂ ∧ HasFiniteMixedMoments μ w₁ w₂ ∧
      multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1 ∧ 0 < ν₁ a₁
    then Classical.choose (h.1.existsUnique_typeII h.2.1 h.2.2.1 h.2.2.2).exists
    else 0

/-- Canonical Type II normalized mixed linear form. -/
@[expose] noncomputable def typeIILinearForm (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ)
    (w₂ : Fin p₂ → ℝ → ℝ) (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (a₁ : Fin p₁) (x : ℝ) : ℝ :=
  linearForm w₁ (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁) x

/-- Defining identity for `typeIILinearForm`. -/
theorem typeIILinearForm_def (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (a₁ : Fin p₁) (x : ℝ) :
    typeIILinearForm μ w₁ w₂ ν₁ ν₂ a₁ x = linearForm w₁ (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁) x := rfl

/-- Canonical Type I normalized mixed multiple orthogonal polynomial tuple. -/
noncomputable def typeIPoly (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (b₀ : Fin p₂) : Fin p₁ → ℝ[X] := by
  classical
  exact if h : IsMixedPerfect μ w₁ w₂ ∧ HasFiniteMixedMoments μ w₁ w₂ ∧
      multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1
    then Classical.choose (h.1.existsUnique_typeI h.2.1 h.2.2 b₀).exists
    else 0

/-- Canonical Type I normalized mixed linear form. -/
@[expose] noncomputable def typeILinearForm (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ)
    (w₂ : Fin p₂ → ℝ → ℝ) (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (b₀ : Fin p₂) (x : ℝ) : ℝ :=
  linearForm w₁ (typeIPoly μ w₁ w₂ ν₁ ν₂ b₀) x

/-- Defining identity for `typeILinearForm`. -/
theorem typeILinearForm_def (μ : Measure ℝ) (w₁ : Fin p₁ → ℝ → ℝ) (w₂ : Fin p₂ → ℝ → ℝ)
    (ν₁ : Fin p₁ → ℕ) (ν₂ : Fin p₂ → ℕ) (b₀ : Fin p₂) (x : ℝ) :
    typeILinearForm μ w₁ w₂ ν₁ ν₂ b₀ x = linearForm w₁ (typeIPoly μ w₁ w₂ ν₁ ν₂ b₀) x := rfl

/-- Specification of `typeIIPoly`. -/
theorem typeIIPoly_spec {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁) ∧
      (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁ a₁).coeff (ν₁ a₁ - 1) = 1 := by
  classical
  have hcond : IsMixedPerfect μ w₁ w₂ ∧ HasFiniteMixedMoments μ w₁ w₂ ∧
      multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1 ∧ 0 < ν₁ a₁ := ⟨hperf, hmom, hnorm, ha₁⟩
  simp only [typeIIPoly, hcond]
  exact Classical.choose_spec (hperf.existsUnique_typeII hmom hnorm ha₁).exists

/-- Uniqueness characterization of `typeIIPoly`. -/
theorem typeIIPoly_unique {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁)
    {A : Fin p₁ → ℝ[X]} (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    (hc : (A a₁).coeff (ν₁ a₁ - 1) = 1) : A = typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁ :=
  (hperf.existsUnique_typeII hmom hnorm ha₁).unique ⟨hA, hc⟩
    (typeIIPoly_spec hperf hmom hnorm ha₁)

/-- In `typeIIPoly`, the normalized component `a₁` is monic of degree `ν₁ a₁ - 1`. -/
theorem monic_typeIIPoly_self {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁) :
    (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁ a₁).Monic ∧
      (typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁ a₁).natDegree = ν₁ a₁ - 1 := by
  have hspec := typeIIPoly_spec hperf hmom hnorm ha₁
  have hdeg := hperf.natDegree_eq_sub_one hnorm
    (fun h0 ↦ by have := hspec.2; simp [h0] at this) hspec.1 ha₁
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hspec.2], hdeg⟩

/-- Every nontrivial mixed-orthogonal tuple is a scalar multiple of `typeIIPoly`. -/
theorem typeIIPoly_eq_smul_of_isMixedOrthogonal {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A) :
    A = (A a₁).coeff (ν₁ a₁ - 1) • typeIIPoly μ w₁ w₂ ν₁ ν₂ a₁ := by
  have hc0 := hperf.coeff_sub_one_ne_zero hnorm hAne hA ha₁
  have hsc := typeIIPoly_unique hperf hmom hnorm ha₁ (hA.smul ((A a₁).coeff (ν₁ a₁ - 1))⁻¹)
    (by simp [inv_mul_cancel₀ hc0])
  rw [← hsc, smul_smul, mul_inv_cancel₀ hc0, one_smul]

/-- Orthogonality of `typeIILinearForm` against lower-degree weighted monomials. -/
theorem integral_typeIILinearForm_mul_eq_zero {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁)
    (b : Fin p₂) {j : ℕ} (hj : j < ν₂ b) :
    ∫ x, typeIILinearForm μ w₁ w₂ ν₁ ν₂ a₁ x * w₂ b x * x ^ j ∂μ = 0 :=
  (typeIIPoly_spec hperf hmom hnorm ha₁).1.2 b j hj

/-- Nonvanishing of the critical `(ν₂ b)`-th moment of `typeIILinearForm`. -/
theorem integral_typeIILinearForm_mul_ne_zero {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {a₁ : Fin p₁} (ha₁ : 0 < ν₁ a₁)
    (b : Fin p₂) : ∫ x, typeIILinearForm μ w₁ w₂ ν₁ ν₂ a₁ x * w₂ b x * x ^ (ν₂ b) ∂μ ≠ 0 := by
  have hspec := typeIIPoly_spec hperf hmom hnorm ha₁
  exact hperf.integral_ne_zero hnorm (fun h0 ↦ by have := hspec.2; simp [h0] at this) hspec.1 b

/-- Specification of `typeIPoly`. -/
theorem typeIPoly_spec {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) (b₀ : Fin p₂) :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ (typeIPoly μ w₁ w₂ ν₁ ν₂ b₀) ∧
      ∫ x, typeILinearForm μ w₁ w₂ ν₁ ν₂ b₀ x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 1 := by
  classical
  have hcond : IsMixedPerfect μ w₁ w₂ ∧ HasFiniteMixedMoments μ w₁ w₂ ∧
      multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1 := ⟨hperf, hmom, hnorm⟩
  simp only [typeILinearForm_def, typeIPoly, hcond]
  exact Classical.choose_spec (hperf.existsUnique_typeI hmom hnorm b₀).exists

/-- Uniqueness characterization of `typeIPoly`. -/
theorem typeIPoly_unique {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) (b₀ : Fin p₂)
    {A : Fin p₁ → ℝ[X]} (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    (hi : ∫ x, linearForm w₁ A x * w₂ b₀ x * x ^ (ν₂ b₀) ∂μ = 1) :
    A = typeIPoly μ w₁ w₂ ν₁ ν₂ b₀ :=
  (hperf.existsUnique_typeI hmom hnorm b₀).unique ⟨hA, hi⟩ (typeIPoly_spec hperf hmom hnorm b₀)

/-- Orthogonality of `typeILinearForm` against lower-degree weighted monomials. -/
theorem integral_typeILinearForm_mul_eq_zero {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) (b₀ b : Fin p₂) {j : ℕ}
    (hj : j < ν₂ b) :
    ∫ x, typeILinearForm μ w₁ w₂ ν₁ ν₂ b₀ x * w₂ b x * x ^ j ∂μ = 0 :=
  (typeIPoly_spec hperf hmom hnorm b₀).1.2 b j hj

end LinearAlgebra

/-! ### 3. Specializations to Type II, Type I, and OPRL -/

section Specializations

/-- Specialization to Type II multiple orthogonality (`p₁ = 1`). -/
theorem isMixedOrthogonal_typeII_iff {p₂ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin 1 → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ} {ν₁ : Fin 1 → ℕ} {ν₂ : Fin p₂ → ℕ}
    {A : Fin 1 → ℝ[X]} :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A ↔
      (A 0).degree < (ν₁ 0 : WithBot ℕ) ∧
        ∀ (b : Fin p₂) (j : ℕ), j < ν₂ b → ∫ x, (A 0).eval x * w₁ 0 x * w₂ b x * x ^ j ∂μ = 0 := by
  simp [isMixedOrthogonal_iff, Fin.forall_fin_one, linearForm_fin_one]

/-- For `p₁ = 1`, `|ν₁| = |ν₂| + 1` makes `(typeIIPoly μ w₁ w₂ ν₁ ν₂ 0) 0` monic of degree
`multiIndexNorm ν₂`. -/
theorem typeIIPoly_fin_one_monic {p₂ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin 1 → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ} {ν₁ : Fin 1 → ℕ} {ν₂ : Fin p₂ → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) :
    (typeIIPoly μ w₁ w₂ ν₁ ν₂ 0 0).Monic ∧
      (typeIIPoly μ w₁ w₂ ν₁ ν₂ 0 0).natDegree = multiIndexNorm ν₂ := by
  have hν : ν₁ 0 = multiIndexNorm ν₂ + 1 := by simpa using hnorm
  simpa [hν] using monic_typeIIPoly_self hperf hmom hnorm (a₁ := 0) (by omega)

/-- Specialization to Type I multiple orthogonality (`p₂ = 1`). -/
theorem isMixedOrthogonal_typeI_iff {p₁ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin 1 → ℝ → ℝ} {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin 1 → ℕ}
    {A : Fin p₁ → ℝ[X]} :
    IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A ↔
      (∀ a, (A a).degree < (ν₁ a : WithBot ℕ)) ∧
        ∀ j : ℕ, j < ν₂ 0 → ∫ x, linearForm w₁ A x * w₂ 0 x * x ^ j ∂μ = 0 := by
  simp [isMixedOrthogonal_iff, Fin.forall_fin_one]

/-- Uniqueness of the Type I specialization (`p₂ = 1`). -/
theorem typeIPoly_fin_one_unique {p₁ : ℕ} {μ : Measure ℝ}
    {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin 1 → ℝ → ℝ} {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin 1 → ℕ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂ + 1) {A : Fin p₁ → ℝ[X]}
    (hA : IsMixedOrthogonal μ w₁ w₂ ν₁ ν₂ A)
    (hi : ∫ x, linearForm w₁ A x * w₂ 0 x * x ^ (multiIndexNorm ν₁ - 1) ∂μ = 1) :
    A = typeIPoly μ w₁ w₂ ν₁ ν₂ 0 := by
  have hν : ν₂ 0 = multiIndexNorm ν₁ - 1 := by have := multiIndexNorm_fin_one ν₂; omega
  exact typeIPoly_unique hperf hmom hnorm 0 hA (hν ▸ hi)

/-- Specialization to standard orthogonal polynomials on the real line (`p₁ = 1`, `p₂ = 1`). -/
theorem isMixedOrthogonal_oprl_iff {μ : Measure ℝ} {w₁ w₂ : Fin 1 → ℝ → ℝ}
    {n : ℕ} {A : Fin 1 → ℝ[X]} :
    IsMixedOrthogonal μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) A ↔
      (A 0).degree < ((n + 1 : ℕ) : WithBot ℕ) ∧
        ∀ j : ℕ, j < n → ∫ x, (A 0).eval x * (w₁ 0 x * w₂ 0 x) * x ^ j ∂μ = 0 := by
  simp only [isMixedOrthogonal_typeII_iff, Fin.forall_fin_one]
  exact ⟨fun ⟨hdeg, h⟩ ↦ ⟨hdeg, fun j hj ↦ by simpa [mul_assoc] using h j hj⟩,
    fun ⟨hdeg, h⟩ ↦ ⟨hdeg, fun j hj ↦ by simpa [mul_assoc] using h j hj⟩⟩

/-- For `p₁ = p₂ = 1`, the Type II specialization yields monic orthogonal polynomials of every
degree `n`. -/
theorem typeIIPoly_oprl_monic {μ : Measure ℝ} {w₁ w₂ : Fin 1 → ℝ → ℝ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂) (n : ℕ) :
    let P := typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0
    P.Monic ∧ P.natDegree = n := by
  have hnorm : multiIndexNorm (fun _ : Fin 1 ↦ n + 1) = multiIndexNorm (fun _ : Fin 1 ↦ n) + 1 := by
    simp
  simpa using typeIIPoly_fin_one_monic hperf hmom hnorm

private lemma integral_eval_mul_oprl_eq_zero {μ : Measure ℝ} {w₁ w₂ : Fin 1 → ℝ → ℝ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    {n : ℕ} {Q : ℝ[X]} (hQ : Q.degree < (n : WithBot ℕ)) :
    let P := typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0
    ∫ x, Q.eval x * P.eval x * (w₁ 0 x * w₂ 0 x) ∂μ = 0 := by
  intro P
  rcases eq_or_ne Q 0 with rfl | hQ0
  · simp
  have hnorm : multiIndexNorm (fun _ : Fin 1 ↦ n + 1) = multiIndexNorm (fun _ : Fin 1 ↦ n) + 1 := by
    simp
  have hspec := typeIIPoly_spec hperf hmom hnorm (a₁ := 0) (by simp)
  have hfun : (fun x ↦ Q.eval x * P.eval x * (w₁ 0 x * w₂ 0 x)) =
      fun x ↦ ∑ j ∈ Finset.range n, Q.coeff j *
        (linearForm w₁ (typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0) x * w₂ 0 x * x ^ j) := by
    ext x; rw [Q.eval_eq_sum_range' ((natDegree_lt_iff_degree_lt hQ0).mpr hQ) x, Finset.sum_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [P, linearForm_fin_one]; ring
  rw [hfun, MeasureTheory.integral_finsetSum _ fun j _ ↦
    (hmom.integrable_linearForm_mul _ 0 j).const_mul (Q.coeff j)]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [integral_const_mul, hspec.1.2 0 j (Finset.mem_range.mp hj), mul_zero]

/-- Mutual orthogonality of distinct-degree OPRL specializations. -/
theorem typeIIPoly_oprl_orthogonal {μ : Measure ℝ} {w₁ w₂ : Fin 1 → ℝ → ℝ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    {m n : ℕ} (hmn : m ≠ n) :
    let P := fun k ↦ typeIIPoly μ w₁ w₂ (fun _ ↦ k + 1) (fun _ ↦ k) 0 0
    ∫ x, (P m).eval x * (P n).eval x * (w₁ 0 x * w₂ 0 x) ∂μ = 0 := by
  intro P
  wlog hlt : m < n generalizing m n
  · simpa [mul_comm ((P n).eval _)] using this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  have hm_deg := typeIIPoly_oprl_monic hperf hmom m
  have hdeg : (P m).degree < (n : WithBot ℕ) := by
    rcases eq_or_ne (P m) 0 with h0 | h0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mp (by
        dsimp only [P] at hm_deg ⊢; rw [hm_deg.2]; exact hlt)
  exact integral_eval_mul_oprl_eq_zero hperf hmom hdeg

/-- Positivity of the weighted squared norm of the OPRL specialization when `0 ≤ w₁ 0 x * w₂ 0 x`
everywhere on `ℝ`. -/
theorem typeIIPoly_oprl_sq_integral_pos {μ : Measure ℝ} {w₁ w₂ : Fin 1 → ℝ → ℝ}
    (hperf : IsMixedPerfect μ w₁ w₂) (hmom : HasFiniteMixedMoments μ w₁ w₂)
    (hnn : ∀ x, 0 ≤ w₁ 0 x * w₂ 0 x) (n : ℕ) :
    let P := typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0
    0 < ∫ x, (P.eval x) ^ 2 * (w₁ 0 x * w₂ 0 x) ∂μ := by
  intro P
  have hnorm : multiIndexNorm (fun _ : Fin 1 ↦ n + 1) = multiIndexNorm (fun _ : Fin 1 ↦ n) + 1 := by
    simp
  have hspec := typeIIPoly_spec hperf hmom hnorm (a₁ := 0) (by simp)
  have hPmon := typeIIPoly_oprl_monic hperf hmom n
  have hPdeg : P.natDegree = n := hPmon.2
  have hne_int := hperf.integral_ne_zero hnorm
    (fun h0 ↦ by have := hspec.2; simp [h0] at this) hspec.1 0
  have hR_deg : (X ^ n - P).degree < (n : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_sub, coeff_X_pow]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hlead : P.coeff n = 1 := by rw [← hPdeg]; exact hPmon.1.coeff_natDegree
      simp [hlead]
    · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m)]
  have hR_zero := integral_eval_mul_oprl_eq_zero hperf hmom hR_deg
  dsimp only [P] at hR_zero ⊢
  have hsub : (fun x ↦ (X ^ n - typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0).eval x *
        (typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0).eval x * (w₁ 0 x * w₂ 0 x)) =
      fun x ↦ linearForm w₁ (typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0) x *
        w₂ 0 x * x ^ n -
        ((typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0 0).eval x) ^ 2 *
          (w₁ 0 x * w₂ 0 x) := by
    ext x; simp only [eval_sub, eval_pow, eval_X, linearForm_fin_one]; ring
  have hsq_int : Integrable (fun x ↦ (P.eval x) ^ 2 * (w₁ 0 x * w₂ 0 x)) μ :=
    (show (fun x ↦ (P.eval x) ^ 2 * (w₁ 0 x * w₂ 0 x)) =
      fun x ↦ (P * P).eval x * w₁ 0 x * w₂ 0 x * x ^ 0 by
        ext x; simp only [eval_mul, pow_zero, mul_one]; ring) ▸
      hmom.integrable_eval_mul (P * P) 0 0 0
  rw [hsub, integral_sub (hmom.integrable_linearForm_mul _ 0 n) hsq_int] at hR_zero
  have heq : ∫ x, (P.eval x) ^ 2 * (w₁ 0 x * w₂ 0 x) ∂μ =
      ∫ x, linearForm w₁ (typeIIPoly μ w₁ w₂ (fun _ ↦ n + 1) (fun _ ↦ n) 0) x *
        w₂ 0 x * x ^ n ∂μ := by dsimp only [P]; linarith
  exact lt_of_le_of_ne (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hnn x))
    (by rwa [heq, ne_comm])

end Specializations

end Polynomial.MixedMultiple
