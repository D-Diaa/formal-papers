module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Unramified Rankin–Selberg Local Euler Factors and Isobaric Log-Dirichlet Positivity

This module develops the local unramified Satake algebra, inverse Euler polynomials, convergent
local logarithmic Euler series, Jacquet–Shalika isobaric positivity kernels, and Cauchy–Schwarz
Dirichlet domination for Rankin–Selberg tensor products on
$\mathrm{GL}_m(\mathbb{A}_F) \times \mathrm{GL}_n(\mathbb{A}_F)$ following Jacquet and Shalika
(1981, Sections 3–5):

1. **Satake Parameters, Contragredients, Tensor Products, and Isobaric Direct Sums**:
   conjugate contragredient tuples, tensor Satake pairs on `Fin m × Fin n`, isobaric direct sums
   via `Fin.append`, and power-sum Satake traces `satakePowerTrace` with multiplicativity,
   isobaric additivity, and unitary self-Rankin nonnegativity.
2. **Inverse Rankin–Selberg Euler Polynomials and Non-Polar Local Euler Factors**:
   the degree-`m * n` polynomial `inverseRankinEulerPoly`, four-factor isobaric multiplicativity,
   non-polar locus `IsNonPolarSatakePair`, and unit-guarded `localRankinEulerFactor`.
3. **Convergent Local Logarithmic Euler Series and Boundary Sharpness**:
   norm summability of `localRankinLogTerm` on the open Satake polydisk, exponential identity
   `exp(localRankinLogSeries) = localRankinEulerFactor`, complex Dirichlet specialization at
   `(q : ℂ) ^ (-s)` under `2 ≤ q`, and sharpness counterexamples at `q = 1` and outside the disk.
4. **Jacquet–Shalika Isobaric Positivity, Phase Twisting, and Trigonometric Kernels**:
   isobaric norm-square expansion, phase-twisted AM–GM bounds, and `3 + 4 cos φ + cos(2φ) ≥ 0`.
5. **Place-Indexed Partial Log-Dirichlet Series Over Number Fields**:
   unconditional Cauchy–Schwarz for `tsum`, summability transfer on `1 < s.re`, and number-field
   specialization over `[NumberField F]` and `[Finite S]`.
6. **Concrete Local Satake Pairs and Multi-Place Isobaric Rankin Packets**:
   data-only structures `UnramifiedSatakePair` and `IsobaricRankinPacket` with admissibility
   predicates, pairwise-distinct positive ground producers, and boundary sharpness counterexamples.
-/

@[expose] public section

namespace Automorphic.UnramifiedRankinProduct

noncomputable section

/-! ### 1. Unramified Satake Eigenvalue Operations and Power-Sum Traces -/

/-- Contragredient Satake family `widetilde(β)_j = conj(β_j)` on `GL_n`. -/
def contragredientSatake {n : ℕ} (β : Fin n → ℂ) : Fin n → ℂ := fun j => starRingEnd ℂ (β j)

/-- Entrywise evaluation of `contragredientSatake`. -/
@[scoped simp] theorem contragredientSatake_apply {n : ℕ} (β : Fin n → ℂ) (j : Fin n) :
    contragredientSatake β j = starRingEnd ℂ (β j) := rfl
/-- Contragredient Satake conjugation is an involution. -/
@[scoped simp] theorem contragredientSatake_involutive {n : ℕ} (β : Fin n → ℂ) :
    contragredientSatake (contragredientSatake β) = β := by
  ext j
  simp [contragredientSatake]
/-- Nonvanishing of all Satake eigenvalues is preserved under contragredient conjugation. -/
theorem contragredientSatake_ne_zero_iff {n : ℕ} (β : Fin n → ℂ) :
    (∀ j, contragredientSatake β j ≠ 0) ↔ ∀ j, β j ≠ 0 := by
  constructor
  · intro h j h0
    apply h j
    simp [contragredientSatake, h0]
  · intro h j
    exact (map_ne_zero (starRingEnd ℂ)).mpr (h j)
/-- Rankin–Selberg tensor Satake family `(i, j) ↦ α_i * conj(β_j)` indexed by `Fin m × Fin n`. -/
def rankinTensorSatake {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) : Fin m × Fin n → ℂ :=
  fun p => α p.1 * starRingEnd ℂ (β p.2)
/-- Pointwise evaluation of `rankinTensorSatake`. -/
@[scoped simp]
theorem rankinTensorSatake_apply {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (p : Fin m × Fin n) :
    rankinTensorSatake α β p = α p.1 * starRingEnd ℂ (β p.2) := rfl
/-- Multiplicativity of the complex norm across a Rankin–Selberg tensor eigenvalue. -/
theorem norm_rankinTensorSatake {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (p : Fin m × Fin n) :
    ‖rankinTensorSatake α β p‖ = ‖α p.1‖ * ‖β p.2‖ := by
  rw [rankinTensorSatake_apply, norm_mul, Complex.norm_conj]
/-- Nonzero Satake families produce nonzero Rankin–Selberg tensor eigenvalues. -/
theorem rankinTensorSatake_ne_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (p : Fin m × Fin n) : rankinTensorSatake α β p ≠ 0 :=
  mul_ne_zero (hα p.1) ((map_ne_zero (starRingEnd ℂ)).mpr (hβ p.2))
/-- Isobaric direct sum `α ⊞ β : Fin (m + n) → ℂ` for parabolic induction to `GL_{m+n}`. -/
def isobaricSumSatake {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) : Fin (m + n) → ℂ := Fin.append α β
/-- Evaluation of `isobaricSumSatake` on the left `Fin m` block. -/
@[scoped simp]
theorem isobaricSumSatake_castAdd {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (i : Fin m) :
    isobaricSumSatake α β (Fin.castAdd n i) = α i := by simp [isobaricSumSatake]
/-- Evaluation of `isobaricSumSatake` on the right `Fin n` block. -/
@[scoped simp]
theorem isobaricSumSatake_natAdd {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (j : Fin n) :
    isobaricSumSatake α β (Fin.natAdd m j) = β j := by simp [isobaricSumSatake]
/-- Contragredient conjugation commutes with isobaric direct sum. -/
theorem contragredientSatake_isobaricSum {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) :
    contragredientSatake (isobaricSumSatake α β) =
      isobaricSumSatake (contragredientSatake α) (contragredientSatake β) := by
  ext r
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · simp [contragredientSatake]
  · simp [contragredientSatake]
/-- Nonvanishing of eigenvalues transfers to the isobaric direct sum `α ⊞ β`. -/
theorem isobaricSumSatake_ne_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) (r : Fin (m + n)) : isobaricSumSatake α β r ≠ 0 := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) r
  · simpa using hα i
  · simpa using hβ j
/-- Prime-power Satake trace `a_α(k) = ∑_{i : Fin m} α_i^k` at exponent `k ∈ ℕ`. -/
def satakePowerTrace {m : ℕ} (α : Fin m → ℂ) (k : ℕ) : ℂ := ∑ i : Fin m, (α i) ^ k
/-- At exponent `k = 0`, the Satake power trace equals the rank `m`. -/
@[scoped simp]
theorem satakePowerTrace_zero {m : ℕ} (α : Fin m → ℂ) : satakePowerTrace α 0 = (m : ℂ) := by
  simp [satakePowerTrace]
/-- At exponent `k = 1`, the Satake power trace is the Hecke eigenvalue sum. -/
@[scoped simp]
theorem satakePowerTrace_one {m : ℕ} (α : Fin m → ℂ) : satakePowerTrace α 1 = ∑ i : Fin m, α i := by
  simp [satakePowerTrace]
/-- Conjugation law `a_{widetilde(β)}(k) = conj(a_β(k))` for contragredient Satake traces. -/
theorem satakePowerTrace_contragredient {n : ℕ} (β : Fin n → ℂ) (k : ℕ) :
    satakePowerTrace (contragredientSatake β) k = starRingEnd ℂ (satakePowerTrace β k) := by
  simp [satakePowerTrace, contragredientSatake, map_sum, map_pow]
/-- Rankin–Selberg trace multiplicativity `∑_{i,j} (α_i * conj(β_j))^k = a_α(k) * conj(a_β(k))`. -/
theorem satakePowerTrace_rankinTensor {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) :
    ∑ p : Fin m × Fin n, (rankinTensorSatake α β p) ^ k =
      satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k) := by
  rw [Fintype.sum_prod_type]
  calc
    ∑ i : Fin m, ∑ j : Fin n, (α i * starRingEnd ℂ (β j)) ^ k
      = ∑ i : Fin m, ∑ j : Fin n, (α i) ^ k * (starRingEnd ℂ (β j)) ^ k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => mul_pow (α i) (starRingEnd ℂ (β j)) k
    _ = (∑ i : Fin m, (α i) ^ k) * ∑ j : Fin n, (starRingEnd ℂ (β j)) ^ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
    _ = satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k) := by
          rw [← satakePowerTrace_contragredient]
          rfl
/-- Isobaric trace additivity `a_{α ⊞ β}(k) = a_α(k) + a_β(k)`. -/
theorem satakePowerTrace_isobaricSum {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) :
    satakePowerTrace (isobaricSumSatake α β) k = satakePowerTrace α k + satakePowerTrace β k := by
  unfold satakePowerTrace
  rw [Fin.sum_univ_add]
  simp
/-- Triangle inequality and unitary rank bound on `satakePowerTrace`. -/
theorem norm_satakePowerTrace_le_and_unitary {m : ℕ} (α : Fin m → ℂ) (k : ℕ) :
    ‖satakePowerTrace α k‖ ≤ ∑ i : Fin m, ‖α i‖ ^ k ∧
      ((∀ i, ‖α i‖ = 1) → ‖satakePowerTrace α k‖ ≤ (m : ℝ)) := by
  have hle : ‖satakePowerTrace α k‖ ≤ ∑ i : Fin m, ‖α i‖ ^ k := by
    calc ‖∑ i : Fin m, (α i) ^ k‖ ≤ ∑ i : Fin m, ‖(α i) ^ k‖ := norm_sum_le _ _
      _ = ∑ i : Fin m, ‖α i‖ ^ k := Finset.sum_congr rfl fun i _ => norm_pow (α i) k
  refine ⟨hle, fun hα => hle.trans ?_⟩
  simp [hα]
/-- Self-Rankin trace real part `‖a_α(k)‖^2`, vanishing imaginary part, and nonnegativity. -/
theorem selfRankinTrace_re_im_and_nonneg {m : ℕ} (α : Fin m → ℂ) (k : ℕ) :
    (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace α k)).re = ‖satakePowerTrace α k‖ ^ 2 ∧
      (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace α k)).im = 0 ∧
      0 ≤ (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace α k)).re := by
  have hre : (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace α k)).re =
      ‖satakePowerTrace α k‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have him : (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace α k)).im = 0 := by
    rw [Complex.mul_conj, Complex.ofReal_im]
  exact ⟨hre, him, hre.symm ▸ sq_nonneg _⟩

/-! ### 2. Inverse Rankin–Selberg Euler Polynomials and Isobaric Multiplicativity -/
/-- Inverse local Rankin–Selberg Euler polynomial `∏_{i,j} (1 - α_i * conj(β_j) * X)` in `ℂ[X]`. -/
def inverseRankinEulerPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - Polynomial.C (α i * starRingEnd ℂ (β j)) * Polynomial.X)
/-- Pointwise evaluation of `inverseRankinEulerPoly` at `X : ℂ`. -/
theorem eval_inverseRankinEulerPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) :
    (inverseRankinEulerPoly α β).eval X =
      ∏ i : Fin m, ∏ j : Fin n, (1 - α i * starRingEnd ℂ (β j) * X) := by
  unfold inverseRankinEulerPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp
/-- At `X = 0`, the inverse Rankin–Selberg Euler polynomial evaluates to `1`. -/
@[scoped simp] theorem eval_zero_inverseRankinEulerPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) :
    (inverseRankinEulerPoly α β).eval 0 = 1 := by
  rw [eval_inverseRankinEulerPoly]
  simp
/-- Constant coefficient `1` and nonvanishing of `inverseRankinEulerPoly` in `ℂ[X]`. -/
theorem coeff_zero_and_ne_zero_inverseRankinEulerPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) :
    (inverseRankinEulerPoly α β).coeff 0 = 1 ∧ inverseRankinEulerPoly α β ≠ 0 := by
  have hc0 : (inverseRankinEulerPoly α β).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact eval_zero_inverseRankinEulerPoly α β
  refine ⟨hc0, fun hzero => ?_⟩
  have h0 : (inverseRankinEulerPoly α β).coeff 0 = 0 := by rw [hzero, Polynomial.coeff_zero]
  exact one_ne_zero (hc0.symm.trans h0)
private theorem degree_linearEulerFactor (c : ℂ) (hc : c ≠ 0) :
    (1 - Polynomial.C c * Polynomial.X).degree = 1 := by
  have heq : (1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X =
      Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
    rw [map_neg, map_one]
    ring
  rw [heq, Polynomial.degree_add_eq_left_of_degree_lt]
  · simp [hc]
  · simp [hc]
/-- When all Satake parameters `α_i` and `β_j` are nonzero, `inverseRankinEulerPoly α β` has
exact polynomial degree `m * n`. -/
theorem degree_inverseRankinEulerPoly {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ j, β j ≠ 0) :
    (inverseRankinEulerPoly α β).degree = ((m * n : ℕ) : WithBot ℕ) := by
  unfold inverseRankinEulerPoly
  rw [Polynomial.degree_prod]
  trans ∑ _ : Fin m, ((n : ℕ) : WithBot ℕ)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.degree_prod]
    trans ∑ _ : Fin n, (1 : WithBot ℕ)
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact degree_linearEulerFactor _
        (mul_ne_zero (hα i) ((map_ne_zero (starRingEnd ℂ)).mpr (hβ j)))
    · simp
  · simp [Nat.cast_mul]
/-- Left isobaric multiplicativity of `inverseRankinEulerPoly`. -/
theorem inverseRankinEulerPoly_isobaric_left {m₁ m₂ n : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (β : Fin n → ℂ) :
    inverseRankinEulerPoly (isobaricSumSatake α₁ α₂) β =
      inverseRankinEulerPoly α₁ β * inverseRankinEulerPoly α₂ β := by
  unfold inverseRankinEulerPoly
  rw [Fin.prod_univ_add]
  simp
/-- Right isobaric multiplicativity of `inverseRankinEulerPoly`. -/
theorem inverseRankinEulerPoly_isobaric_right {m n₁ n₂ : ℕ}
    (α : Fin m → ℂ) (β₁ : Fin n₁ → ℂ) (β₂ : Fin n₂ → ℂ) :
    inverseRankinEulerPoly α (isobaricSumSatake β₁ β₂) =
      inverseRankinEulerPoly α β₁ * inverseRankinEulerPoly α β₂ := by
  unfold inverseRankinEulerPoly
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_add]
  simp
/-- Full four-factor Jacquet–Shalika isobaric factorization of `inverseRankinEulerPoly`. -/
theorem inverseRankinEulerPoly_isobaric_both {m₁ m₂ n₁ n₂ : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (β₁ : Fin n₁ → ℂ) (β₂ : Fin n₂ → ℂ) :
    inverseRankinEulerPoly (isobaricSumSatake α₁ α₂) (isobaricSumSatake β₁ β₂) =
      inverseRankinEulerPoly α₁ β₁ * inverseRankinEulerPoly α₁ β₂ *
        (inverseRankinEulerPoly α₂ β₁ * inverseRankinEulerPoly α₂ β₂) := by
  rw [inverseRankinEulerPoly_isobaric_left, inverseRankinEulerPoly_isobaric_right,
    inverseRankinEulerPoly_isobaric_right]
/-- Non-polar guard asserting that none of the linear factors `1 - α_i * conj(β_j) * X` vanishes. -/
def IsNonPolarSatakePair {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), 1 - α i * starRingEnd ℂ (β j) * X ≠ 0
/-- Equivalence between `IsNonPolarSatakePair` and nonvanishing polynomial evaluation. -/
theorem isNonPolarSatakePair_iff_eval_ne_zero {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) :
    IsNonPolarSatakePair α β X ↔ (inverseRankinEulerPoly α β).eval X ≠ 0 := by
  rw [eval_inverseRankinEulerPoly]
  simp [IsNonPolarSatakePair, Finset.prod_eq_zero_iff]
/-- Every point inside the open Satake polydisk `∀ i j, ‖α_i * conj(β_j) * X‖ < 1` is non-polar. -/
theorem isNonPolarSatakePair_of_polydisk {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ)
    (hdisk : ∀ i j, ‖α i * starRingEnd ℂ (β j) * X‖ < 1) : IsNonPolarSatakePair α β X := by
  intro i j hzero
  have heq : (1 : ℂ) = α i * starRingEnd ℂ (β j) * X := sub_eq_zero.mp hzero
  have hlt := hdisk i j
  rw [← heq, norm_one] at hlt
  exact lt_irrefl 1 hlt
/-- Local unramified Rankin–Selberg Euler factor `∏_{i,j} (1 - α_i * conj(β_j) * X)⁻¹`. -/
def localRankinEulerFactor {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) : ℂ :=
  ∏ i : Fin m, ∏ j : Fin n, (1 - α i * starRingEnd ℂ (β j) * X)⁻¹
/-- Inverse identity and nonvanishing of `localRankinEulerFactor` on non-polar `X`. -/
theorem eval_mul_localRankinEulerFactor {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ)
    (hnp : IsNonPolarSatakePair α β X) :
    (inverseRankinEulerPoly α β).eval X * localRankinEulerFactor α β X = 1 ∧
      localRankinEulerFactor α β X ≠ 0 := by
  have hmul : (inverseRankinEulerPoly α β).eval X * localRankinEulerFactor α β X = 1 := by
    rw [eval_inverseRankinEulerPoly, localRankinEulerFactor, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hnp i j)
  refine ⟨hmul, fun hzero => ?_⟩
  rw [hzero, mul_zero] at hmul
  exact zero_ne_one hmul
/-- Left and right isobaric factorizations of `localRankinEulerFactor` on the non-polar locus. -/
theorem localRankinEulerFactor_isobaric_left {m₁ m₂ n : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (β : Fin n → ℂ) (X : ℂ)
    (hnp₁ : IsNonPolarSatakePair α₁ β X) (hnp₂ : IsNonPolarSatakePair α₂ β X) :
    localRankinEulerFactor (isobaricSumSatake α₁ α₂) β X =
      localRankinEulerFactor α₁ β X * localRankinEulerFactor α₂ β X ∧
        localRankinEulerFactor (isobaricSumSatake α₁ α₂) β X ≠ 0 := by
  have hfac : localRankinEulerFactor (isobaricSumSatake α₁ α₂) β X =
      localRankinEulerFactor α₁ β X * localRankinEulerFactor α₂ β X := by
    unfold localRankinEulerFactor
    rw [Fin.prod_univ_add]
    simp
  refine ⟨hfac, hfac.symm ▸ mul_ne_zero ?_ ?_⟩
  · exact (eval_mul_localRankinEulerFactor α₁ β X hnp₁).2
  · exact (eval_mul_localRankinEulerFactor α₂ β X hnp₂).2
/-- Right isobaric factorization of `localRankinEulerFactor` on the non-polar locus. -/
theorem localRankinEulerFactor_isobaric_right {m n₁ n₂ : ℕ}
    (α : Fin m → ℂ) (β₁ : Fin n₁ → ℂ) (β₂ : Fin n₂ → ℂ) (X : ℂ)
    (hnp₁ : IsNonPolarSatakePair α β₁ X) (hnp₂ : IsNonPolarSatakePair α β₂ X) :
    localRankinEulerFactor α (isobaricSumSatake β₁ β₂) X =
      localRankinEulerFactor α β₁ X * localRankinEulerFactor α β₂ X ∧
        localRankinEulerFactor α (isobaricSumSatake β₁ β₂) X ≠ 0 := by
  have hfac : localRankinEulerFactor α (isobaricSumSatake β₁ β₂) X =
      localRankinEulerFactor α β₁ X * localRankinEulerFactor α β₂ X := by
    unfold localRankinEulerFactor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_add]
    simp
  refine ⟨hfac, hfac.symm ▸ mul_ne_zero ?_ ?_⟩
  · exact (eval_mul_localRankinEulerFactor α β₁ X hnp₁).2
  · exact (eval_mul_localRankinEulerFactor α β₂ X hnp₂).2

/-! ### 3. Convergent Local Log-Euler Series on the Open Satake Polydisk -/
/-- Shifted Taylor series of `-log(1 - z)` indexed over `k : ℕ` with denominator `k + 1 ≥ 1`. -/
theorem hasSum_singleLogEulerSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) (-Complex.log (1 - z)) := by
  have h0 : HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (-Complex.log (1 - z)) :=
    Complex.hasSum_taylorSeries_neg_log hz
  rw [← hasSum_nat_add_iff' 1] at h0
  simpa [Finset.sum_range_one] using h0
/-- Norm summability and exponential identity `exp(∑' z^{k+1}/(k+1)) = (1 - z)⁻¹` on `‖z‖ < 1`. -/
theorem exp_tsum_singleLogEulerSeries (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) ∧
      Complex.exp (∑' k : ℕ, z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) = (1 - z)⁻¹ := by
  have hs := hasSum_singleLogEulerSeries z hz
  refine ⟨hs.summable.norm, ?_⟩
  rw [hs.tsum_eq, Complex.exp_neg]
  have hne : 1 - z ≠ 0 := by
    intro heq
    have h1 : (1 : ℂ) = z := sub_eq_zero.mp heq
    rw [← h1, norm_one] at hz
    exact lt_irrefl 1 hz
  rw [Complex.exp_log hne]
/-- Sharpness of `‖z‖ < 1`: for `1 ≤ ‖z‖`, the single-factor log-Euler series diverges. -/
theorem not_summable_singleLogEulerSeries_of_one_le_norm (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ¬ Summable (fun k : ℕ => ‖z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) ∧
      ¬ Summable (fun k : ℕ => z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
  have hnot_norm : ¬ Summable (fun k : ℕ => ‖z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) := by
    intro hnorm
    have hcomp : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hnorm
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (one_le_pow₀ hz) (by positivity)
    have hharm : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      simpa using Real.not_summable_natCast_inv
    rw [← summable_nat_add_iff 1] at hharm
    exact hharm (by simpa using hcomp)
  exact ⟨hnot_norm, fun hsum => hnot_norm hsum.norm⟩
/-- `k`-th shifted prime-power term `a_α(k + 1) * conj(a_β(k + 1)) * X^{k+1} / (k + 1)`. -/
def localRankinLogTerm {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) (k : ℕ) : ℂ :=
  satakePowerTrace α (k + 1) * starRingEnd ℂ (satakePowerTrace β (k + 1)) *
    X ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
/-- Infinite local Rankin–Selberg logarithmic Euler series summed over `k : ℕ`. -/
def localRankinLogSeries {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) : ℂ :=
  ∑' k : ℕ, localRankinLogTerm α β X k
/-- Double-sum expansion of `localRankinLogTerm` over eigenvalue pairs `(i, j)`. -/
theorem localRankinLogTerm_eq_sum_pairs {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ) (k : ℕ) :
    localRankinLogTerm α β X k =
      ∑ i : Fin m, ∑ j : Fin n, (α i * starRingEnd ℂ (β j) * X) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
  unfold localRankinLogTerm
  rw [← satakePowerTrace_rankinTensor, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [rankinTensorSatake]
  rw [← mul_pow]
/-- Four-term additive isobaric decomposition of `localRankinLogTerm`. -/
theorem localRankinLogTerm_isobaric_both {m₁ m₂ n₁ n₂ : ℕ}
    (α₁ : Fin m₁ → ℂ) (α₂ : Fin m₂ → ℂ) (β₁ : Fin n₁ → ℂ) (β₂ : Fin n₂ → ℂ) (X : ℂ) (k : ℕ) :
    localRankinLogTerm (isobaricSumSatake α₁ α₂) (isobaricSumSatake β₁ β₂) X k =
      localRankinLogTerm α₁ β₁ X k + localRankinLogTerm α₁ β₂ X k +
        localRankinLogTerm α₂ β₁ X k + localRankinLogTerm α₂ β₂ X k := by
  unfold localRankinLogTerm
  rw [satakePowerTrace_isobaricSum, satakePowerTrace_isobaricSum, map_add]
  ring
/-- Nonnegative real part of self-Rankin local log-Euler terms at `x ≥ 0`. -/
theorem selfRankinLogTerm_re_nonneg {m : ℕ} (α : Fin m → ℂ) (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ (localRankinLogTerm α α (x : ℂ) k).re := by
  unfold localRankinLogTerm
  have hpow : ((x : ℂ) ^ (k + 1)) = ((x ^ (k + 1) : ℝ) : ℂ) := by norm_cast
  have hden : (((k + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
  rw [hpow, hden, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  positivity
/-- Exact `HasSum` evaluation of `localRankinLogTerm` on the open Satake polydisk. -/
theorem hasSum_localRankinLogTerm {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ)
    (hdisk : ∀ i j, ‖α i * starRingEnd ℂ (β j) * X‖ < 1) : HasSum (localRankinLogTerm α β X)
      (∑ i : Fin m, ∑ j : Fin n, -Complex.log (1 - α i * starRingEnd ℂ (β j) * X)) := by
  have hfun : localRankinLogTerm α β X = fun k : ℕ =>
      ∑ i : Fin m, ∑ j : Fin n, (α i * starRingEnd ℂ (β j) * X) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) :=
    funext (localRankinLogTerm_eq_sum_pairs α β X)
  rw [hfun]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_singleLogEulerSeries _ (hdisk i j)
/-- Fundamental local log-Euler identity on the open Satake polydisk: norm summability,
`exp(localRankinLogSeries α β X) = localRankinEulerFactor α β X`, and nonvanishing. -/
theorem exp_localRankinLogSeries_eq_eulerFactor {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (X : ℂ)
    (hdisk : ∀ i j, ‖α i * starRingEnd ℂ (β j) * X‖ < 1) :
    Summable (fun k : ℕ => ‖localRankinLogTerm α β X k‖) ∧
      Complex.exp (localRankinLogSeries α β X) = localRankinEulerFactor α β X ∧
        localRankinEulerFactor α β X ≠ 0 := by
  have hs := hasSum_localRankinLogTerm α β X hdisk
  have hnp := isNonPolarSatakePair_of_polydisk α β X hdisk
  refine ⟨hs.summable.norm, ?_, (eval_mul_localRankinEulerFactor α β X hnp).2⟩
  unfold localRankinLogSeries
  rw [hs.tsum_eq, Complex.exp_sum]
  unfold localRankinEulerFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_neg, Complex.exp_log (hnp i j)]
/-- Complex prime-power norm identity `‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re)` under `2 ≤ q`. -/
theorem norm_primePower_cpow_eq_rpow (q : ℕ) (hq : 2 ≤ q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos, Complex.neg_re]
/-- Polydisk membership at `X = (q : ℂ) ^ (-s)` under `2 ≤ q` from pairwise norm bounds. -/
theorem polydisk_of_satake_norm_bound {m n : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (α : Fin m → ℂ) (β : Fin n → ℂ) (s : ℂ)
    (hbound : ∀ i j, ‖α i‖ * ‖β j‖ * (q : ℝ) ^ (-s.re) < 1) :
    ∀ i j, ‖α i * starRingEnd ℂ (β j) * ((q : ℂ) ^ (-s))‖ < 1 := by
  intro i j
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_primePower_cpow_eq_rpow q hq s]
  exact hbound i j
/-- Tempered/unit-bounded Satake parameters lie inside the open polydisk for `2 ≤ q`, `0 < s.re`. -/
theorem polydisk_of_tempered_half_plane {m n : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (α : Fin m → ℂ) (β : Fin n → ℂ) (s : ℂ)
    (hs : 0 < s.re) (hα : ∀ i, ‖α i‖ ≤ 1) (hβ : ∀ j, ‖β j‖ ≤ 1) :
    ∀ i j, ‖α i * starRingEnd ℂ (β j) * ((q : ℂ) ^ (-s))‖ < 1 := by
  refine polydisk_of_satake_norm_bound q hq α β s fun i j => ?_
  have hqgt : (1 : ℝ) < (q : ℝ) := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
    linarith
  have hrpow_pos : 0 < (q : ℝ) ^ (-s.re) :=
    Real.rpow_pos_of_pos (lt_trans zero_lt_one hqgt) (-s.re)
  have hrpow_lt : (q : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hqgt (neg_lt_zero.mpr hs)
  have hprod_le : ‖α i‖ * ‖β j‖ ≤ 1 := by
    nlinarith [hα i, hβ j, norm_nonneg (α i), norm_nonneg (β j)]
  linarith [mul_le_mul_of_nonneg_right hprod_le (le_of_lt hrpow_pos)]
/-- Specialization of the local log-Euler exponential identity to `X_q(s) = (q : ℂ) ^ (-s)`. -/
theorem exp_localRankinLogSeries_cpow_eq_eulerFactor {m n : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (α : Fin m → ℂ) (β : Fin n → ℂ) (s : ℂ)
    (hbound : ∀ i j, ‖α i‖ * ‖β j‖ * (q : ℝ) ^ (-s.re) < 1) :
    IsNonPolarSatakePair α β ((q : ℂ) ^ (-s)) ∧
      Summable (fun k : ℕ => ‖localRankinLogTerm α β ((q : ℂ) ^ (-s)) k‖) ∧
      Complex.exp (localRankinLogSeries α β ((q : ℂ) ^ (-s))) =
        localRankinEulerFactor α β ((q : ℂ) ^ (-s)) ∧
      localRankinEulerFactor α β ((q : ℂ) ^ (-s)) ≠ 0 := by
  have hdisk := polydisk_of_satake_norm_bound q hq α β s hbound
  have hexp := exp_localRankinLogSeries_eq_eulerFactor α β ((q : ℂ) ^ (-s)) hdisk
  exact ⟨isNonPolarSatakePair_of_polydisk α β _ hdisk, hexp.1, hexp.2.1, hexp.2.2⟩
/-- Distinct bounded nonzero Satake pair `(1, 1/2)` used for `q = 1` decay sharpness. -/
def dyadicDecayProbeSatake : Fin 2 → ℂ := fun i => if i.1 = 0 then 1 else (1 / 2 : ℂ)
/-- Sharpness of `2 ≤ q`: at `q = 1`, prime-power decay collapses (`1^{-σ} = 1`) and the
self-Rankin local log-Euler series of `(1, 1/2)` diverges for every `1 < σ`. -/
theorem not_summable_localRankinLogTerm_at_q_eq_one (σ : ℝ) (hσ : 1 < σ) :
    1 < σ ∧ ¬ Summable (localRankinLogTerm dyadicDecayProbeSatake
      dyadicDecayProbeSatake ((1 : ℂ) ^ (-(σ : ℂ)))) := by
  refine ⟨hσ, fun hsum => ?_⟩
  have hre : Summable (fun k : ℕ =>
      (localRankinLogTerm dyadicDecayProbeSatake dyadicDecayProbeSatake
        ((1 : ℂ) ^ (-(σ : ℂ))) k).re) := Complex.reCLM.summable hsum
  have hcomp : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hre
    unfold localRankinLogTerm satakePowerTrace
    rw [Complex.one_cpow, one_pow, mul_one, Fin.sum_univ_two]
    have h0 : dyadicDecayProbeSatake 0 = 1 := rfl
    have h1 : dyadicDecayProbeSatake 1 = (1 / 2 : ℂ) := rfl
    rw [h0, h1, one_pow]
    have hc : (1 : ℂ) + (1 / 2 : ℂ) ^ (k + 1) = (((1 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    have hden : (((k + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hc, hden, Complex.mul_conj, Complex.normSq_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
    have hge1 : (1 : ℝ) ≤ (1 + (1 / 2 : ℝ) ^ (k + 1)) * (1 + (1 / 2 : ℝ) ^ (k + 1)) := by
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  have hharm : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    simpa using Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at hharm
  exact hharm (by simpa using hcomp)
/-- Non-tempered Satake pair `(2, 1)` exhibiting divergence on the polydisk boundary. -/
def nonTemperedBoundarySatake : Fin 2 → ℂ := fun i => if i.1 = 0 then 2 else 1
/-- Closed sharpness theorem verifying both `q = 1` divergence at `σ = 2` and polydisk-boundary
divergence at `q = 2, s = 2` (`‖2 * conj(2) * 2^{-2}‖ = 1`). -/
theorem not_summable_localRankinLogTerm_outside_polydisk : ¬ Summable
        (localRankinLogTerm dyadicDecayProbeSatake dyadicDecayProbeSatake
          ((1 : ℂ) ^ (-((2 : ℝ) : ℂ)))) ∧
      ‖nonTemperedBoundarySatake 0 * starRingEnd ℂ (nonTemperedBoundarySatake 0) *
          ((2 : ℂ) ^ (-(2 : ℂ)))‖ = 1 ∧ ¬ Summable
        (localRankinLogTerm nonTemperedBoundarySatake nonTemperedBoundarySatake
          ((2 : ℂ) ^ (-(2 : ℂ)))) := by
  have hq1 := (not_summable_localRankinLogTerm_at_q_eq_one 2 one_lt_two).2
  have hpow2 : ((2 : ℂ) ^ (-(2 : ℂ))) = (1 / 4 : ℂ) := by
    rw [Complex.cpow_neg]
    norm_num
  have hnorm1 : ‖nonTemperedBoundarySatake 0 *
      starRingEnd ℂ (nonTemperedBoundarySatake 0) * ((2 : ℂ) ^ (-(2 : ℂ)))‖ = 1 := by
    have h0 : nonTemperedBoundarySatake 0 = 2 := rfl
    rw [h0, hpow2]
    norm_num
  refine ⟨hq1, hnorm1, fun hsum => ?_⟩
  have hre : Summable (fun k : ℕ =>
      (localRankinLogTerm nonTemperedBoundarySatake nonTemperedBoundarySatake
        ((2 : ℂ) ^ (-(2 : ℂ))) k).re) := Complex.reCLM.summable hsum
  have hcomp : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hre
    unfold localRankinLogTerm satakePowerTrace
    rw [hpow2, Fin.sum_univ_two]
    have h0 : nonTemperedBoundarySatake 0 = 2 := rfl
    have h1 : nonTemperedBoundarySatake 1 = 1 := rfl
    rw [h0, h1, one_pow]
    have hconj2 : starRingEnd ℂ ((2 : ℂ) ^ (k + 1) + 1) = (2 : ℂ) ^ (k + 1) + 1 := by
      rw [map_add, map_pow, map_ofNat, map_one]
    have hc : ((2 : ℂ) ^ (k + 1) + 1) * starRingEnd ℂ ((2 : ℂ) ^ (k + 1) + 1) *
        (1 / 4 : ℂ) ^ (k + 1) =
          ((((2 : ℝ) ^ (k + 1) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
      rw [hconj2]
      push_cast
      ring
    have hden : (((k + 1 : ℕ) : ℂ)) = (((k + 1 : ℕ) : ℝ) : ℂ) := by norm_cast
    rw [hc, hden, ← Complex.ofReal_div, Complex.ofReal_re]
    have hge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (k + 1) + 1) ^ 2 * (1 / 4 : ℝ) ^ (k + 1) := by
      have h4 : ((2 : ℝ) ^ (k + 1)) ^ 2 * (1 / 4 : ℝ) ^ (k + 1) = 1 := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, ← mul_pow]
        norm_num
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
      have hq4 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (k + 1) := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right hge1 (by positivity)
  have hharm : ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    simpa using Real.not_summable_natCast_inv
  rw [← summable_nat_add_iff 1] at hharm
  exact hharm (by simpa using hcomp)

/-! ### 4. Jacquet–Shalika Isobaric Positivity, Phase Twisting, and Trigonometric Kernels -/
/-- Exact complex norm-square identity and nonnegativity for the isobaric trace `a_{α ⊞ β}(k)`. -/
theorem isobaricTrace_norm_sq_and_nonneg {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) :
    ‖satakePowerTrace (isobaricSumSatake α β) k‖ ^ 2 =
      ‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2 +
        2 * (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k)).re ∧
      0 ≤ ‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2 +
        2 * (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k)).re := by
  have heq : ‖satakePowerTrace (isobaricSumSatake α β) k‖ ^ 2 =
      ‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2 +
        2 * (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k)).re := by
    rw [satakePowerTrace_isobaricSum, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  exact ⟨heq, heq ▸ sq_nonneg _⟩
/-- Unitary phase twist `e^{iθ} • β` of a Satake parameter family `β : Fin n → ℂ`. -/
def phaseTwistSatake {n : ℕ} (θ : ℝ) (β : Fin n → ℂ) : Fin n → ℂ :=
  fun j => Complex.exp ((θ : ℂ) * Complex.I) * β j
/-- Power-sum trace scaling of `phaseTwistSatake` at exponent `k`. -/
theorem satakePowerTrace_phaseTwist {n : ℕ} (θ : ℝ) (β : Fin n → ℂ) (k : ℕ) :
    satakePowerTrace (phaseTwistSatake θ β) k =
      Complex.exp ((((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) * satakePowerTrace β k := by
  unfold satakePowerTrace phaseTwistSatake
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring_nf
/-- Phase-twisted isobaric trace expansion and nonnegativity for any angle `θ : ℝ`. -/
theorem norm_phaseTwist_isobaric_nonneg {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (θ : ℝ) (k : ℕ) :
    ‖satakePowerTrace α k + Complex.exp ((θ : ℂ) * Complex.I) * satakePowerTrace β k‖ ^ 2 =
      ‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2 +
        2 * (Complex.exp (-(θ : ℂ) * Complex.I) *
          (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k))).re ∧
    0 ≤ ‖satakePowerTrace α k + Complex.exp ((θ : ℂ) * Complex.I) * satakePowerTrace β k‖ ^ 2 := by
  refine ⟨?_, sq_nonneg _⟩
  have hexp_conj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    simp
  have hre_eq : (Complex.exp (-(θ : ℂ) * Complex.I) *
      (satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k))).re = (satakePowerTrace α k *
          starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I) * satakePowerTrace β k)).re := by
    rw [map_mul, hexp_conj]
    ring_nf
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, hre_eq]
  simp [Complex.normSq_apply]
  linear_combination
    ((satakePowerTrace β k).re ^ 2 + (satakePowerTrace β k).im ^ 2) * Real.cos_sq_add_sin_sq θ
/-- Pointwise Rankin–Selberg AM–GM trace bound on `‖a_α(k) * conj(a_β(k))‖`. -/
theorem two_mul_norm_rankinTrace_le_sum_sq {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) :
    2 * ‖satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k)‖ ≤
      ‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2 := by
  rw [norm_mul, Complex.norm_conj, ← mul_assoc]
  exact two_mul_le_add_sq ‖satakePowerTrace α k‖ ‖satakePowerTrace β k‖
/-- Explicitly guarded prime-power weighted AM–GM trace bound with denominator `0 < k`. -/
theorem weighted_rankinTrace_amgm_of_pos {m n : ℕ}
    (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) (hk : 0 < k) :
    2 * (‖satakePowerTrace α k * starRingEnd ℂ (satakePowerTrace β k)‖ / (k : ℝ)) ≤
      (‖satakePowerTrace α k‖ ^ 2 + ‖satakePowerTrace β k‖ ^ 2) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (two_mul_norm_rankinTrace_le_sum_sq α β k) (le_of_lt hkpos)
/-- Trigonometric square identity `3 + 4 cos φ + cos(2φ) = 2 (1 + cos φ)^2 ≥ 0`. -/
theorem trig_three_four_one_eq_two_sq_and_nonneg (φ : ℝ) :
    3 + 4 * Real.cos φ + Real.cos (2 * φ) = 2 * (1 + Real.cos φ) ^ 2 ∧
      0 ≤ 3 + 4 * Real.cos φ + Real.cos (2 * φ) := by
  have heq : 3 + 4 * Real.cos φ + Real.cos (2 * φ) = 2 * (1 + Real.cos φ) ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  exact ⟨heq, heq.symm ▸ by positivity⟩
/-- Triple-isobaric self-Rankin cosine kernel nonnegativity and triple phase norm-square bound. -/
theorem tripleIsobaricTrace_norm_sq_nonneg {m n : ℕ}
    (α : Fin m → ℂ) (β : Fin n → ℂ) (k : ℕ) (φ : ℝ) :
    0 ≤ 3 * ‖satakePowerTrace α k‖ ^ 2 + 4 * ‖satakePowerTrace α k‖ ^ 2 * Real.cos φ +
        ‖satakePowerTrace α k‖ ^ 2 * Real.cos (2 * φ) ∧
      0 ≤ ‖(1 : ℂ) + satakePowerTrace α k * Complex.exp (-(φ : ℂ) * Complex.I) +
        satakePowerTrace β k * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 := by
  refine ⟨?_, sq_nonneg _⟩
  have hfact : 3 * ‖satakePowerTrace α k‖ ^ 2 + 4 * ‖satakePowerTrace α k‖ ^ 2 * Real.cos φ +
      ‖satakePowerTrace α k‖ ^ 2 * Real.cos (2 * φ) =
        ‖satakePowerTrace α k‖ ^ 2 * (3 + 4 * Real.cos φ + Real.cos (2 * φ)) := by ring
  rw [hfact]
  exact mul_nonneg (sq_nonneg _) (trig_three_four_one_eq_two_sq_and_nonneg φ).2

/-! ### 5. Place-Indexed Partial Log-Dirichlet Series and Cauchy–Schwarz Domination -/
/-- General unconditional Cauchy–Schwarz inequality for `tsum` over any index type `ι`. -/
theorem tsum_mul_sq_le_tsum_sq_mul_tsum_sq {ι : Type*} (f g : ι → ℝ)
    (hf : Summable (fun x => f x ^ 2)) (hg : Summable (fun x => g x ^ 2)) :
    Summable (fun x => f x * g x) ∧
      (∑' x : ι, f x * g x) ^ 2 ≤ (∑' x : ι, f x ^ 2) * (∑' x : ι, g x ^ 2) := by
  have hfg : Summable (fun x => f x * g x) := by
    refine Summable.of_norm_bounded (hf.add hg) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : 2 * |f x| * |g x| ≤ |f x| ^ 2 + |g x| ^ 2 := two_mul_le_add_sq |f x| |g x|
    rw [sq_abs, sq_abs] at h2
    linarith [mul_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))]
  refine ⟨hfg, ?_⟩
  have ht1 := Filter.Tendsto.pow hfg.hasSum 2
  have ht2 := Filter.Tendsto.mul hf.hasSum hg.hasSum
  exact le_of_tendsto_of_tendsto ht1 ht2
    (Filter.Eventually.of_forall fun s => Finset.sum_mul_sq_le_sq_mul_sq s f g)
/-- Complex partial log-Dirichlet term at `(v, k) ∈ V × ℕ` away from the ramified set `S`. -/
def partialLogDirichletTerm {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ) (p : V × ℕ) : ℂ :=
  Set.indicator {x : V × ℕ | x.1 ∉ S}
    (fun x => localRankinLogTerm (α x.1) (β x.1) ((q x.1 : ℂ) ^ (-s)) x.2) p
/-- Real nonnegative magnitude term of the partial log-Dirichlet series at real `σ`. -/
def partialLogMagnitudeTerm {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (σ : ℝ) (p : V × ℕ) : ℝ :=
  Set.indicator {x : V × ℕ | x.1 ∉ S} (fun x => ‖satakePowerTrace (α x.1) (x.2 + 1) *
        starRingEnd ℂ (satakePowerTrace (β x.1) (x.2 + 1))‖ *
      ((q x.1 : ℝ) ^ (-(((x.2 + 1 : ℕ) : ℝ) * σ))) / ((x.2 + 1 : ℕ) : ℝ)) p
/-- Real self-Rankin partial log-Dirichlet term at real abscissa `σ` away from `S`. -/
def partialSelfLogTerm {V : Type*} {r : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r → ℂ) (σ : ℝ) (p : V × ℕ) : ℝ := Set.indicator {x : V × ℕ | x.1 ∉ S}
    (fun x => ‖satakePowerTrace (α x.1) (x.2 + 1)‖ ^ 2 *
      ((q x.1 : ℝ) ^ (-(((x.2 + 1 : ℕ) : ℝ) * σ))) / ((x.2 + 1 : ℕ) : ℝ)) p
/-- Termwise nonnegativity of `partialSelfLogTerm` under `∀ v ∉ S, 2 ≤ q v`. -/
theorem partialSelfLogTerm_nonneg {V : Type*} {r : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r → ℂ) (σ : ℝ) (hq : ∀ v, v ∉ S → 2 ≤ q v) (p : V × ℕ) :
    0 ≤ partialSelfLogTerm S q α σ p := by
  unfold partialSelfLogTerm
  by_cases hp : p.1 ∉ S
  · rw [Set.indicator_of_mem hp]
    have hqpos : (0 : ℝ) < (q p.1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q p.1 : ℝ) := Nat.ofNat_le_cast.mpr (hq p.1 hp)
      linarith
    have hrpow : 0 ≤ (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ)) :=
      Real.rpow_nonneg (le_of_lt hqpos) _
    positivity
  · rw [Set.indicator_of_notMem hp]
/-- Complex norm of `partialLogDirichletTerm` at `s` equals `partialLogMagnitudeTerm` at `s.re`. -/
theorem norm_partialLogDirichletTerm_eq {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ) (hq : ∀ v, v ∉ S → 2 ≤ q v) (p : V × ℕ) :
    ‖partialLogDirichletTerm S q α β s p‖ = partialLogMagnitudeTerm S q α β s.re p := by
  unfold partialLogDirichletTerm partialLogMagnitudeTerm
  by_cases hp : p.1 ∉ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    unfold localRankinLogTerm
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast,
      norm_primePower_cpow_eq_rpow (q p.1) (hq p.1 hp) s]
    have hqpos : (0 : ℝ) < (q p.1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q p.1 : ℝ) := Nat.ofNat_le_cast.mpr (hq p.1 hp)
      linarith
    rw [← Real.rpow_natCast ((q p.1 : ℝ) ^ (-s.re)) (p.2 + 1), ← Real.rpow_mul (le_of_lt hqpos)]
    have hexp : -s.re * ((p.2 + 1 : ℕ) : ℝ) = -(((p.2 + 1 : ℕ) : ℝ) * s.re) := by ring
    rw [hexp]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
/-- Isobaric partial log-Dirichlet positivity on `1 < σ` for convergent self-Rankin series. -/
theorem partialIsobaricSelfLog_nonneg {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (σ : ℝ) (hσ : 1 < σ) (hq : ∀ v, v ∉ S → 2 ≤ q v)
    (hsum : Summable (partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) σ)) : 1 < σ ∧
      (∀ p : V × ℕ, 0 ≤ partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) σ p) ∧
      0 ≤ ∑' p : V × ℕ, partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) σ p := by
  have hterm := partialSelfLogTerm_nonneg S q (fun v => isobaricSumSatake (α v) (β v)) σ hq
  have htsum := le_of_tendsto_of_tendsto tendsto_const_nhds hsum.hasSum
    (Filter.Eventually.of_forall fun s => Finset.sum_nonneg fun x _ => hterm x)
  exact ⟨hσ, hterm, htsum⟩
/-- Termwise Jacquet–Shalika AM–GM domination on `1 < s.re`. -/
theorem two_mul_norm_partialLogDirichletTerm_le {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ)
    (hs : 1 < s.re) (hq : ∀ v, v ∉ S → 2 ≤ q v) (p : V × ℕ) : 1 < s.re ∧
      2 * ‖partialLogDirichletTerm S q α β s p‖ ≤
        partialSelfLogTerm S q α s.re p + partialSelfLogTerm S q β s.re p := by
  refine ⟨hs, ?_⟩
  rw [norm_partialLogDirichletTerm_eq S q α β s hq p]
  unfold partialLogMagnitudeTerm partialSelfLogTerm
  by_cases hp : p.1 ∉ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    have hqpos : (0 : ℝ) < (q p.1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q p.1 : ℝ) := Nat.ofNat_le_cast.mpr (hq p.1 hp)
      linarith
    have hrpow : 0 ≤ (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * s.re)) :=
      Real.rpow_nonneg (le_of_lt hqpos) _
    have hamgm := two_mul_norm_rankinTrace_le_sum_sq (α p.1) (β p.1) (p.2 + 1)
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hamgm hrpow)
      (by positivity : (0 : ℝ) ≤ (p.2 + 1 : ℕ))
    rw [← add_div, ← add_mul, ← mul_div_assoc, ← mul_assoc]
    exact hdiv
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    linarith
/-- Termwise quadratic upper bound on the isobaric self-Rankin partial log-Dirichlet term. -/
theorem partialIsobaricSelfLogTerm_le_two_mul_add {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (σ : ℝ) (hq : ∀ v, v ∉ S → 2 ≤ q v) (p : V × ℕ) :
    partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) σ p ≤
      2 * (partialSelfLogTerm S q α σ p + partialSelfLogTerm S q β σ p) := by
  unfold partialSelfLogTerm
  by_cases hp : p.1 ∉ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    dsimp
    have hqpos : (0 : ℝ) < (q p.1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q p.1 : ℝ) := Nat.ofNat_le_cast.mpr (hq p.1 hp)
      linarith
    have hrpow : 0 ≤ (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ)) :=
      Real.rpow_nonneg (le_of_lt hqpos) _
    have htri : ‖satakePowerTrace (isobaricSumSatake (α p.1) (β p.1)) (p.2 + 1)‖ ≤
        ‖satakePowerTrace (α p.1) (p.2 + 1)‖ + ‖satakePowerTrace (β p.1) (p.2 + 1)‖ := by
      rw [satakePowerTrace_isobaricSum]
      exact norm_add_le _ _
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (‖satakePowerTrace (α p.1) (p.2 + 1)‖ + ‖satakePowerTrace (β p.1) (p.2 + 1)‖) ^ 2 ≤
        2 * (‖satakePowerTrace (α p.1) (p.2 + 1)‖ ^ 2 +
          ‖satakePowerTrace (β p.1) (p.2 + 1)‖ ^ 2) := by
      nlinarith [sq_nonneg
        (‖satakePowerTrace (α p.1) (p.2 + 1)‖ - ‖satakePowerTrace (β p.1) (p.2 + 1)‖)]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hsq1.trans hsq2) hrpow)
      (by positivity : (0 : ℝ) ≤ (p.2 + 1 : ℕ))
    rw [← add_div, ← add_mul, ← mul_div_assoc, ← mul_assoc]
    exact hdiv
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    linarith
/-- Summability transfer on `1 < s.re` from self-Rankin to cross-Rankin and isobaric series. -/
theorem summable_cross_and_isobaric_of_selfRankin {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ) (hs : 1 < s.re) (hq : ∀ v, v ∉ S → 2 ≤ q v)
    (hα : Summable (partialSelfLogTerm S q α s.re))
    (hβ : Summable (partialSelfLogTerm S q β s.re)) :
    Summable (fun p => ‖partialLogDirichletTerm S q α β s p‖) ∧
      Summable (partialLogDirichletTerm S q α β s) ∧
      Summable (partialLogMagnitudeTerm S q α β s.re) ∧
      Summable (partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) s.re) := by
  have hcross_norm : Summable (fun p => ‖partialLogDirichletTerm S q α β s p‖) := by
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
      ((hα.add hβ).mul_left (1 / 2 : ℝ))
    linarith [(two_mul_norm_partialLogDirichletTerm_le S q α β s hs hq p).2]
  have hmag := hcross_norm.congr fun p => norm_partialLogDirichletTerm_eq S q α β s hq p
  have hiso := Summable.of_nonneg_of_le (partialSelfLogTerm_nonneg S q _ s.re hq)
    (partialIsobaricSelfLogTerm_le_two_mul_add S q α β s.re hq) ((hα.add hβ).mul_left 2)
  exact ⟨hcross_norm, Summable.of_norm hcross_norm, hmag, hiso⟩
private def partialHalfWeightTerm {V : Type*} {r : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r → ℂ) (σ : ℝ) (p : V × ℕ) : ℝ := Set.indicator {x : V × ℕ | x.1 ∉ S}
    (fun x => ‖satakePowerTrace (α x.1) (x.2 + 1)‖ *
      ((q x.1 : ℝ) ^ (-(((x.2 + 1 : ℕ) : ℝ) * σ / 2))) / Real.sqrt ((x.2 + 1 : ℕ) : ℝ)) p
private theorem partialHalfWeightTerm_sq_and_mul {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (σ : ℝ) (hq : ∀ v, v ∉ S → 2 ≤ q v) (p : V × ℕ) :
    (partialHalfWeightTerm S q α σ p) ^ 2 = partialSelfLogTerm S q α σ p ∧
      partialHalfWeightTerm S q α σ p * partialHalfWeightTerm S q β σ p =
        partialLogMagnitudeTerm S q α β σ p := by
  unfold partialHalfWeightTerm partialSelfLogTerm partialLogMagnitudeTerm
  by_cases hp : p.1 ∉ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
      Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    have hqpos : (0 : ℝ) < (q p.1 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (q p.1 : ℝ) := Nat.ofNat_le_cast.mpr (hq p.1 hp)
      linarith
    have hkpos : (0 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by positivity
    have hrpow_sq : ((q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ / 2))) ^ 2 =
        (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
      ring_nf
    constructor
    · rw [div_pow, mul_pow, Real.sq_sqrt hkpos, hrpow_sq]
    · rw [norm_mul, Complex.norm_conj]
      have hsqrt_mul := Real.mul_self_sqrt hkpos
      calc
        (‖satakePowerTrace (α p.1) (p.2 + 1)‖ *
            (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ / 2)) / Real.sqrt ((p.2 + 1 : ℕ) : ℝ)) *
          (‖satakePowerTrace (β p.1) (p.2 + 1)‖ *
            (q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ / 2)) / Real.sqrt ((p.2 + 1 : ℕ) : ℝ))
          = ‖satakePowerTrace (α p.1) (p.2 + 1)‖ * ‖satakePowerTrace (β p.1) (p.2 + 1)‖ *
              ((q p.1 : ℝ) ^ (-(((p.2 + 1 : ℕ) : ℝ) * σ / 2))) ^ 2 /
                (Real.sqrt ((p.2 + 1 : ℕ) : ℝ) * Real.sqrt ((p.2 + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hrpow_sq, hsqrt_mul]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
      Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    norm_num
/-- **Jacquet–Shalika Cauchy–Schwarz Domination Inequality** on `1 < s.re` in both real
magnitude and complex `tsum` forms. -/
theorem jacquet_shalika_cauchy_schwarz {V : Type*} {r₁ r₂ : ℕ} (S : Set V) (q : V → ℕ)
    (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ) (hs : 1 < s.re) (hq : ∀ v, v ∉ S → 2 ≤ q v)
    (hα : Summable (partialSelfLogTerm S q α s.re))
    (hβ : Summable (partialSelfLogTerm S q β s.re)) :
    Summable (partialLogMagnitudeTerm S q α β s.re) ∧
      (∑' p : V × ℕ, partialLogMagnitudeTerm S q α β s.re p) ^ 2 ≤
        (∑' p : V × ℕ, partialSelfLogTerm S q α s.re p) *
          (∑' p : V × ℕ, partialSelfLogTerm S q β s.re p) ∧
      ‖∑' p : V × ℕ, partialLogDirichletTerm S q α β s p‖ ^ 2 ≤
        (∑' p : V × ℕ, partialSelfLogTerm S q α s.re p) *
          (∑' p : V × ℕ, partialSelfLogTerm S q β s.re p) := by
  have htr := summable_cross_and_isobaric_of_selfRankin S q α β s hs hq hα hβ
  have hf := hα.congr fun p => ((partialHalfWeightTerm_sq_and_mul S q α β s.re hq p).1).symm
  have hg := hβ.congr fun p => ((partialHalfWeightTerm_sq_and_mul S q β α s.re hq p).1).symm
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq
    (partialHalfWeightTerm S q α s.re) (partialHalfWeightTerm S q β s.re) hf hg
  have hmul_eq : (∑' p : V × ℕ, partialLogMagnitudeTerm S q α β s.re p) =
      ∑' p : V × ℕ, partialHalfWeightTerm S q α s.re p * partialHalfWeightTerm S q β s.re p :=
    tsum_congr fun p => ((partialHalfWeightTerm_sq_and_mul S q α β s.re hq p).2).symm
  have hsq_α : (∑' p : V × ℕ, (partialHalfWeightTerm S q α s.re p) ^ 2) =
      ∑' p : V × ℕ, partialSelfLogTerm S q α s.re p :=
    tsum_congr fun p => (partialHalfWeightTerm_sq_and_mul S q α β s.re hq p).1
  have hsq_β : (∑' p : V × ℕ, (partialHalfWeightTerm S q β s.re p) ^ 2) =
      ∑' p : V × ℕ, partialSelfLogTerm S q β s.re p :=
    tsum_congr fun p => (partialHalfWeightTerm_sq_and_mul S q β α s.re hq p).1
  have hmag_cs : (∑' p : V × ℕ, partialLogMagnitudeTerm S q α β s.re p) ^ 2 ≤
      (∑' p : V × ℕ, partialSelfLogTerm S q α s.re p) *
        (∑' p : V × ℕ, partialSelfLogTerm S q β s.re p) := by
    rw [hmul_eq, ← hsq_α, ← hsq_β]
    exact hcs.2
  have hnorm_tsum : ‖∑' p : V × ℕ, partialLogDirichletTerm S q α β s p‖ ≤
      ∑' p : V × ℕ, partialLogMagnitudeTerm S q α β s.re p := (norm_tsum_le_tsum_norm htr.1).trans
      (le_of_eq (tsum_congr fun p => norm_partialLogDirichletTerm_eq S q α β s hq p))
  exact ⟨htr.2.2.1, hmag_cs, (pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2).trans hmag_cs⟩
/-- Unramified Rankin–Selberg Cauchy–Schwarz domination and isobaric summability over an
arbitrary number field `F` (`[NumberField F]`) and finite ramified set `(S : Set V) [Finite S]`. -/
theorem numberField_unramified_rankin_cauchy_schwarz
    (F : Type*) [Field F] [NumberField F] {V : Type*} (S : Set V) [Finite S]
    {r₁ r₂ : ℕ} (q : V → ℕ) (α : V → Fin r₁ → ℂ) (β : V → Fin r₂ → ℂ) (s : ℂ)
    (hs : 1 < s.re) (hq : ∀ v, v ∉ (Set.toFinite S).toFinset → 2 ≤ q v)
    (hα : Summable (partialSelfLogTerm S q α s.re))
    (hβ : Summable (partialSelfLogTerm S q β s.re)) :
    FiniteDimensional ℚ F ∧ 1 ≤ Module.finrank ℚ F ∧
      Summable (fun p => ‖partialLogDirichletTerm S q α β s p‖) ∧
      Summable (partialSelfLogTerm S q (fun v => isobaricSumSatake (α v) (β v)) s.re) ∧
      ‖∑' p : V × ℕ, partialLogDirichletTerm S q α β s p‖ ^ 2 ≤
        (∑' p : V × ℕ, partialSelfLogTerm S q α s.re p) *
          (∑' p : V × ℕ, partialSelfLogTerm S q β s.re p) := by
  have hfd : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
  have hdeg : 1 ≤ Module.finrank ℚ F := Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := F))
  have hqS : ∀ v, v ∉ S → 2 ≤ q v := fun v hv => hq v (by simpa using hv)
  have htr := summable_cross_and_isobaric_of_selfRankin S q α β s hs hqS hα hβ
  have hcs := jacquet_shalika_cauchy_schwarz S q α β s hs hqS hα hβ
  exact ⟨hfd, hdeg, htr.1, htr.2.2.2, hcs.2.2⟩

/-! ### 6. Local `UnramifiedSatakePair` Structure and Concrete Ground Producers -/
/-- Pure-data local unramified Rankin–Selberg spectral configuration at a finite place. -/
@[scoped ext]
structure UnramifiedSatakePair where
  /-- Rank `m` of the primary general linear group `GL_m`. -/
  primaryRank : ℕ
  /-- Rank `n` of the contragredient partner group `GL_n`. -/
  partnerRank : ℕ
  /-- Residue field cardinality `q = N(v)` at the unramified place. -/
  residueNorm : ℕ
  /-- Satake parameters `α : Fin primaryRank → ℂ` of the primary factor. -/
  primarySatake : Fin primaryRank → ℂ
  /-- Satake parameters `β : Fin partnerRank → ℂ` of the partner factor. -/
  partnerSatake : Fin partnerRank → ℂ
  /-- Complex spectral parameter `s ∈ ℂ`. -/
  spectralParam : ℂ
/-- Scoped inhabited instance for `UnramifiedSatakePair`. -/
scoped instance instInhabitedUnramifiedSatakePair : Inhabited UnramifiedSatakePair :=
  ⟨{ primaryRank := 2
     partnerRank := 3
     residueNorm := 2
     primarySatake := fun i => if i.1 = 0 then 1 else -1
     partnerSatake := fun j => if j.1 = 0 then 1 else if j.1 = 1 then Complex.I else -1
     spectralParam := 2 }⟩
/-- Complex Dirichlet evaluation point `(residueNorm : ℂ) ^ (-spectralParam)`. -/
def satakePairDirichletEval (P : UnramifiedSatakePair) : ℂ :=
  (P.residueNorm : ℂ) ^ (-P.spectralParam)
/-- Inverse Rankin–Selberg Euler polynomial attached to `P : UnramifiedSatakePair`. -/
def satakePairEulerPoly (P : UnramifiedSatakePair) : Polynomial ℂ :=
  inverseRankinEulerPoly P.primarySatake P.partnerSatake
/-- Local Rankin–Selberg Euler factor of `P` at `satakePairDirichletEval P`. -/
def satakePairEulerFactor (P : UnramifiedSatakePair) : ℂ :=
  localRankinEulerFactor P.primarySatake P.partnerSatake (satakePairDirichletEval P)
/-- Local Rankin–Selberg logarithmic Euler series of `P` at `satakePairDirichletEval P`. -/
def satakePairLogSeries (P : UnramifiedSatakePair) : ℂ :=
  localRankinLogSeries P.primarySatake P.partnerSatake (satakePairDirichletEval P)
/-- Structural nondegeneracy predicate on `UnramifiedSatakePair`. -/
def IsNonDegenerateSatakePair (P : UnramifiedSatakePair) : Prop :=
  2 ≤ P.primaryRank ∧ 2 ≤ P.partnerRank ∧ 2 ≤ P.residueNorm ∧
    (∀ i, P.primarySatake i ≠ 0) ∧ (∀ j, P.partnerSatake j ≠ 0)
/-- Analytic convergence predicate on `UnramifiedSatakePair` above `Re(s) = 1`. -/
def IsConvergentSatakePair (P : UnramifiedSatakePair) : Prop :=
  IsNonDegenerateSatakePair P ∧ 1 < P.spectralParam.re ∧
    ∀ i j, ‖P.primarySatake i * starRingEnd ℂ (P.partnerSatake j) *
      ((P.residueNorm : ℂ) ^ (-P.spectralParam))‖ < 1
/-- Exact Euler polynomial degree `m * n`, log-series summability, and nonvanishing exponential
Euler factor for every convergent `UnramifiedSatakePair`. -/
theorem satakePair_degree_and_exp_logSeries
    (P : UnramifiedSatakePair) (hP : IsConvergentSatakePair P) :
    (satakePairEulerPoly P).degree = ((P.primaryRank * P.partnerRank : ℕ) : WithBot ℕ) ∧
      Summable (fun k : ℕ =>
        ‖localRankinLogTerm P.primarySatake P.partnerSatake (satakePairDirichletEval P) k‖) ∧
      Complex.exp (satakePairLogSeries P) = satakePairEulerFactor P ∧
      satakePairEulerFactor P ≠ 0 := by
  have hdeg := degree_inverseRankinEulerPoly P.primarySatake P.partnerSatake
    hP.1.2.2.2.1 hP.1.2.2.2.2
  have hexp := exp_localRankinLogSeries_eq_eulerFactor
    P.primarySatake P.partnerSatake (satakePairDirichletEval P) hP.2.2
  exact ⟨hdeg, hexp.1, hexp.2.1, hexp.2.2⟩
private theorem natComplexAddDiv_ne_zero_and_norm_le_one
    (a b c : ℕ) (ha : 0 < a) (hc : a + b ≤ c) :
    (((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)) ≠ 0 ∧
      ‖((a : ℂ) + (b : ℂ) * Complex.I) / (c : ℂ)‖ ≤ 1 := by
  have hac : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcc : 0 < (c : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hc)
  have hle : (a : ℝ) + (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  refine ⟨?_, ?_⟩
  · intro h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hre := congrArg Complex.re hnum
    simp at hre
    omega
  · rw [norm_div, Complex.norm_natCast, div_le_one hcc]
    have hnsq : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [Nat.cast_nonneg (α := ℝ) b, norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]
private theorem natComplexSubDiv_ne_zero_and_norm_le_one
    (a b c : ℕ) (ha : 0 < a) (hc : a + b ≤ c) :
    (((a : ℂ) - (b : ℂ) * Complex.I) / (c : ℂ)) ≠ 0 ∧
      ‖((a : ℂ) - (b : ℂ) * Complex.I) / (c : ℂ)‖ ≤ 1 := by
  have hac : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hcc : 0 < (c : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hc)
  have hle : (a : ℝ) + (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  refine ⟨?_, ?_⟩
  · intro h0
    have hnum := (div_eq_zero_iff.mp h0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hre := congrArg Complex.re hnum
    simp at hre
    omega
  · rw [norm_div, Complex.norm_natCast, div_le_one hcc]
    have hnsq : Complex.normSq ((a : ℂ) - (b : ℂ) * Complex.I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    rw [Complex.normSq_eq_norm_sq] at hnsq
    nlinarith [Nat.cast_nonneg (α := ℝ) b, norm_nonneg ((a : ℂ) - (b : ℂ) * Complex.I)]
/-- First positive ground `UnramifiedSatakePair`: `GL_2 × GL_3` at `q = 5`, `s = 2 + i/3`. -/
def quinticRankTwoThreePair : UnramifiedSatakePair where
  primaryRank := 2
  partnerRank := 3
  residueNorm := 5
  primarySatake := fun i => (((i.1 + 3 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) * Complex.I) / (5 : ℕ)
  partnerSatake := fun j => (((j.1 + 1 : ℕ) : ℂ) + ((2 : ℕ) : ℂ) * Complex.I) / (5 : ℕ)
  spectralParam := (2 : ℂ) + Complex.I / 3
/-- Second positive ground `UnramifiedSatakePair`: `GL_3 × GL_4` at `q = 7`, `s = 5/2 - i/2`. -/
def septicRankThreeFourPair : UnramifiedSatakePair where
  primaryRank := 3
  partnerRank := 4
  residueNorm := 7
  primarySatake := fun i => (((i.1 + 1 : ℕ) : ℂ) + ((3 : ℕ) : ℂ) * Complex.I) / (6 : ℕ)
  partnerSatake := fun j => (((j.1 + 2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) * Complex.I) / (7 : ℕ)
  spectralParam := (5 / 2 : ℂ) - Complex.I / 2
/-- Third positive ground `UnramifiedSatakePair`: `GL_4 × GL_2` at `q = 11`, `s = 3 + i`. -/
def undecadicRankFourTwoPair : UnramifiedSatakePair where
  primaryRank := 4
  partnerRank := 2
  residueNorm := 11
  primarySatake := fun i => (((i.1 + 2 : ℕ) : ℂ) + ((2 : ℕ) : ℂ) * Complex.I) / (8 : ℕ)
  partnerSatake := fun j => (((j.1 + 4 : ℕ) : ℂ) - ((3 : ℕ) : ℂ) * Complex.I) / (9 : ℕ)
  spectralParam := (3 : ℂ) + Complex.I
/-- First negative ground `UnramifiedSatakePair`: degenerate `q = 1` configuration. -/
def unitNormDegenerateSatakePair : UnramifiedSatakePair where
  primaryRank := 2
  partnerRank := 3
  residueNorm := 1
  primarySatake := fun i => if i.1 = 0 then 1 else -1
  partnerSatake := fun j => if j.1 = 0 then 1 else if j.1 = 1 then Complex.I else -1
  spectralParam := 2
/-- Second negative ground `UnramifiedSatakePair`: nondegenerate `GL_2 × GL_3` pair at `q = 2`
and `s = 3/2 > 1` breaching the open Satake polydisk (`4 * 2^{-3/2} > 1`). -/
def supercriticalPolydiskSatakePair : UnramifiedSatakePair where
  primaryRank := 2
  partnerRank := 3
  residueNorm := 2
  primarySatake := fun i => if i.1 = 0 then 2 else 1
  partnerSatake := fun j => if j.1 = 0 then 2 else if j.1 = 1 then 1 else -1
  spectralParam := (3 / 2 : ℂ)
/-- Ground verification for `quinticRankTwoThreePair`: admissibility, degree `6`, and
nonvanishing exponential Euler factor. -/
theorem quinticRankTwoThreePair_convergent : IsConvergentSatakePair quinticRankTwoThreePair ∧
      (satakePairEulerPoly quinticRankTwoThreePair).degree = 6 ∧
      Complex.exp (satakePairLogSeries quinticRankTwoThreePair) =
        satakePairEulerFactor quinticRankTwoThreePair ∧
      satakePairEulerFactor quinticRankTwoThreePair ≠ 0 := by
  have hbα := fun i : Fin quinticRankTwoThreePair.primaryRank =>
    natComplexAddDiv_ne_zero_and_norm_le_one (i.1 + 3) 1 5 (by omega)
      (by
        have hi : i.1 < 2 := i.2
        omega)
  have hbβ := fun j : Fin quinticRankTwoThreePair.partnerRank =>
    natComplexAddDiv_ne_zero_and_norm_le_one (j.1 + 1) 2 5 (by omega)
      (by
        have hj : j.1 < 3 := j.2
        omega)
  have hconv : IsConvergentSatakePair quinticRankTwoThreePair :=
    ⟨⟨by decide, by decide, by decide, fun i => (hbα i).1, fun j => (hbβ j).1⟩,
      by simp [quinticRankTwoThreePair], polydisk_of_tempered_half_plane 5 (by decide) _ _ _
        (by simp [quinticRankTwoThreePair]) (fun i => (hbα i).2) (fun j => (hbβ j).2)⟩
  have hmain := satakePair_degree_and_exp_logSeries quinticRankTwoThreePair hconv
  exact ⟨hconv, hmain.1, hmain.2.2.1, hmain.2.2.2⟩
/-- Ground verification for `septicRankThreeFourPair`: admissibility, degree `12`, and
nonvanishing exponential Euler factor. -/
theorem septicRankThreeFourPair_convergent : IsConvergentSatakePair septicRankThreeFourPair ∧
      (satakePairEulerPoly septicRankThreeFourPair).degree = 12 ∧
      Complex.exp (satakePairLogSeries septicRankThreeFourPair) =
        satakePairEulerFactor septicRankThreeFourPair ∧
      satakePairEulerFactor septicRankThreeFourPair ≠ 0 := by
  have hbα := fun i : Fin septicRankThreeFourPair.primaryRank =>
    natComplexAddDiv_ne_zero_and_norm_le_one (i.1 + 1) 3 6 (by omega)
      (by
        have hi : i.1 < 3 := i.2
        omega)
  have hbβ := fun j : Fin septicRankThreeFourPair.partnerRank =>
    natComplexSubDiv_ne_zero_and_norm_le_one (j.1 + 2) 1 7 (by omega)
      (by
        have hj : j.1 < 4 := j.2
        omega)
  have hre : 1 < septicRankThreeFourPair.spectralParam.re := by
    simp [septicRankThreeFourPair]
    norm_num
  have hconv : IsConvergentSatakePair septicRankThreeFourPair :=
    ⟨⟨by decide, by decide, by decide, fun i => (hbα i).1, fun j => (hbβ j).1⟩, hre,
      polydisk_of_tempered_half_plane 7 (by decide) _ _ _
        (lt_trans zero_lt_one hre) (fun i => (hbα i).2) (fun j => (hbβ j).2)⟩
  have hmain := satakePair_degree_and_exp_logSeries septicRankThreeFourPair hconv
  exact ⟨hconv, hmain.1, hmain.2.2.1, hmain.2.2.2⟩
/-- Ground verification for `undecadicRankFourTwoPair`: admissibility, degree `8`, and
nonvanishing exponential Euler factor. -/
theorem undecadicRankFourTwoPair_convergent : IsConvergentSatakePair undecadicRankFourTwoPair ∧
      (satakePairEulerPoly undecadicRankFourTwoPair).degree = 8 ∧
      Complex.exp (satakePairLogSeries undecadicRankFourTwoPair) =
        satakePairEulerFactor undecadicRankFourTwoPair ∧
      satakePairEulerFactor undecadicRankFourTwoPair ≠ 0 := by
  have hbα := fun i : Fin undecadicRankFourTwoPair.primaryRank =>
    natComplexAddDiv_ne_zero_and_norm_le_one (i.1 + 2) 2 8 (by omega)
      (by
        have hi : i.1 < 4 := i.2
        omega)
  have hbβ := fun j : Fin undecadicRankFourTwoPair.partnerRank =>
    natComplexSubDiv_ne_zero_and_norm_le_one (j.1 + 4) 3 9 (by omega)
      (by
        have hj : j.1 < 2 := j.2
        omega)
  have hconv : IsConvergentSatakePair undecadicRankFourTwoPair :=
    ⟨⟨by decide, by decide, by decide, fun i => (hbα i).1, fun j => (hbβ j).1⟩,
      by simp [undecadicRankFourTwoPair], polydisk_of_tempered_half_plane 11 (by decide) _ _ _
        (by simp [undecadicRankFourTwoPair]) (fun i => (hbα i).2) (fun j => (hbβ j).2)⟩
  have hmain := satakePair_degree_and_exp_logSeries undecadicRankFourTwoPair hconv
  exact ⟨hconv, hmain.1, hmain.2.2.1, hmain.2.2.2⟩
/-- Field-level distinctness across all three positive `UnramifiedSatakePair` producers. -/
theorem satakePair_ground_producers_distinct :
    quinticRankTwoThreePair.primaryRank ≠ septicRankThreeFourPair.primaryRank ∧
      septicRankThreeFourPair.partnerRank ≠ undecadicRankFourTwoPair.partnerRank ∧
      quinticRankTwoThreePair.residueNorm < septicRankThreeFourPair.residueNorm ∧
      quinticRankTwoThreePair.primarySatake ⟨0, by decide⟩ ≠
        quinticRankTwoThreePair.primarySatake ⟨1, by decide⟩ ∧
      quinticRankTwoThreePair.partnerSatake ⟨0, by decide⟩ ≠
        quinticRankTwoThreePair.partnerSatake ⟨1, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp [quinticRankTwoThreePair] at hre
  · intro heq
    have hre := congrArg Complex.re heq
    simp [quinticRankTwoThreePair] at hre
    norm_num at hre
/-- Spectral distinctness, Dirichlet nonvanishing, and negative-producer sharpness. -/
theorem satakePair_negative_producers_sharp :
    quinticRankTwoThreePair.spectralParam ≠ septicRankThreeFourPair.spectralParam ∧
      satakePairDirichletEval quinticRankTwoThreePair ≠ 0 ∧
      ¬ IsConvergentSatakePair unitNormDegenerateSatakePair ∧
      IsNonDegenerateSatakePair supercriticalPolydiskSatakePair ∧
      ¬ IsConvergentSatakePair supercriticalPolydiskSatakePair := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp [quinticRankTwoThreePair, septicRankThreeFourPair] at hre
    norm_num at hre
  · unfold satakePairDirichletEval quinticRankTwoThreePair
    intro h0
    have hn := norm_primePower_cpow_eq_rpow 5 (by decide) ((2 : ℂ) + Complex.I / 3)
    rw [h0, norm_zero] at hn
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) (-((2 : ℂ) + Complex.I / 3).re)]
  · intro hc
    have hq := hc.1.2.2.1
    simp [unitNormDegenerateSatakePair] at hq
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro i
      by_cases hi : i.1 = 0
      · simp [supercriticalPolydiskSatakePair, hi]
      · simp [supercriticalPolydiskSatakePair, hi]
    · intro j
      by_cases hj0 : j.1 = 0
      · simp [supercriticalPolydiskSatakePair, hj0]
      · by_cases hj1 : j.1 = 1
        · simp [supercriticalPolydiskSatakePair, hj1]
        · simp [supercriticalPolydiskSatakePair, hj0, hj1]
  · intro hc
    have h00 := hc.2.2 ⟨0, by decide⟩ ⟨0, by decide⟩
    have hn : ‖supercriticalPolydiskSatakePair.primarySatake ⟨0, by decide⟩ *
        starRingEnd ℂ (supercriticalPolydiskSatakePair.partnerSatake ⟨0, by decide⟩) *
          ((supercriticalPolydiskSatakePair.residueNorm : ℂ) ^
            (-supercriticalPolydiskSatakePair.spectralParam))‖ = 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hre : supercriticalPolydiskSatakePair.spectralParam.re = 3 / 2 := by
        simp [supercriticalPolydiskSatakePair]
      have hnp := norm_primePower_cpow_eq_rpow 2 (by decide)
        supercriticalPolydiskSatakePair.spectralParam
      rw [hre] at hnp
      change ‖(2 : ℂ) * starRingEnd ℂ (2 : ℂ) *
        (((2 : ℕ) : ℂ) ^ (-supercriticalPolydiskSatakePair.spectralParam))‖ = _
      rw [norm_mul, norm_mul, Complex.norm_conj, hnp]
      norm_num
    rw [hn] at h00
    have hsq : (1 : ℝ) < (4 * (2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 / 2 : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = (-3 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (-(3 / 2 : ℝ)) by positivity]

/-! ### 7. Multi-Place `IsobaricRankinPacket` Structure and Finite-Packet Domination -/
/-- Pure-data finite packet of unramified places tracking two Satake families at `abscissa`. -/
@[scoped ext]
structure IsobaricRankinPacket where
  /-- Number of unramified local places in the packet. -/
  placeCount : ℕ
  /-- Rank `m` of the first general linear representation `π₁`. -/
  firstRank : ℕ
  /-- Rank `n` of the second general linear representation `π₂`. -/
  secondRank : ℕ
  /-- Residue norm `q(w)` at each tracked place `w : Fin placeCount`. -/
  placeNorm : Fin placeCount → ℕ
  /-- Satake parameters `α(w) : Fin firstRank → ℂ` of `π₁` at place `w`. -/
  firstSatake : Fin placeCount → Fin firstRank → ℂ
  /-- Satake parameters `β(w) : Fin secondRank → ℂ` of `π₂` at place `w`. -/
  secondSatake : Fin placeCount → Fin secondRank → ℂ
  /-- Real evaluation abscissa `σ` in the convergence half-plane. -/
  abscissa : ℝ
/-- Scoped inhabited instance for `IsobaricRankinPacket`. -/
scoped instance instInhabitedIsobaricRankinPacket : Inhabited IsobaricRankinPacket :=
  ⟨{ placeCount := 2
     firstRank := 3
     secondRank := 4
     placeNorm := fun w => 2 * w.1 + 3
     firstSatake := fun w i => (((w.1 + i.1 + 1 : ℕ) : ℂ) + Complex.I) / 10
     secondSatake := fun w j => (((w.1 + j.1 + 2 : ℕ) : ℂ) - Complex.I) / 10
     abscissa := 2 }⟩
/-- Structural nondegeneracy predicate on `IsobaricRankinPacket`. -/
def IsNonDegenerateRankinPacket (K : IsobaricRankinPacket) : Prop :=
  2 ≤ K.placeCount ∧ 2 ≤ K.firstRank ∧ 2 ≤ K.secondRank ∧
    (∀ w, 2 ≤ K.placeNorm w) ∧ StrictMono K.placeNorm
/-- Analytic admissibility predicate on `IsobaricRankinPacket`. -/
def IsAdmissibleRankinPacket (K : IsobaricRankinPacket) : Prop :=
  IsNonDegenerateRankinPacket K ∧ 1 < K.abscissa ∧
    (∀ w i, K.firstSatake w i ≠ 0) ∧ (∀ w j, K.secondSatake w j ≠ 0) ∧
    ∀ w i j, ‖K.firstSatake w i‖ * ‖K.secondSatake w j‖ * ((K.placeNorm w : ℝ) ^ (-K.abscissa)) < 1
/-- Finite-packet cross-Rankin first-power sum across `w : Fin K.placeCount`. -/
def packetFirstPowerCrossSum (K : IsobaricRankinPacket) : ℝ :=
  ∑ w : Fin K.placeCount,
    ‖satakePowerTrace (K.firstSatake w) 1 * starRingEnd ℂ (satakePowerTrace (K.secondSatake w) 1)‖ *
      ((K.placeNorm w : ℝ) ^ (-K.abscissa))
/-- Finite-packet primary self-Rankin first-power sum across `w : Fin K.placeCount`. -/
def packetFirstPowerPrimarySum (K : IsobaricRankinPacket) : ℝ :=
  ∑ w : Fin K.placeCount,
    ‖satakePowerTrace (K.firstSatake w) 1‖ ^ 2 * ((K.placeNorm w : ℝ) ^ (-K.abscissa))
/-- Finite-packet partner self-Rankin first-power sum across `w : Fin K.placeCount`. -/
def packetFirstPowerPartnerSum (K : IsobaricRankinPacket) : ℝ :=
  ∑ w : Fin K.placeCount,
    ‖satakePowerTrace (K.secondSatake w) 1‖ ^ 2 * ((K.placeNorm w : ℝ) ^ (-K.abscissa))
/-- Finite-packet Cauchy–Schwarz domination and local Euler nonvanishing on admissible packets. -/
theorem packet_cauchy_schwarz
    (K : IsobaricRankinPacket) (hK : IsAdmissibleRankinPacket K) :
    packetFirstPowerCrossSum K ^ 2 ≤
        packetFirstPowerPrimarySum K * packetFirstPowerPartnerSum K ∧
      ∀ w : Fin K.placeCount, localRankinEulerFactor (K.firstSatake w) (K.secondSatake w)
          ((K.placeNorm w : ℂ) ^ (-(K.abscissa : ℂ))) ≠ 0 := by
  refine ⟨?_, fun w => ?_⟩
  · let f : Fin K.placeCount → ℝ := fun w =>
      ‖satakePowerTrace (K.firstSatake w) 1‖ * ((K.placeNorm w : ℝ) ^ (-(K.abscissa / 2)))
    let g : Fin K.placeCount → ℝ := fun w =>
      ‖satakePowerTrace (K.secondSatake w) 1‖ * ((K.placeNorm w : ℝ) ^ (-(K.abscissa / 2)))
    have hrpow_sq : ∀ w : Fin K.placeCount,
        ((K.placeNorm w : ℝ) ^ (-(K.abscissa / 2))) ^ 2 = (K.placeNorm w : ℝ) ^ (-K.abscissa) := by
      intro w
      have hqpos : (0 : ℝ) < (K.placeNorm w : ℝ) := by
        have h2 : (2 : ℝ) ≤ (K.placeNorm w : ℝ) := Nat.ofNat_le_cast.mpr (hK.1.2.2.2.1 w)
        linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hqpos)]
      ring_nf
    have hlhs : packetFirstPowerCrossSum K = ∑ w : Fin K.placeCount, f w * g w := by
      unfold packetFirstPowerCrossSum
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [f, g]
      rw [norm_mul, Complex.norm_conj, ← hrpow_sq w]
      ring
    have hrhs1 : (∑ w : Fin K.placeCount, f w ^ 2) = packetFirstPowerPrimarySum K := by
      unfold packetFirstPowerPrimarySum
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [f]
      rw [mul_pow, hrpow_sq w]
    have hrhs2 : (∑ w : Fin K.placeCount, g w ^ 2) = packetFirstPowerPartnerSum K := by
      unfold packetFirstPowerPartnerSum
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp [g]
      rw [mul_pow, hrpow_sq w]
    rw [hlhs, ← hrhs1, ← hrhs2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  · have hbd : ∀ i j, ‖K.firstSatake w i‖ * ‖K.secondSatake w j‖ *
        (K.placeNorm w : ℝ) ^ (-(K.abscissa : ℂ).re) < 1 := by simpa using hK.2.2.2.2 w
    exact (exp_localRankinLogSeries_cpow_eq_eulerFactor
      (K.placeNorm w) (hK.1.2.2.2.1 w) (K.firstSatake w) (K.secondSatake w)
      (K.abscissa : ℂ) hbd).2.2.2
/-- First positive ground `IsobaricRankinPacket`: `2` places, ranks `(3, 4)`, `σ = 5/2`. -/
def twoPlaceRankThreeFourPacket : IsobaricRankinPacket where
  placeCount := 2
  firstRank := 3
  secondRank := 4
  placeNorm := fun w => w.1 + 2
  firstSatake := fun w i => (((w.1 + 1 : ℕ) : ℂ) + ((i.1 + 1 : ℕ) : ℂ) * Complex.I) / (6 : ℕ)
  secondSatake := fun w j => (((w.1 + 2 : ℕ) : ℂ) - ((j.1 + 1 : ℕ) : ℂ) * Complex.I) / (7 : ℕ)
  abscissa := 5 / 2
/-- Second positive ground `IsobaricRankinPacket`: `3` places, ranks `(2, 5)`, `σ = 7/2`. -/
def threePlaceRankTwoFivePacket : IsobaricRankinPacket where
  placeCount := 3
  firstRank := 2
  secondRank := 5
  placeNorm := fun w => 2 * w.1 + 3
  firstSatake := fun w i => (((w.1 + 2 : ℕ) : ℂ) + ((i.1 + 1 : ℕ) : ℂ) * Complex.I) / (8 : ℕ)
  secondSatake := fun w j => (((w.1 + 1 : ℕ) : ℂ) + ((j.1 + 1 : ℕ) : ℂ) * Complex.I) / (10 : ℕ)
  abscissa := 7 / 2
/-- Third positive ground `IsobaricRankinPacket`: `4` places, ranks `(5, 3)`, `σ = 9/2`. -/
def fourPlaceRankFiveThreePacket : IsobaricRankinPacket where
  placeCount := 4
  firstRank := 5
  secondRank := 3
  placeNorm := fun w => 2 * w.1 + 5
  firstSatake := fun w i => (((w.1 + 1 : ℕ) : ℂ) + ((i.1 + 1 : ℕ) : ℂ) * Complex.I) / (12 : ℕ)
  secondSatake := fun w j => (((w.1 + 2 : ℕ) : ℂ) - ((j.1 + 1 : ℕ) : ℂ) * Complex.I) / (12 : ℕ)
  abscissa := 9 / 2
/-- Negative ground `IsobaricRankinPacket` on the boundary line `σ = 1`. -/
def criticalLineRankinPacket : IsobaricRankinPacket where
  placeCount := 2
  firstRank := 3
  secondRank := 4
  placeNorm := fun w => w.1 + 2
  firstSatake := twoPlaceRankThreeFourPacket.firstSatake
  secondSatake := twoPlaceRankThreeFourPacket.secondSatake
  abscissa := 1
private theorem IsobaricRankinPacket.admissible_of_unit_satake (K : IsobaricRankinPacket)
    (hnd : IsNonDegenerateRankinPacket K) (hab : 1 < K.abscissa)
    (hb1 : ∀ w i, K.firstSatake w i ≠ 0 ∧ ‖K.firstSatake w i‖ ≤ 1)
    (hb2 : ∀ w j, K.secondSatake w j ≠ 0 ∧ ‖K.secondSatake w j‖ ≤ 1) :
    IsAdmissibleRankinPacket K := by
  refine ⟨hnd, hab, fun w i => (hb1 w i).1, fun w j => (hb2 w j).1, fun w i j => ?_⟩
  have hdisk := polydisk_of_tempered_half_plane (K.placeNorm w) (hnd.2.2.2.1 w)
    (K.firstSatake w) (K.secondSatake w) (K.abscissa : ℂ)
    (by simpa using lt_trans zero_lt_one hab)
    (fun i' => (hb1 w i').2) (fun j' => (hb2 w j').2) i j
  rw [norm_mul, norm_mul, Complex.norm_conj,
    norm_primePower_cpow_eq_rpow _ (hnd.2.2.2.1 w)] at hdisk
  simpa using hdisk
/-- Admissibility and finite-packet Cauchy–Schwarz verification for all three positive
`IsobaricRankinPacket` ground producers. -/
theorem rankinPacket_positive_producers_admissible :
    IsAdmissibleRankinPacket twoPlaceRankThreeFourPacket ∧
      IsAdmissibleRankinPacket threePlaceRankTwoFivePacket ∧
      IsAdmissibleRankinPacket fourPlaceRankFiveThreePacket ∧
      (packetFirstPowerCrossSum twoPlaceRankThreeFourPacket) ^ 2 ≤
        packetFirstPowerPrimarySum twoPlaceRankThreeFourPacket *
          packetFirstPowerPartnerSum twoPlaceRankThreeFourPacket := by
  have hadm1 : IsAdmissibleRankinPacket twoPlaceRankThreeFourPacket := by
    refine twoPlaceRankThreeFourPacket.admissible_of_unit_satake
      ⟨by decide, by decide, by decide, fun w => ?_, fun a b hab => ?_⟩
      (by
        simp [twoPlaceRankThreeFourPacket]
        norm_num)
      (fun w i => natComplexAddDiv_ne_zero_and_norm_le_one (w.1 + 1) (i.1 + 1) 6 (by omega)
        (by
          have hw : w.1 < 2 := w.2
          have hi : i.1 < 3 := i.2
          omega))
      (fun w j => natComplexSubDiv_ne_zero_and_norm_le_one (w.1 + 2) (j.1 + 1) 7 (by omega)
        (by
          have hw : w.1 < 2 := w.2
          have hj : j.1 < 4 := j.2
          omega))
    · dsimp [twoPlaceRankThreeFourPacket]
      omega
    · have hab' : a.1 < b.1 := hab
      dsimp [twoPlaceRankThreeFourPacket]
      omega
  have hadm2 : IsAdmissibleRankinPacket threePlaceRankTwoFivePacket := by
    refine threePlaceRankTwoFivePacket.admissible_of_unit_satake
      ⟨by decide, by decide, by decide, fun w => ?_, fun a b hab => ?_⟩
      (by
        simp [threePlaceRankTwoFivePacket]
        norm_num)
      (fun w i => natComplexAddDiv_ne_zero_and_norm_le_one (w.1 + 2) (i.1 + 1) 8 (by omega)
        (by
          have hw : w.1 < 3 := w.2
          have hi : i.1 < 2 := i.2
          omega))
      (fun w j => natComplexAddDiv_ne_zero_and_norm_le_one (w.1 + 1) (j.1 + 1) 10 (by omega)
        (by
          have hw : w.1 < 3 := w.2
          have hj : j.1 < 5 := j.2
          omega))
    · dsimp [threePlaceRankTwoFivePacket]
      omega
    · have hab' : a.1 < b.1 := hab
      dsimp [threePlaceRankTwoFivePacket]
      omega
  have hadm3 : IsAdmissibleRankinPacket fourPlaceRankFiveThreePacket := by
    refine fourPlaceRankFiveThreePacket.admissible_of_unit_satake
      ⟨by decide, by decide, by decide, fun w => ?_, fun a b hab => ?_⟩
      (by
        simp [fourPlaceRankFiveThreePacket]
        norm_num)
      (fun w i => natComplexAddDiv_ne_zero_and_norm_le_one (w.1 + 1) (i.1 + 1) 12 (by omega)
        (by
          have hw : w.1 < 4 := w.2
          have hi : i.1 < 5 := i.2
          omega))
      (fun w j => natComplexSubDiv_ne_zero_and_norm_le_one (w.1 + 2) (j.1 + 1) 12 (by omega)
        (by
          have hw : w.1 < 4 := w.2
          have hj : j.1 < 3 := j.2
          omega))
    · dsimp [fourPlaceRankFiveThreePacket]
      omega
    · have hab' : a.1 < b.1 := hab
      dsimp [fourPlaceRankFiveThreePacket]
      omega
  exact ⟨hadm1, hadm2, hadm3,
    (packet_cauchy_schwarz twoPlaceRankThreeFourPacket hadm1).1⟩
/-- Pairwise structural distinctness across all three positive `IsobaricRankinPacket` producers. -/
theorem rankinPacket_ground_producers_distinct :
    twoPlaceRankThreeFourPacket.placeCount < threePlaceRankTwoFivePacket.placeCount ∧
      threePlaceRankTwoFivePacket.firstRank ≠ fourPlaceRankFiveThreePacket.firstRank ∧
      twoPlaceRankThreeFourPacket.secondRank ≠ threePlaceRankTwoFivePacket.secondRank ∧
      twoPlaceRankThreeFourPacket.placeNorm ⟨0, by decide⟩ <
        threePlaceRankTwoFivePacket.placeNorm ⟨0, by decide⟩ ∧
      twoPlaceRankThreeFourPacket.firstSatake ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
        twoPlaceRankThreeFourPacket.firstSatake ⟨1, by decide⟩ ⟨0, by decide⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro heq
  have hre := congrArg Complex.re heq
  simp [twoPlaceRankThreeFourPacket] at hre
  norm_num at hre
/-- Partner Satake variation, abscissa ordering, and `σ = 1` sharpness of
`criticalLineRankinPacket`. -/
theorem rankinPacket_critical_sharpness :
    twoPlaceRankThreeFourPacket.secondSatake ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
        twoPlaceRankThreeFourPacket.secondSatake ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
      twoPlaceRankThreeFourPacket.abscissa < threePlaceRankTwoFivePacket.abscissa ∧
      IsNonDegenerateRankinPacket criticalLineRankinPacket ∧
      ¬ IsAdmissibleRankinPacket criticalLineRankinPacket := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp [twoPlaceRankThreeFourPacket] at hre
  · simp [twoPlaceRankThreeFourPacket, threePlaceRankTwoFivePacket]
    norm_num
  · refine ⟨by decide, by decide, by decide, fun w => ?_, fun a b hab => ?_⟩
    · dsimp [criticalLineRankinPacket]
      omega
    · have hab' : a.1 < b.1 := hab
      dsimp [criticalLineRankinPacket]
      omega
  · intro hc
    have h1 := hc.2.1
    simp [criticalLineRankinPacket] at h1

end

end Automorphic.UnramifiedRankinProduct
