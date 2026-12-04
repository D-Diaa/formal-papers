module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Rankin–Selberg Euler Factors, Continuation Across `Re(s) ≥ 1`, and Power-Sum Positivity

Local analytic and algebraic foundations for unramified Rankin–Selberg tensor-product Euler factors
on `GL_n × GL_m` under the strict Jacquet–Shalika Satake bound `‖α i‖ < √q` (Jacquet–Shalika,
*Amer. J. Math.* **103**, 1981, 499–558 and 777–815, together with Gelbart–Shahidi, *Analytic
Properties of Automorphic L-Functions*, Ch. I):

* **Contragredient operations and local Rankin–Selberg factors (`conjSatake`, `invSatake`,
  `tensorSatake`, `localRankinDenom`, `localRankinEulerZ`, `localRankinEulerS`)**: Hermitian
  conjugate and algebraic inverse Satake tuples, tempered unitary coincidence, Kronecker tensor
  flattening, symmetry in `(α, β)`, and block-sum multiplicativity in both arguments under
  `Fin.append`.
* **Zero-freeness, pole-freeness, uniform bounds, and holomorphicity across `Re(s) ≥ 1`**: under
  `1 < q`, `∀ i, ‖α i‖ < √q`, and `∀ j, ‖β j‖ < √q`, there exists a positive strip margin `δ > 0`
  on which `‖α i * β j * q ^ (-s)‖ < 1` for `1 - δ < s.re`, ensuring non-vanishing, complex
  differentiability, and uniform two-sided modulus bounds across `1 ≤ s.re` as well as invariance
  under finite sets of unramified places.
* **Newton power-sum logarithmic-exponential series and self-Rankin–Selberg positivity
  (`satakeNewtonPowerSum`, `localRankinEulerZ_eq_exp_tsum_powerSum`,
  `one_le_re_self_localRankinEulerS`)**: additivity under `Fin.append`, tensor multiplicativity,
  Hermitian norm-square positivity, the complex Taylor-series identity expressing
  `localRankinEulerZ` as the exponential of the power-sum series, and real positivity
  `im = 0 ∧ 1 ≤ re` for `L_q(σ, α × conjSatake α)` on `1 ≤ σ`.
* **Concrete unconditional witnesses and the `GL_2` trivial-representation boundary pole**:
  tempered depth-zero parameters (`temperedDepthZeroGL2Satake`), non-tempered exponent-`1/4`
  complementary-series parameters (`complementaryQuarterSatake`), and the boundary sharpness
  counterexample `localRankinDenom_eq_zero_gl2_trivial_rep` at `(√q, (√q)⁻¹)`.

## Main declarations

- `AutomorphicForm.conjSatake`, `AutomorphicForm.invSatake`, `AutomorphicForm.tensorSatake`
- `AutomorphicForm.localRankinDenom`, `AutomorphicForm.localRankinEulerZ`,
  `AutomorphicForm.localRankinEulerS`
- `AutomorphicForm.localRankinEulerZ_comm`, `AutomorphicForm.localRankinDenom_append_left`,
  `AutomorphicForm.localRankinDenom_append_right`, `AutomorphicForm.localRankinEulerZ_append_left`,
  `AutomorphicForm.localRankinEulerZ_append_right`,
  `AutomorphicForm.localRankinEulerS_append_left`, `AutomorphicForm.localRankinEulerS_append_right`
- `AutomorphicForm.exists_re_margin_lt_one`,
  `AutomorphicForm.localRankinDenom_ne_zero_of_jacquetShalika`,
  `AutomorphicForm.localRankinEulerS_ne_zero_of_jacquetShalika`,
  `AutomorphicForm.differentiableAt_localRankinEulerS_of_jacquetShalika`,
  `AutomorphicForm.exists_re_margin_differentiableAt_and_ne_zero`
- `AutomorphicForm.satakeNewtonPowerSum`, `AutomorphicForm.satakeNewtonPowerSum_append`,
  `AutomorphicForm.satakeNewtonPowerSum_mul`,
  `AutomorphicForm.satakeNewtonPowerSum_mul_conjSatake`,
  `AutomorphicForm.localRankinEulerZ_eq_exp_tsum_powerSum`,
  `AutomorphicForm.one_le_re_self_localRankinEulerS`
- `AutomorphicForm.temperedDepthZeroGL2Satake`, `AutomorphicForm.complementaryQuarterSatake`,
  `AutomorphicForm.localRankinGL2TrivialSatake`,
  `AutomorphicForm.localRankinDenom_eq_zero_gl2_trivial_rep`
-/

@[expose] public section

namespace AutomorphicForm

open scoped Topology

/-! ### 1. Contragredient Satake Tuples, Local Rankin–Selberg Factors, and Block Multiplicativity -/

section LocalRankinAlgebra

/-- Coordinatewise complex conjugation of an `m`-tuple of Satake parameters, modeling the
contragredient of a unitary unramified representation. -/
def conjSatake (m : ℕ) (β : Fin m → ℂ) : Fin m → ℂ := fun j ↦ star (β j)

/-- Definitional unfolding of `AutomorphicForm.conjSatake`. -/
theorem conjSatake_def (m : ℕ) (β : Fin m → ℂ) :
    conjSatake m β = fun j ↦ star (β j) := rfl

/-- Coordinate evaluation of `AutomorphicForm.conjSatake`. -/
@[simp, grind =]
theorem conjSatake_apply (m : ℕ) (β : Fin m → ℂ) (j : Fin m) :
    conjSatake m β j = star (β j) := rfl

/-- Coordinatewise algebraic inversion of an `m`-tuple of Satake parameters. -/
noncomputable def invSatake (m : ℕ) (β : Fin m → ℂ) : Fin m → ℂ := fun j ↦ (β j)⁻¹

/-- Definitional unfolding of `AutomorphicForm.invSatake`. -/
theorem invSatake_def (m : ℕ) (β : Fin m → ℂ) :
    invSatake m β = fun j ↦ (β j)⁻¹ := rfl

/-- Coordinate evaluation of `AutomorphicForm.invSatake`. -/
@[simp, grind =]
theorem invSatake_apply (m : ℕ) (β : Fin m → ℂ) (j : Fin m) :
    invSatake m β j = (β j)⁻¹ := rfl

/-- Kronecker tensor product `α ⊗ β : Fin (n * m) → ℂ` of two Satake tuples indexed via
`finProdFinEquiv`. -/
def tensorSatake (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) : Fin (n * m) → ℂ :=
  fun k ↦ α (finProdFinEquiv.symm k).1 * β (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `AutomorphicForm.tensorSatake`. -/
theorem tensorSatake_def (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    tensorSatake n m α β =
      fun k ↦ α (finProdFinEquiv.symm k).1 * β (finProdFinEquiv.symm k).2 := rfl

/-- Evaluation of `AutomorphicForm.tensorSatake` on `finProdFinEquiv (i, j)`. -/
@[simp, grind =]
theorem tensorSatake_apply (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (i : Fin n) (j : Fin m) :
    tensorSatake n m α β (finProdFinEquiv (i, j)) = α i * β j := by
  simp [tensorSatake]

/-- Local Rankin–Selberg polynomial denominator `∏ i, ∏ j, (1 - α i * β j * z)`. -/
def localRankinDenom (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z)

/-- Definitional unfolding of `AutomorphicForm.localRankinDenom`. -/
theorem localRankinDenom_def (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinDenom n m α β z = ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z) := rfl

/-- Formal local Rankin–Selberg Euler factor `(localRankinDenom n m α β z)⁻¹`. -/
noncomputable def localRankinEulerZ (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) : ℂ :=
  (localRankinDenom n m α β z)⁻¹

/-- Definitional unfolding of `AutomorphicForm.localRankinEulerZ`. -/
theorem localRankinEulerZ_def (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEulerZ n m α β z = (localRankinDenom n m α β z)⁻¹ := rfl

/-- Complex-`s` local Rankin–Selberg Euler factor `localRankinEulerZ n m α β ((q : ℂ) ^ (-s))`. -/
noncomputable def localRankinEulerS (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : ℂ :=
  localRankinEulerZ n m α β ((q : ℂ) ^ (-s))

/-- Definitional unfolding of `AutomorphicForm.localRankinEulerS`. -/
theorem localRankinEulerS_def (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinEulerS n m q α β s = localRankinEulerZ n m α β ((q : ℂ) ^ (-s)) := rfl

/-- `AutomorphicForm.conjSatake` is an involution. -/
@[simp]
theorem conjSatake_conjSatake (m : ℕ) (β : Fin m → ℂ) :
    conjSatake m (conjSatake m β) = β := by
  ext j
  simp [conjSatake]

/-- Coordinatewise norm invariance under `AutomorphicForm.conjSatake`. -/
theorem norm_conjSatake_apply (m : ℕ) (β : Fin m → ℂ) (j : Fin m) :
    ‖conjSatake m β j‖ = ‖β j‖ :=
  norm_star (β j)

/-- `AutomorphicForm.conjSatake` commutes with `Fin.append`. -/
theorem conjSatake_append (m₁ m₂ : ℕ) (β₁ : Fin m₁ → ℂ) (β₂ : Fin m₂ → ℂ) :
    conjSatake (m₁ + m₂) (Fin.append β₁ β₂) =
      Fin.append (conjSatake m₁ β₁) (conjSatake m₂ β₂) := by
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [conjSatake]
  · simp [conjSatake]

/-- `AutomorphicForm.invSatake` is an involution on `ℂ`. -/
@[simp]
theorem invSatake_invSatake (m : ℕ) (β : Fin m → ℂ) :
    invSatake m (invSatake m β) = β := by
  ext j
  simp [invSatake]

/-- `AutomorphicForm.invSatake` commutes with `Fin.append`. -/
theorem invSatake_append (m₁ m₂ : ℕ) (β₁ : Fin m₁ → ℂ) (β₂ : Fin m₂ → ℂ) :
    invSatake (m₁ + m₂) (Fin.append β₁ β₂) =
      Fin.append (invSatake m₁ β₁) (invSatake m₂ β₂) := by
  ext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [invSatake]
  · simp [invSatake]

/-- For tempered Satake parameters (`‖β j‖ = 1` for all `j`), the Hermitian contragredient
`conjSatake` coincides with the algebraic inverse `invSatake`. -/
theorem conjSatake_eq_invSatake_of_norm_eq_one {m : ℕ} {β : Fin m → ℂ}
    (hβ : ∀ j : Fin m, ‖β j‖ = 1) :
    conjSatake m β = invSatake m β := by
  ext j
  have hj0 : β j ≠ 0 := by
    intro h0
    have hnorm := hβ j
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hj0
  rw [conjSatake_apply, invSatake_apply, mul_inv_cancel₀ hj0, RCLike.star_def, RCLike.mul_conj,
    hβ j]
  norm_num

/-- Empty left rank normalization for `AutomorphicForm.localRankinDenom`. -/
@[simp]
theorem localRankinDenom_zero_left (m : ℕ) (α : Fin 0 → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinDenom 0 m α β z = 1 := by
  simp [localRankinDenom]

/-- Empty right rank normalization for `AutomorphicForm.localRankinDenom`. -/
@[simp]
theorem localRankinDenom_zero_right (n : ℕ) (α : Fin n → ℂ) (β : Fin 0 → ℂ) (z : ℂ) :
    localRankinDenom n 0 α β z = 1 := by
  simp [localRankinDenom]

/-- Constant-term normalization `localRankinDenom n m α β 0 = 1`. -/
@[simp]
theorem localRankinDenom_at_zero (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinDenom n m α β 0 = 1 := by
  simp [localRankinDenom]

/-- Rank-`(1, 1)` evaluation of `AutomorphicForm.localRankinDenom`. -/
@[simp]
theorem localRankinDenom_one_one (α β : Fin 1 → ℂ) (z : ℂ) :
    localRankinDenom 1 1 α β z = 1 - α 0 * β 0 * z := by
  simp [localRankinDenom]

/-- Empty left rank normalization for `AutomorphicForm.localRankinEulerZ`. -/
@[simp]
theorem localRankinEulerZ_zero_left (m : ℕ) (α : Fin 0 → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEulerZ 0 m α β z = 1 := by
  simp [localRankinEulerZ]

/-- Empty right rank normalization for `AutomorphicForm.localRankinEulerZ`. -/
@[simp]
theorem localRankinEulerZ_zero_right (n : ℕ) (α : Fin n → ℂ) (β : Fin 0 → ℂ) (z : ℂ) :
    localRankinEulerZ n 0 α β z = 1 := by
  simp [localRankinEulerZ]

/-- Constant-term normalization `localRankinEulerZ n m α β 0 = 1`. -/
@[simp]
theorem localRankinEulerZ_at_zero (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinEulerZ n m α β 0 = 1 := by
  simp [localRankinEulerZ]

/-- Rank-`(1, 1)` evaluation of `AutomorphicForm.localRankinEulerZ`. -/
@[simp]
theorem localRankinEulerZ_one_one (α β : Fin 1 → ℂ) (z : ℂ) :
    localRankinEulerZ 1 1 α β z = (1 - α 0 * β 0 * z)⁻¹ := by
  simp [localRankinEulerZ]

/-- Empty left rank normalization for `AutomorphicForm.localRankinEulerS`. -/
@[simp]
theorem localRankinEulerS_zero_left (m : ℕ) (q : ℝ) (α : Fin 0 → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinEulerS 0 m q α β s = 1 := by
  simp [localRankinEulerS]

/-- Empty right rank normalization for `AutomorphicForm.localRankinEulerS`. -/
@[simp]
theorem localRankinEulerS_zero_right (n : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin 0 → ℂ) (s : ℂ) :
    localRankinEulerS n 0 q α β s = 1 := by
  simp [localRankinEulerS]

/-- Complex conjugation of `AutomorphicForm.localRankinDenom` acts via `conjSatake` on both tuples
and `star` on `z`. -/
theorem star_localRankinDenom (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    star (localRankinDenom n m α β z) =
      localRankinDenom n m (conjSatake n α) (conjSatake m β) (star z) := by
  simp only [localRankinDenom, RCLike.star_def, map_prod, map_sub, map_one, map_mul,
    conjSatake_apply]

/-- Complex conjugation of `AutomorphicForm.localRankinEulerZ` acts via `conjSatake` on both tuples
and `star` on `z`. -/
theorem star_localRankinEulerZ (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    star (localRankinEulerZ n m α β z) =
      localRankinEulerZ n m (conjSatake n α) (conjSatake m β) (star z) := by
  rw [localRankinEulerZ, localRankinEulerZ, ← star_localRankinDenom, RCLike.star_def, map_inv₀]

/-- Flattening `localRankinDenom n m α β z` into a standard degree-`n * m` factor via
`tensorSatake`. -/
theorem localRankinDenom_eq_tensorSatake (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinDenom n m α β z = localRankinDenom (n * m) 1 (tensorSatake n m α β) ![1] z := by
  rw [localRankinDenom, localRankinDenom]
  simp only [Fin.prod_univ_one, Matrix.cons_val_fin_one, mul_one]
  rw [← Fintype.prod_prod_type']
  refine Fintype.prod_equiv finProdFinEquiv _ _ (fun p ↦ ?_)
  rw [tensorSatake_apply]

/-- Flattening `localRankinEulerZ n m α β z` into a standard degree-`n * m` factor via
`tensorSatake`. -/
theorem localRankinEulerZ_eq_tensorSatake (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEulerZ n m α β z = localRankinEulerZ (n * m) 1 (tensorSatake n m α β) ![1] z := by
  rw [localRankinEulerZ, localRankinEulerZ, localRankinDenom_eq_tensorSatake]

/-- Symmetry of the local Rankin–Selberg denominator under swapping `(n, α)` and `(m, β)`. -/
theorem localRankinDenom_comm (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinDenom n m α β z = localRankinDenom m n β α z := by
  rw [localRankinDenom, localRankinDenom, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- Symmetry of the formal local Rankin–Selberg Euler factor under swapping `(n, α)` and
`(m, β)`. -/
theorem localRankinEulerZ_comm (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    localRankinEulerZ n m α β z = localRankinEulerZ m n β α z := by
  rw [localRankinEulerZ, localRankinEulerZ, localRankinDenom_comm]

/-- Symmetry of the complex-`s` local Rankin–Selberg Euler factor under swapping `(n, α)` and
`(m, β)`. -/
theorem localRankinEulerS_comm (n m : ℕ) (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinEulerS n m q α β s = localRankinEulerS m n q β α s := by
  rw [localRankinEulerS, localRankinEulerS, localRankinEulerZ_comm]

/-- Left block-sum multiplicativity of `AutomorphicForm.localRankinDenom` under `Fin.append`. -/
theorem localRankinDenom_append_left (n₁ n₂ m : ℕ) (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ)
    (β : Fin m → ℂ) (z : ℂ) :
    localRankinDenom (n₁ + n₂) m (Fin.append α₁ α₂) β z =
      localRankinDenom n₁ m α₁ β z * localRankinDenom n₂ m α₂ β z := by
  simp only [localRankinDenom, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Right block-sum multiplicativity of `AutomorphicForm.localRankinDenom` under `Fin.append`. -/
theorem localRankinDenom_append_right (n m₁ m₂ : ℕ) (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ)
    (β₂ : Fin m₂ → ℂ) (z : ℂ) :
    localRankinDenom n (m₁ + m₂) α (Fin.append β₁ β₂) z =
      localRankinDenom n m₁ α β₁ z * localRankinDenom n m₂ α β₂ z := by
  rw [localRankinDenom_comm, localRankinDenom_append_left, localRankinDenom_comm m₁ n,
    localRankinDenom_comm m₂ n]

/-- Left block-sum multiplicativity of `AutomorphicForm.localRankinEulerZ` under `Fin.append`. -/
theorem localRankinEulerZ_append_left (n₁ n₂ m : ℕ) (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ)
    (β : Fin m → ℂ) (z : ℂ) :
    localRankinEulerZ (n₁ + n₂) m (Fin.append α₁ α₂) β z =
      localRankinEulerZ n₁ m α₁ β z * localRankinEulerZ n₂ m α₂ β z := by
  rw [localRankinEulerZ, localRankinDenom_append_left, mul_inv, ← localRankinEulerZ,
    ← localRankinEulerZ]

/-- Right block-sum multiplicativity of `AutomorphicForm.localRankinEulerZ` under `Fin.append`. -/
theorem localRankinEulerZ_append_right (n m₁ m₂ : ℕ) (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ)
    (β₂ : Fin m₂ → ℂ) (z : ℂ) :
    localRankinEulerZ n (m₁ + m₂) α (Fin.append β₁ β₂) z =
      localRankinEulerZ n m₁ α β₁ z * localRankinEulerZ n m₂ α β₂ z := by
  rw [localRankinEulerZ, localRankinDenom_append_right, mul_inv, ← localRankinEulerZ,
    ← localRankinEulerZ]

/-- Left block-sum multiplicativity of `AutomorphicForm.localRankinEulerS` under `Fin.append`. -/
theorem localRankinEulerS_append_left (n₁ n₂ m : ℕ) (q : ℝ) (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ)
    (β : Fin m → ℂ) (s : ℂ) :
    localRankinEulerS (n₁ + n₂) m q (Fin.append α₁ α₂) β s =
      localRankinEulerS n₁ m q α₁ β s * localRankinEulerS n₂ m q α₂ β s :=
  localRankinEulerZ_append_left n₁ n₂ m α₁ α₂ β ((q : ℂ) ^ (-s))

/-- Right block-sum multiplicativity of `AutomorphicForm.localRankinEulerS` under `Fin.append`. -/
theorem localRankinEulerS_append_right (n m₁ m₂ : ℕ) (q : ℝ) (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ)
    (β₂ : Fin m₂ → ℂ) (s : ℂ) :
    localRankinEulerS n (m₁ + m₂) q α (Fin.append β₁ β₂) s =
      localRankinEulerS n m₁ q α β₁ s * localRankinEulerS n m₂ q α β₂ s :=
  localRankinEulerZ_append_right n m₁ m₂ α β₁ β₂ ((q : ℂ) ^ (-s))

end LocalRankinAlgebra

/-! ### 2. Open-Strip Margin, Zero-Freeness, Bounds, and Holomorphicity Across `Re(s) ≥ 1` -/

section JacquetShalikaAnalytic

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma one_sub_norm_le_norm_one_sub (w : ℂ) : 1 - ‖w‖ ≤ ‖1 - w‖ := by
  simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) w

private lemma norm_one_sub_le_one_add_norm (w : ℂ) : ‖1 - w‖ ≤ 1 + ‖w‖ := by
  simpa only [norm_one] using norm_sub_le (1 : ℂ) w

private lemma norm_mul_lt_self_of_lt_sqrt {q : ℝ} (hq : 0 ≤ q) {u v : ℂ}
    (hu : ‖u‖ < Real.sqrt q) (hv : ‖v‖ < Real.sqrt q) :
    ‖u‖ * ‖v‖ < q := by
  calc
    ‖u‖ * ‖v‖ < Real.sqrt q * Real.sqrt q :=
      mul_lt_mul'' hu hv (norm_nonneg u) (norm_nonneg v)
    _ = q := Real.mul_self_sqrt hq

/-- Under `1 < q` and the strict Jacquet–Shalika bounds `‖α i‖ < √q` and `‖β j‖ < √q`, there exists
an open strip margin `δ > 0` past `Re(s) = 1` such that `‖α i * β j * q ^ (-s)‖ < 1` for every `s`
with `1 - δ < s.re`. -/
theorem exists_re_margin_lt_one {n m : ℕ} {q : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re → ∀ (i : Fin n) (j : Fin m),
      ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun _ _ i ↦ i.elim0⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun _ _ _ j ↦ j.elim0⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hne : (Finset.univ : Finset (Fin n × Fin m)).Nonempty := by
    refine ⟨(⟨0, hn⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ : Finset (Fin n × Fin m)).sup' hne (fun p ↦ ‖α p.1‖ * ‖β p.2‖)
  have hMq : M < q := by
    rw [Finset.sup'_lt_iff]
    intro p _
    exact norm_mul_lt_self_of_lt_sqrt hq0.le (hα p.1) (hβ p.2)
  let B : ℝ := max M 1
  have hB_one : 1 ≤ B := le_max_right M 1
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_one
  have hBq : B < q := max_lt hMq hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hdiv : Real.log B / Real.log q < 1 :=
    (div_lt_one hlogq).mpr (Real.log_lt_log hB_pos hBq)
  refine ⟨1 - Real.log B / Real.log q, sub_pos.mpr hdiv, fun s hs i j ↦ ?_⟩
  have hs' : Real.log B / Real.log q < s.re := by linarith
  have hlog_lt : Real.log B + Real.log q * (-s.re) < 0 := by
    have hmul : Real.log B < s.re * Real.log q := (div_lt_iff₀ hlogq).mp hs'
    linarith
  have hij_le_B : ‖α i‖ * ‖β j‖ ≤ B :=
    (Finset.le_sup' (fun p : Fin n × Fin m ↦ ‖α p.1‖ * ‖β p.2‖)
      (Finset.mem_univ (i, j))).trans (le_max_left M 1)
  have hcpow : ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  rw [norm_mul, norm_mul, hcpow]
  calc
    ‖α i‖ * ‖β j‖ * q ^ (-s.re) ≤ B * q ^ (-s.re) :=
      mul_le_mul_of_nonneg_right hij_le_B (Real.rpow_nonneg hq0.le (-s.re))
    _ = Real.exp (Real.log B + Real.log q * (-s.re)) := by
      rw [Real.exp_add, Real.exp_log hB_pos, ← Real.rpow_def_of_pos hq0]
    _ < 1 := Real.exp_lt_one_iff.mpr hlog_lt

/-- On the closed half-plane `1 ≤ s.re`, the strict Jacquet–Shalika bounds force every local
eigenvalue product `α i * β j * q ^ (-s)` strictly inside the open unit disk. -/
theorem norm_mul_cpow_neg_lt_one_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) (i : Fin n) (j : Fin m) :
    ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_re_margin_lt_one hq hα hβ
  exact hmargin s (by linarith) i j

/-- Non-vanishing of `localRankinDenom n m α β z` whenever all `‖α i * β j * z‖ < 1`. -/
theorem localRankinDenom_ne_zero_of_norm_lt_one {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {z : ℂ} (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    localRankinDenom n m α β z ≠ 0 := by
  rw [localRankinDenom]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  exact one_sub_ne_zero_of_norm_lt_one (hz i j)

/-- Non-vanishing of `localRankinEulerZ n m α β z` whenever all `‖α i * β j * z‖ < 1`. -/
theorem localRankinEulerZ_ne_zero_of_norm_lt_one {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {z : ℂ} (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    localRankinEulerZ n m α β z ≠ 0 :=
  inv_ne_zero (localRankinDenom_ne_zero_of_norm_lt_one hz)

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ S, f i w) z := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | cons a s ha ih =>
    have hhead : DifferentiableAt ℂ (f a) z := hf a (Finset.mem_cons_self a s)
    have htail : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ s, f i w) z :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hmul : DifferentiableAt ℂ (fun w : ℂ ↦ f a w * ∏ i ∈ s, f i w) z :=
      hhead.mul htail
    simpa only [Finset.prod_cons] using hmul

/-- Two-sided triangle-inequality modulus bounds for `localRankinDenom n m α β z` on the open
unit polydisk `∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem norm_localRankinDenom_bounds_of_norm_lt_one {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {z : ℂ} (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i * β j * z‖)) ≤ ‖localRankinDenom n m α β z‖ ∧
      ‖localRankinDenom n m α β z‖ ≤ ∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i * β j * z‖) := by
  rw [localRankinDenom]
  simp only [norm_prod]
  refine ⟨?_, ?_⟩
  · refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_) fun i _ ↦ ?_
    · exact sub_nonneg.mpr (hz i j).le
    · refine Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (hz i j).le) fun j _ ↦ ?_
      exact one_sub_norm_le_norm_one_sub _
  · refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
      fun i _ ↦ ?_
    refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
    exact norm_one_sub_le_one_add_norm _

/-- Two-sided modulus bounds for `localRankinEulerZ n m α β z` on `∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem norm_localRankinEulerZ_bounds_of_norm_lt_one {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {z : ℂ} (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i * β j * z‖))⁻¹ ≤ ‖localRankinEulerZ n m α β z‖ ∧
      ‖localRankinEulerZ n m α β z‖ ≤ (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i * β j * z‖))⁻¹ := by
  obtain ⟨hlow, hupp⟩ := norm_localRankinDenom_bounds_of_norm_lt_one hz
  have hpos_low : 0 < ∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i * β j * z‖) :=
    Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ sub_pos.mpr (hz i j)
  have hpos_denom : 0 < ‖localRankinDenom n m α β z‖ := hpos_low.trans_le hlow
  rw [localRankinEulerZ, norm_inv]
  exact ⟨inv_anti₀ hpos_denom hupp, inv_anti₀ hpos_low hlow⟩

/-- The polynomial denominator `z ↦ localRankinDenom n m α β z` is entire on `ℂ`. -/
theorem differentiable_localRankinDenom (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) :
    Differentiable ℂ (localRankinDenom n m α β) := by
  intro z
  unfold localRankinDenom
  refine differentiableAt_finset_prod Finset.univ _ fun i _ ↦ ?_
  refine differentiableAt_finset_prod Finset.univ _ fun j _ ↦ ?_
  exact (differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (α i * β j)).mul
    differentiableAt_id)

/-- Complex differentiability of `z ↦ localRankinEulerZ n m α β z` whenever
`∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem differentiableAt_localRankinEulerZ_of_norm_lt_one {n m : ℕ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {z : ℂ} (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    DifferentiableAt ℂ (localRankinEulerZ n m α β) z :=
  ((differentiable_localRankinDenom n m α β z).inv (localRankinDenom_ne_zero_of_norm_lt_one hz))

/-- Under `1 < q` and the strict Jacquet–Shalika bounds `‖α i‖ < √q` and `‖β j‖ < √q`, the local
Rankin–Selberg denominator is non-zero everywhere on `1 ≤ s.re`. -/
theorem localRankinDenom_ne_zero_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinDenom n m α β ((q : ℂ) ^ (-s)) ≠ 0 :=
  localRankinDenom_ne_zero_of_norm_lt_one (norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs)

/-- Under `1 < q` and the strict Jacquet–Shalika bounds `‖α i‖ < √q` and `‖β j‖ < √q`, the local
Rankin–Selberg Euler factor is non-zero everywhere on `1 ≤ s.re`. -/
theorem localRankinEulerS_ne_zero_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    localRankinEulerS n m q α β s ≠ 0 :=
  localRankinEulerZ_ne_zero_of_norm_lt_one (norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs)

private lemma norm_mul_cpow_neg_le_inv_of_one_le_re {q : ℝ} (hq : 1 < q) {u v s : ℂ}
    (hs : 1 ≤ s.re) :
    ‖u * v * (q : ℂ) ^ (-s)‖ ≤ ‖u‖ * ‖v‖ * q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re,
    ← Real.rpow_neg_one q]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)

private lemma one_sub_norm_mul_inv_pos_of_lt_sqrt {q : ℝ} (hq : 1 < q) {u v : ℂ}
    (hu : ‖u‖ < Real.sqrt q) (hv : ‖v‖ < Real.sqrt q) :
    0 < 1 - ‖u‖ * ‖v‖ * q⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hmul : ‖u‖ * ‖v‖ * q⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hq0]
    exact norm_mul_lt_self_of_lt_sqrt hq0.le hu hv
  exact sub_pos.mpr hmul

/-- Uniform upper modulus bound for `localRankinEulerS` across the closed half-plane `1 ≤ s.re`
under the strict Jacquet–Shalika bounds. -/
theorem norm_localRankinEulerS_le_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖localRankinEulerS n m q α β s‖ ≤
      (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * q⁻¹))⁻¹ := by
  have hz := norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs
  have hupp := (norm_localRankinEulerZ_bounds_of_norm_lt_one hz).2
  refine hupp.trans (inv_anti₀ ?_ ?_)
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    exact one_sub_norm_mul_inv_pos_of_lt_sqrt hq (hα i) (hβ j)
  · refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_) fun i _ ↦ ?_
    · exact (one_sub_norm_mul_inv_pos_of_lt_sqrt hq (hα i) (hβ j)).le
    · refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
      · exact (one_sub_norm_mul_inv_pos_of_lt_sqrt hq (hα i) (hβ j)).le
      · exact sub_le_sub_left (norm_mul_cpow_neg_le_inv_of_one_le_re hq hs) 1

/-- Uniform positive lower modulus bound for `localRankinEulerS` across the closed half-plane
`1 ≤ s.re` under the strict Jacquet–Shalika bounds. -/
theorem le_norm_localRankinEulerS_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * q⁻¹))⁻¹ ≤
      ‖localRankinEulerS n m q α β s‖ := by
  have hz := norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs
  have hlow := (norm_localRankinEulerZ_bounds_of_norm_lt_one hz).1
  refine (inv_anti₀ ?_ ?_).trans hlow
  · refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ ?_
    linarith [norm_nonneg (α i * β j * (q : ℂ) ^ (-s))]
  · refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_) fun i _ ↦ ?_
    · linarith [norm_nonneg (α i * β j * (q : ℂ) ^ (-s))]
    · refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
      · linarith [norm_nonneg (α i * β j * (q : ℂ) ^ (-s))]
      · linarith [norm_mul_cpow_neg_le_inv_of_one_le_re (u := α i) (v := β j) hq hs]

/-- For `0 < q`, the complex-`s` local Rankin–Selberg denominator
`s ↦ localRankinDenom n m α β ((q : ℂ) ^ (-s))` is entire on `ℂ`. -/
theorem differentiable_localRankinDenom_cpow (n m : ℕ) {q : ℝ} (hq : 0 < q) (α : Fin n → ℂ)
    (β : Fin m → ℂ) :
    Differentiable ℂ (fun s : ℂ ↦ localRankinDenom n m α β ((q : ℂ) ^ (-s))) := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hcpow : Differentiable ℂ (fun s : ℂ ↦ (q : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl hq_ne)
  exact (differentiable_localRankinDenom n m α β).comp hcpow

/-- Complex differentiability of `localRankinEulerS` at any `s` where `0 < q` and all
`‖α i * β j * q ^ (-s)‖ < 1`. -/
theorem differentiableAt_localRankinEulerS_of_norm_lt_one {n m : ℕ} {q : ℝ} (hq : 0 < q)
    {α : Fin n → ℂ} {β : Fin m → ℂ} {s : ℂ}
    (hs : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    DifferentiableAt ℂ (localRankinEulerS n m q α β) s := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (q : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hq_ne)
  exact (differentiableAt_localRankinEulerZ_of_norm_lt_one hs).comp s hcpow

/-- Holomorphicity of `localRankinEulerS n m q α β` at every `s : ℂ` with `1 ≤ s.re` under `1 < q`
and the strict Jacquet–Shalika bounds `‖α i‖ < √q` and `‖β j‖ < √q`. -/
theorem differentiableAt_localRankinEulerS_of_jacquetShalika {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (localRankinEulerS n m q α β) s :=
  differentiableAt_localRankinEulerS_of_norm_lt_one (zero_lt_one.trans hq)
    (norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs)

/-- Open-strip holomorphic continuation and zero-freeness past `Re(s) = 1`: under `1 < q` and the
strict Jacquet–Shalika bounds, there exists `δ > 0` such that `localRankinEulerS n m q α β` is
both complex-differentiable and non-zero at every `s : ℂ` with `1 - δ < s.re`. -/
theorem exists_re_margin_differentiableAt_and_ne_zero {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, 1 - δ < s.re →
      DifferentiableAt ℂ (localRankinEulerS n m q α β) s ∧
        localRankinEulerS n m q α β s ≠ 0 := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_re_margin_lt_one hq hα hβ
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hlt := hmargin s hs
  exact ⟨differentiableAt_localRankinEulerS_of_norm_lt_one (zero_lt_one.trans hq) hlt,
    localRankinEulerZ_ne_zero_of_norm_lt_one hlt⟩

/-- Any finite product of local Rankin–Selberg Euler factors satisfying the strict Jacquet–Shalika
bound is non-vanishing across `1 ≤ s.re`, ensuring that inserting or omitting finitely many
unramified places leaves pole orders along `Re(s) ≥ 1` invariant. -/
theorem prod_localRankinEulerS_ne_zero_of_jacquetShalika {ι : Type*} (S : Finset ι)
    (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v) → ℂ) (β : ∀ v, Fin (m v) → ℂ)
    (hq : ∀ v ∈ S, 1 < q v) (hα : ∀ v ∈ S, ∀ i : Fin (n v), ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ S, ∀ j : Fin (m v), ‖β v j‖ < Real.sqrt (q v)) {s : ℂ} (hs : 1 ≤ s.re) :
    (∏ v ∈ S, localRankinEulerS (n v) (m v) (q v) (α v) (β v) s) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v hv ↦
    localRankinEulerS_ne_zero_of_jacquetShalika (hq v hv) (hα v hv) (hβ v hv) hs

/-- Any finite product of local Rankin–Selberg Euler factors satisfying the strict Jacquet–Shalika
bound is complex-differentiable at every `s : ℂ` with `1 ≤ s.re`. -/
theorem differentiableAt_prod_localRankinEulerS_of_jacquetShalika {ι : Type*} (S : Finset ι)
    (n m : ι → ℕ) (q : ι → ℝ) (α : ∀ v, Fin (n v) → ℂ) (β : ∀ v, Fin (m v) → ℂ)
    (hq : ∀ v ∈ S, 1 < q v) (hα : ∀ v ∈ S, ∀ i : Fin (n v), ‖α v i‖ < Real.sqrt (q v))
    (hβ : ∀ v ∈ S, ∀ j : Fin (m v), ‖β v j‖ < Real.sqrt (q v)) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ v ∈ S, localRankinEulerS (n v) (m v) (q v) (α v) (β v) w)
      s :=
  differentiableAt_finset_prod S _ fun v hv ↦
    differentiableAt_localRankinEulerS_of_jacquetShalika (hq v hv) (hα v hv) (hβ v hv) hs

end JacquetShalikaAnalytic

/-! ### 3. Newton Power-Sum Exponential Series and Self-Rankin–Selberg Real Positivity -/

section PowerSumSeries

/-- The `r`-th Newton power sum `∑ i : Fin n, (α i) ^ r` of an `n`-tuple of Satake parameters. -/
def satakeNewtonPowerSum (n : ℕ) (α : Fin n → ℂ) (r : ℕ) : ℂ :=
  ∑ i : Fin n, (α i) ^ r

/-- Definitional unfolding of `AutomorphicForm.satakeNewtonPowerSum`. -/
theorem satakeNewtonPowerSum_def (n : ℕ) (α : Fin n → ℂ) (r : ℕ) :
    satakeNewtonPowerSum n α r = ∑ i : Fin n, (α i) ^ r := rfl

/-- Empty-tuple Newton power sum `satakeNewtonPowerSum 0 α r = 0`. -/
@[simp]
theorem satakeNewtonPowerSum_zero_left (α : Fin 0 → ℂ) (r : ℕ) :
    satakeNewtonPowerSum 0 α r = 0 := by
  simp [satakeNewtonPowerSum]

/-- Zeroth Newton power sum `satakeNewtonPowerSum n α 0 = n`. -/
@[simp]
theorem satakeNewtonPowerSum_zero_right (n : ℕ) (α : Fin n → ℂ) :
    satakeNewtonPowerSum n α 0 = n := by
  simp [satakeNewtonPowerSum]

/-- First Newton power sum `satakeNewtonPowerSum n α 1 = ∑ i, α i` (the Hecke trace). -/
@[simp]
theorem satakeNewtonPowerSum_one_right (n : ℕ) (α : Fin n → ℂ) :
    satakeNewtonPowerSum n α 1 = ∑ i : Fin n, α i := by
  simp [satakeNewtonPowerSum]

/-- Additivity of `AutomorphicForm.satakeNewtonPowerSum` under `Fin.append` (isobaric direct
sums). -/
theorem satakeNewtonPowerSum_append (n₁ n₂ : ℕ) (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (r : ℕ) :
    satakeNewtonPowerSum (n₁ + n₂) (Fin.append α₁ α₂) r =
      satakeNewtonPowerSum n₁ α₁ r + satakeNewtonPowerSum n₂ α₂ r := by
  simp only [satakeNewtonPowerSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Double-sum factorization of `satakeNewtonPowerSum n α r * satakeNewtonPowerSum m β r`. -/
theorem satakeNewtonPowerSum_mul (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (r : ℕ) :
    satakeNewtonPowerSum n α r * satakeNewtonPowerSum m β r =
      ∑ i : Fin n, ∑ j : Fin m, (α i * β j) ^ r := by
  rw [satakeNewtonPowerSum, satakeNewtonPowerSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]

/-- Multiplicativity of `AutomorphicForm.satakeNewtonPowerSum` on `tensorSatake`. -/
theorem satakeNewtonPowerSum_tensorSatake (n m : ℕ) (α : Fin n → ℂ) (β : Fin m → ℂ) (r : ℕ) :
    satakeNewtonPowerSum (n * m) (tensorSatake n m α β) r =
      satakeNewtonPowerSum n α r * satakeNewtonPowerSum m β r := by
  rw [satakeNewtonPowerSum, satakeNewtonPowerSum_mul, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ (fun p ↦ ?_)).symm
  rw [tensorSatake_apply]

/-- Complex conjugation of `AutomorphicForm.satakeNewtonPowerSum` via `conjSatake`. -/
theorem satakeNewtonPowerSum_conjSatake (n : ℕ) (α : Fin n → ℂ) (r : ℕ) :
    satakeNewtonPowerSum n (conjSatake n α) r = star (satakeNewtonPowerSum n α r) := by
  simp only [satakeNewtonPowerSum, conjSatake_apply, RCLike.star_def, map_sum, map_pow]

/-- Hermitian norm-square identity for
`satakeNewtonPowerSum n α r * satakeNewtonPowerSum n (conjSatake n α) r`. -/
theorem satakeNewtonPowerSum_mul_conjSatake (n : ℕ) (α : Fin n → ℂ) (r : ℕ) :
    satakeNewtonPowerSum n α r * satakeNewtonPowerSum n (conjSatake n α) r =
      ((‖satakeNewtonPowerSum n α r‖ ^ 2 : ℝ) : ℂ) := by
  rw [satakeNewtonPowerSum_conjSatake, RCLike.star_def, RCLike.mul_conj]
  norm_cast

/-- Unconditional `HasSum` identity equating the Newton power-sum Taylor series to the finite sum
of `-Complex.log (1 - α i * β j * z)` whenever `∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem hasSum_powerSum_localRankin {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    HasSum
      (fun r : ℕ ↦ satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
        z ^ (r + 1) / ((r + 1 : ℕ) : ℂ))
      (∑ i : Fin n, ∑ j : Fin m, -Complex.log (1 - α i * β j * z)) := by
  have hsum : HasSum
      (fun r : ℕ ↦ ∑ i : Fin n, ∑ j : Fin m,
        (α i * β j * z) ^ (r + 1) / ((r + 1 : ℕ) : ℂ))
      (∑ i : Fin n, ∑ j : Fin m, -Complex.log (1 - α i * β j * z)) := by
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' (hz i j)
  refine hsum.congr_fun fun r ↦ ?_
  rw [satakeNewtonPowerSum_mul, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_pow]

/-- Summability of the Newton power-sum logarithmic series on `∀ i j, ‖α i * β j * z‖ < 1`. -/
theorem summable_powerSum_localRankin {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable (fun r : ℕ ↦ satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
      z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) :=
  (hasSum_powerSum_localRankin hz).summable

/-- **Newton Power-Sum Exponential & Logarithmic Series Identity**: whenever
`∀ i j, ‖α i * β j * z‖ < 1`, the power-sum series is summable and its complex exponential equals
`localRankinEulerZ n m α β z`. -/
theorem localRankinEulerZ_eq_exp_tsum_powerSum {n m : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {z : ℂ}
    (hz : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * z‖ < 1) :
    Summable (fun r : ℕ ↦ satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
      z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) ∧
      localRankinEulerZ n m α β z =
        Complex.exp (∑' r : ℕ, satakeNewtonPowerSum n α (r + 1) *
          satakeNewtonPowerSum m β (r + 1) * z ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) := by
  have hhas := hasSum_powerSum_localRankin hz
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq, Complex.exp_sum]
  have hprod : (∏ i : Fin n, Complex.exp (∑ j : Fin m, -Complex.log (1 - α i * β j * z))) =
      ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * z)⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_neg, Complex.exp_log (one_sub_ne_zero_of_norm_lt_one (hz i j))]
  rw [hprod]
  simp only [localRankinEulerZ, localRankinDenom, Finset.prod_inv_distrib]

/-- Complex-`s` specialization of `localRankinEulerZ_eq_exp_tsum_powerSum` across `1 ≤ s.re` under
the strict Jacquet–Shalika bounds. -/
theorem localRankinEulerS_eq_exp_tsum_powerSum_of_jacquetShalika {n m : ℕ} {q : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q)
    (hβ : ∀ j : Fin m, ‖β j‖ < Real.sqrt q) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable (fun r : ℕ ↦ satakeNewtonPowerSum n α (r + 1) * satakeNewtonPowerSum m β (r + 1) *
      ((q : ℂ) ^ (-s)) ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) ∧
      localRankinEulerS n m q α β s =
        Complex.exp (∑' r : ℕ, satakeNewtonPowerSum n α (r + 1) *
          satakeNewtonPowerSum m β (r + 1) * ((q : ℂ) ^ (-s)) ^ (r + 1) /
          ((r + 1 : ℕ) : ℂ)) :=
  localRankinEulerZ_eq_exp_tsum_powerSum (norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hβ hs)

/-- **Self-Rankin–Selberg Real Positivity**: for `1 < q`, `∀ i, ‖α i‖ < √q`, and real `1 ≤ σ`, the
self-Rankin–Selberg local Euler factor `L_q(σ, α × conjSatake n α)` has zero imaginary part and
real part at least `1`. -/
theorem one_le_re_self_localRankinEulerS {n : ℕ} {q : ℝ} {α : Fin n → ℂ} (hq : 1 < q)
    (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).im = 0 ∧
      1 ≤ (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).re := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα_conj : ∀ j : Fin n, ‖conjSatake n α j‖ < Real.sqrt q := fun j ↦ by
    simpa only [norm_conjSatake_apply] using hα j
  have hσ_re : 1 ≤ (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hσ
  have hz : ∀ (i j : Fin n), ‖α i * conjSatake n α j * (q : ℂ) ^ (-(σ : ℂ))‖ < 1 :=
    norm_mul_cpow_neg_lt_one_of_jacquetShalika hq hα hα_conj hσ_re
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = ((q ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow hq0.le]
  obtain ⟨-, hexp⟩ := localRankinEulerZ_eq_exp_tsum_powerSum hz
  let c : ℕ → ℝ :=
    fun r ↦ ‖satakeNewtonPowerSum n α (r + 1)‖ ^ 2 * (q ^ (-σ)) ^ (r + 1) / ((r + 1 : ℕ) : ℝ)
  have hterm : (fun r : ℕ ↦ satakeNewtonPowerSum n α (r + 1) *
      satakeNewtonPowerSum n (conjSatake n α) (r + 1) *
      ((q : ℂ) ^ (-(σ : ℂ))) ^ (r + 1) / ((r + 1 : ℕ) : ℂ)) = fun r ↦ ((c r : ℝ) : ℂ) := by
    ext r
    rw [satakeNewtonPowerSum_mul_conjSatake, hcpow]
    simp only [c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hc_nonneg : ∀ r : ℕ, 0 ≤ c r := fun r ↦ by
    dsimp only [c]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (Real.rpow_nonneg hq0.le _) _))
      (Nat.cast_nonneg (r + 1))
  have htsum_nonneg : 0 ≤ ∑' r : ℕ, c r := tsum_nonneg hc_nonneg
  have hval : localRankinEulerS n n q α (conjSatake n α) (σ : ℂ) =
      ((Real.exp (∑' r : ℕ, c r) : ℝ) : ℂ) := by
    rw [localRankinEulerS, hexp, hterm, ← Complex.ofReal_tsum, Complex.ofReal_exp]
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Real.one_le_exp htsum_nonneg⟩

/-- Imaginary-part projection of `AutomorphicForm.one_le_re_self_localRankinEulerS`. -/
theorem im_self_localRankinEulerS_eq_zero {n : ℕ} {q : ℝ} {α : Fin n → ℂ} (hq : 1 < q)
    (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).im = 0 :=
  (one_le_re_self_localRankinEulerS hq hα hσ).1

/-- Real-part lower-bound projection of `AutomorphicForm.one_le_re_self_localRankinEulerS`. -/
theorem one_le_re_self_localRankinEulerS_only {n : ℕ} {q : ℝ} {α : Fin n → ℂ} (hq : 1 < q)
    (hα : ∀ i : Fin n, ‖α i‖ < Real.sqrt q) {σ : ℝ} (hσ : 1 ≤ σ) :
    1 ≤ (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).re :=
  (one_le_re_self_localRankinEulerS hq hα hσ).2

end PowerSumSeries

/-! ### 4. Tempered and Complementary-Series Witnesses and the `GL_2` Boundary Counterexample -/

section WitnessesAndSharpness

private lemma one_lt_sqrt_of_one_lt {q : ℝ} (hq : 1 < q) : 1 < Real.sqrt q := by
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hq

/-- Every tempered Satake tuple (`∀ i, ‖α i‖ = 1`) satisfies the strict Jacquet–Shalika bound
`‖α i‖ < √q` for `1 < q`. -/
theorem norm_lt_sqrt_of_norm_eq_one {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ}
    (hα : ∀ i : Fin n, ‖α i‖ = 1) (i : Fin n) :
    ‖α i‖ < Real.sqrt q := by
  rw [hα i]
  exact one_lt_sqrt_of_one_lt hq

/-- Non-vanishing of `localRankinEulerS` across `1 ≤ s.re` for tempered Satake tuples. -/
theorem localRankinEulerS_ne_zero_of_tempered {n m : ℕ} {q : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ = 1) (hβ : ∀ j : Fin m, ‖β j‖ = 1) {s : ℂ}
    (hs : 1 ≤ s.re) :
    localRankinEulerS n m q α β s ≠ 0 :=
  localRankinEulerS_ne_zero_of_jacquetShalika hq (norm_lt_sqrt_of_norm_eq_one hq hα)
    (norm_lt_sqrt_of_norm_eq_one hq hβ) hs

/-- Holomorphicity of `localRankinEulerS` across `1 ≤ s.re` for tempered Satake tuples. -/
theorem differentiableAt_localRankinEulerS_of_tempered {n m : ℕ} {q : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ = 1) (hβ : ∀ j : Fin m, ‖β j‖ = 1)
    {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (localRankinEulerS n m q α β) s :=
  differentiableAt_localRankinEulerS_of_jacquetShalika hq (norm_lt_sqrt_of_norm_eq_one hq hα)
    (norm_lt_sqrt_of_norm_eq_one hq hβ) hs

/-- Real positivity `im = 0 ∧ 1 ≤ re` on `1 ≤ σ` for tempered self-Rankin–Selberg factors. -/
theorem one_le_re_self_localRankinEulerS_of_tempered {n : ℕ} {q : ℝ} {α : Fin n → ℂ} (hq : 1 < q)
    (hα : ∀ i : Fin n, ‖α i‖ = 1) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).im = 0 ∧
      1 ≤ (localRankinEulerS n n q α (conjSatake n α) (σ : ℂ)).re :=
  one_le_re_self_localRankinEulerS hq (norm_lt_sqrt_of_norm_eq_one hq hα) hσ

/-- Concrete traceless determinant-`1` tempered Satake pair `![I, -I]` on `GL_2`. -/
def temperedDepthZeroGL2Satake : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Definitional unfolding of `AutomorphicForm.temperedDepthZeroGL2Satake`. -/
theorem temperedDepthZeroGL2Satake_def :
    temperedDepthZeroGL2Satake = ![Complex.I, -Complex.I] := rfl

/-- Both coordinates of `AutomorphicForm.temperedDepthZeroGL2Satake` have unit modulus `1`. -/
theorem norm_temperedDepthZeroGL2Satake_eq_one (i : Fin 2) :
    ‖temperedDepthZeroGL2Satake i‖ = 1 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [temperedDepthZeroGL2Satake]
  · rw [Fin.eq_zero j]
    simp [temperedDepthZeroGL2Satake]

/-- Exact evaluation `localRankinDenom = 9 / 16` for `temperedDepthZeroGL2Satake` at `q = 2`,
`s = 1` (`z = 2⁻¹`). -/
theorem localRankinDenom_temperedDepthZeroGL2Satake_two :
    localRankinDenom 2 2 temperedDepthZeroGL2Satake (conjSatake 2 temperedDepthZeroGL2Satake)
      ((2 : ℂ)⁻¹) = (9 : ℂ) / 16 := by
  simp only [localRankinDenom, Fin.prod_univ_two, Fin.isValue, temperedDepthZeroGL2Satake,
    conjSatake_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    RCLike.star_def, Complex.conj_I, map_neg, neg_mul, mul_neg, neg_neg, Complex.I_mul_I]
  norm_num

/-- Strict positivity witness `1 < re L_2(1, α_temp × conjSatake α_temp)` (`= 16 / 9`) showing that
the lower bound `1 ≤ re` in `one_le_re_self_localRankinEulerS` is non-constant and genuinely strict
on non-zero Satake tuples. -/
theorem one_lt_re_self_temperedDepthZeroGL2Satake :
    1 < (localRankinEulerS 2 2 2 temperedDepthZeroGL2Satake
      (conjSatake 2 temperedDepthZeroGL2Satake) (1 : ℂ)).re := by
  have hcpow : ((2 : ℝ) : ℂ) ^ (-(1 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [Complex.cpow_neg_one]
    norm_num
  rw [localRankinEulerS, localRankinEulerZ, hcpow,
    localRankinDenom_temperedDepthZeroGL2Satake_two]
  norm_num

/-- Non-tempered unitary complementary-series Satake pair `![q ^ (1 / 4), (q ^ (1 / 4))⁻¹]` on
`GL_2` at exponent `1 / 4`. -/
noncomputable def complementaryQuarterSatake (q : ℝ) : Fin 2 → ℂ :=
  ![((q ^ (1 / 4 : ℝ) : ℝ) : ℂ), (((q ^ (1 / 4 : ℝ) : ℝ) : ℂ))⁻¹]

/-- Definitional unfolding of `AutomorphicForm.complementaryQuarterSatake`. -/
theorem complementaryQuarterSatake_def (q : ℝ) :
    complementaryQuarterSatake q =
      ![((q ^ (1 / 4 : ℝ) : ℝ) : ℂ), (((q ^ (1 / 4 : ℝ) : ℝ) : ℂ))⁻¹] := rfl

/-- Unit-determinant relation `α 0 * α 1 = 1` for `complementaryQuarterSatake q` (`0 < q`). -/
theorem mul_complementaryQuarterSatake {q : ℝ} (hq : 0 < q) :
    complementaryQuarterSatake q 0 * complementaryQuarterSatake q 1 = 1 := by
  have hpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq (1 / 4 : ℝ)
  have hne : ((q ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  simp only [complementaryQuarterSatake, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact mul_inv_cancel₀ hne

/-- For `1 < q`, the first coordinate of `complementaryQuarterSatake q` strictly exceeds `1` in
modulus (`1 < q ^ (1 / 4)`). -/
theorem one_lt_norm_complementaryQuarterSatake_zero {q : ℝ} (hq : 1 < q) :
    1 < ‖complementaryQuarterSatake q 0‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hgt : 1 < q ^ (1 / 4 : ℝ) := Real.one_lt_rpow hq (by norm_num)
  have hpos : 0 ≤ q ^ (1 / 4 : ℝ) := (Real.rpow_pos_of_pos hq0 _).le
  rw [complementaryQuarterSatake, Matrix.cons_val_zero, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  exact hgt

/-- `complementaryQuarterSatake q` (`1 < q`) is genuinely non-tempered (`¬ ∀ i, ‖α i‖ = 1`). -/
theorem not_forall_norm_complementaryQuarterSatake_eq_one {q : ℝ} (hq : 1 < q) :
    ¬ ∀ i : Fin 2, ‖complementaryQuarterSatake q i‖ = 1 := by
  intro hall
  have h1 := one_lt_norm_complementaryQuarterSatake_zero hq
  rw [hall 0] at h1
  exact lt_irrefl 1 h1

/-- Both coordinates of the non-tempered complementary-series pair `complementaryQuarterSatake q`
(`1 < q`) satisfy the strict Jacquet–Shalika bound `< √q`. -/
theorem norm_complementaryQuarterSatake_lt_sqrt {q : ℝ} (hq : 1 < q) (i : Fin 2) :
    ‖complementaryQuarterSatake q i‖ < Real.sqrt q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpos : 0 < q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq0 (1 / 4 : ℝ)
  have hlt_sqrt : q ^ (1 / 4 : ℝ) < Real.sqrt q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by norm_num)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [complementaryQuarterSatake, Matrix.cons_val_zero, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact hlt_sqrt
  · rw [Fin.eq_zero j]
    change ‖complementaryQuarterSatake q 1‖ < Real.sqrt q
    rw [complementaryQuarterSatake, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hinv_lt_one : (q ^ (1 / 4 : ℝ))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq (by norm_num))
    exact hinv_lt_one.trans (one_lt_sqrt_of_one_lt hq)

/-- Non-vanishing across `1 ≤ s.re` for the non-tempered complementary-series local Euler factor. -/
theorem localRankinEulerS_ne_zero_complementaryQuarterSatake {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 1 ≤ s.re) :
    localRankinEulerS 2 2 q (complementaryQuarterSatake q)
      (conjSatake 2 (complementaryQuarterSatake q)) s ≠ 0 := by
  have hα := norm_complementaryQuarterSatake_lt_sqrt hq
  have hβ : ∀ j : Fin 2, ‖conjSatake 2 (complementaryQuarterSatake q) j‖ < Real.sqrt q :=
    fun j ↦ by simpa only [norm_conjSatake_apply] using hα j
  exact localRankinEulerS_ne_zero_of_jacquetShalika hq hα hβ hs

/-- Holomorphicity across `1 ≤ s.re` for the non-tempered complementary-series local Euler
factor. -/
theorem differentiableAt_localRankinEulerS_complementaryQuarterSatake {q : ℝ} (hq : 1 < q)
    {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (localRankinEulerS 2 2 q (complementaryQuarterSatake q)
      (conjSatake 2 (complementaryQuarterSatake q))) s := by
  have hα := norm_complementaryQuarterSatake_lt_sqrt hq
  have hβ : ∀ j : Fin 2, ‖conjSatake 2 (complementaryQuarterSatake q) j‖ < Real.sqrt q :=
    fun j ↦ by simpa only [norm_conjSatake_apply] using hα j
  exact differentiableAt_localRankinEulerS_of_jacquetShalika hq hα hβ hs

/-- Real positivity `im = 0 ∧ 1 ≤ re` on `1 ≤ σ` for the non-tempered complementary-series local
Euler factor. -/
theorem one_le_re_self_complementaryQuarterSatake {q : ℝ} (hq : 1 < q) {σ : ℝ} (hσ : 1 ≤ σ) :
    (localRankinEulerS 2 2 q (complementaryQuarterSatake q)
      (conjSatake 2 (complementaryQuarterSatake q)) (σ : ℂ)).im = 0 ∧
      1 ≤ (localRankinEulerS 2 2 q (complementaryQuarterSatake q)
        (conjSatake 2 (complementaryQuarterSatake q)) (σ : ℂ)).re :=
  one_le_re_self_localRankinEulerS hq (norm_complementaryQuarterSatake_lt_sqrt hq) hσ

/-- Non-cuspidal Satake pair `![√q, (√q)⁻¹]` of the trivial representation of `GL_2`. -/
noncomputable def localRankinGL2TrivialSatake (q : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]

/-- Definitional unfolding of `AutomorphicForm.localRankinGL2TrivialSatake`. -/
theorem localRankinGL2TrivialSatake_def (q : ℝ) :
    localRankinGL2TrivialSatake q = ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] := rfl

/-- The first coordinate of `localRankinGL2TrivialSatake q` lies directly on the Jacquet–Shalika
boundary `‖α 0‖ = √q`. -/
theorem norm_localRankinGL2TrivialSatake_zero (q : ℝ) :
    ‖localRankinGL2TrivialSatake q 0‖ = Real.sqrt q := by
  rw [localRankinGL2TrivialSatake, Matrix.cons_val_zero, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg q)]

/-- Both coordinates of `localRankinGL2TrivialSatake q` (`1 < q`) satisfy the non-strict bound
`≤ √q`. -/
theorem norm_localRankinGL2TrivialSatake_le_sqrt {q : ℝ} (hq : 1 < q) (i : Fin 2) :
    ‖localRankinGL2TrivialSatake q i‖ ≤ Real.sqrt q := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (norm_localRankinGL2TrivialSatake_zero q).le
  · rw [Fin.eq_zero j]
    change ‖localRankinGL2TrivialSatake q 1‖ ≤ Real.sqrt q
    rw [localRankinGL2TrivialSatake, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
    have h1 : 1 < Real.sqrt q := one_lt_sqrt_of_one_lt hq
    exact (inv_lt_one_of_one_lt₀ h1).le.trans h1.le

/-- **Sharpness Counterexample (`GL_2` Trivial Representation)**: for `1 < q` and
`α = β = ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]`, the local Rankin–Selberg denominator
vanishes at `z = (q : ℂ)⁻¹` (`s = 1`), creating a pole on the edge `Re(s) = 1` as soon as the
strict Jacquet–Shalika bound `‖α i‖ < √q` is weakened to `‖α i‖ ≤ √q`. -/
theorem localRankinDenom_eq_zero_gl2_trivial_rep {q : ℝ} (hq : 1 < q) :
    localRankinDenom 2 2 ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹]
      ![(Real.sqrt q : ℂ), ((Real.sqrt q : ℂ))⁻¹] ((q : ℂ)⁻¹) = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hsq : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq0.le]
  simp only [localRankinDenom, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hsq, mul_inv_cancel₀ hq_ne, sub_self, zero_mul, zero_mul]

/-- Formulation of `localRankinDenom_eq_zero_gl2_trivial_rep` via
`localRankinGL2TrivialSatake`. -/
theorem localRankinDenom_localRankinGL2TrivialSatake_eq_zero {q : ℝ} (hq : 1 < q) :
    localRankinDenom 2 2 (localRankinGL2TrivialSatake q) (localRankinGL2TrivialSatake q)
      ((q : ℂ)⁻¹) = 0 :=
  localRankinDenom_eq_zero_gl2_trivial_rep hq

/-- Complex-`s` boundary vanishing at `s = 1` for `localRankinGL2TrivialSatake q` (`1 < q`). -/
theorem localRankinDenom_localRankinGL2TrivialSatake_cpow_neg_one {q : ℝ} (hq : 1 < q) :
    localRankinDenom 2 2 (localRankinGL2TrivialSatake q) (localRankinGL2TrivialSatake q)
      ((q : ℂ) ^ (-(1 : ℂ))) = 0 := by
  rw [Complex.cpow_neg_one]
  exact localRankinDenom_localRankinGL2TrivialSatake_eq_zero hq

end WitnessesAndSharpness

end AutomorphicForm

end
