module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
public import PaperLib.Algebra.GeneralisedGaussKuzmin.MarkovOperator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generalised Gauss–Kuzmin Transfer Operator, Doob Normalization, and Koopman Duality

This module develops `GenContFract.genGaussTransferOp`, its Doob-normalized Markov operator
`GenContFract.genGaussMarkovOp` with respect to `GenContFract.genGaussKernel`, and
Koopman–Perron–Frobenius adjoint duality on `[0, 1]`:

- The weight kernel `h_α(x) = (α + x)⁻¹`, the unnormalized transfer operator `(L_N f)(x)`, and the
  normalized Markov operator `(P_N u)(x)` with weights `(N + x) / ((N + j + x) * (N + j + 1 + x))`.
- Absolute summability on `[0, 1]` for bounded functions, exact fixed points `L_N h_N = h_N` and
  `P_N 1 = 1`, unconditional Doob normalization `P_N = doobTransform L_N h_N`, `n`-fold iterate
  conjugacy, and preservation of continuity, measurability, and Kuzmin interval bounds on `[0, 1]`.
- One-step and iterated `L¹([0, 1])` Koopman adjoint duality between `genGaussMap N` and
  `genGaussTransferOp N`, Borel preimage transport, and stationary kernel expectation invariance.

## Main declarations

- `GenContFract.genGaussKernel`, `GenContFract.gaussKernel`: invariant weight kernel `x ↦ (α + x)⁻¹`
  and classical specialization `x ↦ (1 + x)⁻¹`.
- `GenContFract.genGaussTransferOp`, `GenContFract.gaussTransferOp`: generalised and classical
  Gauss–Kuzmin Ruelle–Perron–Frobenius transfer operators.
- `GenContFract.genGaussMarkovOp`, `GenContFract.gaussMarkovOp`: Doob-normalized generalised and
  classical Gauss–Kuzmin Markov operators.
- `GenContFract.genGaussTransferOp_genGaussKernel`, `GenContFract.genGaussMarkovOp_one`,
  `GenContFract.genGaussMarkovOp_eq_doobTransform`,
  `GenContFract.iterate_genGaussMarkovOp_mul_kernel`, `GenContFract.iterate_genGaussTransferOp_eq`:
  eigenfunction fixed point, unit preservation, Doob representation, and iterate conjugacy.
- `GenContFract.setIntegral_comp_genGaussMap_mul`,
  `GenContFract.setIntegral_comp_iterate_genGaussMap_mul`,
  `GenContFract.setIntegral_preimage_iterate_genGaussMap`,
  `GenContFract.setIntegral_genGaussMarkovOp_mul_kernel`: Koopman adjoint duality and stationary
  kernel expectation invariance.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace GenContFract

section Definitions

/-- The unnormalized invariant Gauss–Kuzmin weight kernel `h_α(x) = (α + x)⁻¹`, taking the value `0`
at the pole `x = -α` by totalized real inversion. -/
noncomputable def genGaussKernel (α x : ℝ) : ℝ := (α + x)⁻¹

/-- Definitional unfolding of `GenContFract.genGaussKernel`. -/
theorem genGaussKernel_def (α x : ℝ) : genGaussKernel α x = (α + x)⁻¹ := by rfl

/-- Quotient representation `genGaussKernel α x = 1 / (α + x)`. -/
theorem genGaussKernel_eq_one_div (α x : ℝ) : genGaussKernel α x = 1 / (α + x) :=
  (one_div (α + x)).symm

/-- Value of `genGaussKernel α` at `0`: `genGaussKernel α 0 = α⁻¹`. -/
@[simp, grind =]
theorem genGaussKernel_zero (α : ℝ) : genGaussKernel α 0 = α⁻¹ := by simp [genGaussKernel]

/-- Totalized pole value `genGaussKernel α (-α) = 0`. -/
@[simp, grind =]
theorem genGaussKernel_neg_self (α : ℝ) : genGaussKernel α (-α) = 0 := by simp [genGaussKernel]

/-- Strict positivity of `genGaussKernel α x` for `0 < α` and `0 ≤ x`. -/
theorem genGaussKernel_pos {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 < genGaussKernel α x := by
  rw [genGaussKernel_def]; positivity

/-- Nonnegativity of `genGaussKernel α x` for `0 ≤ α` and `0 ≤ x`. -/
theorem genGaussKernel_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x) : 0 ≤ genGaussKernel α x := by
  rw [genGaussKernel_def]; positivity

/-- Nonvanishing of `genGaussKernel α x` for `0 < α` and `0 ≤ x`. -/
theorem genGaussKernel_ne_zero {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : genGaussKernel α x ≠ 0 :=
  (genGaussKernel_pos hα hx).ne'

/-- Upper bound `genGaussKernel α x ≤ α⁻¹` for `0 < α` and `0 ≤ x`. -/
theorem genGaussKernel_le_inv {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : genGaussKernel α x ≤ α⁻¹ := by
  rw [genGaussKernel_def]; exact inv_anti₀ hα (le_add_of_nonneg_right hx)

/-- Lower bound `(α + 1)⁻¹ ≤ genGaussKernel α x` on `[0, 1]` for `0 < α`. -/
theorem inv_add_one_le_genGaussKernel {α x : ℝ} (hα : 0 < α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (α + 1)⁻¹ ≤ genGaussKernel α x := by
  rw [genGaussKernel_def]; exact inv_anti₀ (by linarith) (by linarith)

/-- Cancellation `(α + x) * genGaussKernel α x = 1` away from the pole `α + x = 0`. -/
theorem mul_genGaussKernel_cancel {α x : ℝ} (hαx : α + x ≠ 0) :
    (α + x) * genGaussKernel α x = 1 := by
  rw [genGaussKernel_def]; exact mul_inv_cancel₀ hαx

/-- Continuity of `genGaussKernel α` on `[0, 1]` for `0 < α`. -/
theorem continuousOn_genGaussKernel {α : ℝ} (hα : 0 < α) :
    ContinuousOn (genGaussKernel α) (Icc 0 1) := by
  have h : genGaussKernel α = fun x : ℝ ↦ (α + x)⁻¹ := funext (genGaussKernel_def α)
  have hlin : ContinuousOn (fun x : ℝ ↦ α + x) (Icc 0 1) := continuousOn_const.add continuousOn_id
  rw [h]
  exact hlin.inv₀ fun _ hx ↦ by linarith [hx.1]

/-- The classical unnormalized Gauss–Kuzmin weight kernel `h_1(x) = (1 + x)⁻¹`. -/
noncomputable def gaussKernel (x : ℝ) : ℝ := genGaussKernel 1 x

/-- Definitional unfolding of `GenContFract.gaussKernel`. -/
theorem gaussKernel_def (x : ℝ) : gaussKernel x = genGaussKernel 1 x := by rfl

/-- Explicit inverse formula `gaussKernel x = (1 + x)⁻¹`. -/
theorem gaussKernel_eq_inv (x : ℝ) : gaussKernel x = (1 + x)⁻¹ := by rfl

/-- Value of `gaussKernel` at `0`: `gaussKernel 0 = 1`. -/
@[simp, grind =]
theorem gaussKernel_zero : gaussKernel 0 = 1 := by simp [gaussKernel]

/-- The generalised Gauss–Kuzmin Ruelle–Perron–Frobenius transfer operator
`(L_N f)(x) = ∑' j : ℕ, (N / (N + j + x) ^ 2) * f (N / (N + j + x))`. -/
noncomputable def genGaussTransferOp (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))

/-- Definitional unfolding of `GenContFract.genGaussTransferOp`. -/
theorem genGaussTransferOp_def (N : ℕ) :
    genGaussTransferOp N = fun f x ↦
      ∑' j : ℕ, ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x)) := by rfl

/-- Pointwise series expansion of `genGaussTransferOp N f x`. -/
@[simp, grind =]
theorem genGaussTransferOp_apply (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    genGaussTransferOp N f x =
      ∑' j : ℕ, ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x)) := by rfl

/-- The classical Gauss–Kuzmin transfer operator `L_1 = genGaussTransferOp 1`. -/
noncomputable def gaussTransferOp (f : ℝ → ℝ) (x : ℝ) : ℝ := genGaussTransferOp 1 f x

/-- Definitional unfolding of `GenContFract.gaussTransferOp`. -/
theorem gaussTransferOp_def : gaussTransferOp = genGaussTransferOp 1 := by rfl

/-- Explicit series expansion of `gaussTransferOp f x`. -/
theorem gaussTransferOp_apply (f : ℝ → ℝ) (x : ℝ) :
    gaussTransferOp f x =
      ∑' j : ℕ, (1 / (1 + (j : ℝ) + x) ^ 2) * f (1 / (1 + (j : ℝ) + x)) := by
  simp [gaussTransferOp]

/-- The Doob-normalized generalised Gauss–Kuzmin Markov operator
`(P_N u)(x) = ∑' j : ℕ, ((N + x) / ((N + j + x) * (N + j + 1 + x))) * u (N / (N + j + x))`. -/
noncomputable def genGaussMarkovOp (N : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ,
    (((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
      u ((N : ℝ) / ((N : ℝ) + j + x))

/-- Definitional unfolding of `GenContFract.genGaussMarkovOp`. -/
theorem genGaussMarkovOp_def (N : ℕ) :
    genGaussMarkovOp N = fun u x ↦
      ∑' j : ℕ, (((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
        u ((N : ℝ) / ((N : ℝ) + j + x)) := by rfl

/-- Pointwise series expansion of `genGaussMarkovOp N u x`. -/
@[simp, grind =]
theorem genGaussMarkovOp_apply (N : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    genGaussMarkovOp N u x =
      ∑' j : ℕ, (((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
        u ((N : ℝ) / ((N : ℝ) + j + x)) := by rfl

/-- The classical normalized Gauss–Kuzmin Markov operator `P_1 = genGaussMarkovOp 1`. -/
noncomputable def gaussMarkovOp (u : ℝ → ℝ) (x : ℝ) : ℝ := genGaussMarkovOp 1 u x

/-- Definitional unfolding of `GenContFract.gaussMarkovOp`. -/
theorem gaussMarkovOp_def : gaussMarkovOp = genGaussMarkovOp 1 := by rfl

/-- Explicit series expansion of `gaussMarkovOp u x`. -/
theorem gaussMarkovOp_apply (u : ℝ → ℝ) (x : ℝ) :
    gaussMarkovOp u x =
      ∑' j : ℕ, ((1 + x) / ((1 + (j : ℝ) + x) * (1 + (j : ℝ) + 1 + x))) *
        u (1 / (1 + (j : ℝ) + x)) := by simp [gaussMarkovOp]


end Definitions

section SummabilityAndDoob

private lemma natCast_pos_of_one_le {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < N := by
  exact_mod_cast Nat.pos_of_ne_zero (by omega)

/-- For `1 ≤ N`, `j : ℕ`, and `x ∈ [0, 1]`, the branch evaluation `N / (N + j + x)` lies in
`[0, 1]`. -/
theorem div_add_natCast_add_mem_Icc {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (N : ℝ) / ((N : ℝ) + j + x) ∈ Icc 0 1 := by
  rw [← genGaussBranch_def]
  exact genGaussBranch_mem_unit_Icc (natCast_pos_of_one_le hN)
    (le_add_of_nonneg_right (Nat.cast_nonneg j)) hx

private lemma hasSum_inv_mul_succ {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ ↦ 1 / ((a + j) * (a + j + 1))) (1 / a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hterm : ∀ j : ℕ,
      1 / ((a + j) * (a + j + 1)) = 1 / (a + j) - 1 / (a + ((j + 1 : ℕ) : ℝ)) := fun j ↦ by
    have h1 : 0 < a + j := by positivity
    have h2 : 0 < a + ((j + 1 : ℕ) : ℝ) := by positivity
    push_cast; field_simp; ring
  have hsum : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, 1 / ((a + j) * (a + j + 1))) = 1 / a - 1 / (a + M) := fun M ↦ by
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (a + j)) M, Nat.cast_zero, add_zero]
  simp_rw [hsum]
  have hlim : Tendsto (fun M : ℕ ↦ 1 / (a + M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / a)).sub hlim

/-- Exact telescoping identity: for `1 ≤ N` and `x ∈ [0, 1]`, the Markov transition weights
`w_j(x) = (N + x) / ((N + j + x) * (N + j + 1 + x))` sum to `1`. -/
theorem hasSum_genGaussMarkovWeight {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasSum (fun j : ℕ ↦ ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) 1 := by
  have ha : 0 < (N : ℝ) + x := add_pos_of_pos_of_nonneg (natCast_pos_of_one_le hN) hx.1
  have hmul := (hasSum_inv_mul_succ ha).mul_left ((N : ℝ) + x)
  rw [mul_one_div_cancel ha.ne'] at hmul
  exact hmul.congr_fun fun _ ↦ by ring

/-- Summability of the Markov transition weights on `[0, 1]` for `1 ≤ N`. -/
theorem summable_genGaussMarkovWeight {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun j : ℕ ↦ ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) :=
  (hasSum_genGaussMarkovWeight hN hx).summable

/-- Total mass `∑' j, w_j(x) = 1` of the Markov transition weights on `[0, 1]` for `1 ≤ N`. -/
theorem tsum_genGaussMarkovWeight {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∑' j : ℕ, ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) = 1 :=
  (hasSum_genGaussMarkovWeight hN hx).tsum_eq

/-- Exact telescoping `HasSum` for the action of `genGaussTransferOp N` on `genGaussKernel N`
at `x ∈ [0, 1]`. -/
theorem hasSum_genGaussTransferOp_genGaussKernel {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasSum
      (fun j : ℕ ↦ ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) *
        genGaussKernel (N : ℝ) ((N : ℝ) / ((N : ℝ) + j + x)))
      (genGaussKernel (N : ℝ) x) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have ha : 0 < (N : ℝ) + x := add_pos_of_pos_of_nonneg hNpos hx.1
  have hbase := hasSum_inv_mul_succ ha
  rw [← genGaussKernel_eq_one_div] at hbase
  refine hbase.congr_fun fun j ↦ ?_
  have hj1 : 0 < (N : ℝ) + j + x := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj2 : 0 < (N : ℝ) + j + 1 + x := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hker : 0 < (N : ℝ) + (N : ℝ) / ((N : ℝ) + j + x) := by positivity
  rw [genGaussKernel_def]; field_simp; ring

/-- **Eigenfunction fixed-point theorem**: for `1 ≤ N` and `x ∈ [0, 1]`, `genGaussKernel N` is an
exact fixed point of `genGaussTransferOp N`. -/
theorem genGaussTransferOp_genGaussKernel {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussTransferOp N (genGaussKernel (N : ℝ)) x = genGaussKernel (N : ℝ) x :=
  (hasSum_genGaussTransferOp_genGaussKernel hN hx).tsum_eq

/-- **Unit fixed-point theorem**: for `1 ≤ N` and `x ∈ [0, 1]`, `genGaussMarkovOp N 1 x = 1`. -/
theorem genGaussMarkovOp_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N 1 x = 1 := by
  rw [genGaussMarkovOp_apply]
  simpa only [Pi.one_apply, mul_one] using tsum_genGaussMarkovWeight hN hx

/-- Preservation of `fun _ ↦ 1` on `[0, 1]` by `genGaussMarkovOp N` (`1 ≤ N`). -/
theorem genGaussMarkovOp_fun_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N (fun _ ↦ 1) x = 1 :=
  genGaussMarkovOp_one hN hx

/-- Preservation of arbitrary constant functions `fun _ ↦ c` on `[0, 1]` by `genGaussMarkovOp N`
(`1 ≤ N`). -/
theorem genGaussMarkovOp_const {N : ℕ} (hN : 1 ≤ N) (c : ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N (fun _ ↦ c) x = c := by
  rw [genGaussMarkovOp_apply, tsum_mul_right, tsum_genGaussMarkovWeight hN hx, one_mul]

private lemma summable_natCast_div_add_sq {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun j : ℕ ↦ (N : ℝ) / ((N : ℝ) + j) ^ 2) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((hasSum_inv_mul_succ hNpos).summable.mul_left (N : ℝ))
  rw [mul_one_div]
  refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
  push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma tsum_natCast_div_add_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' j : ℕ, (N : ℝ) / ((N : ℝ) + j) ^ 2) ≤ 1 / (N : ℝ) + 1 := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have hsum := summable_natCast_div_add_sq hN
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, Nat.cast_zero, add_zero]
  have hfirst : (N : ℝ) / (N : ℝ) ^ 2 = 1 / (N : ℝ) := by field_simp
  have htail_maj : HasSum (fun k : ℕ ↦ (N : ℝ) * (1 / (((N : ℝ) + k) * ((N : ℝ) + k + 1)))) 1 := by
    simpa only [mul_one_div_cancel hNpos.ne'] using (hasSum_inv_mul_succ hNpos).mul_left (N : ℝ)
  have htail_le : (∑' k : ℕ, (N : ℝ) / ((N : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 := by
    rw [← htail_maj.tsum_eq]
    refine ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun k ↦ ?_) htail_maj.summable
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith

private lemma abs_transferTerm_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ M) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))| ≤
      M * ((N : ℝ) / ((N : ℝ) + j) ^ 2) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have hz : (N : ℝ) / ((N : ℝ) + j + x) ∈ Icc 0 1 := div_add_natCast_add_mem_Icc hN j hx
  have hjac_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) + j + x) ^ 2 := by positivity
  have hjac_le : (N : ℝ) / ((N : ℝ) + j + x) ^ 2 ≤ (N : ℝ) / ((N : ℝ) + j) ^ 2 :=
    div_le_div_of_nonneg_left hNpos.le (by positivity)
      (by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) j])
  rw [abs_mul, abs_of_nonneg hjac_nonneg, mul_comm M]
  exact mul_le_mul hjac_le (hf _ hz) (abs_nonneg _) (by positivity)

/-- Absolute summability of the defining series of `genGaussTransferOp N f x` on `[0, 1]` whenever
`f` is bounded on `[0, 1]`. -/
theorem summable_abs_genGaussTransferOp_term {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun j : ℕ ↦
      |((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ abs_transferTerm_le hN hf j hx)
    ((summable_natCast_div_add_sq hN).mul_left M)

/-- Summability of the defining series of `genGaussTransferOp N f x` on `[0, 1]` whenever `f` is
bounded on `[0, 1]`. -/
theorem summable_genGaussTransferOp_term {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun j : ℕ ↦
      ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))) :=
  (summable_abs_genGaussTransferOp_term hN hf hx).of_abs

/-- Uniform `ℓ¹` bound `∑' j, |(N / (N + j + x) ^ 2) * f(N / (N + j + x))| ≤ M * (1 / N + 1)` on
`[0, 1]` for functions bounded by `M` on `[0, 1]`. -/
theorem tsum_abs_genGaussTransferOp_term_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    (∑' j : ℕ, |((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))|) ≤
      M * (1 / (N : ℝ) + 1) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf 0 ⟨le_rfl, zero_le_one⟩)
  refine ((summable_abs_genGaussTransferOp_term hN hf hx).tsum_le_tsum
    (fun j ↦ abs_transferTerm_le hN hf j hx) ((summable_natCast_div_add_sq hN).mul_left M)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_natCast_div_add_sq_le hN) hM0

/-- Uniform supremum bound `|genGaussTransferOp N f x| ≤ M * (1 / N + 1)` on `[0, 1]` whenever
`|f| ≤ M` on `[0, 1]`. -/
theorem abs_genGaussTransferOp_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |genGaussTransferOp N f x| ≤ M * (1 / (N : ℝ) + 1) := by
  rw [genGaussTransferOp_apply, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by
    simpa only [Real.norm_eq_abs] using summable_abs_genGaussTransferOp_term hN hf hx)).trans
      (by simpa only [Real.norm_eq_abs] using tsum_abs_genGaussTransferOp_term_le hN hf hx)

/-- Absolute summability of the defining series of `genGaussMarkovOp N u x` on `[0, 1]` whenever `u`
is bounded on `[0, 1]`. -/
theorem summable_abs_genGaussMarkovOp_term {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun j : ℕ ↦
      |(((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
        u ((N : ℝ) / ((N : ℝ) + j + x))|) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((summable_genGaussMarkovWeight hN hx).mul_right M)
  have hz : (N : ℝ) / ((N : ℝ) + j + x) ∈ Icc 0 1 := div_add_natCast_add_mem_Icc hN j hx
  have hw : 0 ≤ ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x)) :=
    div_nonneg (by linarith [hx.1]) (mul_pos
      (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])
      (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])).le
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hu _ hz) hw

/-- Summability of the defining series of `genGaussMarkovOp N u x` on `[0, 1]` whenever `u` is
bounded on `[0, 1]`. -/
theorem summable_genGaussMarkovOp_term {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable (fun j : ℕ ↦
      (((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x))) *
        u ((N : ℝ) / ((N : ℝ) + j + x))) :=
  (summable_abs_genGaussMarkovOp_term hN hu hx).of_abs

/-- **Exact Doob `h`-transform representation**: for `1 ≤ N`, `x ∈ [0, 1]`, and *every* function
`u : ℝ → ℝ` (unconditionally, without boundedness hypotheses), `genGaussMarkovOp N u x` coincides
with `MeasureTheory.doobTransform (genGaussTransferOp N) (genGaussKernel N) u x`. -/
theorem genGaussMarkovOp_eq_doobTransform {N : ℕ} (hN : 1 ≤ N) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N u x =
      doobTransform (genGaussTransferOp N) (genGaussKernel (N : ℝ)) u x := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  rw [doobTransform_apply, genGaussMarkovOp_apply, genGaussTransferOp_apply, genGaussKernel_def,
    div_inv_eq_mul, mul_comm _ ((N : ℝ) + x), ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hj1 : 0 < (N : ℝ) + j + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
  have hj2 : 0 < (N : ℝ) + j + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
  have hker : 0 < (N : ℝ) + (N : ℝ) / ((N : ℝ) + j + x) := by positivity
  rw [genGaussKernel_def]; field_simp; ring

/-- Clearing the kernel denominator in `genGaussMarkovOp_eq_doobTransform` for all `u : ℝ → ℝ` and
`x ∈ [0, 1]` (`1 ≤ N`). -/
theorem genGaussMarkovOp_mul_kernel {N : ℕ} (hN : 1 ≤ N) (u : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N u x * genGaussKernel (N : ℝ) x =
      genGaussTransferOp N (fun y ↦ u y * genGaussKernel (N : ℝ) y) x := by
  rw [genGaussMarkovOp_eq_doobTransform hN u hx]
  exact doobTransform_mul_self u (genGaussKernel_ne_zero (natCast_pos_of_one_le hN) hx.1)

/-- Locality of `genGaussTransferOp N` on `[0, 1]` (`1 ≤ N`): its values on `[0, 1]` depend only on
the restriction of the input function to `[0, 1]`. -/
theorem eqOn_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) {f g : ℝ → ℝ}
    (hfg : EqOn f g (Icc 0 1)) :
    EqOn (genGaussTransferOp N f) (genGaussTransferOp N g) (Icc 0 1) := fun x hx ↦ by
  rw [genGaussTransferOp_apply, genGaussTransferOp_apply]
  exact tsum_congr fun j ↦ by rw [hfg (div_add_natCast_add_mem_Icc hN j hx)]

/-- Locality of `genGaussMarkovOp N` on `[0, 1]` (`1 ≤ N`): its values on `[0, 1]` depend only on
the restriction of the input function to `[0, 1]`. -/
theorem eqOn_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) {u v : ℝ → ℝ}
    (huv : EqOn u v (Icc 0 1)) :
    EqOn (genGaussMarkovOp N u) (genGaussMarkovOp N v) (Icc 0 1) := fun x hx ↦ by
  rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply]
  exact tsum_congr fun j ↦ by rw [huv (div_add_natCast_add_mem_Icc hN j hx)]

private lemma iterate_genGaussMarkovOp_eq_iterate_doobTransform {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    (u : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ((genGaussMarkovOp N)^[n] u) x =
      ((doobTransform (genGaussTransferOp N) (genGaussKernel (N : ℝ)))^[n] u) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (eqOn_genGaussMarkovOp hN (fun _ hy ↦ ih hy) hx).trans
      (genGaussMarkovOp_eq_doobTransform hN _ hx)

/-- **Unconditional multiplicative iterate conjugacy**: for `1 ≤ N`, `n : ℕ`, `u : ℝ → ℝ`, and
`x ∈ [0, 1]`,
`((genGaussMarkovOp N)^[n] u) x * genGaussKernel N x = ((genGaussTransferOp N)^[n] (u * h_N)) x`. -/
theorem iterate_genGaussMarkovOp_mul_kernel {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ((genGaussMarkovOp N)^[n] u) x * genGaussKernel (N : ℝ) x =
      ((genGaussTransferOp N)^[n] (fun y ↦ u y * genGaussKernel (N : ℝ) y)) x := by
  rw [iterate_genGaussMarkovOp_eq_iterate_doobTransform hN n u hx]
  exact iterate_doobTransform_mul (fun _ _ hfg ↦ eqOn_genGaussTransferOp hN hfg)
    (fun _ hy ↦ genGaussKernel_ne_zero (natCast_pos_of_one_le hN) hy.1) n u hx

/-- Quotient iterate conjugacy for `(genGaussMarkovOp N)^[n] u` on `[0, 1]` (`1 ≤ N`). -/
theorem iterate_genGaussMarkovOp_apply {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ((genGaussMarkovOp N)^[n] u) x =
      ((genGaussTransferOp N)^[n] (fun y ↦ u y * genGaussKernel (N : ℝ) y)) x /
        genGaussKernel (N : ℝ) x := by
  rw [iterate_genGaussMarkovOp_eq_iterate_doobTransform hN n u hx]
  exact iterate_doobTransform_apply (fun _ _ hfg ↦ eqOn_genGaussTransferOp hN hfg)
    (fun _ hy ↦ genGaussKernel_ne_zero (natCast_pos_of_one_le hN) hy.1) n u hx

/-- **Unconditional transfer-to-Markov iterate conjugacy**: for `1 ≤ N`, `n : ℕ`, `f : ℝ → ℝ`, and
`x ∈ [0, 1]`,
`((genGaussTransferOp N)^[n] f)(x) = ((genGaussMarkovOp N)^[n] (y ↦ (N + y) * f y))(x) * h_N(x)`. -/
theorem iterate_genGaussTransferOp_eq {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (f : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ((genGaussTransferOp N)^[n] f) x =
      ((genGaussMarkovOp N)^[n] (fun y ↦ ((N : ℝ) + y) * f y)) x * genGaussKernel (N : ℝ) x := by
  have hdiv : (fun y : ℝ ↦ f y / genGaussKernel (N : ℝ) y) = fun y ↦ ((N : ℝ) + y) * f y := by
    ext y; rw [genGaussKernel_def, div_inv_eq_mul, mul_comm]
  rw [iterate_eq_iterate_doobTransform_mul (fun _ _ hfg ↦ eqOn_genGaussTransferOp hN hfg)
    (fun _ hy ↦ genGaussKernel_ne_zero (natCast_pos_of_one_le hN) hy.1) n f hx, hdiv,
    ← iterate_genGaussMarkovOp_eq_iterate_doobTransform hN n _ hx]

/-- Unconditional real scalar homogeneity of `genGaussTransferOp N`. -/
theorem genGaussTransferOp_smul (N : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    genGaussTransferOp N (c • f) x = c * genGaussTransferOp N f x := by
  rw [genGaussTransferOp_apply, genGaussTransferOp_apply, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [Pi.smul_apply, mul_left_comm]

/-- Unconditional real scalar homogeneity of `genGaussMarkovOp N`. -/
theorem genGaussMarkovOp_smul (N : ℕ) (c : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    genGaussMarkovOp N (c • u) x = c * genGaussMarkovOp N u x := by
  rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [Pi.smul_apply, mul_left_comm]

/-- Pointwise additivity of `genGaussTransferOp N` on `[0, 1]` for functions bounded on `[0, 1]`. -/
theorem genGaussTransferOp_add {N : ℕ} (hN : 1 ≤ N) {f g : ℝ → ℝ} {Mf Mg : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ Mf) (hg : ∀ y ∈ Icc 0 1, |g y| ≤ Mg) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    genGaussTransferOp N (f + g) x = genGaussTransferOp N f x + genGaussTransferOp N g x := by
  rw [genGaussTransferOp_apply, genGaussTransferOp_apply, genGaussTransferOp_apply,
    ← ((summable_genGaussTransferOp_term hN hf hx).hasSum.add
      (summable_genGaussTransferOp_term hN hg hx).hasSum).tsum_eq]
  exact tsum_congr fun _ ↦ by simp [Pi.add_apply, mul_add]

/-- Pointwise additivity of `genGaussMarkovOp N` on `[0, 1]` for functions bounded on `[0, 1]`. -/
theorem genGaussMarkovOp_add {N : ℕ} (hN : 1 ≤ N) {u v : ℝ → ℝ} {Mu Mv : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ Mu) (hv : ∀ y ∈ Icc 0 1, |v y| ≤ Mv) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N (u + v) x = genGaussMarkovOp N u x + genGaussMarkovOp N v x := by
  rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply, genGaussMarkovOp_apply,
    ← ((summable_genGaussMarkovOp_term hN hu hx).hasSum.add
      (summable_genGaussMarkovOp_term hN hv hx).hasSum).tsum_eq]
  exact tsum_congr fun _ ↦ by simp [Pi.add_apply, mul_add]

/-- Pointwise subtraction compatibility of `genGaussMarkovOp N` on `[0, 1]` for functions bounded on
`[0, 1]`. -/
theorem genGaussMarkovOp_sub {N : ℕ} (hN : 1 ≤ N) {u v : ℝ → ℝ} {Mu Mv : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ Mu) (hv : ∀ y ∈ Icc 0 1, |v y| ≤ Mv) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N (u - v) x = genGaussMarkovOp N u x - genGaussMarkovOp N v x := by
  rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply, genGaussMarkovOp_apply,
    ← ((summable_genGaussMarkovOp_term hN hu hx).hasSum.sub
      (summable_genGaussMarkovOp_term hN hv hx).hasSum).tsum_eq]
  exact tsum_congr fun _ ↦ by simp [Pi.sub_apply, mul_sub]

/-- Monotonicity of `genGaussTransferOp N` on `[0, 1]` for functions bounded on `[0, 1]`. -/
theorem genGaussTransferOp_mono_on {N : ℕ} (hN : 1 ≤ N) {f g : ℝ → ℝ} {Mf Mg : ℝ}
    (hf : ∀ y ∈ Icc 0 1, |f y| ≤ Mf) (hg : ∀ y ∈ Icc 0 1, |g y| ≤ Mg)
    (hfg : ∀ y ∈ Icc 0 1, f y ≤ g y) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussTransferOp N f x ≤ genGaussTransferOp N g x := by
  rw [genGaussTransferOp_apply, genGaussTransferOp_apply]
  refine (summable_genGaussTransferOp_term hN hf hx).tsum_le_tsum (fun j ↦ ?_)
    (summable_genGaussTransferOp_term hN hg hx)
  exact mul_le_mul_of_nonneg_left (hfg _ (div_add_natCast_add_mem_Icc hN j hx)) (by positivity)

/-- Monotonicity of `genGaussMarkovOp N` on `[0, 1]` for functions bounded on `[0, 1]`. -/
theorem genGaussMarkovOp_mono_on {N : ℕ} (hN : 1 ≤ N) {u v : ℝ → ℝ} {Mu Mv : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ Mu) (hv : ∀ y ∈ Icc 0 1, |v y| ≤ Mv)
    (huv : ∀ y ∈ Icc 0 1, u y ≤ v y) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N u x ≤ genGaussMarkovOp N v x := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  rw [genGaussMarkovOp_apply, genGaussMarkovOp_apply]
  refine (summable_genGaussMarkovOp_term hN hu hx).tsum_le_tsum (fun j ↦ ?_)
    (summable_genGaussMarkovOp_term hN hv hx)
  have hw : 0 ≤ ((N : ℝ) + x) / (((N : ℝ) + j + x) * ((N : ℝ) + j + 1 + x)) :=
    div_nonneg (by linarith [hx.1]) (mul_pos
      (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])
      (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j])).le
  exact mul_le_mul_of_nonneg_left (huv _ (div_add_natCast_add_mem_Icc hN j hx)) hw

/-- **Kuzmin interval sandwich bound**: if `u` takes values in `[m, M]` on `[0, 1]`, then
`genGaussMarkovOp N u` also takes values in `[m, M]` on `[0, 1]` (`1 ≤ N`). -/
theorem genGaussMarkovOp_mem_Icc {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {m M : ℝ}
    (hu : ∀ y ∈ Icc 0 1, u y ∈ Icc m M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    genGaussMarkovOp N u x ∈ Icc m M := by
  have hbdd : ∀ y ∈ Icc 0 1, |u y| ≤ max |m| |M| := fun y hy ↦
    abs_le.mpr ⟨by linarith [(hu y hy).1, neg_abs_le m, le_max_left |m| |M|],
      (hu y hy).2.trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩
  refine ⟨?_, ?_⟩
  · rw [← genGaussMarkovOp_const hN m hx]
    exact genGaussMarkovOp_mono_on hN (fun _ _ ↦ le_rfl) hbdd (fun y hy ↦ (hu y hy).1) hx
  · rw [← genGaussMarkovOp_const hN M hx]
    exact genGaussMarkovOp_mono_on hN hbdd (fun _ _ ↦ le_rfl) (fun y hy ↦ (hu y hy).2) hx

/-- Iterated Kuzmin interval sandwich bound for `(genGaussMarkovOp N)^[n] u` on `[0, 1]`. -/
theorem iterate_genGaussMarkovOp_mem_Icc {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {u : ℝ → ℝ} {m M : ℝ}
    (hu : ∀ y ∈ Icc 0 1, u y ∈ Icc m M) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ((genGaussMarkovOp N)^[n] u) x ∈ Icc m M := by
  induction n generalizing x with
  | zero => exact hu x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact genGaussMarkovOp_mem_Icc hN (fun _ hy ↦ ih hy) hx

/-- Supremum norm contraction `|genGaussMarkovOp N u x| ≤ B` on `[0, 1]` whenever `|u| ≤ B` on
`[0, 1]` (`1 ≤ N`). -/
theorem abs_genGaussMarkovOp_le {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {B : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |genGaussMarkovOp N u x| ≤ B :=
  abs_le.mpr (genGaussMarkovOp_mem_Icc hN (fun y hy ↦ abs_le.mp (hu y hy)) hx)

/-- Iterated supremum norm contraction `|((genGaussMarkovOp N)^[n] u) x| ≤ B` on `[0, 1]`
(`1 ≤ N`). -/
theorem abs_iterate_genGaussMarkovOp_le {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {u : ℝ → ℝ} {B : ℝ}
    (hu : ∀ y ∈ Icc 0 1, |u y| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |((genGaussMarkovOp N)^[n] u) x| ≤ B :=
  abs_le.mpr (iterate_genGaussMarkovOp_mem_Icc hN n (fun y hy ↦ abs_le.mp (hu y hy)) hx)

/-- Weierstrass `M`-test continuity preservation: `genGaussTransferOp N` maps continuous functions
on `[0, 1]` to continuous functions on `[0, 1]` (`1 ≤ N`). -/
theorem continuousOn_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (genGaussTransferOp N f) (Icc 0 1) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hMbdd : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ M := fun y hy ↦ by
    simpa only [Real.norm_eq_abs] using hM y hy
  refine continuousOn_tsum (fun j ↦ ?_) ((summable_natCast_div_add_sq hN).mul_left M)
    (fun j x hx ↦ ?_)
  · have hden_cont : ContinuousOn (fun x : ℝ ↦ (N : ℝ) + j + x) (Icc 0 1) :=
      continuousOn_const.add continuousOn_id
    have hden_ne : ∀ x ∈ Icc (0 : ℝ) 1, (N : ℝ) + j + x ≠ 0 := fun x hx ↦ by
      have : (0 : ℝ) < N := natCast_pos_of_one_le hN
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
    have hbranch_cont : ContinuousOn (fun x : ℝ ↦ (N : ℝ) / ((N : ℝ) + j + x)) (Icc 0 1) :=
      continuousOn_const.div hden_cont hden_ne
    have hjac_cont : ContinuousOn (fun x : ℝ ↦ (N : ℝ) / ((N : ℝ) + j + x) ^ 2) (Icc 0 1) :=
      continuousOn_const.div (hden_cont.pow 2) fun x hx ↦ pow_ne_zero 2 (hden_ne x hx)
    exact hjac_cont.mul (hf.comp hbranch_cont fun _ hx ↦ div_add_natCast_add_mem_Icc hN j hx)
  · simpa only [Real.norm_eq_abs] using abs_transferTerm_le hN hMbdd j hx

/-- Iterated continuity preservation for `(genGaussTransferOp N)^[n]` on `[0, 1]` (`1 ≤ N`). -/
theorem continuousOn_iterate_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn ((genGaussTransferOp N)^[n] f) (Icc 0 1) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuousOn_genGaussTransferOp hN ih

/-- Continuity preservation for `genGaussMarkovOp N` on `[0, 1]` (`1 ≤ N`). -/
theorem continuousOn_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn (genGaussMarkovOp N u) (Icc 0 1) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have hker := continuousOn_genGaussKernel hNpos
  have hdoob : ContinuousOn
      (doobTransform (genGaussTransferOp N) (genGaussKernel (N : ℝ)) u) (Icc 0 1) := by
    have h : doobTransform (genGaussTransferOp N) (genGaussKernel (N : ℝ)) u =
        fun x ↦ genGaussTransferOp N
          (fun y ↦ u y * genGaussKernel (N : ℝ) y) x / genGaussKernel (N : ℝ) x :=
      funext (doobTransform_apply _ _ _)
    rw [h]
    exact (continuousOn_genGaussTransferOp hN (hu.mul hker)).div hker fun _ hx ↦
      genGaussKernel_ne_zero hNpos hx.1
  exact hdoob.congr fun x hx ↦ genGaussMarkovOp_eq_doobTransform hN u hx

/-- Iterated continuity preservation for `(genGaussMarkovOp N)^[n]` on `[0, 1]` (`1 ≤ N`). -/
theorem continuousOn_iterate_genGaussMarkovOp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) :
    ContinuousOn ((genGaussMarkovOp N)^[n] u) (Icc 0 1) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact continuousOn_genGaussMarkovOp hN ih


end SummabilityAndDoob

section KoopmanDuality

private lemma measurable_genGaussMap (α : ℝ) : Measurable (genGaussMap α) := by
  have h : genGaussMap α = fun x : ℝ ↦ Int.fract (α / x) := funext (genGaussMap_def α)
  rw [h]
  exact measurable_fract.comp (measurable_const.div measurable_id)

private lemma measurable_iterate_genGaussMap (α : ℝ) (n : ℕ) : Measurable ((genGaussMap α)^[n]) :=
  (measurable_genGaussMap α).iterate n

private lemma hasDerivWithinAt_genGaussBranch_Ioo {N : ℕ} (j : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hN : 1 ≤ N) :
    HasDerivWithinAt (genGaussBranch (N : ℝ) ((N : ℝ) + j))
      (-((N : ℝ) / ((N : ℝ) + j + x) ^ 2)) (Ioo 0 1) x := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have hden : (N : ℝ) + j + x ≠ 0 := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
  have hfun : genGaussBranch (N : ℝ) ((N : ℝ) + j) = fun t : ℝ ↦ (N : ℝ) / ((N : ℝ) + j + t) :=
    funext (genGaussBranch_def (N : ℝ) ((N : ℝ) + j))
  rw [hfun]
  have hd_div := (hasDerivAt_const x (N : ℝ)).div
    ((hasDerivAt_const x ((N : ℝ) + j)).add (hasDerivAt_id' x)) hden
  convert hd_div.hasDerivWithinAt using 1
  dsimp only [Pi.add_apply]
  ring

private lemma cylinder_pullback_integrableOn_and_integral {N : ℕ} (hN : 1 ≤ N) (j : ℕ)
    {g f : ℝ → ℝ} (hH : IntegrableOn (fun y ↦ g (genGaussMap (N : ℝ) y) * f y) (Icc 0 1)) :
    IntegrableOn
        (fun x ↦ g x * (((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))))
        (Icc 0 1) ∧
      (∫ y in Ioc ((N : ℝ) / ((N : ℝ) + j + 1)) ((N : ℝ) / ((N : ℝ) + j)),
          g (genGaussMap (N : ℝ) y) * f y) =
        ∫ x in Icc (0 : ℝ) 1,
          g x * (((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))) := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  set b : ℝ := (N : ℝ) + j
  have hb : 0 < b := by positivity
  have himg : genGaussBranch (N : ℝ) b '' Ioo 0 1 = Ioo ((N : ℝ) / (b + 1)) ((N : ℝ) / b) :=
    image_genGaussBranch_Ioo hNpos hb
  have hinj : InjOn (genGaussBranch (N : ℝ) b) (Ioo 0 1) :=
    ((strictAntiOn_genGaussBranch hNpos hb).mono Ioo_subset_Icc_self).injOn
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (genGaussBranch (N : ℝ) b) (-((N : ℝ) / (b + x) ^ 2)) (Ioo 0 1) x :=
    fun x hx ↦ hasDerivWithinAt_genGaussBranch_Ioo j hx hN
  have hsub_Icc : Ioo ((N : ℝ) / (b + 1)) ((N : ℝ) / b) ⊆ Icc 0 1 := by
    rw [← himg]
    rintro _ ⟨x, hx, rfl⟩
    exact genGaussBranch_mem_unit_Icc hNpos (le_add_of_nonneg_right (Nat.cast_nonneg j))
      (Ioo_subset_Icc_self hx)
  have hH_img : IntegrableOn (fun y ↦ g (genGaussMap (N : ℝ) y) * f y)
      (genGaussBranch (N : ℝ) b '' Ioo 0 1) := by
    rw [himg]; exact hH.mono_set hsub_Icc
  have hpull_int_Ioo := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (fun y ↦ g (genGaussMap (N : ℝ) y) * f y)).mp hH_img
  have hpull_eq_on_Ioo :
      EqOn
        (fun x ↦ |-((N : ℝ) / (b + x) ^ 2)| •
          (g (genGaussMap (N : ℝ) (genGaussBranch (N : ℝ) b x)) * f (genGaussBranch (N : ℝ) b x)))
        (fun x ↦ g x * (((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))))
        (Ioo 0 1) := by
    intro x hx
    dsimp only
    have hbk : b = (((N : ℤ) + (j : ℤ) : ℤ) : ℝ) := by simp [b]
    have hmap : genGaussMap (N : ℝ) (genGaussBranch (N : ℝ) b x) = x := by
      rw [hbk]; exact genGaussMap_genGaussBranch_of_pos hNpos ((N : ℤ) + j) ⟨hx.1.le, hx.2⟩
    have hjac_nonneg : 0 ≤ (N : ℝ) / (b + x) ^ 2 := by positivity
    rw [smul_eq_mul, abs_neg, abs_of_nonneg hjac_nonneg, hmap, genGaussBranch_def]
    dsimp only [b]; ring
  have hTarget_Ioo : IntegrableOn
      (fun x ↦ g x * (((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))))
      (Ioo 0 1) := hpull_int_Ioo.congr_fun hpull_eq_on_Ioo measurableSet_Ioo
  refine ⟨(integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp hTarget_Ioo, ?_⟩
  rw [integral_Ioc_eq_integral_Ioo]
  change (∫ y in Ioo ((N : ℝ) / (b + 1)) ((N : ℝ) / b), g (genGaussMap (N : ℝ) y) * f y) = _
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo hpull_eq_on_Ioo, setIntegral_congr_set Ioo_ae_eq_Icc]

/-- Preservation of `AEStronglyMeasurable` on `[0, 1]` under `genGaussTransferOp N` (`1 ≤ N`) for
functions bounded on `[0, 1]`. -/
theorem aestronglyMeasurable_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_bdd : ∀ y ∈ Icc 0 1, |f y| ≤ M) :
    AEStronglyMeasurable (genGaussTransferOp N f) (volume.restrict (Icc 0 1)) := by
  have hf_int : IntegrableOn f (Icc 0 1) :=
    ⟨hf_meas, .restrict_of_bounded (C := M) measure_Icc_lt_top
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun y hy ↦ by
        simpa only [Real.norm_eq_abs] using hf_bdd y hy))⟩
  have hterm_meas : ∀ j : ℕ,
      AEStronglyMeasurable
        (fun x ↦ ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x)))
        (volume.restrict (Icc 0 1)) := fun j ↦ by
    have h1 : IntegrableOn (fun y ↦ (1 : ℝ → ℝ) (genGaussMap (N : ℝ) y) * f y) (Icc 0 1) := by
      simpa only [Pi.one_apply, one_mul] using hf_int
    simpa only [Pi.one_apply, one_mul] using
      (cylinder_pullback_integrableOn_and_integral hN j h1).1.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun K x ↦
      ∑ j ∈ Finset.range K, ((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x)))
    (fun K ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hterm_meas j) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun _ hx ↦
    (summable_genGaussTransferOp_term hN hf_bdd hx).hasSum.tendsto_sum_nat

/-- Iterated preservation of `AEStronglyMeasurable` and boundedness on `[0, 1]` under
`(genGaussTransferOp N)^[n]` (`1 ≤ N`). -/
theorem aestronglyMeasurable_iterate_genGaussTransferOp {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f : ℝ → ℝ}
    {M : ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_bdd : ∀ y ∈ Icc 0 1, |f y| ≤ M) :
    AEStronglyMeasurable ((genGaussTransferOp N)^[n] f) (volume.restrict (Icc 0 1)) ∧
      ∀ x ∈ Icc 0 1, |((genGaussTransferOp N)^[n] f) x| ≤ M * (1 / (N : ℝ) + 1) ^ n := by
  induction n with
  | zero =>
    exact ⟨hf_meas, fun x hx ↦ by
      simpa only [pow_zero, mul_one, Function.iterate_zero_apply] using hf_bdd x hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨aestronglyMeasurable_genGaussTransferOp hN ih.1 ih.2, fun _ hx ↦ ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact abs_genGaussTransferOp_le hN ih.2 hx

/-- **One-Step Koopman–Perron–Frobenius Adjoint Duality**: for `1 ≤ N`, every
`AEStronglyMeasurable` function `f` bounded on `[0, 1]`, and every Borel measurable function `g`
bounded on `[0, 1]`,
`∫ y in [0, 1], g (genGaussMap N y) * f y = ∫ x in [0, 1], g x * genGaussTransferOp N f x`. -/
theorem setIntegral_comp_genGaussMap_mul {N : ℕ} (hN : 1 ≤ N) {f g : ℝ → ℝ} {Mf Mg : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_bdd : ∀ y ∈ Icc 0 1, |f y| ≤ Mf) (hg_meas : Measurable g)
    (hg_bdd : ∀ x ∈ Icc 0 1, |g x| ≤ Mg) :
    (∫ y in Icc (0 : ℝ) 1, g (genGaussMap (N : ℝ) y) * f y) =
      ∫ x in Icc (0 : ℝ) 1, g x * genGaussTransferOp N f x := by
  have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hg_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hgT_meas : AEStronglyMeasurable (fun y ↦ g (genGaussMap (N : ℝ) y))
      (volume.restrict (Icc 0 1)) :=
    (hg_meas.comp (measurable_genGaussMap (N : ℝ))).aestronglyMeasurable
  have hH_int : IntegrableOn (fun y ↦ g (genGaussMap (N : ℝ) y) * f y) (Icc 0 1) := by
    refine ⟨hgT_meas.mul hf_meas, .restrict_of_bounded (C := Mg * Mf) measure_Icc_lt_top ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg_bdd _ (genGaussMap_mem_Icc _ _)) (hf_bdd y hy) (abs_nonneg _) hMg0
  have hH_Ioc : IntegrableOn (fun y ↦ g (genGaussMap (N : ℝ) y) * f y)
      (⋃ j : ℕ, Ioc ((N : ℝ) / ((N : ℝ) + j + 1)) ((N : ℝ) / ((N : ℝ) + j))) := by
    rw [iUnion_Ioc_genGauss_eq_Ioc hN]; exact hH_int.mono_set Ioc_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioc, ← iUnion_Ioc_genGauss_eq_Ioc hN,
    integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwiseDisjoint_Ioc_genGauss N) hH_Ioc]
  have hcyl := fun j ↦ cylinder_pullback_integrableOn_and_integral hN j hH_int
  simp_rw [fun j ↦ (hcyl j).2]
  let F : ℕ → ℝ → ℝ := fun j x ↦
    g x * (((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x)))
  let bound : ℕ → ℝ → ℝ := fun j _ ↦ (Mg * Mf) * ((N : ℝ) / ((N : ℝ) + j) ^ 2)
  have hdom : HasSum
      (fun j : ℕ ↦ ∫ x in Icc (0 : ℝ) 1, F j x)
      (∫ x in Icc (0 : ℝ) 1, g x * genGaussTransferOp N f x) := by
    refine hasSum_integral_of_dominated_convergence (μ := volume.restrict (Icc 0 1)) bound
      (fun j ↦ (hcyl j).1.aestronglyMeasurable) (fun j ↦ ?_) ?_ ?_ ?_
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx ↦ ?_
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |g x| * |((N : ℝ) / ((N : ℝ) + j + x) ^ 2) * f ((N : ℝ) / ((N : ℝ) + j + x))|
            ≤ Mg * (Mf * ((N : ℝ) / ((N : ℝ) + j) ^ 2)) :=
              mul_le_mul (hg_bdd x hx) (abs_transferTerm_le hN hf_bdd j hx) (abs_nonneg _) hMg0
        _ = (Mg * Mf) * ((N : ℝ) / ((N : ℝ) + j) ^ 2) := by ring
    · exact Eventually.of_forall fun _ ↦ (summable_natCast_div_add_sq hN).mul_left (Mg * Mf)
    · exact integrable_const (∑' j : ℕ, (Mg * Mf) * ((N : ℝ) / ((N : ℝ) + j) ^ 2))
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [genGaussTransferOp_apply]
      exact (summable_genGaussTransferOp_term hN hf_bdd hx).hasSum.mul_left (g x)
  exact hdom.tsum_eq

/-- Continuous-observable specialization of `setIntegral_comp_genGaussMap_mul`: when `f` is
continuous on `[0, 1]`, boundedness and measurability of `f` on `[0, 1]` are automatic. -/
theorem setIntegral_comp_genGaussMap_mul_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {f g : ℝ → ℝ}
    {Mg : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg_meas : Measurable g)
    (hg_bdd : ∀ x ∈ Icc 0 1, |g x| ≤ Mg) :
    (∫ y in Icc (0 : ℝ) 1, g (genGaussMap (N : ℝ) y) * f y) =
      ∫ x in Icc (0 : ℝ) 1, g x * genGaussTransferOp N f x := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact setIntegral_comp_genGaussMap_mul hN (hf.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hMf y hy) hg_meas hg_bdd

/-- **Iterated Koopman–Perron–Frobenius Adjoint Duality**: for `1 ≤ N`, `n : ℕ`, every
`AEStronglyMeasurable` function `f` bounded on `[0, 1]`, and every Borel measurable function `g`
bounded on `[0, 1]`, the integral of `g ∘ (genGaussMap N)^[n] * f` over `[0, 1]` equals the
integral of `g * (genGaussTransferOp N)^[n] f` over `[0, 1]`. -/
theorem setIntegral_comp_iterate_genGaussMap_mul {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {f g : ℝ → ℝ}
    {Mf Mg : ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_bdd : ∀ y ∈ Icc 0 1, |f y| ≤ Mf) (hg_meas : Measurable g)
    (hg_bdd : ∀ x ∈ Icc 0 1, |g x| ≤ Mg) :
    (∫ y in Icc (0 : ℝ) 1, g ((genGaussMap (N : ℝ))^[n] y) * f y) =
      ∫ x in Icc (0 : ℝ) 1, g x * ((genGaussTransferOp N)^[n] f) x := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hg_comp_meas : Measurable (g ∘ genGaussMap (N : ℝ)) :=
      hg_meas.comp (measurable_genGaussMap (N : ℝ))
    have hg_comp_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |(g ∘ genGaussMap (N : ℝ)) x| ≤ Mg :=
      fun _ _ ↦ hg_bdd _ (genGaussMap_mem_Icc _ _)
    have hfn := aestronglyMeasurable_iterate_genGaussTransferOp hN n hf_meas hf_bdd
    calc
      (∫ y in Icc (0 : ℝ) 1, g ((genGaussMap (N : ℝ))^[n + 1] y) * f y)
          = ∫ y in Icc (0 : ℝ) 1,
              (g ∘ genGaussMap (N : ℝ)) ((genGaussMap (N : ℝ))^[n] y) * f y := by
            simp only [Function.iterate_succ_apply', Function.comp_apply]
      _ = ∫ x in Icc (0 : ℝ) 1,
            g (genGaussMap (N : ℝ) x) * ((genGaussTransferOp N)^[n] f) x :=
            ih hg_comp_meas hg_comp_bdd
      _ = ∫ x in Icc (0 : ℝ) 1, g x * ((genGaussTransferOp N)^[n + 1] f) x := by
            rw [Function.iterate_succ_apply']
            exact setIntegral_comp_genGaussMap_mul hN hfn.1 hfn.2 hg_meas hg_bdd

/-- Continuous-density specialization of `setIntegral_comp_iterate_genGaussMap_mul` (`1 ≤ N`). -/
theorem setIntegral_comp_iterate_genGaussMap_mul_of_continuousOn {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {f g : ℝ → ℝ} {Mg : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hg_meas : Measurable g)
    (hg_bdd : ∀ x ∈ Icc 0 1, |g x| ≤ Mg) :
    (∫ y in Icc (0 : ℝ) 1, g ((genGaussMap (N : ℝ))^[n] y) * f y) =
      ∫ x in Icc (0 : ℝ) 1, g x * ((genGaussTransferOp N)^[n] f) x := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact setIntegral_comp_iterate_genGaussMap_mul hN n (hf.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hMf y hy) hg_meas hg_bdd

/-- **Preimage Integral Transport Formula**: for `1 ≤ N`, `n : ℕ`, any Borel set `A`, and any
`AEStronglyMeasurable` function `f` bounded on `[0, 1]`, the integral of `f` over
`((genGaussMap N)^[n] ⁻¹' A) ∩ [0, 1]` equals the integral of `(genGaussTransferOp N)^[n] f` over
`A ∩ [0, 1]`. -/
theorem setIntegral_preimage_iterate_genGaussMap {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) {f : ℝ → ℝ} {Mf : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_bdd : ∀ y ∈ Icc 0 1, |f y| ≤ Mf) :
    (∫ y in ((genGaussMap (N : ℝ))^[n] ⁻¹' A) ∩ Icc 0 1, f y) =
      ∫ x in A ∩ Icc 0 1, ((genGaussTransferOp N)^[n] f) x := by
  have hg_meas : Measurable (A.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hA
  have hg_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |A.indicator (1 : ℝ → ℝ) x| ≤ 1 := fun x _ ↦ by
    by_cases hxA : x ∈ A <;> simp [hxA]
  have hpre_meas : MeasurableSet ((genGaussMap (N : ℝ))^[n] ⁻¹' A) :=
    hA.preimage (measurable_iterate_genGaussMap (N : ℝ) n)
  have hlhs : (fun y : ℝ ↦ A.indicator (1 : ℝ → ℝ) ((genGaussMap (N : ℝ))^[n] y) * f y) =
      ((genGaussMap (N : ℝ))^[n] ⁻¹' A).indicator f := by
    ext y; by_cases hy : (genGaussMap (N : ℝ))^[n] y ∈ A <;> simp [hy]
  have hrhs : (fun x : ℝ ↦ A.indicator (1 : ℝ → ℝ) x * ((genGaussTransferOp N)^[n] f) x) =
      A.indicator ((genGaussTransferOp N)^[n] f) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hduality := setIntegral_comp_iterate_genGaussMap_mul hN n hf_meas hf_bdd hg_meas hg_bdd
  rw [hlhs, hrhs, setIntegral_indicator hpre_meas, setIntegral_indicator hA,
    inter_comm (Icc 0 1), inter_comm (Icc 0 1)] at hduality
  exact hduality

/-- Continuous-density specialization of `setIntegral_preimage_iterate_genGaussMap` (`1 ≤ N`). -/
theorem setIntegral_preimage_iterate_genGaussMap_of_continuousOn {N : ℕ} (hN : 1 ≤ N) (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ y in ((genGaussMap (N : ℝ))^[n] ⁻¹' A) ∩ Icc 0 1, f y) =
      ∫ x in A ∩ Icc 0 1, ((genGaussTransferOp N)^[n] f) x := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact setIntegral_preimage_iterate_genGaussMap hN n hA
    (hf.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hMf y hy)

/-- **Stationary Kernel Expectation Invariance**: for `1 ≤ N` and every `AEStronglyMeasurable`
function `u` bounded on `[0, 1]`, `genGaussMarkovOp N` preserves weighted integrals against
`genGaussKernel N` over `[0, 1]`. -/
theorem setIntegral_genGaussMarkovOp_mul_kernel {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ} {M : ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 1)))
    (hu_bdd : ∀ y ∈ Icc 0 1, |u y| ≤ M) :
    (∫ x in Icc (0 : ℝ) 1, genGaussMarkovOp N u x * genGaussKernel (N : ℝ) x) =
      ∫ x in Icc (0 : ℝ) 1, u x * genGaussKernel (N : ℝ) x := by
  have hNpos : (0 : ℝ) < N := natCast_pos_of_one_le hN
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hu_bdd 0 ⟨le_rfl, zero_le_one⟩)
  have hker_meas : AEStronglyMeasurable (genGaussKernel (N : ℝ)) (volume.restrict (Icc 0 1)) :=
    (continuousOn_genGaussKernel hNpos).aestronglyMeasurable measurableSet_Icc
  have hf_meas : AEStronglyMeasurable (fun y ↦ u y * genGaussKernel (N : ℝ) y)
      (volume.restrict (Icc 0 1)) := hu_meas.mul hker_meas
  have hprod_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |u y * genGaussKernel (N : ℝ) y| ≤ M * (N : ℝ)⁻¹ :=
    fun y hy ↦ by
      rw [abs_mul, abs_of_pos (genGaussKernel_pos hNpos hy.1)]
      exact mul_le_mul (hu_bdd y hy) (genGaussKernel_le_inv hNpos hy.1)
        (genGaussKernel_nonneg hNpos.le hy.1) hM0
  have h1 := setIntegral_comp_genGaussMap_mul (g := fun _ ↦ (1 : ℝ)) (Mg := 1) hN hf_meas
    hprod_bdd measurable_const (fun _ _ ↦ by norm_num)
  simp only [one_mul] at h1
  rw [h1]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ genGaussMarkovOp_mul_kernel hN u hx

/-- Continuous-observable specialization of `setIntegral_genGaussMarkovOp_mul_kernel` (`1 ≤ N`). -/
theorem setIntegral_genGaussMarkovOp_mul_kernel_of_continuousOn {N : ℕ} (hN : 1 ≤ N) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) :
    (∫ x in Icc (0 : ℝ) 1, genGaussMarkovOp N u x * genGaussKernel (N : ℝ) x) =
      ∫ x in Icc (0 : ℝ) 1, u x * genGaussKernel (N : ℝ) x := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact setIntegral_genGaussMarkovOp_mul_kernel hN (hu.aestronglyMeasurable measurableSet_Icc)
    (fun y hy ↦ by simpa only [Real.norm_eq_abs] using hM y hy)

/-- Lipschitz-observable specialization of `setIntegral_genGaussMarkovOp_mul_kernel` (`1 ≤ N`). -/
theorem setIntegral_genGaussMarkovOp_mul_kernel_of_lipschitzOnWith {N : ℕ} (hN : 1 ≤ N)
    {K : ℝ≥0} {u : ℝ → ℝ} (hu : LipschitzOnWith K u (Icc 0 1)) :
    (∫ x in Icc (0 : ℝ) 1, genGaussMarkovOp N u x * genGaussKernel (N : ℝ) x) =
      ∫ x in Icc (0 : ℝ) 1, u x * genGaussKernel (N : ℝ) x :=
  setIntegral_genGaussMarkovOp_mul_kernel_of_continuousOn hN hu.continuousOn

end KoopmanDuality

end GenContFract
