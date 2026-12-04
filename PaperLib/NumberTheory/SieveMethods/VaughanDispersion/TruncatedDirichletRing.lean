module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Dirichlet Convolution Ring and Vaughan–Heath-Brown Identities

This module develops the algebraic and combinatorial theory of cutoff and tail projections on the
Dirichlet convolution ring `ArithmeticFunction R`, Vaughan's four-part partition of the von
Mangoldt function `ArithmeticFunction.vonMangoldt`, Heath-Brown's $k$-fold resolvent identity,
bilinear summatory decompositions over arbitrary real modules and over `ℂ`, and sharp support
boundary witnesses (following R. C. Vaughan 1977, *C. R. Acad. Sci. Paris* 285, A981–A983, and
H. Davenport 2000, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, Ch. 24 and Ch. 28).

## Main declarations

- **Cutoff and tail operators**: `truncLe`, `truncGt`, `truncLeLinearMap`, `truncGtLinearMap`,
  `truncLe_truncLe`, `truncLe_add_truncGt`, `truncLe_eq_zero_of_lt_one`, `truncGt_truncGt`,
  `truncLe_mul_truncLe_apply_eq_zero_of_gt`, `truncGt_mul_truncGt_apply_eq_zero_of_le`.
- **Vaughan's truncated kernels and four-part ring identity**: `mangoldtLow`, `mangoldtHigh`,
  `moebiusLow`, `moebiusHigh`, `typeIKernel`, `typeIIKernel`, `typeIIKernel_eq_one_sub`,
  `vonMangoldt_eq_four_part`, `vonMangoldt_eq_davenport_four_part`, `vonMangoldt_apply_of_gt`.
- **Support, low-range cancellation, and magnitude bounds**: `typeIKernel_eq_zero_of_gt`,
  `abs_typeIKernel_le_log`, `typeIKernel_mul_zeta_apply_of_le`, `typeIIKernel_eq_zero_of_le`,
  `abs_typeIIKernel_le_divisors_card`, `abs_typeIIKernel_le_divisors_card_sub_one`.
- **Heath-Brown's $k$-fold resolvent identity**: `resolventDefect`, `one_sub_resolventDefect_pow`,
  `vonMangoldt_eq_heathBrown`, `vonMangoldt_eq_heathBrown_one`, `vonMangoldt_eq_heathBrown_two`,
  `exists_fin_prod_gt_of_resolventDefect_pow_ne_zero`, `resolventDefect_pow_eq_zero_of_le`.
- **Summatory four-part and three-part decompositions**: `sumTypeZero`, `sumTypeILog`,
  `sumTypeIConv`, `sumTypeII`, `sum_Icc_vonMangoldt_smul_eq_four_part`,
  `sum_Ioc_vonMangoldt_smul_eq_three_part`, `sum_Icc_vonMangoldt_mul_complex_eq_four_part`,
  `sum_Ioc_vonMangoldt_mul_complex_eq_three_part`.
- **Small-parameter evaluations and sharpness counterexamples**: concrete values of `typeIKernel`
  and `typeIIKernel` at $(U, V) = (2, 2)$ and $(3, 3)$ on $1 \le n \le 6$, failure of the
  three-term formula at $(n, U, V) = (2, 3, 3)$ (`vonMangoldt_two_ne_three_part_at_three_three`),
  prime boundary sharpness (`typeIIKernel_prime_of_gt`), and quadratic resolvent boundary
  sharpness (`resolventDefect_two_sq_eq_zero_of_lt_nine`, `resolventDefect_two_sq_nine`).
-/

@[expose] public section

open Finset

namespace NumberTheory.SieveMethods.VaughanDispersion.TruncatedDirichletRing

/-! ### 1. Cutoff and Tail Operators on `ArithmeticFunction R` -/

section CutoffZero

variable {R : Type*} [Zero R]

/-- Low-range cutoff projection on `ArithmeticFunction R`, retaining `f n` for `(n : ℝ) ≤ U` and
vanishing for `(n : ℝ) > U` (as well as at `n = 0`). -/
noncomputable def truncLe (U : ℝ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩

/-- Definitional formula for `truncLe`. -/
theorem truncLe_def (U : ℝ) (f : ArithmeticFunction R) :
    truncLe U f = ⟨fun n ↦ if (n : ℝ) ≤ U then f n else 0, by simp⟩ := rfl

@[simp]
theorem truncLe_apply (U : ℝ) (f : ArithmeticFunction R) (n : ℕ) :
    truncLe U f n = if (n : ℝ) ≤ U then f n else 0 := rfl

/-- Evaluation of `truncLe` on the low range `(n : ℝ) ≤ U`. -/
theorem truncLe_apply_of_le {U : ℝ} (f : ArithmeticFunction R) {n : ℕ} (hn : (n : ℝ) ≤ U) :
    truncLe U f n = f n := ite_eq_left hn

/-- Vanishing of `truncLe` on the strict high range `U < (n : ℝ)`. -/
theorem truncLe_apply_of_gt {U : ℝ} (f : ArithmeticFunction R) {n : ℕ} (hn : U < (n : ℝ)) :
    truncLe U f n = 0 := ite_eq_right (not_le.mpr hn)

@[simp]
theorem truncLe_zero (U : ℝ) : truncLe U (0 : ArithmeticFunction R) = 0 := by
  ext n
  simp

/-- When `U < 1`, every positive integer lies above `U`, so `truncLe U f = 0`. -/
theorem truncLe_eq_zero_of_lt_one {U : ℝ} (hU : U < 1) (f : ArithmeticFunction R) :
    truncLe U f = 0 := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact truncLe_apply_of_gt f (hU.trans_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)))

/-- Iterated low-range cutoffs compose via `min U V`. -/
theorem truncLe_truncLe (U V : ℝ) (f : ArithmeticFunction R) :
    truncLe U (truncLe V f) = truncLe (min U V) f := by
  ext n
  simp only [truncLe_apply, le_min_iff]
  by_cases hU : (n : ℝ) ≤ U
  · by_cases hV : (n : ℝ) ≤ V
    · simp [hU, hV]
    · simp [hU, hV]
  · simp [hU]

/-- Idempotence of the low-range cutoff `truncLe U`. -/
theorem truncLe_idem (U : ℝ) (f : ArithmeticFunction R) :
    truncLe U (truncLe U f) = truncLe U f := by
  rw [truncLe_truncLe, min_self]

end CutoffZero

section CutoffLinearity

/-- Additivity of `truncLe U`. -/
theorem truncLe_add {R : Type*} [AddMonoid R] (U : ℝ) (f g : ArithmeticFunction R) :
    truncLe U (f + g) = truncLe U f + truncLe U g := by
  ext n
  simp only [truncLe_apply, add_apply]
  split_ifs
  · rfl
  · exact (add_zero 0).symm

/-- Compatibility of `truncLe U` with pointwise scalar multiplication. -/
theorem truncLe_smul {S R : Type*} [Zero R] [SMulZeroClass S R] (U : ℝ) (c : S)
    (f : ArithmeticFunction R) : truncLe U (c • f) = c • truncLe U f := by
  ext n
  simp only [truncLe_apply, smul_apply]
  split_ifs
  · rfl
  · exact (smul_zero c).symm

/-- `truncLe U` bundled as an `S`-linear endomorphism of `ArithmeticFunction R`. -/
noncomputable def truncLeLinearMap {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (U : ℝ) : ArithmeticFunction R →ₗ[S] ArithmeticFunction R where
  toFun := truncLe U
  map_add' := truncLe_add U
  map_smul' := truncLe_smul U

/-- Definitional formula for `truncLeLinearMap`. -/
theorem truncLeLinearMap_def {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] (U : ℝ)
    (f : ArithmeticFunction R) : truncLeLinearMap (S := S) U f = truncLe U f := rfl

@[simp]
theorem truncLeLinearMap_apply {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] (U : ℝ)
    (f : ArithmeticFunction R) (n : ℕ) : truncLeLinearMap (S := S) U f n = truncLe U f n := rfl

end CutoffLinearity

section CutoffOrder

variable {R : Type*} [Zero R] [Preorder R]

/-- Pointwise nonnegativity of `truncLe U f` for a nonnegative arithmetic function `f`. -/
theorem truncLe_nonneg (U : ℝ) {f : ArithmeticFunction R} (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    0 ≤ truncLe U f n := by
  rw [truncLe_apply]
  split_ifs
  · exact hf n
  · exact le_rfl

/-- Pointwise upper bound `truncLe U f n ≤ f n` for a nonnegative arithmetic function `f`. -/
theorem truncLe_le_self (U : ℝ) {f : ArithmeticFunction R} (hf : ∀ n, 0 ≤ f n) (n : ℕ) :
    truncLe U f n ≤ f n := by
  rw [truncLe_apply]
  split_ifs
  · exact le_rfl
  · exact hf n

/-- Monotonicity of `truncLe U f` in the cutoff `U` when `f` is pointwise nonnegative. -/
theorem truncLe_mono_cutoff {U V : ℝ} (hUV : U ≤ V) {f : ArithmeticFunction R}
    (hf : ∀ n, 0 ≤ f n) (n : ℕ) : truncLe U f n ≤ truncLe V f n := by
  rw [truncLe_apply, truncLe_apply]
  split_ifs with hU hV
  · exact le_rfl
  · exact absurd (hU.trans hUV) hV
  · exact hf n
  · exact le_rfl

end CutoffOrder

section TailOperator

variable {R : Type*} [AddCommGroup R]

/-- High-range tail projection `f - truncLe U f` on `ArithmeticFunction R`, retaining `f n` for
`U < (n : ℝ)` and vanishing for `(n : ℝ) ≤ U`. -/
noncomputable def truncGt (U : ℝ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  f - truncLe U f

/-- Definitional formula for `truncGt`. -/
theorem truncGt_def (U : ℝ) (f : ArithmeticFunction R) : truncGt U f = f - truncLe U f := rfl

@[simp]
theorem truncGt_apply (U : ℝ) (f : ArithmeticFunction R) (n : ℕ) :
    truncGt U f n = if U < (n : ℝ) then f n else 0 := by
  rw [truncGt_def, sub_apply, truncLe_apply]
  by_cases hgt : U < (n : ℝ)
  · rw [ite_eq_right (not_le.mpr hgt), ite_eq_left hgt, sub_zero]
  · rw [ite_eq_left (not_lt.mp hgt), ite_eq_right hgt, sub_self]

/-- Exact additive partition `truncLe U f + truncGt U f = f`. -/
theorem truncLe_add_truncGt (U : ℝ) (f : ArithmeticFunction R) :
    truncLe U f + truncGt U f = f := add_sub_cancel (truncLe U f) f

@[simp]
theorem truncGt_zero (U : ℝ) : truncGt U (0 : ArithmeticFunction R) = 0 := by
  rw [truncGt_def, truncLe_zero, sub_zero]

/-- Iterated high-range tails compose via `max U V`. -/
theorem truncGt_truncGt (U V : ℝ) (f : ArithmeticFunction R) :
    truncGt U (truncGt V f) = truncGt (max U V) f := by
  ext n
  simp only [truncGt_apply, max_lt_iff]
  by_cases hU : U < (n : ℝ)
  · by_cases hV : V < (n : ℝ)
    · simp [hU, hV]
    · simp [hU, hV]
  · simp [hU]

/-- Additivity of `truncGt U`. -/
theorem truncGt_add (U : ℝ) (f g : ArithmeticFunction R) :
    truncGt U (f + g) = truncGt U f + truncGt U g := by
  ext n
  simp only [truncGt_apply, add_apply]
  split_ifs
  · rfl
  · exact (add_zero 0).symm

/-- Compatibility of `truncGt U` with pointwise scalar multiplication. -/
theorem truncGt_smul {S : Type*} [Semiring S] [Module S R] (U : ℝ) (c : S)
    (f : ArithmeticFunction R) : truncGt U (c • f) = c • truncGt U f := by
  rw [truncGt_def, truncLe_smul, ← smul_sub, truncGt_def]

/-- `truncGt U` bundled as an `S`-linear endomorphism of `ArithmeticFunction R`. -/
noncomputable def truncGtLinearMap {S : Type*} [Semiring S] [Module S R] (U : ℝ) :
    ArithmeticFunction R →ₗ[S] ArithmeticFunction R where
  toFun := truncGt U
  map_add' := truncGt_add U
  map_smul' := truncGt_smul U

/-- Definitional formula for `truncGtLinearMap`. -/
theorem truncGtLinearMap_def {S : Type*} [Semiring S] [Module S R] (U : ℝ)
    (f : ArithmeticFunction R) : truncGtLinearMap (S := S) U f = truncGt U f := rfl

@[simp]
theorem truncGtLinearMap_apply {S : Type*} [Semiring S] [Module S R] (U : ℝ)
    (f : ArithmeticFunction R) (n : ℕ) : truncGtLinearMap (S := S) U f n = truncGt U f n := rfl

/-- Antitonicity of `truncGt U f` in the cutoff `U` when `f` is pointwise nonnegative. -/
theorem truncGt_antitone_cutoff [Preorder R] {U V : ℝ} (hUV : U ≤ V) {f : ArithmeticFunction R}
    (hf : ∀ n, 0 ≤ f n) (n : ℕ) : truncGt V f n ≤ truncGt U f n := by
  rw [truncGt_apply, truncGt_apply]
  split_ifs with hV hU
  · exact le_rfl
  · exact absurd (hUV.trans_lt hV) hU
  · exact hf n
  · exact le_rfl

end TailOperator

section ConvolutionSupport

/-- Dirichlet convolution of two low-truncated arithmetic functions vanishes strictly above the
product threshold `U * V`. -/
theorem truncLe_mul_truncLe_apply_eq_zero_of_gt {R : Type*} [Semiring R] (U V : ℝ)
    (f g : ArithmeticFunction R) {n : ℕ} (hn : U * V < (n : ℝ)) :
    (truncLe U f * truncLe V g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [truncLe_apply, truncLe_apply]
  split_ifs with hp1 hp2
  · exfalso
    have hU0 : 0 ≤ U := (Nat.cast_nonneg p.1).trans hp1
    have hprod : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hle : (p.1 : ℝ) * (p.2 : ℝ) ≤ U * V :=
      mul_le_mul hp1 hp2 (Nat.cast_nonneg p.2) hU0
    linarith
  · exact mul_zero (f p.1)
  · exact zero_mul (g p.2)
  · exact zero_mul 0

/-- Dirichlet convolution of two high-truncated arithmetic functions vanishes at or below the
product threshold `U * V` whenever `0 ≤ U` and `0 ≤ V`. -/
theorem truncGt_mul_truncGt_apply_eq_zero_of_le {R : Type*} [Ring R] {U V : ℝ} (hU : 0 ≤ U)
    (hV : 0 ≤ V) (f g : ArithmeticFunction R) {n : ℕ} (hn : (n : ℝ) ≤ U * V) :
    (truncGt U f * truncGt V g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [truncGt_apply, truncGt_apply]
  split_ifs with hp1 hp2
  · exfalso
    have hp2_pos : 0 < (p.2 : ℝ) := hV.trans_lt hp2
    have hprod : (p.1 : ℝ) * (p.2 : ℝ) = (n : ℝ) := by
      exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hlt : U * V < (p.1 : ℝ) * (p.2 : ℝ) := calc
      U * V ≤ U * (p.2 : ℝ) := mul_le_mul_of_nonneg_left hp2.le hU
      _ < (p.1 : ℝ) * (p.2 : ℝ) := mul_lt_mul_of_pos_right hp1 hp2_pos
    linarith
  · exact mul_zero (f p.1)
  · exact zero_mul (g p.2)
  · exact zero_mul 0

end ConvolutionSupport

/-! ### 2. Vaughan's Truncated Kernels and Four-Part Ring Identity -/

/-- Low-range von Mangoldt kernel $\Lambda_{\le U} = \mathrm{truncLe}_U(\Lambda)$. -/
noncomputable def mangoldtLow (U : ℝ) : ArithmeticFunction ℝ :=
  truncLe U ArithmeticFunction.vonMangoldt

/-- Definitional formula for `mangoldtLow`. -/
theorem mangoldtLow_def (U : ℝ) : mangoldtLow U = truncLe U ArithmeticFunction.vonMangoldt := rfl

@[simp]
theorem mangoldtLow_apply (U : ℝ) (n : ℕ) :
    mangoldtLow U n = if (n : ℝ) ≤ U then ArithmeticFunction.vonMangoldt n else 0 := rfl

/-- High-range von Mangoldt tail $\Lambda_{> U} = \mathrm{truncGt}_U(\Lambda)$. -/
noncomputable def mangoldtHigh (U : ℝ) : ArithmeticFunction ℝ :=
  truncGt U ArithmeticFunction.vonMangoldt

/-- Definitional formula for `mangoldtHigh`. -/
theorem mangoldtHigh_def (U : ℝ) : mangoldtHigh U = truncGt U ArithmeticFunction.vonMangoldt := rfl

@[simp]
theorem mangoldtHigh_apply (U : ℝ) (n : ℕ) :
    mangoldtHigh U n = if U < (n : ℝ) then ArithmeticFunction.vonMangoldt n else 0 :=
  truncGt_apply U ArithmeticFunction.vonMangoldt n

/-- Exact low-high partition $\Lambda_{\le U} + \Lambda_{> U} = \Lambda$. -/
theorem mangoldtLow_add_mangoldtHigh (U : ℝ) :
    mangoldtLow U + mangoldtHigh U = ArithmeticFunction.vonMangoldt :=
  truncLe_add_truncGt U ArithmeticFunction.vonMangoldt

/-- Low-range Möbius kernel $\mu_{\le V} = \mathrm{truncLe}_V(\mu)$ in `ArithmeticFunction ℝ`. -/
noncomputable def moebiusLow (V : ℝ) : ArithmeticFunction ℝ :=
  truncLe V (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

/-- Definitional formula for `moebiusLow`. -/
theorem moebiusLow_def (V : ℝ) :
    moebiusLow V = truncLe V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := rfl

@[simp]
theorem moebiusLow_apply (V : ℝ) (n : ℕ) :
    moebiusLow V n = if (n : ℝ) ≤ V then (ArithmeticFunction.moebius n : ℝ) else 0 := rfl

/-- High-range Möbius tail $\mu_{> V} = \mathrm{truncGt}_V(\mu)$ in `ArithmeticFunction ℝ`. -/
noncomputable def moebiusHigh (V : ℝ) : ArithmeticFunction ℝ :=
  truncGt V (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

/-- Definitional formula for `moebiusHigh`. -/
theorem moebiusHigh_def (V : ℝ) :
    moebiusHigh V = truncGt V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := rfl

@[simp]
theorem moebiusHigh_apply (V : ℝ) (n : ℕ) :
    moebiusHigh V n = if V < (n : ℝ) then (ArithmeticFunction.moebius n : ℝ) else 0 :=
  truncGt_apply V (ArithmeticFunction.moebius : ArithmeticFunction ℝ) n

/-- Exact low-high partition $\mu_{\le V} + \mu_{> V} = \mu$ in `ArithmeticFunction ℝ`. -/
theorem moebiusLow_add_moebiusHigh (V : ℝ) :
    moebiusLow V + moebiusHigh V = (ArithmeticFunction.moebius : ArithmeticFunction ℝ) :=
  truncLe_add_truncGt V (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

/-- Vaughan's Type I convolution kernel $a_{U,V} = \Lambda_{\le U} * \mu_{\le V}$. -/
noncomputable def typeIKernel (U V : ℝ) : ArithmeticFunction ℝ :=
  mangoldtLow U * moebiusLow V

/-- Definitional formula for `typeIKernel`. -/
theorem typeIKernel_def (U V : ℝ) : typeIKernel U V = mangoldtLow U * moebiusLow V := rfl

@[simp]
theorem typeIKernel_apply (U V : ℝ) (n : ℕ) :
    typeIKernel U V n = ∑ p ∈ n.divisorsAntidiagonal, mangoldtLow U p.1 * moebiusLow V p.2 := rfl

/-- Vaughan's Type II divisor-sum kernel $b_V = \mu_{> V} * \zeta$. -/
noncomputable def typeIIKernel (V : ℝ) : ArithmeticFunction ℝ :=
  moebiusHigh V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Definitional formula for `typeIIKernel`. -/
theorem typeIIKernel_def (V : ℝ) :
    typeIIKernel V = moebiusHigh V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := rfl

@[simp]
theorem typeIIKernel_apply (V : ℝ) (k : ℕ) :
    typeIIKernel V k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (ArithmeticFunction.moebius d : ℝ) := by
  rw [typeIIKernel_def, ArithmeticFunction.coe_mul_zeta_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ ↦ moebiusHigh_apply V d

/-- Exact Dirichlet-ring identity $b_V = 1 - \mu_{\le V} * \zeta$ deduced from $\mu * \zeta = 1$. -/
theorem typeIIKernel_eq_one_sub (V : ℝ) :
    typeIIKernel V = 1 - moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  rw [typeIIKernel_def, moebiusHigh_def, truncGt_def, sub_mul,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, moebiusLow_def]

/-- **Vaughan's four-part identity** in the Dirichlet convolution ring `ArithmeticFunction ℝ`:
$\Lambda = \Lambda_{\le U} + \mu_{\le V} * \log - a_{U,V} * \zeta + \Lambda_{> U} * b_V$. -/
theorem vonMangoldt_eq_four_part (U V : ℝ) :
    ArithmeticFunction.vonMangoldt =
      mangoldtLow U + moebiusLow V * ArithmeticFunction.log -
        typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        mangoldtHigh U * typeIIKernel V := by
  rw [typeIIKernel_eq_one_sub, typeIKernel_def, mangoldtHigh_def, truncGt_def,
    ← ArithmeticFunction.vonMangoldt_mul_zeta, mangoldtLow_def]
  ring

/-- Symmetric sign formulation of Vaughan's four-part identity matching Davenport,
*Multiplicative Number Theory*, Ch. 24:
$\Lambda = \Lambda_{\le U} + \mu_{\le V} * \log - a_{U,V} * \zeta -
  \Lambda_{> U} * (\mu_{\le V} * \zeta - 1)$. -/
theorem vonMangoldt_eq_davenport_four_part (U V : ℝ) :
    ArithmeticFunction.vonMangoldt =
      mangoldtLow U + moebiusLow V * ArithmeticFunction.log -
        typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) -
        mangoldtHigh U * (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) - 1) := by
  rw [vonMangoldt_eq_four_part U V, typeIIKernel_eq_one_sub]
  ring

/-- Pointwise evaluation of Vaughan's four-part identity at an arbitrary natural number `n`. -/
theorem vonMangoldt_apply_four_part (U V : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      mangoldtLow U n + (moebiusLow V * ArithmeticFunction.log) n -
        (typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
        (mangoldtHigh U * typeIIKernel V) n := by
  have h := DFunLike.congr_fun (vonMangoldt_eq_four_part U V) n
  simpa only [add_apply, sub_apply] using h

/-- **Pointwise three-part Vaughan identity** for integers strictly above `U`: when
`U < (n : ℝ)`, `mangoldtLow U n = 0`, leaving two Type I terms and one Type II term. -/
theorem vonMangoldt_apply_of_gt {U : ℝ} (V : ℝ) {n : ℕ} (hn : U < (n : ℝ)) :
    ArithmeticFunction.vonMangoldt n =
      (moebiusLow V * ArithmeticFunction.log) n -
        (typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n +
        (mangoldtHigh U * typeIIKernel V) n := by
  rw [vonMangoldt_apply_four_part U V n, mangoldtLow_def, truncLe_apply_of_gt _ hn, zero_add]

/-! ### 3. Support, Low-Range Cancellation, and Pointwise Magnitude Bounds -/

/-- Support bound for Vaughan's Type I kernel: whenever $U V < (n : \mathbb{R})$,
$a_{U,V}(n) = 0$. -/
theorem typeIKernel_eq_zero_of_gt (U V : ℝ) {n : ℕ} (hn : U * V < (n : ℝ)) :
    typeIKernel U V n = 0 := by
  rw [typeIKernel_def, mangoldtLow_def, moebiusLow_def]
  exact truncLe_mul_truncLe_apply_eq_zero_of_gt U V _ _ hn

/-- Natural-cutoff specialization of `typeIKernel_eq_zero_of_gt`: when $U V < n$ in `ℕ`,
`typeIKernel (U : ℝ) (V : ℝ) n = 0`. -/
theorem typeIKernel_natCast_eq_zero_of_gt {U V n : ℕ} (hn : U * V < n) :
    typeIKernel (U : ℝ) (V : ℝ) n = 0 :=
  typeIKernel_eq_zero_of_gt (U : ℝ) (V : ℝ) (by exact_mod_cast hn)

/-- At `n = 1`, `typeIKernel U V 1 = 0` for all cutoffs `U, V` since $\Lambda(1) = 0$. -/
theorem typeIKernel_one (U V : ℝ) : typeIKernel U V 1 = 0 := by
  simp

private lemma abs_moebiusLow_le_one (V : ℝ) (n : ℕ) : |moebiusLow V n| ≤ 1 := by
  rw [moebiusLow_apply]
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · norm_num

/-- Pointwise logarithmic bound $|a_{U,V}(n)| \le \log n$ valid for all $U, V \in \mathbb{R}$ and
all $n \in \mathbb{N}$ (using $\sum_{d \mid n} \Lambda(d) = \log n$ and $|\mu(n/d)| \le 1$). -/
theorem abs_typeIKernel_le_log (U V : ℝ) (n : ℕ) : |typeIKernel U V n| ≤ Real.log n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [typeIKernel_apply]
  calc
    |∑ p ∈ n.divisorsAntidiagonal, mangoldtLow U p.1 * moebiusLow V p.2|
      ≤ ∑ p ∈ n.divisorsAntidiagonal, |mangoldtLow U p.1 * moebiusLow V p.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt p.1 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hnn : 0 ≤ mangoldtLow U p.1 :=
        truncLe_nonneg U (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) p.1
      have hle : mangoldtLow U p.1 ≤ ArithmeticFunction.vonMangoldt p.1 :=
        truncLe_le_self U (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg) p.1
      rw [abs_mul, abs_of_nonneg hnn]
      calc
        mangoldtLow U p.1 * |moebiusLow V p.2|
          ≤ ArithmeticFunction.vonMangoldt p.1 * 1 :=
          mul_le_mul hle (abs_moebiusLow_le_one V p.2) (abs_nonneg _)
            ArithmeticFunction.vonMangoldt_nonneg
        _ = ArithmeticFunction.vonMangoldt p.1 := mul_one _
    _ = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d :=
      Nat.sum_divisorsAntidiagonal fun d _ ↦ ArithmeticFunction.vonMangoldt d
    _ = Real.log n := ArithmeticFunction.vonMangoldt_sum

/-- Low-range Möbius inversion identity: for $(k : \mathbb{R}) \le V$, every divisor of $k$ lies
at or below $V$, so $(\mu_{\le V} * \zeta)(k) = 1(k)$. -/
theorem moebiusLow_mul_zeta_apply_of_le {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
      (1 : ArithmeticFunction ℝ) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  have hcongr :
      ∑ d ∈ k.divisors, moebiusLow V d =
        ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    exact truncLe_apply_of_le _ ((Nat.cast_le.mpr (Nat.divisor_le hd)).trans hk)
  have hmz :
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) k =
        ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [hcongr, ← hmz, ArithmeticFunction.coe_moebius_mul_coe_zeta]

/-- Exact low-range cancellation for the Type I zeta convolution: whenever
$(m : \mathbb{R}) \le V$, $(a_{U,V} * \zeta)(m) = \Lambda_{\le U}(m)$. -/
theorem typeIKernel_mul_zeta_apply_of_le_right (U : ℝ) {V : ℝ} {m : ℕ} (hmV : (m : ℝ) ≤ V) :
    (typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m = mangoldtLow U m := by
  rw [typeIKernel_def, mul_assoc, ArithmeticFunction.mul_apply]
  have hcongr :
      ∑ p ∈ m.divisorsAntidiagonal,
          mangoldtLow U p.1 *
            (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) p.2 =
        ∑ p ∈ m.divisorsAntidiagonal,
          mangoldtLow U p.1 * (1 : ArithmeticFunction ℝ) p.2 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2_mem : p.2 ∈ m.divisors := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    have hp2_le : (p.2 : ℝ) ≤ V := (Nat.cast_le.mpr (Nat.divisor_le hp2_mem)).trans hmV
    rw [moebiusLow_mul_zeta_apply_of_le hp2_le]
  rw [hcongr, ← ArithmeticFunction.mul_apply, mul_one]

/-- Simultaneous low-range identity: when $(m : \mathbb{R}) \le U$ and $(m : \mathbb{R}) \le V$,
$(a_{U,V} * \zeta)(m) = \Lambda(m)$, canceling $\Lambda_{\le U}(m)$ in Vaughan's decomposition. -/
theorem typeIKernel_mul_zeta_apply_of_le {U V : ℝ} {m : ℕ} (hmU : (m : ℝ) ≤ U)
    (hmV : (m : ℝ) ≤ V) :
    (typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m =
      ArithmeticFunction.vonMangoldt m := by
  rw [typeIKernel_mul_zeta_apply_of_le_right U hmV, mangoldtLow_def, truncLe_apply_of_le _ hmU]

/-- On the low range $(m : \mathbb{R}) \le V$, the logarithmic Type I piece
$(\mu_{\le V} * \log)(m)$ alone reproduces $\Lambda(m)$. -/
theorem moebiusLow_mul_log_apply_of_le {V : ℝ} {m : ℕ} (hmV : (m : ℝ) ≤ V) :
    (moebiusLow V * ArithmeticFunction.log) m = ArithmeticFunction.vonMangoldt m := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta, ← mul_assoc,
    mul_comm (moebiusLow V) ArithmeticFunction.vonMangoldt, mul_assoc,
    ArithmeticFunction.mul_apply]
  have hcongr :
      ∑ p ∈ m.divisorsAntidiagonal,
          ArithmeticFunction.vonMangoldt p.1 *
            (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) p.2 =
        ∑ p ∈ m.divisorsAntidiagonal,
          ArithmeticFunction.vonMangoldt p.1 * (1 : ArithmeticFunction ℝ) p.2 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2_mem : p.2 ∈ m.divisors := Nat.snd_mem_divisors_of_mem_antidiagonal hp
    rw [moebiusLow_mul_zeta_apply_of_le ((Nat.cast_le.mpr (Nat.divisor_le hp2_mem)).trans hmV)]
  rw [hcongr, ← ArithmeticFunction.mul_apply, mul_one]

/-- Support bound for Vaughan's Type II kernel: whenever $(k : \mathbb{R}) \le V$,
$b_V(k) = 0$ (in particular $b_V(1) = 0$ for $V \ge 1$). -/
theorem typeIIKernel_eq_zero_of_le {V : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ V) :
    typeIIKernel V k = 0 := by
  rw [typeIIKernel_apply]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  exact absurd hd.2 (not_lt.mpr ((Nat.cast_le.mpr (Nat.divisor_le hd.1)).trans hk))

/-- Explicit vanishing at $k = 1$ when $1 \le V$. -/
theorem typeIIKernel_one_of_one_le {V : ℝ} (hV : 1 ≤ V) : typeIIKernel V 1 = 0 :=
  typeIIKernel_eq_zero_of_le (by simpa only [Nat.cast_one] using hV)

/-- Divisor-count bound $|b_V(k)| \le \tau(k)$ valid for all $V \in \mathbb{R}$ and
$k \in \mathbb{N}$. -/
theorem abs_typeIIKernel_le_divisors_card (V : ℝ) (k : ℕ) :
    |typeIIKernel V k| ≤ (k.divisors.card : ℝ) := by
  rw [typeIIKernel_apply]
  calc
    |∑ d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)),
          |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (1 : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ ≤ ∑ _d ∈ k.divisors, (1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
    _ = (k.divisors.card : ℝ) := by simp

/-- Sharper divisor-count bound $|b_V(k)| \le \tau(k) - 1$ for $1 \le V$ and $1 \le k$, since the
unit divisor $d = 1$ is excluded from the filter $d > V$. -/
theorem abs_typeIIKernel_le_divisors_card_sub_one {V : ℝ} (hV : 1 ≤ V) {k : ℕ} (hk : 1 ≤ k) :
    |typeIIKernel V k| ≤ (k.divisors.card : ℝ) - 1 := by
  have h1_mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hk)
  have hsub : k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)) ⊆ k.divisors.erase 1 := by
    intro d hd
    rw [Finset.mem_filter] at hd
    refine Finset.mem_erase.mpr ⟨?_, hd.1⟩
    rintro rfl
    norm_num at hd
    linarith
  rw [typeIIKernel_apply]
  calc
    |∑ d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)),
          |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ k.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (1 : ℝ) :=
      Finset.sum_le_sum fun d _ ↦ by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    _ ≤ ∑ _d ∈ k.divisors.erase 1, (1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
    _ = ((k.divisors.erase 1).card : ℝ) := by simp
    _ = (k.divisors.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem h1_mem, Nat.cast_sub (Finset.card_pos.mpr ⟨1, h1_mem⟩),
        Nat.cast_one]

/-! ### 4. Generalized $k$-Fold Heath-Brown–Vaughan Resolvent Identity -/

/-- Approximate-inverse resolvent defect $D_V = 1 - \mu_{\le V} * \zeta$ in
`ArithmeticFunction ℝ`. -/
noncomputable def resolventDefect (V : ℝ) : ArithmeticFunction ℝ :=
  1 - moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

/-- Definitional formula for `resolventDefect`. -/
theorem resolventDefect_def (V : ℝ) :
    resolventDefect V = 1 - moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := rfl

/-- `resolventDefect V` coincides with Vaughan's Type II kernel `typeIIKernel V`. -/
theorem resolventDefect_eq_typeIIKernel (V : ℝ) : resolventDefect V = typeIIKernel V :=
  (typeIIKernel_eq_one_sub V).symm

@[simp]
theorem resolventDefect_apply (V : ℝ) (n : ℕ) :
    resolventDefect V n =
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ V < (d : ℝ)), (ArithmeticFunction.moebius d : ℝ) := by
  rw [resolventDefect_eq_typeIIKernel, typeIIKernel_apply]

/-- Geometric resolvent identity in `ArithmeticFunction ℝ`: for every $k \in \mathbb{N}$,
$1 - D_V^k = \left(\sum_{j=0}^{k-1} D_V^j\right) * (\mu_{\le V} * \zeta)$. -/
theorem one_sub_resolventDefect_pow (V : ℝ) (k : ℕ) :
    1 - resolventDefect V ^ k =
      (∑ j ∈ Finset.range k, resolventDefect V ^ j) *
        (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  have hgeom := geom_sum_mul_neg (resolventDefect V) k
  rw [resolventDefect_def, sub_sub_cancel] at hgeom
  rw [← resolventDefect_def] at hgeom
  exact hgeom.symm

/-- **Heath-Brown's $k$-fold Vaughan identity** in `ArithmeticFunction ℝ`:
$\Lambda = \sum_{j=0}^{k-1} D_V^j * \mu_{\le V} * \log + D_V^k * \Lambda$. -/
theorem vonMangoldt_eq_heathBrown (V : ℝ) (k : ℕ) :
    ArithmeticFunction.vonMangoldt =
      (∑ j ∈ Finset.range k, resolventDefect V ^ j * moebiusLow V * ArithmeticFunction.log) +
        resolventDefect V ^ k * ArithmeticFunction.vonMangoldt := by
  have h1 := congrArg (· * ArithmeticFunction.vonMangoldt) (one_sub_resolventDefect_pow V k)
  simp only [sub_mul, one_mul] at h1
  have hrhs :
      (∑ j ∈ Finset.range k, resolventDefect V ^ j) *
          (moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
          ArithmeticFunction.vonMangoldt =
        ∑ j ∈ Finset.range k, resolventDefect V ^ j * moebiusLow V * ArithmeticFunction.log := by
    rw [mul_assoc (∑ j ∈ Finset.range k, resolventDefect V ^ j),
      mul_assoc (moebiusLow V), ArithmeticFunction.zeta_mul_vonMangoldt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  rw [hrhs] at h1
  exact eq_add_of_sub_eq h1

/-- Specialization of Heath-Brown's identity at $k = 1$: truncated Möbius inversion
$\Lambda = \mu_{\le V} * \log + D_V * \Lambda$. -/
theorem vonMangoldt_eq_heathBrown_one (V : ℝ) :
    ArithmeticFunction.vonMangoldt =
      moebiusLow V * ArithmeticFunction.log +
        resolventDefect V * ArithmeticFunction.vonMangoldt := by
  simpa using vonMangoldt_eq_heathBrown V 1

/-- Specialization of Heath-Brown's identity at $k = 2$: quadratic resolvent decomposition
$\Lambda = \mu_{\le V} * \log + D_V * \mu_{\le V} * \log + D_V^2 * \Lambda$. -/
theorem vonMangoldt_eq_heathBrown_two (V : ℝ) :
    ArithmeticFunction.vonMangoldt =
      moebiusLow V * ArithmeticFunction.log +
        resolventDefect V * moebiusLow V * ArithmeticFunction.log +
        resolventDefect V ^ 2 * ArithmeticFunction.vonMangoldt := by
  have h := vonMangoldt_eq_heathBrown V 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_mul] at h
  exact h

/-- Bridge from Heath-Brown's resolvent remainder $D_V * \Lambda$ to Vaughan's four-part identity:
splitting $\Lambda = \Lambda_{\le U} + \Lambda_{> U}$ inside $D_V * \Lambda$ yields
$\Lambda_{\le U} - a_{U,V} * \zeta + \Lambda_{> U} * b_V$, recovering `vonMangoldt_eq_four_part`. -/
theorem resolventDefect_mul_vonMangoldt_eq (U V : ℝ) :
    resolventDefect V * ArithmeticFunction.vonMangoldt =
      mangoldtLow U - typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
        mangoldtHigh U * typeIIKernel V := by
  calc
    resolventDefect V * ArithmeticFunction.vonMangoldt
      = resolventDefect V * (mangoldtLow U + mangoldtHigh U) := by rw [mangoldtLow_add_mangoldtHigh]
    _ = (1 - moebiusLow V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) * mangoldtLow U +
          mangoldtHigh U * typeIIKernel V := by
      rw [mul_add, resolventDefect_eq_typeIIKernel, mul_comm (typeIIKernel V) (mangoldtHigh U),
        ← typeIIKernel_eq_one_sub]
    _ = mangoldtLow U - typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
          mangoldtHigh U * typeIIKernel V := by
      rw [typeIKernel_def]
      ring

/-- Any nonzero value of the $k$-fold resolvent power $D_V^k(n)$ forces $n$ to factor as a product
of $k$ natural numbers each strictly greater than $V$. -/
theorem exists_fin_prod_gt_of_resolventDefect_pow_ne_zero {V : ℝ} {k n : ℕ}
    (hne : (resolventDefect V ^ k) n ≠ 0) :
    ∃ f : Fin k → ℕ, (∏ i, f i = n) ∧ ∀ i, V < (f i : ℝ) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hne
    by_cases hn1 : n = 1
    · exact ⟨Fin.elim0, by simp [hn1], fun i ↦ Fin.elim0 i⟩
    · exact absurd (ArithmeticFunction.one_apply_ne hn1) hne
  | succ m ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply] at hne
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hleft_ne : resolventDefect V p.1 ≠ 0 := left_ne_zero_of_mul hp_ne
    have hp1_gt : V < (p.1 : ℝ) := by
      by_contra hle
      rw [not_lt] at hle
      rw [resolventDefect_eq_typeIIKernel, typeIIKernel_eq_zero_of_le hle] at hleft_ne
      exact hleft_ne rfl
    obtain ⟨g, hg_prod, hg_gt⟩ := ih (right_ne_zero_of_mul hp_ne)
    refine ⟨Fin.cons p.1 g, ?_, fun i ↦ Fin.cases hp1_gt (fun j ↦ hg_gt j) i⟩
    rw [Fin.prod_cons, hg_prod, (Nat.mem_divisorsAntidiagonal.mp hp_mem).1]

/-- Sharp integer support floor for $D_V^k$: for every $V \ge 0$ and $k \in \mathbb{N}$,
$(D_V^k)(n) = 0$ for all $n < (\lfloor V \rfloor_+ + 1)^k$. -/
theorem resolventDefect_pow_eq_zero_of_lt_floor_succ_pow {V : ℝ} (hV : 0 ≤ V) {k n : ℕ}
    (hn : n < (⌊V⌋₊ + 1) ^ k) : (resolventDefect V ^ k) n = 0 := by
  by_contra hne
  obtain ⟨f, rfl, hf_gt⟩ := exists_fin_prod_gt_of_resolventDefect_pow_ne_zero hne
  have hle : (⌊V⌋₊ + 1) ^ k ≤ ∏ i : Fin k, f i := by
    simpa using Finset.pow_card_le_prod Finset.univ f (⌊V⌋₊ + 1) fun i _ ↦
      Nat.succ_le_of_lt ((Nat.floor_lt hV).mpr (hf_gt i))
  exact absurd hn (not_lt.mpr hle)

/-- Real power support bound for $D_V^k$: for $V \ge 1$ and $k \ge 1$, $(D_V^k)(n) = 0$ whenever
$(n : \mathbb{R}) \le V^k$. -/
theorem resolventDefect_pow_eq_zero_of_le {V : ℝ} (hV : 1 ≤ V) {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : (n : ℝ) ≤ V ^ k) : (resolventDefect V ^ k) n = 0 := by
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  by_contra hne
  obtain ⟨f, rfl, hf_gt⟩ := exists_fin_prod_gt_of_resolventDefect_pow_ne_zero hne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hlt : V ^ (m + 1) < ((∏ i : Fin (m + 1), f i : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Fin.prod_univ_succ, pow_succ']
    have htail : V ^ m ≤ ∏ j : Fin m, (f j.succ : ℝ) := by
      calc
        V ^ m = ∏ _j : Fin m, V := by simp
        _ ≤ ∏ j : Fin m, (f j.succ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hV0) fun j _ ↦ (hf_gt j.succ).le
    have hpos_tail : 0 < ∏ j : Fin m, (f j.succ : ℝ) :=
      Finset.prod_pos fun j _ ↦ hV0.trans_lt (hf_gt j.succ)
    calc
      V * V ^ m ≤ V * ∏ j : Fin m, (f j.succ : ℝ) := mul_le_mul_of_nonneg_left htail hV0
      _ < (f 0 : ℝ) * ∏ j : Fin m, (f j.succ : ℝ) := mul_lt_mul_of_pos_right (hf_gt 0) hpos_tail
  exact absurd hlt (not_lt.mpr hn)

/-! ### 5. Summatory Four-Part and Three-Part Decompositions -/

section SummatoryModule

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Type 0 short-range summatory piece
$S_0(U, N; w) = \sum_{1 \le n \le \min(N, \lfloor U \rfloor_+)} \Lambda(n) \cdot w(n)$. -/
noncomputable def sumTypeZero (U : ℝ) (N : ℕ) (w : ℕ → M) : M :=
  ∑ n ∈ Finset.Icc 1 (min N ⌊U⌋₊), ArithmeticFunction.vonMangoldt n • w n

/-- Definitional formula for `sumTypeZero`. -/
theorem sumTypeZero_def (U : ℝ) (N : ℕ) (w : ℕ → M) :
    sumTypeZero U N w = ∑ n ∈ Finset.Icc 1 (min N ⌊U⌋₊), ArithmeticFunction.vonMangoldt n • w n :=
  rfl

@[simp]
theorem sumTypeZero_zero (U : ℝ) (N : ℕ) : sumTypeZero U N (0 : ℕ → M) = 0 := by
  simp [sumTypeZero_def]

/-- Type I logarithmic progression sum $S_{\mathrm{I},\log}(V, N; w)$. -/
noncomputable def sumTypeILog (V : ℝ) (N : ℕ) (w : ℕ → M) : M :=
  ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
    (ArithmeticFunction.moebius m : ℝ) • ∑ k ∈ Finset.Icc 1 (N / m), Real.log k • w (m * k)

/-- Definitional formula for `sumTypeILog`. -/
theorem sumTypeILog_def (V : ℝ) (N : ℕ) (w : ℕ → M) :
    sumTypeILog V N w =
      ∑ m ∈ Finset.Icc 1 ⌊V⌋₊,
        (ArithmeticFunction.moebius m : ℝ) •
          ∑ k ∈ Finset.Icc 1 (N / m), Real.log k • w (m * k) := rfl

@[simp]
theorem sumTypeILog_zero (V : ℝ) (N : ℕ) : sumTypeILog V N (0 : ℕ → M) = 0 := by
  simp [sumTypeILog_def]

/-- Type I convolution progression sum $S_{\mathrm{I},\mathrm{conv}}(U, V, N; w)$. -/
noncomputable def sumTypeIConv (U V : ℝ) (N : ℕ) (w : ℕ → M) : M :=
  ∑ m ∈ Finset.Icc 1 ⌊U * V⌋₊, typeIKernel U V m • ∑ k ∈ Finset.Icc 1 (N / m), w (m * k)

/-- Definitional formula for `sumTypeIConv`. -/
theorem sumTypeIConv_def (U V : ℝ) (N : ℕ) (w : ℕ → M) :
    sumTypeIConv U V N w =
      ∑ m ∈ Finset.Icc 1 ⌊U * V⌋₊, typeIKernel U V m • ∑ k ∈ Finset.Icc 1 (N / m), w (m * k) := rfl

@[simp]
theorem sumTypeIConv_zero (U V : ℝ) (N : ℕ) : sumTypeIConv U V N (0 : ℕ → M) = 0 := by
  simp [sumTypeIConv_def]

/-- Type II bilinear summatory piece $S_{\mathrm{II}}(U, V, N; w)$. -/
noncomputable def sumTypeII (U V : ℝ) (N : ℕ) (w : ℕ → M) : M :=
  ∑ m ∈ Finset.Ioc ⌊U⌋₊ N,
    ArithmeticFunction.vonMangoldt m • ∑ k ∈ Finset.Ioc ⌊V⌋₊ (N / m), typeIIKernel V k • w (m * k)

/-- Definitional formula for `sumTypeII`. -/
theorem sumTypeII_def (U V : ℝ) (N : ℕ) (w : ℕ → M) :
    sumTypeII U V N w =
      ∑ m ∈ Finset.Ioc ⌊U⌋₊ N,
        ArithmeticFunction.vonMangoldt m •
          ∑ k ∈ Finset.Ioc ⌊V⌋₊ (N / m), typeIIKernel V k • w (m * k) := rfl

@[simp]
theorem sumTypeII_zero (U V : ℝ) (N : ℕ) : sumTypeII U V N (0 : ℕ → M) = 0 := by
  simp [sumTypeII_def]

/-- Symmetric hyperbolic pair-filter representation of `sumTypeII` over pairs $(m, k)$ satisfying
$U < m$, $V < k$, and $m k \le N$. -/
theorem sumTypeII_eq_sum_filter (U V : ℝ) (N : ℕ) (w : ℕ → M) :
    sumTypeII U V N w =
      ∑ p ∈ (Finset.Ioc ⌊U⌋₊ N ×ˢ Finset.Ioc ⌊V⌋₊ N).filter (fun p : ℕ × ℕ ↦ p.1 * p.2 ≤ N),
        (ArithmeticFunction.vonMangoldt p.1 * typeIIKernel V p.2) • w (p.1 * p.2) := by
  rw [sumTypeII_def]
  have hsmul :
      (∑ m ∈ Finset.Ioc ⌊U⌋₊ N,
          ArithmeticFunction.vonMangoldt m •
            ∑ k ∈ Finset.Ioc ⌊V⌋₊ (N / m), typeIIKernel V k • w (m * k)) =
        ∑ m ∈ Finset.Ioc ⌊U⌋₊ N,
          ∑ k ∈ Finset.Ioc ⌊V⌋₊ (N / m),
            (ArithmeticFunction.vonMangoldt m * typeIIKernel V k) • w (m * k) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_smul _ _ _).symm
  rw [hsmul, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ (x.1, x.2)) (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, k⟩ hx
    rw [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ioc] at hx
    rcases hx with ⟨⟨hmU, hmN⟩, hkV, hkNm⟩
    have hm_pos : 0 < m := Nat.zero_lt_of_lt hmU
    have hmk : m * k ≤ N := mul_comm k m ▸ (Nat.le_div_iff_mul_le hm_pos).mp hkNm
    have hkN : k ≤ N := (Nat.le_mul_of_pos_left k hm_pos).trans hmk
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hmU, hmN⟩, Finset.mem_Ioc.mpr ⟨hkV, hkN⟩⟩, hmk⟩
  · rintro ⟨m, k⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc] at hp
    rcases hp with ⟨⟨⟨hmU, hmN⟩, hkV, _⟩, hmk⟩
    have hkNm : k ≤ N / m :=
      (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hmU)).mpr (mul_comm m k ▸ hmk)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hmU, hmN⟩, Finset.mem_Ioc.mpr ⟨hkV, hkNm⟩⟩
  · rintro ⟨m, k⟩ _
    rfl
  · rintro ⟨m, k⟩ _
    rfl
  · rintro ⟨m, k⟩ _
    rfl

private lemma sum_Icc_divisorsAntidiagonal_nat {E : Type*} [AddCommMonoid E] (N : ℕ)
    (g : ℕ → ℕ → E) :
    ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, g p.1 p.2 =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / m), g m k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.2.1, x.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, m, k⟩ hx
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨⟨_, hnN⟩, hmk, hn0⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmk.symm ▸ hn0))
    have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmk.symm ▸ hn0))
    have hmN : m ≤ N := (hmk ▸ Nat.le_mul_of_pos_right m hk0).trans hnN
    have hkN : k ≤ N / m := (Nat.le_div_iff_mul_le hm0).mpr (mul_comm m k ▸ hmk.trans_le hnN)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm0, hmN⟩, Finset.mem_Icc.mpr ⟨hk0, hkN⟩⟩
  · rintro ⟨m, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hm1, _⟩, hk1, hkNm⟩
    have hmk_pos : 1 ≤ m * k := Nat.mul_pos hm1 hk1
    have hmkN : m * k ≤ N := mul_comm k m ▸ (Nat.le_div_iff_mul_le hm1).mp hkNm
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmkN⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hmk_pos⟩⟩
  · rintro ⟨n, m, k⟩ hx
    rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    ext
    · exact hx.2.1
    · rfl
  · rintro ⟨m, k⟩ _
    rfl
  · rintro ⟨n, m, k⟩ _
    rfl

private lemma sum_Icc_conv_smul_nat (N : ℕ) (a b : ArithmeticFunction ℝ) (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ((a * b) n) • w n =
      ∑ m ∈ Finset.Icc 1 N, a m • ∑ k ∈ Finset.Icc 1 (N / m), b k • w (m * k) := by
  calc
    ∑ n ∈ Finset.Icc 1 N, ((a * b) n) • w n
      = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, a p.1 • (b p.2 • w (p.1 * p.2)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [mul_smul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / m), a m • (b k • w (m * k)) :=
      sum_Icc_divisorsAntidiagonal_nat N (fun m k ↦ a m • (b k • w (m * k)))
    _ = ∑ m ∈ Finset.Icc 1 N, a m • ∑ k ∈ Finset.Icc 1 (N / m), b k • w (m * k) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm

private lemma sum_Icc_mangoldtLow_eq {U : ℝ} (hU : 0 ≤ U) (N : ℕ) (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, mangoldtLow U n • w n = sumTypeZero U N w := by
  rw [sumTypeZero_def]
  have hsub : Finset.Icc 1 (min N ⌊U⌋₊) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (min_le_left N ⌊U⌋₊)
  refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm.trans ?_
  · rw [Finset.mem_Icc] at hn hnot
    have hnU : ¬ (n : ℝ) ≤ U := fun hle ↦ hnot ⟨hn.1, le_min hn.2 (Nat.le_floor hle)⟩
    rw [mangoldtLow_apply, ite_eq_right hnU, zero_smul]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hnU : (n : ℝ) ≤ U :=
      (Nat.cast_le.mpr (hn.2.trans (min_le_right N ⌊U⌋₊))).trans (Nat.floor_le hU)
    rw [mangoldtLow_apply, ite_eq_left hnU]

private lemma sum_Icc_cutoff_outer {X : ℝ} (hX : 0 ≤ X) (N : ℕ) (a : ℕ → ℝ) (inner : ℕ → ℕ → M)
    (hsupp : ∀ m : ℕ, X < (m : ℝ) → a m = 0) :
    ∑ m ∈ Finset.Icc 1 N, a m • ∑ k ∈ Finset.Icc 1 (N / m), inner m k =
      ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, a m • ∑ k ∈ Finset.Icc 1 (N / m), inner m k := by
  rcases le_total N ⌊X⌋₊ with hle | hle
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_
    rw [Finset.mem_Icc] at hm hnot
    rw [Nat.div_eq_of_lt (lt_of_not_ge fun h ↦ hnot ⟨hm.1, h⟩)]
    simp
  · refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun m hm hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hm hnot
    rw [hsupp m ((Nat.floor_lt hX).mp (lt_of_not_ge fun h ↦ hnot ⟨hm.1, h⟩)), zero_smul]

private lemma sum_Icc_moebiusLow_log_eq {V : ℝ} (hV : 0 ≤ V) (N : ℕ) (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ((moebiusLow V * ArithmeticFunction.log) n) • w n =
      sumTypeILog V N w := by
  rw [sum_Icc_conv_smul_nat, sumTypeILog_def]
  simp_rw [ArithmeticFunction.log_apply]
  rw [sum_Icc_cutoff_outer hV N (moebiusLow V) (fun m k ↦ Real.log k • w (m * k))
    (fun m hm ↦ truncLe_apply_of_gt _ hm)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [moebiusLow_apply, ite_eq_left ((Nat.cast_le.mpr hm.2).trans (Nat.floor_le hV))]

private lemma sum_Icc_typeIKernel_zeta_eq {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (N : ℕ)
    (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N,
        ((typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) • w n =
      sumTypeIConv U V N w := by
  rw [sum_Icc_conv_smul_nat, sumTypeIConv_def]
  have hinner : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 (N / m),
          ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) k) • w (m * k)) =
        ∑ k ∈ Finset.Icc 1 (N / m), w (m * k) := fun m ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rw [ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1),
        Nat.cast_one, one_smul]
  simp_rw [hinner]
  exact sum_Icc_cutoff_outer (mul_nonneg hU hV) N (typeIKernel U V) (fun m k ↦ w (m * k))
    (fun _ hm ↦ typeIKernel_eq_zero_of_gt U V hm)

private lemma sum_Icc_mangoldtHigh_typeIIKernel_eq {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (N : ℕ)
    (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ((mangoldtHigh U * typeIIKernel V) n) • w n =
      sumTypeII U V N w := by
  rw [sum_Icc_conv_smul_nat, sumTypeII_def]
  have hinner : ∀ m : ℕ,
      (∑ k ∈ Finset.Icc 1 (N / m), typeIIKernel V k • w (m * k)) =
        ∑ k ∈ Finset.Ioc ⌊V⌋₊ (N / m), typeIIKernel V k • w (m * k) := fun m ↦ by
    have hsub : Finset.Ioc ⌊V⌋₊ (N / m) ⊆ Finset.Icc 1 (N / m) := fun k hk ↦ by
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk.1), hk.2⟩
    refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc] at hnot
    have hkV : k ≤ ⌊V⌋₊ := le_of_not_gt fun h ↦ hnot ⟨h, hk.2⟩
    rw [typeIIKernel_eq_zero_of_le ((Nat.cast_le.mpr hkV).trans (Nat.floor_le hV)), zero_smul]
  simp_rw [hinner]
  have houter : Finset.Ioc ⌊U⌋₊ N ⊆ Finset.Icc 1 N := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt hm.1), hm.2⟩
  refine (Finset.sum_subset houter fun m hm hnot ↦ ?_).symm.trans ?_
  · rw [Finset.mem_Icc] at hm
    rw [Finset.mem_Ioc] at hnot
    have hmU : m ≤ ⌊U⌋₊ := le_of_not_gt fun h ↦ hnot ⟨h, hm.2⟩
    have hle : ¬ U < (m : ℝ) := not_lt.mpr ((Nat.cast_le.mpr hmU).trans (Nat.floor_le hU))
    rw [mangoldtHigh_apply, ite_eq_right hle, zero_smul]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ioc] at hm
    rw [mangoldtHigh_apply, ite_eq_left ((Nat.floor_lt hU).mp hm.1)]

/-- **Summatory four-part Vaughan identity** over `[Module ℝ M]`: for $U \ge 0$, $V \ge 0$,
$N \in \mathbb{N}$, and any weight $w : \mathbb{N} \to M$,
$\sum_{1 \le n \le N} \Lambda(n) \cdot w(n) =
S_0(U, N; w) + S_{\mathrm{I},\log}(V, N; w) - S_{\mathrm{I},\mathrm{conv}}(U, V, N; w) +
S_{\mathrm{II}}(U, V, N; w)$. -/
theorem sum_Icc_vonMangoldt_smul_eq_four_part {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (N : ℕ)
    (w : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n • w n =
      sumTypeZero U N w + sumTypeILog V N w - sumTypeIConv U V N w + sumTypeII U V N w := by
  calc
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n • w n
      = ∑ n ∈ Finset.Icc 1 N,
          (mangoldtLow U n • w n +
            ((moebiusLow V * ArithmeticFunction.log) n) • w n -
            ((typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) • w n +
            ((mangoldtHigh U * typeIIKernel V) n) • w n) :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [vonMangoldt_apply_four_part U V n, add_smul, sub_smul, add_smul]
    _ = (∑ n ∈ Finset.Icc 1 N, mangoldtLow U n • w n) +
          (∑ n ∈ Finset.Icc 1 N, ((moebiusLow V * ArithmeticFunction.log) n) • w n) -
          (∑ n ∈ Finset.Icc 1 N,
            ((typeIKernel U V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n) • w n) +
          (∑ n ∈ Finset.Icc 1 N, ((mangoldtHigh U * typeIIKernel V) n) • w n) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = sumTypeZero U N w + sumTypeILog V N w - sumTypeIConv U V N w + sumTypeII U V N w := by
      rw [sum_Icc_mangoldtLow_eq hU N w, sum_Icc_moebiusLow_log_eq hV N w,
        sum_Icc_typeIKernel_zeta_eq hU hV N w, sum_Icc_mangoldtHigh_typeIIKernel_eq hU hV N w]

private lemma Icc_sdiff_Icc_min_eq_Ioc (K N : ℕ) :
    Finset.Icc 1 N \ Finset.Icc 1 (min N K) = Finset.Ioc K N := by
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]
  omega

/-- **Summatory three-part Vaughan identity** on `(U, N]` over `[Module ℝ M]`: for $U \ge 0$,
$V \ge 0$, and $N \in \mathbb{N}$,
$\sum_{\lfloor U \rfloor_+ < n \le N} \Lambda(n) \cdot w(n) =
S_{\mathrm{I},\log}(V, N; w) - S_{\mathrm{I},\mathrm{conv}}(U, V, N; w) +
S_{\mathrm{II}}(U, V, N; w)$. -/
theorem sum_Ioc_floor_vonMangoldt_smul_eq_three_part {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (N : ℕ)
    (w : ℕ → M) :
    ∑ n ∈ Finset.Ioc ⌊U⌋₊ N, ArithmeticFunction.vonMangoldt n • w n =
      sumTypeILog V N w - sumTypeIConv U V N w + sumTypeII U V N w := by
  have hsub : Finset.Icc 1 (min N ⌊U⌋₊) ⊆ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right (min_le_left N ⌊U⌋₊)
  have hsplit := Finset.sum_sdiff hsub (f := fun n ↦ ArithmeticFunction.vonMangoldt n • w n)
  rw [Icc_sdiff_Icc_min_eq_Ioc, ← sumTypeZero_def,
    sum_Icc_vonMangoldt_smul_eq_four_part hU hV N w] at hsplit
  have hlin :
      (∑ n ∈ Finset.Ioc ⌊U⌋₊ N, ArithmeticFunction.vonMangoldt n • w n) + sumTypeZero U N w =
        (sumTypeILog V N w - sumTypeIConv U V N w + sumTypeII U V N w) + sumTypeZero U N w := by
    rw [hsplit]
    abel
  exact add_right_cancel hlin

/-- Natural-cutoff specialization of the three-part summatory Vaughan identity on `Finset.Ioc U N`
with zero side conditions on `U, V, N : ℕ`. -/
theorem sum_Ioc_vonMangoldt_smul_eq_three_part (U V N : ℕ) (w : ℕ → M) :
    ∑ n ∈ Finset.Ioc U N, ArithmeticFunction.vonMangoldt n • w n =
      sumTypeILog (V : ℝ) N w - sumTypeIConv (U : ℝ) (V : ℝ) N w +
        sumTypeII (U : ℝ) (V : ℝ) N w := by
  have h := sum_Ioc_floor_vonMangoldt_smul_eq_three_part (Nat.cast_nonneg U) (Nat.cast_nonneg V) N w
  simpa only [Nat.floor_natCast] using h

end SummatoryModule

section SummatoryComplex

/-- **Complex summatory four-part Vaughan identity** over `Finset.Icc 1 N` for any complex weight
`w : ℕ → ℂ`. -/
theorem sum_Icc_vonMangoldt_mul_complex_eq_four_part {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (N : ℕ)
    (w : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, w n * (ArithmeticFunction.vonMangoldt n : ℂ) =
      sumTypeZero U N w + sumTypeILog V N w - sumTypeIConv U V N w + sumTypeII U V N w := by
  simp_rw [mul_comm (w _) (ArithmeticFunction.vonMangoldt _ : ℂ), ← Complex.real_smul]
  exact sum_Icc_vonMangoldt_smul_eq_four_part hU hV N w

/-- **Complex summatory three-part Vaughan identity** over `Finset.Ioc U N` for natural cutoffs
`U, V, N : ℕ` and any complex weight `w : ℕ → ℂ`. -/
theorem sum_Ioc_vonMangoldt_mul_complex_eq_three_part (U V N : ℕ) (w : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc U N, w n * (ArithmeticFunction.vonMangoldt n : ℂ) =
      sumTypeILog (V : ℝ) N w - sumTypeIConv (U : ℝ) (V : ℝ) N w +
        sumTypeII (U : ℝ) (V : ℝ) N w := by
  simp_rw [mul_comm (w _) (ArithmeticFunction.vonMangoldt _ : ℂ), ← Complex.real_smul]
  exact sum_Ioc_vonMangoldt_smul_eq_three_part U V N w

end SummatoryComplex

/-! ### 6. Small-Parameter Sanity Checks and Sharpness Counterexamples -/

private lemma vonMangoldt_two : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
  ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two

private lemma vonMangoldt_three : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
  ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three

private lemma moebius_two : ArithmeticFunction.moebius 2 = -1 :=
  ArithmeticFunction.moebius_apply_prime Nat.prime_two

private lemma moebius_three : ArithmeticFunction.moebius 3 = -1 :=
  ArithmeticFunction.moebius_apply_prime Nat.prime_three

private lemma moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by norm_num)]
  norm_num

private lemma moebius_six : ArithmeticFunction.moebius 6 = 1 := by
  have hcop : Nat.Coprime 2 3 := by decide
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  rw [h6, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_two,
    moebius_three]
  norm_num

/-- **Sharpness Counterexample 2 (support boundary of `typeIIKernel`)**: for every prime $p$ and
every cutoff $1 \le V < p$, `typeIIKernel V p = -1` (hence `typeIIKernel V p ≠ 0`), showing that
$(k : \mathbb{R}) \le V$ in `typeIIKernel_eq_zero_of_le` is sharp and attaining equality in
`abs_typeIIKernel_le_divisors_card_sub_one`. -/
theorem typeIIKernel_prime_of_gt {V : ℝ} (hV : 1 ≤ V) {p : ℕ} (hp : p.Prime) (hpV : V < (p : ℝ)) :
    typeIIKernel V p = -1 := by
  rw [typeIIKernel_apply, hp.divisors, Finset.filter_insert]
  have h1 : ¬ V < ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    linarith
  rw [ite_eq_right h1, Finset.filter_singleton, ite_eq_left hpV, Finset.sum_singleton,
    ArithmeticFunction.moebius_apply_prime hp]
  norm_num

/-- Sanity check: `typeIIKernel 2 3 = -1` (prime $3 > 2$). -/
theorem typeIIKernel_two_three : typeIIKernel 2 3 = -1 :=
  typeIIKernel_prime_of_gt (by norm_num) Nat.prime_three (by norm_num)

/-- Sanity check: `typeIIKernel 2 4 = 0` (since $d = 4$ is the sole divisor of $4$ above $2$ and
$\mu(4) = 0$, whereas `typeIIKernel 1 4 = -1`). -/
theorem typeIIKernel_two_four : typeIIKernel 2 4 = 0 := by
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [typeIIKernel_apply, hdiv, Finset.filter_insert, ite_eq_right (by norm_num),
    Finset.filter_insert, ite_eq_right (by norm_num), Finset.filter_singleton,
    ite_eq_left (by norm_num), Finset.sum_singleton, moebius_four]
  norm_num

/-- Sanity check: `typeIIKernel 2 5 = -1` (prime $5 > 2$). -/
theorem typeIIKernel_two_five : typeIIKernel 2 5 = -1 :=
  typeIIKernel_prime_of_gt (by norm_num) (by norm_num) (by norm_num)

/-- Sanity check: `typeIIKernel 3 6 = 1` (since $d = 6$ is the sole divisor of $6$ above $3$ and
$\mu(6) = 1$). -/
theorem typeIIKernel_three_six : typeIIKernel 3 6 = 1 := by
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [typeIIKernel_apply, hdiv, Finset.filter_insert, ite_eq_right (by norm_num),
    Finset.filter_insert, ite_eq_right (by norm_num), Finset.filter_insert,
    ite_eq_right (by norm_num), Finset.filter_singleton, ite_eq_left (by norm_num),
    Finset.sum_singleton, moebius_six]
  norm_num

/-- Sanity check: `typeIKernel 2 2 2 = Real.log 2`. -/
theorem typeIKernel_two_two_two : typeIKernel 2 2 2 = Real.log 2 := by
  have hant : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
  rw [typeIKernel_apply, hant, Finset.sum_pair (by decide)]
  simp only [mangoldtLow_apply, moebiusLow_apply, ArithmeticFunction.vonMangoldt_apply_one,
    ArithmeticFunction.moebius_apply_one, vonMangoldt_two, moebius_two]
  norm_num

/-- Sanity check: `typeIKernel 2 2 4 = -Real.log 2`. -/
theorem typeIKernel_two_two_four : typeIKernel 2 2 4 = -Real.log 2 := by
  have hant : (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} := by decide
  rw [typeIKernel_apply, hant, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [mangoldtLow_apply, moebiusLow_apply, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, moebius_two]
  norm_num

/-- Sanity check: `typeIKernel 2 2 6 = 0` (since $6 > 2 \cdot 2$). -/
theorem typeIKernel_two_two_six : typeIKernel 2 2 6 = 0 :=
  typeIKernel_eq_zero_of_gt 2 2 (by norm_num)

/-- Sanity check: `typeIKernel 3 3 6 = -Real.log 6` (from $(2, 3)$ and $(3, 2)$). -/
theorem typeIKernel_three_three_six : typeIKernel 3 3 6 = -Real.log 6 := by
  have hant : (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} := by decide
  rw [typeIKernel_apply, hant, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp only [mangoldtLow_apply, moebiusLow_apply, ArithmeticFunction.vonMangoldt_apply_one,
    vonMangoldt_two, vonMangoldt_three, moebius_two, moebius_three]
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog6]
  norm_num
  ring

/-- **Sharpness Counterexample 1 (evaluation)**: at $n = 2$ and $(U, V) = (3, 3)$, the three-term
high-range expression in `vonMangoldt_apply_of_gt` evaluates to $0$. -/
theorem three_part_rhs_at_two_three_three_eq_zero :
    (moebiusLow 3 * ArithmeticFunction.log) 2 -
        (typeIKernel 3 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) 2 +
        (mangoldtHigh 3 * typeIIKernel 3) 2 = 0 := by
  have h1 : (moebiusLow 3 * ArithmeticFunction.log) 2 = ArithmeticFunction.vonMangoldt 2 :=
    moebiusLow_mul_log_apply_of_le (by norm_num)
  have h2 :
      (typeIKernel 3 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) 2 =
        ArithmeticFunction.vonMangoldt 2 :=
    typeIKernel_mul_zeta_apply_of_le (by norm_num) (by norm_num)
  have h3 : (mangoldtHigh 3 * typeIIKernel 3) 2 = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp2_le : (p.2 : ℝ) ≤ 3 :=
      (Nat.cast_le.mpr (Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hp))).trans
        (by norm_num)
    rw [typeIIKernel_eq_zero_of_le hp2_le, mul_zero]
  rw [h1, h2, h3, sub_self, add_zero]

/-- **Sharpness Counterexample 1 (strict necessity of $U < n$)**: at $n = 2$ with $U = 3, V = 3$,
$\Lambda(2) = \log 2 > 0$ whereas the three-term formula gives $0$, proving that
$U < (n : \mathbb{R})$ cannot be omitted in `vonMangoldt_apply_of_gt`. -/
theorem vonMangoldt_two_ne_three_part_at_three_three :
    ArithmeticFunction.vonMangoldt 2 ≠
      (moebiusLow 3 * ArithmeticFunction.log) 2 -
        (typeIKernel 3 3 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) 2 +
        (mangoldtHigh 3 * typeIIKernel 3) 2 := by
  rw [three_part_rhs_at_two_three_three_eq_zero, vonMangoldt_two]
  exact ne_of_gt (Real.log_pos (by norm_num))

/-- Nonvanishing corollary of `typeIIKernel_prime_of_gt` at primes $p > V \ge 1$. -/
theorem typeIIKernel_prime_ne_zero_of_gt {V : ℝ} (hV : 1 ≤ V) {p : ℕ} (hp : p.Prime)
    (hpV : V < (p : ℝ)) : typeIIKernel V p ≠ 0 := by
  rw [typeIIKernel_prime_of_gt hV hp hpV]
  norm_num

private lemma resolventDefect_pow_apply_prime_pow_eq_zero_of_lt {V : ℝ} (hV : 1 ≤ V) {p : ℕ}
    (hp : p.Prime) {k m : ℕ} (hmk : m < k) :
    (resolventDefect V ^ k) (p ^ m) = 0 := by
  by_contra hne
  obtain ⟨f, hprod, hf_gt⟩ := exists_fin_prod_gt_of_resolventDefect_pow_ne_zero hne
  have hge_p : ∀ i : Fin k, p ≤ f i := fun i ↦ by
    have hfi_gt1 : 1 < f i := by exact_mod_cast hV.trans_lt (hf_gt i)
    have hdvd : f i ∣ p ^ m := hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [pow_zero] at hj
      omega
    · calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hj0)
        _ = f i := hj.symm
  have hpow_le : p ^ k ≤ p ^ m := by
    rw [← hprod]
    simpa using Finset.pow_card_le_prod Finset.univ f p fun i _ ↦ hge_p i
  exact absurd (Nat.pow_lt_pow_right hp.one_lt hmk) (not_lt.mpr hpow_le)

/-- Exact $k$-th prime-power evaluation of $D_V^k$: for every $V \ge 1$, every prime $p > V$, and
every $k \in \mathbb{N}$, $(D_V^k)(p^k) = (-1)^k$. -/
theorem resolventDefect_pow_apply_prime_pow {V : ℝ} (hV : 1 ≤ V) {p : ℕ} (hp : p.Prime)
    (hpV : V < (p : ℝ)) (k : ℕ) :
    (resolventDefect V ^ k) (p ^ k) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ resolventDefect V x * (resolventDefect V ^ m) y,
      Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ']
    have h0 : resolventDefect V (p ^ 0) = 0 := by
      rw [pow_zero, resolventDefect_eq_typeIIKernel]
      exact typeIIKernel_one_of_one_le hV
    rw [h0, zero_mul, add_zero, Finset.sum_range_succ']
    have htail :
        ∑ i ∈ Finset.range m,
            resolventDefect V (p ^ (i + 2)) *
              (resolventDefect V ^ m) (p ^ (m + 1) / p ^ (i + 2)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Nat.pow_div (by omega) hp.pos,
        resolventDefect_pow_apply_prime_pow_eq_zero_of_lt hV hp (by omega), mul_zero]
    have hdiv1 : p ^ (m + 1) / p ^ 1 = p ^ m := by
      rw [pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [htail, zero_add, hdiv1, pow_one, ih, resolventDefect_eq_typeIIKernel,
      typeIIKernel_prime_of_gt hV hp hpV, pow_succ']

/-- **Sharpness Counterexample 3 (vanishing below $9$)**: at $V = 2$, $(D_2^2)(n) = 0$ for every
integer $n < 9$ (and in particular for all $n \le 4$). -/
theorem resolventDefect_two_sq_eq_zero_of_lt_nine {n : ℕ} (hn : n < 9) :
    (resolventDefect 2 ^ 2) n = 0 := by
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  refine resolventDefect_pow_eq_zero_of_lt_floor_succ_pow (by norm_num) ?_
  rw [hfl]
  simpa using hn

/-- **Sharpness Counterexample 3 (nonvanishing at $n = 9 = 3^2 > 2^2$)**:
`(resolventDefect 2 ^ 2) 9 = 1`, showing that the $V^2$ threshold in
`resolventDefect_pow_eq_zero_of_le` cannot be extended to all integers above $V^2$. -/
theorem resolventDefect_two_sq_nine : (resolventDefect 2 ^ 2) 9 = 1 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, resolventDefect_pow_apply_prime_pow (by norm_num) Nat.prime_three (by norm_num) 2]
  norm_num

/-- Nonvanishing form of Sharpness Counterexample 3 at $V = 2, n = 9$. -/
theorem resolventDefect_two_sq_nine_ne_zero : (resolventDefect 2 ^ 2) 9 ≠ 0 := by
  rw [resolventDefect_two_sq_nine]
  norm_num

end NumberTheory.SieveMethods.VaughanDispersion.TruncatedDirichletRing
