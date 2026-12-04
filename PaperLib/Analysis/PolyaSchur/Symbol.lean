module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Analysis.PolyaSchur.RankTwo

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Operator Symbols, Differential Preservers, and Divergent-Symbol Witnesses

Formal and analytic operator symbols `G_T(z, w) = ∑ (-1)^k T[z^k] w^k / k!` for `ℝ`-linear
endomorphisms of `ℝ[X]`, linearity and single-term differential-operator closed forms, the
Borcea–Brändén three-case condition `Polynomial.BorceaBrandenCondition`, standard Lean axioms
infinite-rank
Hermite differential preservers (`xD - α D²` for `α > 0`), and sharpness witnesses (`xD + D²` and
a rank-one hyperbolicity preserver with everywhere divergent formal symbol outside `w = 0`).

## Main declarations

* `Polynomial.symbolCoeff`, `Polynomial.formalSymbol`, `Polynomial.symbolTerm`,
  `Polynomial.symbolFun`, `Polynomial.HasConvergentSymbol`: formal power-series symbol in
  `PowerSeries ℝ[X]` and analytic symbol `ℂ → ℂ → ℂ` via `tsum`, together with linearity APIs.
* `Polynomial.hasSum_symbolTerm_mul_iterate_derivative`,
  `Polynomial.symbolFun_mul_iterate_derivative`: closed-form symbol `P(z) (-w)^m exp(-zw)` for any
  single-term differential operator `f ↦ P * derivative^[m] f`.
* `Polynomial.BorceaBrandenCondition`: the three-case Borcea–Brändén classification predicate.
* `Polynomial.hermiteSymbolPreserverOp`,
  `Polynomial.isHyperbolicityPreserver_hermiteSymbolPreserverOp`,
  `Polynomial.symbolFun_hermiteSymbolPreserverOp_mem_realStableBivariateClosure`,
  `Polynomial.borceaBrandenCondition_hermiteSymbolPreserverOp`,
  `Polynomial.not_isRankAtMostTwoInterlacingOp_hermiteSymbolPreserverOp`: base case (under standard
  Lean axioms)
  proving that `xD - α D²` (`α > 0`) is an infinite-rank hyperbolicity preserver whose symbol
  converges to `-(z + α w) w exp(-zw) ∈ realStableBivariateClosure`.
* `Polynomial.divergentSymbolRankOneOp`,
  `Polynomial.isHyperbolicityPreserver_divergentSymbolRankOneOp`,
  `Polynomial.not_hasConvergentSymbol_divergentSymbolRankOneOp`: rank-one interlacing preserver
  `X^k ↦ (k!)^2 • 1` whose formal symbol diverges at `(0, w)` for every `w ≠ 0`, showing why
  rank-at-most-two operators in Borcea–Brändén's theorem cannot be required to have convergent
  symbols.
-/

@[expose] public section

open scoped Nat

namespace Polynomial

/-! ### Formal and analytic symbol of a linear operator on `ℝ[X]` -/

/-- The `k`-th polynomial coefficient `((-1)^k / k!) • T(X^k)` in the formal symbol of a linear
operator `T : ℝ[X] →ₗ[ℝ] ℝ[X]`. -/
noncomputable def symbolCoeff (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) : ℝ[X] :=
  ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • T (X ^ k)

theorem symbolCoeff_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) :
    symbolCoeff T k = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • T (X ^ k) := rfl

@[simp, grind =] theorem symbolCoeff_zero (k : ℕ) :
    symbolCoeff (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) k = 0 := by simp [symbolCoeff]

/-- The formal symbol `G_T(z, w) = ∑_{k=0}^∞ ((-1)^k / k!) T[z^k] w^k` of a linear operator
`T : ℝ[X] →ₗ[ℝ] ℝ[X]`, represented as a formal power series in `w` over `ℝ[X]`. -/
noncomputable def formalSymbol (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : PowerSeries ℝ[X] :=
  PowerSeries.mk (symbolCoeff T)

theorem formalSymbol_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    formalSymbol T = PowerSeries.mk (symbolCoeff T) := rfl

/-- Extracting the `k`-th coefficient of `formalSymbol T` recovers `symbolCoeff T k`. -/
@[simp, grind =] theorem coeff_formalSymbol (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) :
    PowerSeries.coeff k (formalSymbol T) = symbolCoeff T k :=
  PowerSeries.coeff_mk k (symbolCoeff T)

/-- The `k`-th complex term `((-1)^k * (T (X^k))(z) * w^k) / k!` of the symbol series of `T`
evaluated at `(z, w) ∈ ℂ²`. -/
noncomputable def symbolTerm (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k * aeval z (T (X ^ k)) * w ^ k) / (k.factorial : ℂ)

theorem symbolTerm_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm T z w k = ((-1 : ℂ) ^ k * aeval z (T (X ^ k)) * w ^ k) / (k.factorial : ℂ) := rfl

@[simp, grind =] theorem symbolTerm_zero_op (z w : ℂ) (k : ℕ) :
    symbolTerm (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) z w k = 0 := by simp [symbolTerm]

/-- The analytic symbol function `G_T(z, w) = ∑_{k=0}^∞ ((-1)^k T[z^k] w^k) / k!` evaluated via
`tsum` at `(z, w) ∈ ℂ²`. -/
noncomputable def symbolFun (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) : ℂ :=
  ∑' k : ℕ, symbolTerm T z w k

theorem symbolFun_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) :
    symbolFun T z w = ∑' k : ℕ, symbolTerm T z w k := rfl

@[simp, grind =] theorem symbolFun_zero_op (z w : ℂ) :
    symbolFun (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) z w = 0 := by simp [symbolFun]

/-- A linear operator `T : ℝ[X] →ₗ[ℝ] ℝ[X]` has a convergent symbol if the defining series
`∑_{k=0}^∞ ((-1)^k T[z^k] w^k) / k!` is summable in `ℂ` at every `(z, w) ∈ ℂ²`. -/
def HasConvergentSymbol (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  ∀ z w : ℂ, Summable (symbolTerm T z w)

theorem hasConvergentSymbol_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    HasConvergentSymbol T = ∀ z w : ℂ, Summable (symbolTerm T z w) := rfl

@[simp, grind =] theorem hasConvergentSymbol_iff {T : ℝ[X] →ₗ[ℝ] ℝ[X]} :
    HasConvergentSymbol T ↔ ∀ z w : ℂ, Summable (symbolTerm T z w) := Iff.rfl

theorem hasConvergentSymbol_zero : HasConvergentSymbol (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) := fun z w ↦ by
  have h0 : symbolTerm (0 : ℝ[X] →ₗ[ℝ] ℝ[X]) z w = 0 := by ext k; simp
  rw [h0]; exact summable_zero

theorem symbolTerm_add (S T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm (S + T) z w k = symbolTerm S z w k + symbolTerm T z w k := by
  simp only [symbolTerm, LinearMap.add_apply, map_add]
  ring

theorem symbolTerm_sub (S T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm (S - T) z w k = symbolTerm S z w k - symbolTerm T z w k := by
  simp only [symbolTerm, LinearMap.sub_apply, map_sub]
  ring

theorem symbolTerm_smul (c : ℝ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm (c • T) z w k = (c : ℂ) * symbolTerm T z w k := by
  simp only [symbolTerm, LinearMap.smul_apply, map_smul, Complex.real_smul]
  ring

theorem symbolTerm_neg (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) (k : ℕ) :
    symbolTerm (-T) z w k = -symbolTerm T z w k := by
  simp only [symbolTerm, LinearMap.neg_apply, map_neg]
  ring

/-- The sum of two operators with convergent symbols has a convergent symbol. -/
theorem hasConvergentSymbol_add {S T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : HasConvergentSymbol S) (hT : HasConvergentSymbol T) :
    HasConvergentSymbol (S + T) := fun z w ↦ by
  change Summable fun k ↦ symbolTerm (S + T) z w k
  simp_rw [symbolTerm_add]
  exact (hS z w).add (hT z w)

/-- The difference of two operators with convergent symbols has a convergent symbol. -/
theorem hasConvergentSymbol_sub {S T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : HasConvergentSymbol S) (hT : HasConvergentSymbol T) :
    HasConvergentSymbol (S - T) := fun z w ↦ by
  change Summable fun k ↦ symbolTerm (S - T) z w k
  simp_rw [symbolTerm_sub]
  exact (hS z w).sub (hT z w)

/-- Any real scalar multiple of an operator with convergent symbol has a convergent symbol. -/
theorem hasConvergentSymbol_smul (c : ℝ) {T : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hT : HasConvergentSymbol T) :
    HasConvergentSymbol (c • T) := fun z w ↦ by
  change Summable fun k ↦ symbolTerm (c • T) z w k
  simp_rw [symbolTerm_smul]
  exact (hT z w).mul_left (c : ℂ)

/-- Additivity of `symbolFun` at any point `(z, w)` where both symbol series are summable. -/
theorem symbolFun_add {S T : ℝ[X] →ₗ[ℝ] ℝ[X]} {z w : ℂ}
    (hS : Summable (symbolTerm S z w)) (hT : Summable (symbolTerm T z w)) :
    symbolFun (S + T) z w = symbolFun S z w + symbolFun T z w := by
  simp_rw [symbolFun, symbolTerm_add]
  exact hS.tsum_add hT

/-- Subtractivity of `symbolFun` at any point `(z, w)` where both symbol series are summable. -/
theorem symbolFun_sub {S T : ℝ[X] →ₗ[ℝ] ℝ[X]} {z w : ℂ}
    (hS : Summable (symbolTerm S z w)) (hT : Summable (symbolTerm T z w)) :
    symbolFun (S - T) z w = symbolFun S z w - symbolFun T z w := by
  simp_rw [symbolFun, symbolTerm_sub]
  exact hS.tsum_sub hT

/-- Scalar homogeneity of `symbolFun`. -/
theorem symbolFun_smul (c : ℝ) (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (z w : ℂ) :
    symbolFun (c • T) z w = (c : ℂ) * symbolFun T z w := by
  simp_rw [symbolFun, symbolTerm_smul]
  exact tsum_mul_left

/-! ### Closed-form symbol of single-term differential operators -/

/-- Any linear operator `T` acting on monomials as `T (X^k) = P * derivative^[m] (X^k)` has `k`-th
symbol term `0` for `k < m` and `P(z) (-w)^m ((-zw)^(k-m) / (k-m)!)` for `k ≥ m`. -/
theorem symbolTerm_of_apply_X_pow_eq_mul_iterate_derivative {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (m : ℕ)
    (P : ℝ[X]) (hT : ∀ k : ℕ, T (X ^ k) = P * derivative^[m] (X ^ k)) (z w : ℂ) (k : ℕ) :
    symbolTerm T z w k =
      if m ≤ k then
        aeval z P * (-w) ^ m * ((-(z * w)) ^ (k - m) / ((k - m).factorial : ℂ))
      else 0 := by
  simp only [symbolTerm, hT k, iterate_derivative_X_pow_eq_C_mul,
    map_mul, aeval_C, map_pow, aeval_X, Complex.coe_algebraMap, Complex.ofReal_natCast]
  split_ifs with hmk
  · have hfac : (((k - m).factorial : ℂ) * (k.descFactorial m : ℂ)) = (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hmk
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
    have hpow : (-1 : ℂ) ^ k * z ^ (k - m) * w ^ k = (-w) ^ m * (-(z * w)) ^ (k - m) := by
      have h1 : (-1 : ℂ) ^ k = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmk]
      have h2 : w ^ k = w ^ m * w ^ (k - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmk]
      rw [h1, h2, neg_pow w, neg_pow (z * w), mul_pow]
      ring
    rw [div_eq_iff hk_ne]
    calc
      (-1 : ℂ) ^ k * (aeval z P * ((k.descFactorial m : ℂ) * z ^ (k - m))) * w ^ k =
          aeval z P * (k.descFactorial m : ℂ) * ((-1 : ℂ) ^ k * z ^ (k - m) * w ^ k) := by ring
      _ = aeval z P * (k.descFactorial m : ℂ) * ((-w) ^ m * (-(z * w)) ^ (k - m)) := by rw [hpow]
      _ = aeval z P * (-w) ^ m * ((-(z * w)) ^ (k - m) / ((k - m).factorial : ℂ)) *
            (((k - m).factorial : ℂ) * (k.descFactorial m : ℂ)) := by
          field_simp [hkm_ne]
      _ = aeval z P * (-w) ^ m * ((-(z * w)) ^ (k - m) / ((k - m).factorial : ℂ)) *
            (k.factorial : ℂ) := by rw [hfac]
  · have hlt : k < m := Nat.lt_of_not_ge hmk
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

/-- Any linear operator `T` acting on monomials as `T (X^k) = P * derivative^[m] (X^k)` has symbol
series summing unconditionally to `P(z) (-w)^m exp(-zw)` at every `(z, w) ∈ ℂ²`. -/
theorem hasSum_symbolTerm_mul_iterate_derivative {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (m : ℕ) (P : ℝ[X])
    (hT : ∀ k : ℕ, T (X ^ k) = P * derivative^[m] (X ^ k)) (z w : ℂ) :
    HasSum (symbolTerm T z w) (aeval z P * (-w) ^ m * Complex.exp (-(z * w))) := by
  rw [← hasSum_nat_add_iff' m]
  have hfin : (∑ k ∈ Finset.range m, symbolTerm T z w k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [symbolTerm_of_apply_X_pow_eq_mul_iterate_derivative m P hT]
    simp [not_le.mpr (Finset.mem_range.mp hk)]
  rw [hfin, sub_zero]
  have hshift : (fun j : ℕ ↦ symbolTerm T z w (j + m)) =
      fun j : ℕ ↦ aeval z P * (-w) ^ m * ((-(z * w)) ^ j / (j.factorial : ℂ)) := by
    funext j
    rw [symbolTerm_of_apply_X_pow_eq_mul_iterate_derivative m P hT]
    simp
  rw [hshift]
  have hexp : HasSum (fun j : ℕ ↦ (-(z * w)) ^ j / (j.factorial : ℂ)) (Complex.exp (-(z * w))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-(z * w))
  exact hexp.mul_left (aeval z P * (-w) ^ m)

/-- Closed-form formula for the analytic symbol of an operator satisfying
`T (X^k) = P * derivative^[m] (X^k)`. -/
theorem symbolFun_mul_iterate_derivative {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (m : ℕ) (P : ℝ[X])
    (hT : ∀ k : ℕ, T (X ^ k) = P * derivative^[m] (X ^ k)) (z w : ℂ) :
    symbolFun T z w = aeval z P * (-w) ^ m * Complex.exp (-(z * w)) :=
  (hasSum_symbolTerm_mul_iterate_derivative m P hT z w).tsum_eq

/-! ### The Borcea–Brändén three-case condition -/

/-- The three-case Borcea–Brändén characterization condition for a linear operator
`T : ℝ[X] →ₗ[ℝ] ℝ[X]`: either
(a) `T` is a rank-at-most-two interlacing operator,
(b) `T` has a convergent symbol with `G_T(z, w) ∈ realStableBivariateClosure`, or
(c) `T` has a convergent symbol with `G_T(z, -w) ∈ realStableBivariateClosure`. -/
def BorceaBrandenCondition (T : ℝ[X] →ₗ[ℝ] ℝ[X]) : Prop :=
  IsRankAtMostTwoInterlacingOp T ∨
    (HasConvergentSymbol T ∧ symbolFun T ∈ realStableBivariateClosure) ∨
    (HasConvergentSymbol T ∧ (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure)

theorem borceaBrandenCondition_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    BorceaBrandenCondition T =
      (IsRankAtMostTwoInterlacingOp T ∨
        (HasConvergentSymbol T ∧ symbolFun T ∈ realStableBivariateClosure) ∨
        (HasConvergentSymbol T ∧ (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure)) :=
  rfl

@[simp, grind =] theorem borceaBrandenCondition_iff {T : ℝ[X] →ₗ[ℝ] ℝ[X]} :
    BorceaBrandenCondition T ↔
      IsRankAtMostTwoInterlacingOp T ∨
        (HasConvergentSymbol T ∧ symbolFun T ∈ realStableBivariateClosure) ∨
        (HasConvergentSymbol T ∧ (fun z w ↦ symbolFun T z (-w)) ∈ realStableBivariateClosure) :=
  Iff.rfl

/-! ### Base case (under standard Lean axioms): the infinite-rank Hermite differential preserver `xD
  - α D²` -/

/-- The second-order Hermite differential operator `f ↦ X * f' - C α * f''` on `ℝ[X]`. -/
noncomputable def hermiteSymbolPreserverOp (α : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (LinearMap.mulLeft ℝ X).comp derivative - α • (derivative.comp derivative)

@[simp, grind =] theorem hermiteSymbolPreserverOp_apply (α : ℝ) (f : ℝ[X]) :
    hermiteSymbolPreserverOp α f = X * f.derivative - C α * f.derivative.derivative := by
  simp [hermiteSymbolPreserverOp, smul_eq_C_mul]

/-- Base case (under standard Lean axioms): for every `α > 0`, `hermiteSymbolPreserverOp α` (`xD - α
  D²`) is a
hyperbolicity preserver. -/
theorem isHyperbolicityPreserver_hermiteSymbolPreserverOp {α : ℝ} (hα : 0 < α) :
    IsHyperbolicityPreserver (hermiteSymbolPreserverOp α) := fun p hp ↦ by
  rw [hermiteSymbolPreserverOp_apply]
  exact hp.derivative.X_mul_sub_C_mul_derivative hα

/-- For every `α ∈ ℝ`, `hermiteSymbolPreserverOp α` has an everywhere convergent symbol. -/
theorem hasConvergentSymbol_hermiteSymbolPreserverOp (α : ℝ) :
    HasConvergentSymbol (hermiteSymbolPreserverOp α) := by
  have h1 : HasConvergentSymbol ((LinearMap.mulLeft ℝ X).comp derivative) := fun z w ↦
    hasSum_symbolTerm_mul_iterate_derivative 1 X (fun _ ↦ rfl) z w |>.summable
  have h2 : HasConvergentSymbol (derivative.comp derivative) := fun z w ↦
    hasSum_symbolTerm_mul_iterate_derivative 2 1
      (fun f ↦ by simp [Function.iterate_succ_apply']) z w |>.summable
  exact hasConvergentSymbol_sub h1 (hasConvergentSymbol_smul α h2)

/-- Closed-form symbol of `hermiteSymbolPreserverOp α`:
`G_{xD - α D²}(z, w) = -((z + α w) w) exp(-zw)`. -/
theorem symbolFun_hermiteSymbolPreserverOp (α : ℝ) (z w : ℂ) :
    symbolFun (hermiteSymbolPreserverOp α) z w =
      -((z + (α : ℂ) * w) * w) * Complex.exp (-(z * w)) := by
  let T₁ : ℝ[X] →ₗ[ℝ] ℝ[X] := (LinearMap.mulLeft ℝ X).comp derivative
  let T₂ : ℝ[X] →ₗ[ℝ] ℝ[X] := derivative.comp derivative
  have hs1 := hasSum_symbolTerm_mul_iterate_derivative (T := T₁) 1 X (fun _ ↦ rfl) z w
  have hs2 := hasSum_symbolTerm_mul_iterate_derivative (T := T₂) 2 1
    (fun f ↦ by simp [T₂, Function.iterate_succ_apply']) z w
  change symbolFun (T₁ - α • T₂) z w = _
  rw [symbolFun_sub hs1.summable ((hasConvergentSymbol_smul α
    (fun z' w' ↦ (hasSum_symbolTerm_mul_iterate_derivative (T := T₂) 2 1
      (fun f ↦ by simp [T₂, Function.iterate_succ_apply']) z' w').summable)) z w),
    symbolFun_smul, symbolFun_def T₁, symbolFun_def T₂, hs1.tsum_eq, hs2.tsum_eq]
  simp only [aeval_X, map_one]
  ring

/-- For `α > 0`, the symbol of `hermiteSymbolPreserverOp α` belongs to
`realStableBivariateClosure`. -/
theorem symbolFun_hermiteSymbolPreserverOp_mem_realStableBivariateClosure {α : ℝ} (hα : 0 < α) :
    symbolFun (hermiteSymbolPreserverOp α) ∈ realStableBivariateClosure := by
  have h : symbolFun (hermiteSymbolPreserverOp α) =
      fun z w : ℂ ↦ -((z + (α : ℂ) * w) * w) * Complex.exp (-(z * w)) :=
    funext₂ (symbolFun_hermiteSymbolPreserverOp α)
  rw [h]
  exact neg_add_smul_mul_exp_neg_mul_mem_realStableBivariateClosure hα

/-- Verification (under standard Lean axioms) that `hermiteSymbolPreserverOp α` (`α > 0`) satisfies
  case (b) of
`BorceaBrandenCondition`. -/
theorem borceaBrandenCondition_hermiteSymbolPreserverOp {α : ℝ} (hα : 0 < α) :
    BorceaBrandenCondition (hermiteSymbolPreserverOp α) :=
  Or.inr (Or.inl ⟨hasConvergentSymbol_hermiteSymbolPreserverOp α,
    symbolFun_hermiteSymbolPreserverOp_mem_realStableBivariateClosure hα⟩)

/-- For every `α ∈ ℝ`, `hermiteSymbolPreserverOp α` has range of cardinal rank `≥ 3`, and hence
is NOT a rank-at-most-two interlacing operator (showing that the transcendental symbol branch of
`BorceaBrandenCondition` is genuinely non-redundant). -/
theorem not_isRankAtMostTwoInterlacingOp_hermiteSymbolPreserverOp (α : ℝ) :
    ¬ IsRankAtMostTwoInterlacingOp (hermiteSymbolPreserverOp α) := by
  intro h2
  have hrk := rank_range_le_two_of_isRankAtMostTwoInterlacingOp h2
  have h3 : (3 : Cardinal) ≤ Module.rank ℝ (LinearMap.range (hermiteSymbolPreserverOp α)) := by
    rw [show (3 : Cardinal) = ((3 : ℕ) : Cardinal) by norm_num, Module.le_rank_iff]
    let p : Fin 3 → ℝ[X] := ![X, X ^ 2, X ^ 3]
    let v : Fin 3 → LinearMap.range (hermiteSymbolPreserverOp α) :=
      fun i ↦ ⟨hermiteSymbolPreserverOp α (p i), ⟨p i, rfl⟩⟩
    refine ⟨v, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
    have hval : (∑ i : Fin 3, g i • (v i : ℝ[X])) = 0 := by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        using congrArg Subtype.val hg
    have hp0 : hermiteSymbolPreserverOp α X = X := by simp
    have hp1 : hermiteSymbolPreserverOp α (X ^ 2) = C 2 * X ^ 2 - C (2 * α) := by
      rw [hermiteSymbolPreserverOp_apply]
      simp only [derivative_X_pow, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
        derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X, mul_one, C_mul, C_ofNat]
      ring
    have hp2 : hermiteSymbolPreserverOp α (X ^ 3) = C 3 * X ^ 3 - C (6 * α) * X := by
      rw [hermiteSymbolPreserverOp_apply]
      simp only [derivative_X_pow, Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 from rfl,
        derivative_mul, derivative_ofNat, zero_mul, zero_add, show (2 - 1 : ℕ) = 1 from rfl,
        pow_one, C_mul, C_ofNat]
      ring
    have hexp : g 0 • (X : ℝ[X]) + g 1 • (C 2 * X ^ 2 - C (2 * α)) +
        g 2 • (C 3 * X ^ 3 - C (6 * α) * X) = 0 := by
      simpa only [Fin.sum_univ_three, v, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, hp0, hp1, hp2] using hval
    have hg2 : g 2 = 0 := by
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 3) hexp
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
      norm_num at hc
      linarith
    have hg1 : g 1 = 0 := by
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 2) hexp
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc
      norm_num at hc
      linarith
    have hg0 : g 0 = 0 := by
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff 1) hexp
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_sub, coeff_C_mul,
        coeff_X_pow, coeff_X, coeff_C, coeff_zero, hg2] at hc
      norm_num at hc
      linarith
    intro i; fin_cases i <;> assumption
  exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (2 : Cardinal) < 3) h3) hrk

/-! ### Sharpness witness (under standard Lean axioms): rank-one preserver with divergent formal
  symbol -/

/-- The `ℝ`-linear functional on `ℝ[X]` mapping each monomial `X^k` to `(k!)^2`. -/
noncomputable def sqFactorialFunctional : ℝ[X] →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ fun k : ℕ ↦ ((k.factorial : ℝ) ^ 2)

@[simp, grind =] theorem sqFactorialFunctional_X_pow (k : ℕ) :
    sqFactorialFunctional (X ^ k) = (k.factorial : ℝ) ^ 2 := by
  have h := (Polynomial.basisMonomials ℝ).constr_basis ℝ (fun n : ℕ ↦ ((n.factorial : ℝ) ^ 2)) k
  simpa only [sqFactorialFunctional, coe_basisMonomials, monomial_one_right_eq_X_pow] using h

/-- The rank-one operator `f ↦ sqFactorialFunctional f • 1` on `ℝ[X]`. -/
noncomputable def divergentSymbolRankOneOp : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  rankTwoOp sqFactorialFunctional 0 1 0

@[simp, grind =] theorem divergentSymbolRankOneOp_apply (f : ℝ[X]) :
    divergentSymbolRankOneOp f = C (sqFactorialFunctional f) := by
  simp [divergentSymbolRankOneOp, rankTwoOp_apply, smul_eq_C_mul]

/-- `divergentSymbolRankOneOp` is a rank-at-most-two interlacing operator. -/
theorem isRankAtMostTwoInterlacingOp_divergentSymbolRankOneOp :
    IsRankAtMostTwoInterlacingOp divergentSymbolRankOneOp :=
  ⟨sqFactorialFunctional, 0, 1, 0,
    ⟨isRealHyperbolic_one, isRealHyperbolic_zero, Or.inr (Or.inl rfl)⟩, rfl⟩

/-- `divergentSymbolRankOneOp` unconditionally preserves hyperbolicity. -/
theorem isHyperbolicityPreserver_divergentSymbolRankOneOp :
    IsHyperbolicityPreserver divergentSymbolRankOneOp :=
  isHyperbolicityPreserver_of_isRankAtMostTwoInterlacingOp
    isRankAtMostTwoInterlacingOp_divergentSymbolRankOneOp

/-- For every `z, w ∈ ℂ` with `w ≠ 0`, the symbol series of `divergentSymbolRankOneOp` diverges at
`(z, w)` (`k`-th term `(-1)^k * k! * w^k`). -/
theorem not_summable_symbolTerm_divergentSymbolRankOneOp (z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    ¬ Summable (symbolTerm divergentSymbolRankOneOp z w) := by
  intro hsum
  have hnorm : ∀ k : ℕ, ‖symbolTerm divergentSymbolRankOneOp z w k‖ =
      (k.factorial : ℝ) * ‖w‖ ^ k := fun k ↦ by
    have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hterm : symbolTerm divergentSymbolRankOneOp z w k =
        (-1 : ℂ) ^ k * (k.factorial : ℂ) * w ^ k := by
      simp only [symbolTerm, divergentSymbolRankOneOp_apply, sqFactorialFunctional_X_pow,
        aeval_C, Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_natCast]
      field_simp [hk_ne]
    rw [hterm, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, norm_pow]
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ (k.factorial : ℝ) * ‖w‖ ^ k)
      Filter.atTop (nhds 0) := by
    have ht := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    simpa [hnorm] using ht.norm
  have ht2 : Filter.Tendsto (fun k : ℕ ↦ (‖w‖⁻¹) ^ k / (k.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp (‖w‖⁻¹ : ℝ)).summable.tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at hexp
  have hprod : Filter.Tendsto
      (fun k : ℕ ↦ ((k.factorial : ℝ) * ‖w‖ ^ k) * ((‖w‖⁻¹) ^ k / (k.factorial : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using ht1.mul ht2
  have heq : (fun k : ℕ ↦ ((k.factorial : ℝ) * ‖w‖ ^ k) * ((‖w‖⁻¹) ^ k / (k.factorial : ℝ))) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    rw [inv_pow]
    field_simp [hk_ne, hw_ne]
  rw [heq] at hprod
  exact zero_ne_one (tendsto_nhds_unique hprod tendsto_const_nhds)

/-- `divergentSymbolRankOneOp` does NOT have an everywhere convergent symbol on `ℂ²`, despite
being a hyperbolicity preserver. -/
theorem not_hasConvergentSymbol_divergentSymbolRankOneOp :
    ¬ HasConvergentSymbol divergentSymbolRankOneOp :=
  fun h ↦ not_summable_symbolTerm_divergentSymbolRankOneOp 0 one_ne_zero (h 0 1)

end Polynomial

