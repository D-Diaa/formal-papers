module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.SumPrimeReciprocals

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Degree-$n$ Standard Euler Products, Satake Log Series, and $\mathrm{Re}(s) > 1$ Nonvanishing

Degree-$n$ local Satake parameters, contragredient conjugation, isobaric direct sums,
inverse-polynomial local Euler factors, Taylor logarithmic prime-power series, global Euler
product convergence, holomorphicity, and nonvanishing on $\mathrm{Re}(s) > 1 + \theta$ (and on
$\mathrm{Re}(s) > 1$ in the tempered case $\theta = 0$), following H. Jacquet and J. A. Shalika
(1976), *A non-vanishing theorem for zeta functions of $\mathrm{GL}_n$*, *Invent. Math.* 38, 1–16,
§1:

* **Local Satake parameters, contragredient dual, and isobaric direct sums**:
  `conjSatake`, `isobaricSumSatake`, `IsBoundedExponentSatake`, `IsTemperedSatake`, and
  `IsSubcriticalSatake`, with exponent monotonicity and closure under conjugation and `Fin.append`.
* **Inverse-polynomial local Euler factors and power sums**:
  `satakePowerSum`, `satakeLocalPoly`, and `satakeLocalFactor`, with root norm bounds
  $\|\alpha_{p,j} p^{-s}\| \le p^{\theta - \mathrm{Re}(s)} < 1$ and nonvanishing on
  $\theta < \mathrm{Re}(s)$.
* **Local logarithmic expansion and global prime-power log series**:
  `satakeLogPrimeTerm`, `standardLogSeries`, and `standardEulerProd`, proving
  $\exp(\mathrm{satakeLogPrimeTerm}) = \mathrm{satakeLocalFactor}$ and uniform geometric
  majorization summing against `Nat.Primes.summable_rpow` on $\mathrm{Re}(s) > 1 + \theta$.
* **Global Euler product convergence, holomorphicity, nonvanishing, and functoriality**:
  `HasProd` and `∏'` convergence to `standardEulerProd`, nonvanishing on $\mathrm{Re}(s) > 1$,
  holomorphicity via `Complex.differentiableOn_tsum_of_summable_norm`, single-prime Euler factor
  stripping, contragredient conjugation symmetry
  $L^S(\sigma - i t, \tilde{\pi}) = \overline{L^S(\sigma + i t, \pi)}$, and isobaric direct-sum
  multiplicativity $L^S(s, \pi_1 \boxplus \pi_2) = L^S(s, \pi_1) L^S(s, \pi_2)$.
* **Higher-rank automorphic witnesses and $\mathrm{Re}(s) = 1$ divergence sharpness**:
  tempered degree-$2$ antipodal unitary witness `antipodalUnitarySatake` ($1 + p^{-2s}$),
  non-self-dual degree-$3$ unitary witness `nonSelfDualUnitarySatake`, and divergence of both
  `not_summable_two_div_primes` and `not_summable_satakeLogPrimeTerm_trivialRankTwoSatake_one`
  at $s = 1$ for `trivialRankTwoSatake`.

## Main declarations

- `Automorphic.EdgeLineNonvanishing.conjSatake`,
  `Automorphic.EdgeLineNonvanishing.isobaricSumSatake`,
  `Automorphic.EdgeLineNonvanishing.IsBoundedExponentSatake`,
  `Automorphic.EdgeLineNonvanishing.IsTemperedSatake`,
  `Automorphic.EdgeLineNonvanishing.IsSubcriticalSatake`
- `Automorphic.EdgeLineNonvanishing.satakePowerSum`,
  `Automorphic.EdgeLineNonvanishing.satakeLocalPoly`,
  `Automorphic.EdgeLineNonvanishing.satakeLocalFactor`,
  `Automorphic.EdgeLineNonvanishing.satakeLocalPoly_ne_zero_of_bound`,
  `Automorphic.EdgeLineNonvanishing.satakeLocalFactor_ne_zero_of_bound`
- `Automorphic.EdgeLineNonvanishing.satakeLogPrimeTerm`,
  `Automorphic.EdgeLineNonvanishing.standardLogSeries`,
  `Automorphic.EdgeLineNonvanishing.standardEulerProd`,
  `Automorphic.EdgeLineNonvanishing.cexp_tsum_satakePowerSum_eq_satakeLocalFactor`,
  `Automorphic.EdgeLineNonvanishing.summable_satakeLogPrimeTerm_of_isBoundedExponentSatake`,
  `Automorphic.EdgeLineNonvanishing.summable_satakeLogPrimeTerm_of_isTemperedSatake`
- `Automorphic.EdgeLineNonvanishing.hasProd_satakeLocalFactor_of_isBoundedExponentSatake`,
  `Automorphic.EdgeLineNonvanishing.hasProd_satakeLocalFactor_of_isTemperedSatake`,
  `Automorphic.EdgeLineNonvanishing.standardEulerProd_ne_zero`,
  `Automorphic.EdgeLineNonvanishing.differentiableOn_standardEulerProd_of_isTemperedSatake`,
  `Automorphic.EdgeLineNonvanishing.standardEulerProd_conjSatake_sub_mul_I`,
  `Automorphic.EdgeLineNonvanishing.standardEulerProd_isobaricSumSatake_of_isTemperedSatake`
- `Automorphic.EdgeLineNonvanishing.antipodalUnitarySatake`,
  `Automorphic.EdgeLineNonvanishing.nonSelfDualUnitarySatake`,
  `Automorphic.EdgeLineNonvanishing.trivialRankTwoSatake`,
  `Automorphic.EdgeLineNonvanishing.not_summable_two_div_primes`,
  `Automorphic.EdgeLineNonvanishing.not_summable_satakeLogPrimeTerm_trivialRankTwoSatake_one`
-/

@[expose] public section

open Complex Finset Filter
open scoped Topology

namespace Automorphic.EdgeLineNonvanishing

/-! ### Degree-$n$ local Satake parameters, contragredient duality, and isobaric sums -/

/-- Contragredient (complex-conjugate) degree-$n$ local Satake parameters
$\tilde{\alpha}_{p,j} = \overline{\alpha_{p,j}}$. -/
def conjSatake {n : ℕ} (α : ℕ → Fin n → ℂ) (p : ℕ) (j : Fin n) : ℂ :=
  starRingEnd ℂ (α p j)

/-- Coordinate evaluation of `conjSatake`. -/
@[scoped simp] theorem conjSatake_apply {n : ℕ} (α : ℕ → Fin n → ℂ) (p : ℕ) (j : Fin n) :
    conjSatake α p j = starRingEnd ℂ (α p j) := rfl

/-- Contragredient conjugation `conjSatake` is an involution. -/
@[scoped simp] theorem conjSatake_conjSatake {n : ℕ} (α : ℕ → Fin n → ℂ) :
    conjSatake (conjSatake α) = α := by
  funext p j
  simp [conjSatake]

/-- Contragredient conjugation preserves the complex norm of every local Satake parameter. -/
theorem norm_conjSatake {n : ℕ} (α : ℕ → Fin n → ℂ) (p : ℕ) (j : Fin n) :
    ‖conjSatake α p j‖ = ‖α p j‖ :=
  Complex.norm_conj (α p j)

/-- Isobaric direct-sum concatenation $\alpha_1 \boxplus \alpha_2$ via `Fin.append`. -/
def isobaricSumSatake {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ)
    (p : ℕ) : Fin (n₁ + n₂) → ℂ :=
  Fin.append (α₁ p) (α₂ p)

/-- Unfolding formula for `isobaricSumSatake`. -/
lemma isobaricSumSatake_def {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ) (p : ℕ) :
    isobaricSumSatake α₁ α₂ p = Fin.append (α₁ p) (α₂ p) := rfl

/-- Left block projection of `isobaricSumSatake` along `Fin.castAdd`. -/
@[scoped simp]
theorem isobaricSumSatake_castAdd {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ)
    (p : ℕ) (i : Fin n₁) :
    isobaricSumSatake α₁ α₂ p (Fin.castAdd n₂ i) = α₁ p i := by
  simp [isobaricSumSatake]

/-- Right block projection of `isobaricSumSatake` along `Fin.natAdd`. -/
@[scoped simp]
theorem isobaricSumSatake_natAdd {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ)
    (p : ℕ) (j : Fin n₂) :
    isobaricSumSatake α₁ α₂ p (Fin.natAdd n₁ j) = α₂ p j := by
  simp [isobaricSumSatake]

/-- Contragredient conjugation commutes with `isobaricSumSatake`. -/
theorem conjSatake_isobaricSumSatake {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ) :
    conjSatake (isobaricSumSatake α₁ α₂) =
      isobaricSumSatake (conjSatake α₁) (conjSatake α₂) := by
  funext p k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [conjSatake, isobaricSumSatake]
  · simp [conjSatake, isobaricSumSatake]

/-- Uniform exponent bound $\|\alpha_{p,j}\| \le p^\theta$ across all primes $p$ and $j$. -/
def IsBoundedExponentSatake {n : ℕ} (θ : ℝ) (α : ℕ → Fin n → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ (p : ℝ) ^ θ

/-- Ramanujan–Petersson temperedness bound $\|\alpha_{p,j}\| \le 1$ across all primes $p$. -/
def IsTemperedSatake {n : ℕ} (α : ℕ → Fin n → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1

/-- Jacquet–Shalika subcritical bound: $\exists \theta < 1/2$ with `IsBoundedExponentSatake`. -/
def IsSubcriticalSatake {n : ℕ} (α : ℕ → Fin n → ℂ) : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 ∧ IsBoundedExponentSatake θ α

/-- Temperedness coincides with `IsBoundedExponentSatake 0`. -/
theorem isTemperedSatake_iff_isBoundedExponentSatake_zero {n : ℕ} {α : ℕ → Fin n → ℂ} :
    IsTemperedSatake α ↔ IsBoundedExponentSatake 0 α := by
  simp [IsTemperedSatake, IsBoundedExponentSatake]

/-- Monotonicity of `IsBoundedExponentSatake` in $\theta_1 \le \theta_2$. -/
theorem IsBoundedExponentSatake.mono {n : ℕ} {θ₁ θ₂ : ℝ} {α : ℕ → Fin n → ℂ}
    (hθ : θ₁ ≤ θ₂) (hα : IsBoundedExponentSatake θ₁ α) : IsBoundedExponentSatake θ₂ α := by
  intro p hp j
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  exact (hα p hp j).trans (Real.rpow_le_rpow_of_exponent_le hp1 hθ)

/-- Every tempered Satake family satisfies `IsBoundedExponentSatake θ` for all $\theta \ge 0$. -/
theorem IsTemperedSatake.isBoundedExponentSatake_of_nonneg {n : ℕ} {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hθ : 0 ≤ θ) (hα : IsTemperedSatake α) :
    IsBoundedExponentSatake θ α :=
  (isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα).mono hθ

/-- Every tempered Satake family satisfies `IsSubcriticalSatake` via $\theta = 0$. -/
theorem IsTemperedSatake.isSubcriticalSatake {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) : IsSubcriticalSatake α :=
  ⟨0, by norm_num, isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα⟩

/-- Every `IsSubcriticalSatake` family satisfies `IsBoundedExponentSatake (1 / 2)`. -/
theorem IsSubcriticalSatake.isBoundedExponentSatake_half {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : IsSubcriticalSatake α) : IsBoundedExponentSatake (1 / 2) α := by
  rcases hα with ⟨θ, hθ, hbound⟩
  exact hbound.mono hθ.le

/-- Stability of `IsBoundedExponentSatake` under contragredient conjugation. -/
theorem IsBoundedExponentSatake.conjSatake {n : ℕ} {θ : ℝ} {α : ℕ → Fin n → ℂ}
    (hα : IsBoundedExponentSatake θ α) :
    IsBoundedExponentSatake θ (Automorphic.EdgeLineNonvanishing.conjSatake α) := by
  intro p hp j
  rw [norm_conjSatake]
  exact hα p hp j

/-- Stability of `IsTemperedSatake` under contragredient conjugation. -/
theorem IsTemperedSatake.conjSatake {n : ℕ} {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) :
    IsTemperedSatake (Automorphic.EdgeLineNonvanishing.conjSatake α) := by
  rw [isTemperedSatake_iff_isBoundedExponentSatake_zero] at hα ⊢
  exact hα.conjSatake

/-- Stability of `IsSubcriticalSatake` under contragredient conjugation. -/
theorem IsSubcriticalSatake.conjSatake {n : ℕ} {α : ℕ → Fin n → ℂ} (hα : IsSubcriticalSatake α) :
    IsSubcriticalSatake (Automorphic.EdgeLineNonvanishing.conjSatake α) := by
  rcases hα with ⟨θ, hθ, hbound⟩
  exact ⟨θ, hθ, hbound.conjSatake⟩

/-- Closure of `IsBoundedExponentSatake θ` under isobaric direct sums. -/
theorem IsBoundedExponentSatake.isobaricSumSatake {n₁ n₂ : ℕ} {θ : ℝ}
    {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsBoundedExponentSatake θ α₁) (h₂ : IsBoundedExponentSatake θ α₂) :
    IsBoundedExponentSatake θ (Automorphic.EdgeLineNonvanishing.isobaricSumSatake α₁ α₂) := by
  intro p hp k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa [Automorphic.EdgeLineNonvanishing.isobaricSumSatake] using h₁ p hp i
  · simpa [Automorphic.EdgeLineNonvanishing.isobaricSumSatake] using h₂ p hp j

/-- Closure of `IsTemperedSatake` under isobaric direct sums. -/
theorem IsTemperedSatake.isobaricSumSatake {n₁ n₂ : ℕ} {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) :
    IsTemperedSatake (Automorphic.EdgeLineNonvanishing.isobaricSumSatake α₁ α₂) := by
  rw [isTemperedSatake_iff_isBoundedExponentSatake_zero] at h₁ h₂ ⊢
  exact h₁.isobaricSumSatake h₂

/-- Closure of `IsSubcriticalSatake` under isobaric direct sums. -/
theorem IsSubcriticalSatake.isobaricSumSatake {n₁ n₂ : ℕ}
    {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsSubcriticalSatake α₁) (h₂ : IsSubcriticalSatake α₂) :
    IsSubcriticalSatake (Automorphic.EdgeLineNonvanishing.isobaricSumSatake α₁ α₂) := by
  rcases h₁ with ⟨θ₁, hθ₁, hb₁⟩
  rcases h₂ with ⟨θ₂, hθ₂, hb₂⟩
  exact ⟨max θ₁ θ₂, max_lt hθ₁ hθ₂,
    (hb₁.mono (le_max_left θ₁ θ₂)).isobaricSumSatake (hb₂.mono (le_max_right θ₁ θ₂))⟩

/-! ### Inverse-polynomial local Euler factors and Satake power sums -/

/-- The $m$-th Newton power sum $\sum_{j=1}^n \alpha_{p,j}^m$ of the Satake parameters at $p$. -/
def satakePowerSum {n : ℕ} (α : ℕ → Fin n → ℂ) (p m : ℕ) : ℂ :=
  ∑ j : Fin n, (α p j) ^ m

/-- Unfolding formula for `satakePowerSum`. -/
lemma satakePowerSum_def {n : ℕ} (α : ℕ → Fin n → ℂ) (p m : ℕ) :
    satakePowerSum α p m = ∑ j : Fin n, (α p j) ^ m := rfl

/-- At exponent $m = 0$, `satakePowerSum α p 0` equals the degree $n$. -/
@[scoped simp] theorem satakePowerSum_zero {n : ℕ} (α : ℕ → Fin n → ℂ) (p : ℕ) :
    satakePowerSum α p 0 = (n : ℂ) := by
  simp [satakePowerSum]

/-- At exponent $m = 1$, `satakePowerSum α p 1` is the Hecke trace $\sum_j \alpha_{p,j}$. -/
theorem satakePowerSum_one {n : ℕ} (α : ℕ → Fin n → ℂ) (p : ℕ) :
    satakePowerSum α p 1 = ∑ j : Fin n, α p j := by
  simp [satakePowerSum]

/-- Unramified inverse local Euler polynomial $\prod_{j=1}^n (1 - \alpha_{p,j} p^{-s})$ for
$p \notin S$, normalized to $1$ for $p \in S$. -/
noncomputable def satakeLocalPoly {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (p : ℕ) (s : ℂ) : ℂ :=
  if p ∈ S then 1 else ∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s))

/-- Unfolding formula for `satakeLocalPoly`. -/
lemma satakeLocalPoly_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalPoly S α p s =
      if p ∈ S then 1 else ∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)) := rfl

/-- At a ramified/excluded place $p \in S$, `satakeLocalPoly` equals $1$. -/
@[scoped simp] theorem satakeLocalPoly_of_mem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∈ S) (s : ℂ) : satakeLocalPoly S α p s = 1 :=
  ite_eq_left hp

/-- Outside $S$, `satakeLocalPoly` expands as the degree-$n$ local polynomial in $p^{-s}$. -/
theorem satakeLocalPoly_of_notMem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∉ S) (s : ℂ) :
    satakeLocalPoly S α p s = ∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)) :=
  ite_eq_right hp

/-- Local degree-$n$ Euler factor $L_p^S(s, \alpha) = P_p^S(s, \alpha)^{-1}$. -/
noncomputable def satakeLocalFactor {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (p : ℕ) (s : ℂ) : ℂ :=
  (satakeLocalPoly S α p s)⁻¹

/-- Unfolding formula for `satakeLocalFactor`. -/
lemma satakeLocalFactor_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalFactor S α p s = (satakeLocalPoly S α p s)⁻¹ := rfl

/-- At an excluded place $p \in S$, `satakeLocalFactor` equals $1$. -/
@[scoped simp] theorem satakeLocalFactor_of_mem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∈ S) (s : ℂ) : satakeLocalFactor S α p s = 1 := by
  rw [satakeLocalFactor, satakeLocalPoly_of_mem α hp, inv_one]

/-- Outside $S$, `satakeLocalFactor` is the inverse of the local Satake polynomial. -/
theorem satakeLocalFactor_of_notMem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∉ S) (s : ℂ) :
    satakeLocalFactor S α p s = (∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)))⁻¹ := by
  rw [satakeLocalFactor, satakeLocalPoly_of_notMem α hp]

/-- Contragredient conjugation conjugates every Newton power sum `satakePowerSum`. -/
theorem satakePowerSum_conjSatake {n : ℕ} (α : ℕ → Fin n → ℂ) (p m : ℕ) :
    satakePowerSum (conjSatake α) p m = starRingEnd ℂ (satakePowerSum α p m) := by
  simp [satakePowerSum, conjSatake]

/-- Additivity of Newton power sums `satakePowerSum` under `isobaricSumSatake`. -/
theorem satakePowerSum_isobaricSumSatake {n₁ n₂ : ℕ} (α₁ : ℕ → Fin n₁ → ℂ)
    (α₂ : ℕ → Fin n₂ → ℂ) (p m : ℕ) :
    satakePowerSum (isobaricSumSatake α₁ α₂) p m =
      satakePowerSum α₁ p m + satakePowerSum α₂ p m := by
  rw [satakePowerSum_def, satakePowerSum_def, satakePowerSum_def, Fin.sum_univ_add]
  simp [isobaricSumSatake]

/-- Norm bound $\| \sum_{j=1}^n \alpha_{p,j}^m \| \le n \, (p^\theta)^m$ under
`IsBoundedExponentSatake θ α`. -/
theorem norm_satakePowerSum_le {n : ℕ} {θ : ℝ} {α : ℕ → Fin n → ℂ}
    (hα : IsBoundedExponentSatake θ α) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ‖satakePowerSum α p m‖ ≤ (n : ℝ) * ((p : ℝ) ^ θ) ^ m := by
  calc
    ‖satakePowerSum α p m‖ ≤ ∑ j : Fin n, ‖(α p j) ^ m‖ := norm_sum_le univ _
    _ ≤ ∑ _j : Fin n, ((p : ℝ) ^ θ) ^ m := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hα p hp j) m
    _ = (n : ℝ) * ((p : ℝ) ^ θ) ^ m := by simp

/-- Tempered norm bound $\| \sum_{j=1}^n \alpha_{p,j}^m \| \le n$ at every prime $p$. -/
theorem norm_satakePowerSum_le_of_isTemperedSatake {n : ℕ} {α : ℕ → Fin n → ℂ}
    (hα : IsTemperedSatake α) {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ‖satakePowerSum α p m‖ ≤ (n : ℝ) := by
  have hb := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα
  simpa using norm_satakePowerSum_le hb hp m

private lemma natCast_cpow_conj (p : ℕ) (w : ℂ) :
    (p : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((p : ℂ) ^ w) := by
  have harg : ((p : ℂ)).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj (p : ℂ) w harg, Complex.conj_natCast]

/-- Pointwise root-term norm bound $\|\alpha \cdot p^{-s}\| \le p^{\theta - \mathrm{Re}(s)}$ for
$p \ge 2$ and $\|\alpha\| \le p^\theta$. -/
theorem norm_satakeRoot_le {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} {a s : ℂ} (ha : ‖a‖ ≤ (p : ℝ) ^ θ) :
    ‖a * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (θ - s.re) := by
  have hp_pos : 0 < p := by omega
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp_pos (-s), Complex.neg_re]
  calc
    ‖a‖ * (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ θ * (p : ℝ) ^ (-s.re) := by gcongr
    _ = (p : ℝ) ^ (θ - s.re) := by rw [sub_eq_add_neg, ← Real.rpow_add hp_rpos]

/-- Strict contractivity $\|\alpha \cdot p^{-s}\| < 1$ for $p \ge 2$, $\|\alpha\| \le p^\theta$,
and $\theta < \mathrm{Re}(s)$. -/
theorem norm_satakeRoot_lt_one {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} {a s : ℂ}
    (ha : ‖a‖ ≤ (p : ℝ) ^ θ) (hs : θ < s.re) : ‖a * (p : ℂ) ^ (-s)‖ < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (by omega)
  exact (norm_satakeRoot_le hp ha).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hs))

/-- Nonvanishing of $1 - \alpha \cdot p^{-s} \ne 0$ for $p \ge 2$, $\|\alpha\| \le p^\theta$, and
$\theta < \mathrm{Re}(s)$. -/
theorem one_sub_satakeRoot_ne_zero {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} {a s : ℂ}
    (ha : ‖a‖ ≤ (p : ℝ) ^ θ) (hs : θ < s.re) : 1 - a * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hsub
  have heq : 1 = a * (p : ℂ) ^ (-s) := sub_eq_zero.mp hsub
  have hlt : ‖a * (p : ℂ) ^ (-s)‖ < 1 := norm_satakeRoot_lt_one hp ha hs
  rw [← heq, norm_one] at hlt
  exact lt_irrefl (1 : ℝ) hlt

/-- Nonvanishing of `satakeLocalPoly S α p s` for $p \ge 2$ when $\|\alpha_{p,j}\| \le p^\theta$
and $\theta < \mathrm{Re}(s)$. -/
theorem satakeLocalPoly_ne_zero_of_bound {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} {s : ℂ}
    (hα : ∀ j : Fin n, ‖α p j‖ ≤ (p : ℝ) ^ θ) (hs : θ < s.re) :
    satakeLocalPoly S α p s ≠ 0 := by
  by_cases hpS : p ∈ S
  · rw [satakeLocalPoly_of_mem α hpS]
    exact one_ne_zero
  · rw [satakeLocalPoly_of_notMem α hpS]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ one_sub_satakeRoot_ne_zero hp (hα j) hs

/-- Nonvanishing of `satakeLocalFactor S α p s` for $p \ge 2$ when $\|\alpha_{p,j}\| \le p^\theta$
and $\theta < \mathrm{Re}(s)$. -/
theorem satakeLocalFactor_ne_zero_of_bound {n : ℕ} (S : Finset ℕ) {α : ℕ → Fin n → ℂ}
    {p : ℕ} (hp : 2 ≤ p) {θ : ℝ} {s : ℂ}
    (hα : ∀ j : Fin n, ‖α p j‖ ≤ (p : ℝ) ^ θ) (hs : θ < s.re) :
    satakeLocalFactor S α p s ≠ 0 :=
  inv_ne_zero (satakeLocalPoly_ne_zero_of_bound S hp hα hs)

/-- Nonvanishing of `satakeLocalPoly` at primes under `IsBoundedExponentSatake θ α`. -/
theorem satakeLocalPoly_ne_zero_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) : satakeLocalPoly S α p s ≠ 0 :=
  satakeLocalPoly_ne_zero_of_bound S hp.two_le (hα p hp) hs

/-- Nonvanishing of `satakeLocalFactor` at primes under `IsBoundedExponentSatake θ α`. -/
theorem satakeLocalFactor_ne_zero_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) : satakeLocalFactor S α p s ≠ 0 :=
  satakeLocalFactor_ne_zero_of_bound S hp.two_le (hα p hp) hs

/-- Nonvanishing of `satakeLocalPoly` at primes under `IsTemperedSatake` on $0 < \mathrm{Re}(s)$. -/
theorem satakeLocalPoly_ne_zero_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : satakeLocalPoly S α p s ≠ 0 :=
  satakeLocalPoly_ne_zero_of_isBoundedExponentSatake S
    (isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα) hp hs

/-- Nonvanishing of `satakeLocalFactor` at primes under `IsTemperedSatake α` on
$0 < \mathrm{Re}(s)$. -/
theorem satakeLocalFactor_ne_zero_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : satakeLocalFactor S α p s ≠ 0 :=
  satakeLocalFactor_ne_zero_of_isBoundedExponentSatake S
    (isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα) hp hs

/-- Inverse cancellation $P_p^S(s, \alpha) \cdot L_p^S(s, \alpha) = 1$ at primes on
$\theta < \mathrm{Re}(s)$. -/
theorem satakeLocalPoly_mul_satakeLocalFactor {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    satakeLocalPoly S α p s * satakeLocalFactor S α p s = 1 :=
  mul_inv_cancel₀ (satakeLocalPoly_ne_zero_of_isBoundedExponentSatake S hα hp hs)

/-- Contragredient conjugation identity for `satakeLocalPoly`. -/
theorem satakeLocalPoly_conjSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalPoly S (conjSatake α) p (starRingEnd ℂ s) =
      starRingEnd ℂ (satakeLocalPoly S α p s) := by
  by_cases hpS : p ∈ S
  · rw [satakeLocalPoly_of_mem _ hpS, satakeLocalPoly_of_mem _ hpS, map_one]
  · rw [satakeLocalPoly_of_notMem _ hpS, satakeLocalPoly_of_notMem _ hpS, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_one, map_mul, conjSatake_apply, ← map_neg, natCast_cpow_conj]

/-- Contragredient conjugation identity for `satakeLocalFactor`. -/
theorem satakeLocalFactor_conjSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalFactor S (conjSatake α) p (starRingEnd ℂ s) =
      starRingEnd ℂ (satakeLocalFactor S α p s) := by
  rw [satakeLocalFactor, satakeLocalFactor, satakeLocalPoly_conjSatake, map_inv₀]

/-- Multiplicativity of `satakeLocalPoly` under `isobaricSumSatake`. -/
theorem satakeLocalPoly_isobaricSumSatake {n₁ n₂ : ℕ} (S : Finset ℕ)
    (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalPoly S (isobaricSumSatake α₁ α₂) p s =
      satakeLocalPoly S α₁ p s * satakeLocalPoly S α₂ p s := by
  by_cases hpS : p ∈ S
  · simp [satakeLocalPoly_of_mem, hpS]
  · simp only [satakeLocalPoly_of_notMem _ hpS]
    rw [Fin.prod_univ_add]
    simp [isobaricSumSatake]

/-- Multiplicativity of `satakeLocalFactor` under `isobaricSumSatake`. -/
theorem satakeLocalFactor_isobaricSumSatake {n₁ n₂ : ℕ} (S : Finset ℕ)
    (α₁ : ℕ → Fin n₁ → ℂ) (α₂ : ℕ → Fin n₂ → ℂ) (p : ℕ) (s : ℂ) :
    satakeLocalFactor S (isobaricSumSatake α₁ α₂) p s =
      satakeLocalFactor S α₁ p s * satakeLocalFactor S α₂ p s := by
  rw [satakeLocalFactor, satakeLocalPoly_isobaricSumSatake, mul_inv,
    ← satakeLocalFactor_def, ← satakeLocalFactor_def]

private lemma differentiable_finset_prod {ι : Type*} (u : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ u, Differentiable ℂ (F i)) :
    Differentiable ℂ (fun s ↦ ∏ i ∈ u, F i s) := by
  classical
  induction u using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a t ha ih =>
    have hprod : (fun s ↦ ∏ i ∈ insert a t, F i s) = fun s ↦ F a s * ∏ i ∈ t, F i s := by
      funext s
      exact Finset.prod_insert ha
    rw [hprod]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Entire holomorphicity of `satakeLocalPoly S α p` for every $p \ne 0$. -/
theorem differentiable_satakeLocalPoly {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    {p : ℕ} (hp : p ≠ 0) : Differentiable ℂ (satakeLocalPoly S α p) := by
  by_cases hpS : p ∈ S
  · have hconst : satakeLocalPoly S α p = fun _ ↦ (1 : ℂ) := by
      funext s
      exact satakeLocalPoly_of_mem α hpS s
    rw [hconst]
    exact differentiable_const (1 : ℂ)
  · have heq : satakeLocalPoly S α p = fun s ↦ ∏ j : Fin n, (1 - α p j * (p : ℂ) ^ (-s)) := by
      funext s
      exact satakeLocalPoly_of_notMem α hpS s
    rw [heq]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    refine differentiable_finset_prod univ _ fun j _ ↦ (differentiable_const (1 : ℂ)).sub ?_
    exact ((differentiable_id.neg).const_cpow (Or.inl hp0)).const_mul (α p j)

/-- Holomorphicity of `satakeLocalFactor S α p` on $\{\mathrm{Re}(s) > \theta\}$ at any prime. -/
theorem differentiableOn_satakeLocalFactor_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (satakeLocalFactor S α p) {s : ℂ | θ < s.re} :=
  (differentiable_satakeLocalPoly S α hp.ne_zero).differentiableOn.inv fun _ hs ↦
    satakeLocalPoly_ne_zero_of_isBoundedExponentSatake S hα hp hs

/-! ### Local logarithmic expansion and global prime-power log series -/

/-- Local prime-power logarithmic series $\sum_{m \ge 1} \frac{1}{m}
(\sum_{j=1}^n \alpha_{p,j}^m) p^{-m s}$ for $p \notin S$, and $0$ for $p \in S$. -/
noncomputable def satakeLogPrimeTerm {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (p : ℕ) (s : ℂ) : ℂ :=
  if p ∈ S then 0
  else ∑' m : ℕ, if m = 0 then 0 else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)

/-- Unfolding formula for `satakeLogPrimeTerm`. -/
lemma satakeLogPrimeTerm_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLogPrimeTerm S α p s =
      if p ∈ S then 0
      else ∑' m : ℕ,
        if m = 0 then 0 else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ) := rfl

/-- At a bad/ramified prime $p \in S$, `satakeLogPrimeTerm` vanishes. -/
@[scoped simp] theorem satakeLogPrimeTerm_of_mem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∈ S) (s : ℂ) : satakeLogPrimeTerm S α p s = 0 :=
  ite_eq_left hp

/-- Outside $S$, `satakeLogPrimeTerm` is the Taylor logarithmic prime-power series at $p$. -/
theorem satakeLogPrimeTerm_of_notMem {n : ℕ} {S : Finset ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ∉ S) (s : ℂ) :
    satakeLogPrimeTerm S α p s =
      ∑' m : ℕ, if m = 0 then 0 else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ) :=
  ite_eq_right hp

/-- Global prime-power logarithmic series $\log L^S(s, \alpha)$ summed over `Nat.Primes`. -/
noncomputable def standardLogSeries {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, satakeLogPrimeTerm S α p.1 s

/-- Unfolding formula for `standardLogSeries`. -/
lemma standardLogSeries_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardLogSeries S α s = ∑' p : Nat.Primes, satakeLogPrimeTerm S α p.1 s := rfl

/-- Partial global degree-$n$ standard Euler product $L^S(s, \alpha) :=
\exp(\mathrm{standardLogSeries}\,S\,\alpha\,s)$. -/
noncomputable def standardEulerProd {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (standardLogSeries S α s)

/-- Unfolding formula for `standardEulerProd`. -/
lemma standardEulerProd_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerProd S α s = Complex.exp (standardLogSeries S α s) := rfl

private lemma ite_zero_div_natCast_eq (f : ℕ → ℂ) (m : ℕ) :
    (if m = 0 then (0 : ℂ) else f m / (m : ℂ)) = f m / (m : ℂ) := by
  by_cases hm : m = 0
  · subst hm
    simp
  · exact ite_eq_right hm

private lemma cpow_neg_natCast_mul_eq_pow (p m : ℕ) (s : ℂ) :
    (p : ℂ) ^ (-(m : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ m := by
  have hexp : -(m : ℂ) * s = (m : ℂ) * (-s) := by ring
  rw [hexp, Complex.cpow_nat_mul]

/-- Taylor logarithmic identity $-\log(1 - z) = \sum_{m=1}^\infty z^m / m$ for $\|z\| < 1$. -/
theorem neg_clog_one_sub_eq_tsum_ite {z : ℂ} (hz : ‖z‖ < 1) :
    -Complex.log (1 - z) = ∑' m : ℕ, if m = 0 then 0 else z ^ m / (m : ℂ) := by
  have hsum : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else z ^ m / (m : ℂ))
      (-Complex.log (1 - z)) :=
    (Complex.hasSum_taylorSeries_neg_log hz).congr_fun fun m ↦
      ite_zero_div_natCast_eq (fun k ↦ z ^ k) m
  exact hsum.tsum_eq.symm

/-- Local `HasSum` expansion of the Satake power-sum series to $-\sum_{j=1}^n \log(1 - \alpha_{p,j}
p^{-s})$ for $p \ge 2$ and $\theta < \mathrm{Re}(s)$. -/
theorem hasSum_satakePowerSum_logSeries {n : ℕ} {θ : ℝ} {α : ℕ → Fin n → ℂ}
    {p : ℕ} (hp : 2 ≤ p) {s : ℂ}
    (hα : ∀ j : Fin n, ‖α p j‖ ≤ (p : ℝ) ^ θ) (hs : θ < s.re) :
    HasSum
      (fun m : ℕ ↦
        if m = 0 then 0 else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ))
      (∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-s))) := by
  have hterm : ∀ j ∈ (univ : Finset (Fin n)),
      HasSum (fun m : ℕ ↦ (α p j * (p : ℂ) ^ (-s)) ^ m / (m : ℂ))
        (-Complex.log (1 - α p j * (p : ℂ) ^ (-s))) := fun j _ ↦
    Complex.hasSum_taylorSeries_neg_log (norm_satakeRoot_lt_one hp (hα j) hs)
  refine (hasSum_sum hterm).congr_fun fun m ↦ ?_
  rw [ite_zero_div_natCast_eq (fun k ↦ satakePowerSum α p k * (p : ℂ) ^ (-(k : ℂ) * s)) m]
  rw [satakePowerSum_def, cpow_neg_natCast_mul_eq_pow, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]

/-- Evaluation of `satakeLogPrimeTerm` via principal-branch logarithms when
$\theta < \mathrm{Re}(s)$. -/
theorem satakeLogPrimeTerm_eq_sum_neg_clog {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    satakeLogPrimeTerm S α p s =
      if p ∈ S then 0 else ∑ j : Fin n, -Complex.log (1 - α p j * (p : ℂ) ^ (-s)) := by
  by_cases hpS : p ∈ S
  · rw [satakeLogPrimeTerm_of_mem α hpS, ite_eq_left hpS]
  · rw [satakeLogPrimeTerm_of_notMem α hpS, ite_eq_right hpS]
    exact (hasSum_satakePowerSum_logSeries hp.two_le (hα p hp) hs).tsum_eq

/-- Local exponential-logarithmic identity: exponentiating the prime-power series recovers
`satakeLocalFactor S α p s` for $p \notin S$ and $\theta < \mathrm{Re}(s)$. -/
theorem cexp_tsum_satakePowerSum_eq_satakeLocalFactor {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) {s : ℂ} (hs : θ < s.re) :
    Complex.exp
      (∑' m : ℕ, if m = 0 then 0 else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)) =
      satakeLocalFactor S α p s := by
  rw [(hasSum_satakePowerSum_logSeries hp.two_le (hα p hp) hs).tsum_eq]
  rw [Complex.exp_sum, satakeLocalFactor_of_notMem α hpS, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_neg, Complex.exp_log (one_sub_satakeRoot_ne_zero hp.two_le (hα p hp j) hs)]

/-- Uniform local identity $\exp(\mathrm{satakeLogPrimeTerm}\,S\,\alpha\,p\,s) =
\mathrm{satakeLocalFactor}\,S\,\alpha\,p\,s$ at every prime $p$ when $\theta < \mathrm{Re}(s)$. -/
theorem cexp_satakeLogPrimeTerm_eq_satakeLocalFactor {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    Complex.exp (satakeLogPrimeTerm S α p s) = satakeLocalFactor S α p s := by
  by_cases hpS : p ∈ S
  · rw [satakeLogPrimeTerm_of_mem α hpS, Complex.exp_zero, satakeLocalFactor_of_mem α hpS]
  · rw [satakeLogPrimeTerm_of_notMem α hpS]
    exact cexp_tsum_satakePowerSum_eq_satakeLocalFactor S hα hp hpS hs

/-- Tempered specialization of `cexp_satakeLogPrimeTerm_eq_satakeLocalFactor` on
$0 < \mathrm{Re}(s)$. -/
theorem cexp_satakeLogPrimeTerm_eq_satakeLocalFactor_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) :
    Complex.exp (satakeLogPrimeTerm S α p s) = satakeLocalFactor S α p s :=
  cexp_satakeLogPrimeTerm_eq_satakeLocalFactor S
    (isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα) hp hs

/-! ### Quantitative prime-power tail bounds and global absolute summability -/

/-- Stagewise majorant $\|\frac{1}{m} (\sum_j \alpha_{p,j}^m) p^{-m s}\| \le n (p^{\theta -
\sigma_0})^m$ for $\sigma_0 \le \mathrm{Re}(s)$. -/
theorem norm_satakePowerSum_term_le {n : ℕ} {θ σ₀ : ℝ} {α : ℕ → Fin n → ℂ}
    (hα : IsBoundedExponentSatake θ α) {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : σ₀ ≤ s.re) (m : ℕ) :
    ‖if m = 0 then (0 : ℂ)
      else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)‖ ≤
      if m = 0 then (0 : ℝ) else (n : ℝ) * ((p : ℝ) ^ (θ - σ₀)) ^ m := by
  by_cases hm : m = 0
  · simp [hm]
  · rw [ite_eq_right hm, ite_eq_right hm, norm_div, norm_mul, Complex.norm_natCast]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hdiv : ‖satakePowerSum α p m‖ * ‖(p : ℂ) ^ (-(m : ℂ) * s)‖ / (m : ℝ) ≤
        ‖satakePowerSum α p m‖ * ‖(p : ℂ) ^ (-(m : ℂ) * s)‖ :=
      div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm1
    refine hdiv.trans ?_
    rw [cpow_neg_natCast_mul_eq_pow, norm_pow,
      Complex.norm_natCast_cpow_of_pos hp.pos (-s), Complex.neg_re]
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    have hle_exp : (p : ℝ) ^ (θ - s.re) ≤ (p : ℝ) ^ (θ - σ₀) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (sub_le_sub_left hs θ)
    calc
      ‖satakePowerSum α p m‖ * ((p : ℝ) ^ (-s.re)) ^ m
          ≤ ((n : ℝ) * ((p : ℝ) ^ θ) ^ m) * ((p : ℝ) ^ (-s.re)) ^ m := by
        gcongr
        exact norm_satakePowerSum_le hα hp m
      _ = (n : ℝ) * ((p : ℝ) ^ θ * (p : ℝ) ^ (-s.re)) ^ m := by rw [mul_assoc, ← mul_pow]
      _ = (n : ℝ) * ((p : ℝ) ^ (θ - s.re)) ^ m := by rw [sub_eq_add_neg, ← Real.rpow_add hp_rpos]
      _ ≤ (n : ℝ) * ((p : ℝ) ^ (θ - σ₀)) ^ m := by gcongr

private lemma summable_ite_geom_majorant (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else (n : ℝ) * r ^ m) := by
  refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (n : ℝ)).of_nonneg_of_le ?_ ?_
  · intro m
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 m)
  · intro m
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 m)
    · exact le_rfl

private lemma tsum_ite_geom_majorant (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, if m = 0 then (0 : ℝ) else (n : ℝ) * r ^ m) = (n : ℝ) * (1 - r)⁻¹ * r := by
  have hsum := summable_ite_geom_majorant n hr0 hr1
  rw [hsum.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_add]
  have hshift : (fun k : ℕ ↦ if k + 1 = 0 then (0 : ℝ) else (n : ℝ) * r ^ (k + 1)) =
      fun k : ℕ ↦ ((n : ℝ) * r) * r ^ k := by
    funext k
    simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  ring

/-- Norm-summability of the local Satake logarithmic series in $m$ on $\theta < \mathrm{Re}(s)$. -/
theorem summable_satakePowerSum_term_norm {n : ℕ} {θ : ℝ} {α : ℕ → Fin n → ℂ}
    (hα : IsBoundedExponentSatake θ α) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    Summable (fun m : ℕ ↦
      ‖if m = 0 then (0 : ℂ)
        else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)‖) := by
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr0 : 0 ≤ (p : ℝ) ^ (θ - s.re) := Real.rpow_nonneg hp_rpos.le _
  have hr1 : (p : ℝ) ^ (θ - s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hs)
  exact (summable_ite_geom_majorant n hr0 hr1).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_satakePowerSum_term_le hα hp le_rfl)

/-- Uniform prime-wise geometric majorant on $\{\sigma_0 \le \mathrm{Re}(s)\}$ for
$\theta < \sigma_0$: $\|\mathrm{satakeLogPrimeTerm}\,S\,\alpha\,p\,s\| \le
n (1 - 2^{\theta - \sigma_0})^{-1} p^{\theta - \sigma_0}$. -/
theorem norm_satakeLogPrimeTerm_le_uniform {n : ℕ} (S : Finset ℕ) {θ σ₀ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) (hσ₀ : θ < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖satakeLogPrimeTerm S α p s‖ ≤
      (n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹ * (p : ℝ) ^ (θ - σ₀) := by
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hneg : θ - σ₀ < 0 := sub_neg.mpr hσ₀
  have h2_lt : (2 : ℝ) ^ (θ - σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  have hp_le_2 : (p : ℝ) ^ (θ - σ₀) ≤ (2 : ℝ) ^ (θ - σ₀) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 hneg.le
  have hr0 : 0 ≤ (p : ℝ) ^ (θ - σ₀) := Real.rpow_nonneg hp_rpos.le _
  have hr1 : (p : ℝ) ^ (θ - σ₀) < 1 := hp_le_2.trans_lt h2_lt
  have hsub_pos : 0 < 1 - (2 : ℝ) ^ (θ - σ₀) := sub_pos.mpr h2_lt
  by_cases hpS : p ∈ S
  · rw [satakeLogPrimeTerm_of_mem α hpS, norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr hsub_pos.le)) hr0
  · rw [satakeLogPrimeTerm_of_notMem α hpS]
    have hmaj := summable_ite_geom_majorant n hr0 hr1
    have hnorm_sum := summable_satakePowerSum_term_norm hα hp (hσ₀.trans_le hs)
    calc
      ‖∑' m : ℕ, if m = 0 then (0 : ℂ)
          else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)‖
          ≤ ∑' m : ℕ, ‖if m = 0 then (0 : ℂ)
                else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' m : ℕ, if m = 0 then (0 : ℝ) else (n : ℝ) * ((p : ℝ) ^ (θ - σ₀)) ^ m :=
        hnorm_sum.tsum_le_tsum (norm_satakePowerSum_term_le hα hp hs) hmaj
      _ = (n : ℝ) * (1 - (p : ℝ) ^ (θ - σ₀))⁻¹ * (p : ℝ) ^ (θ - σ₀) :=
        tsum_ite_geom_majorant n hr0 hr1
      _ ≤ (n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹ * (p : ℝ) ^ (θ - σ₀) := by gcongr

/-- Pointwise norm bound on `satakeLogPrimeTerm S α p s` when $\theta < \mathrm{Re}(s)$. -/
theorem norm_satakeLogPrimeTerm_le {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    ‖satakeLogPrimeTerm S α p s‖ ≤
      (n : ℝ) * (1 - (2 : ℝ) ^ (θ - s.re))⁻¹ * (p : ℝ) ^ (θ - s.re) :=
  norm_satakeLogPrimeTerm_le_uniform S hα hp hs le_rfl

/-- Norm-summability over `Nat.Primes` of `satakeLogPrimeTerm` on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem summable_norm_satakeLogPrimeTerm_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    Summable (fun p : Nat.Primes ↦ ‖satakeLogPrimeTerm S α p.1 s‖) := by
  have hθs : θ < s.re := by linarith
  have hexp : θ - s.re < -1 := by linarith
  have hp_sum : Summable (fun p : Nat.Primes ↦
      (n : ℝ) * (1 - (2 : ℝ) ^ (θ - s.re))⁻¹ * (p.1 : ℝ) ^ (θ - s.re)) :=
    (Nat.Primes.summable_rpow.mpr hexp).mul_left ((n : ℝ) * (1 - (2 : ℝ) ^ (θ - s.re))⁻¹)
  exact hp_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦
    norm_satakeLogPrimeTerm_le S hα p.prop hθs

/-- Summability over `Nat.Primes` of `satakeLogPrimeTerm` on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem summable_satakeLogPrimeTerm_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    Summable (fun p : Nat.Primes ↦ satakeLogPrimeTerm S α p.1 s) :=
  (summable_norm_satakeLogPrimeTerm_of_isBoundedExponentSatake S hα hs).of_norm

/-- Absolute summability over `Nat.Primes` of `satakeLogPrimeTerm` on $\mathrm{Re}(s) > 1$ under
`IsTemperedSatake α`. -/
theorem summable_norm_satakeLogPrimeTerm_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ ‖satakeLogPrimeTerm S α p.1 s‖) := by
  have hb := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα
  have hs0 : 1 + (0 : ℝ) < s.re := by simpa using hs
  exact summable_norm_satakeLogPrimeTerm_of_isBoundedExponentSatake S hb hs0

/-- Summability over `Nat.Primes` of `satakeLogPrimeTerm` on $\mathrm{Re}(s) > 1$ under
`IsTemperedSatake α`. -/
theorem summable_satakeLogPrimeTerm_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ satakeLogPrimeTerm S α p.1 s) :=
  (summable_norm_satakeLogPrimeTerm_of_isTemperedSatake S hα hs).of_norm

/-- Uniform vertical-half-plane bound on `standardLogSeries S α s` for
$1 + \theta < \sigma_0 \le \mathrm{Re}(s)$. -/
theorem norm_standardLogSeries_le_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ σ₀ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    (hσ₀ : 1 + θ < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖standardLogSeries S α s‖ ≤
      ∑' p : Nat.Primes, (n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹ * (p.1 : ℝ) ^ (θ - σ₀) := by
  have hθ : θ < σ₀ := by linarith
  have hexp : θ - σ₀ < -1 := by linarith
  have hmaj : Summable (fun p : Nat.Primes ↦
      (n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹ * (p.1 : ℝ) ^ (θ - σ₀)) :=
    (Nat.Primes.summable_rpow.mpr hexp).mul_left ((n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹)
  have hnorm := summable_norm_satakeLogPrimeTerm_of_isBoundedExponentSatake S hα (hσ₀.trans_le hs)
  rw [standardLogSeries_def]
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun p ↦ norm_satakeLogPrimeTerm_le_uniform S hα p.prop hθ hs) hmaj)

/-! ### Global Euler product convergence, holomorphicity, nonvanishing, and functoriality -/

/-- Global Euler product `HasProd` convergence on $\mathrm{Re}(s) > 1 + \theta$ under
`IsBoundedExponentSatake θ α`. -/
theorem hasProd_satakeLocalFactor_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    HasProd (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) (standardEulerProd S α s) := by
  have hθs : θ < s.re := by linarith
  have hsum : HasSum (fun p : Nat.Primes ↦ satakeLogPrimeTerm S α p.1 s)
      (standardLogSeries S α s) :=
    (summable_satakeLogPrimeTerm_of_isBoundedExponentSatake S hα hs).hasSum
  have hfn : (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) =
      Complex.exp ∘ fun p : Nat.Primes ↦ satakeLogPrimeTerm S α p.1 s := by
    funext p
    exact (cexp_satakeLogPrimeTerm_eq_satakeLocalFactor S hα p.prop hθs).symm
  rw [hfn]
  exact hsum.cexp

/-- Multipliability of the Euler product over `Nat.Primes` on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem multipliable_satakeLocalFactor_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    Multipliable (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) :=
  (hasProd_satakeLocalFactor_of_isBoundedExponentSatake S hα hs).multipliable

/-- Infinite product identity $\prod'_p L_p^S(s, \alpha) = \mathrm{standardEulerProd}\,S\,\alpha\,s$
on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem tprod_satakeLocalFactor_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    (∏' p : Nat.Primes, satakeLocalFactor S α p.1 s) = standardEulerProd S α s :=
  (hasProd_satakeLocalFactor_of_isBoundedExponentSatake S hα hs).tprod_eq

/-- Tempered global Euler product `HasProd` convergence on $\mathrm{Re}(s) > 1$. -/
theorem hasProd_satakeLocalFactor_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) (standardEulerProd S α s) := by
  have hb := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα
  have hs0 : 1 + (0 : ℝ) < s.re := by simpa using hs
  exact hasProd_satakeLocalFactor_of_isBoundedExponentSatake S hb hs0

/-- Tempered multipliability of the global Euler product on $\mathrm{Re}(s) > 1$. -/
theorem multipliable_satakeLocalFactor_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) :=
  (hasProd_satakeLocalFactor_of_isTemperedSatake S hα hs).multipliable

/-- Tempered infinite product identity on $\mathrm{Re}(s) > 1$. -/
theorem tprod_satakeLocalFactor_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, satakeLocalFactor S α p.1 s) = standardEulerProd S α s :=
  (hasProd_satakeLocalFactor_of_isTemperedSatake S hα hs).tprod_eq

/-- Subcritical global Euler product convergence on $\mathrm{Re}(s) \ge 3 / 2$. -/
theorem hasProd_satakeLocalFactor_of_isSubcriticalSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsSubcriticalSatake α) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    HasProd (fun p : Nat.Primes ↦ satakeLocalFactor S α p.1 s) (standardEulerProd S α s) := by
  rcases hα with ⟨θ, hθ, hb⟩
  have hsθ : 1 + θ < s.re := by linarith
  exact hasProd_satakeLocalFactor_of_isBoundedExponentSatake S hb hsθ

/-- Nonvanishing of `standardEulerProd S α s` for every $s \in \mathbb{C}$. -/
theorem standardEulerProd_ne_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerProd S α s ≠ 0 :=
  Complex.exp_ne_zero (standardLogSeries S α s)

/-- Nonvanishing of $\prod'_p L_p^S(s, \alpha)$ on $\mathrm{Re}(s) > 1 + \theta$ under
`IsBoundedExponentSatake θ α`. -/
theorem tprod_satakeLocalFactor_ne_zero_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {s : ℂ} (hs : 1 + θ < s.re) :
    (∏' p : Nat.Primes, satakeLocalFactor S α p.1 s) ≠ 0 := by
  rw [tprod_satakeLocalFactor_of_isBoundedExponentSatake S hα hs]
  exact standardEulerProd_ne_zero S α s

/-- Nonvanishing of $\prod'_p L_p^S(s, \alpha)$ on $\mathrm{Re}(s) > 1$ under `IsTemperedSatake`. -/
theorem tprod_satakeLocalFactor_ne_zero_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, satakeLocalFactor S α p.1 s) ≠ 0 := by
  rw [tprod_satakeLocalFactor_of_isTemperedSatake S hα hs]
  exact standardEulerProd_ne_zero S α s

private lemma isOpen_re_gt (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma differentiable_satakeLogStage {n : ℕ} (α : ℕ → Fin n → ℂ) {p : ℕ}
    (hp : p ≠ 0) (m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦
      if m = 0 then (0 : ℂ)
      else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)) := by
  by_cases hm : m = 0
  · simp [hm]
  · have heq : (fun s : ℂ ↦
        if m = 0 then (0 : ℂ)
        else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ)) =
        fun s : ℂ ↦ satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * s) / (m : ℂ) := by
      funext s
      exact ite_eq_right hm
    rw [heq]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hexp : Differentiable ℂ (fun s : ℂ ↦ -(m : ℂ) * s) :=
      differentiable_id.const_mul (-(m : ℂ))
    exact ((hexp.const_cpow (Or.inl hp0)).const_mul (satakePowerSum α p m)).div_const (m : ℂ)

/-- Holomorphicity of `satakeLogPrimeTerm S α p` on $\{\mathrm{Re}(s) > \theta\}$ at any prime. -/
theorem differentiableOn_satakeLogPrimeTerm_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (satakeLogPrimeTerm S α p) {s : ℂ | θ < s.re} := by
  by_cases hpS : p ∈ S
  · have hzero : satakeLogPrimeTerm S α p = fun _ ↦ (0 : ℂ) := by
      funext s
      exact satakeLogPrimeTerm_of_mem α hpS s
    rw [hzero]
    exact differentiableOn_const (0 : ℂ)
  · intro s₀ hs₀
    set σ₀ : ℝ := (θ + s₀.re) / 2 with hσ₀_def
    have hs₀' : θ < s₀.re := hs₀
    have hθσ : θ < σ₀ := by linarith [hσ₀_def, hs₀']
    have hσs₀ : σ₀ < s₀.re := by linarith [hσ₀_def, hs₀']
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hr0 : 0 ≤ (p : ℝ) ^ (θ - σ₀) := Real.rpow_nonneg hp_rpos.le _
    have hr1 : (p : ℝ) ^ (θ - σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (sub_neg.mpr hθσ)
    have hdiff_sub : DifferentiableOn ℂ (satakeLogPrimeTerm S α p) {w : ℂ | σ₀ < w.re} := by
      have heq : satakeLogPrimeTerm S α p = fun w : ℂ ↦ ∑' m : ℕ, if m = 0 then (0 : ℂ)
          else satakePowerSum α p m * (p : ℂ) ^ (-(m : ℂ) * w) / (m : ℂ) := by
        funext w
        exact satakeLogPrimeTerm_of_notMem α hpS w
      rw [heq]
      refine Complex.differentiableOn_tsum_of_summable_norm
        (summable_ite_geom_majorant n hr0 hr1)
        (fun m ↦ (differentiable_satakeLogStage α hp.ne_zero m).differentiableOn)
        (isOpen_re_gt σ₀) fun m w hw ↦ norm_satakePowerSum_term_le hα hp (le_of_lt hw) m
    exact (hdiff_sub.differentiableAt ((isOpen_re_gt σ₀).mem_nhds hσs₀)).differentiableWithinAt

/-- Holomorphicity of `standardLogSeries S α` on $\{\mathrm{Re}(s) > 1 + \theta\}$ under
`IsBoundedExponentSatake θ α`. -/
theorem differentiableOn_standardLogSeries_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) :
    DifferentiableOn ℂ (standardLogSeries S α) {s : ℂ | 1 + θ < s.re} := by
  intro s₀ hs₀
  set σ₀ : ℝ := (1 + θ + s₀.re) / 2 with hσ₀_def
  have hs₀' : 1 + θ < s₀.re := hs₀
  have h1θσ : 1 + θ < σ₀ := by linarith [hσ₀_def, hs₀']
  have hσs₀ : σ₀ < s₀.re := by linarith [hσ₀_def, hs₀']
  have hθσ : θ < σ₀ := by linarith
  have hexp : θ - σ₀ < -1 := by linarith
  have hu : Summable (fun p : Nat.Primes ↦
      (n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹ * (p.1 : ℝ) ^ (θ - σ₀)) :=
    (Nat.Primes.summable_rpow.mpr hexp).mul_left ((n : ℝ) * (1 - (2 : ℝ) ^ (θ - σ₀))⁻¹)
  have hsub : {w : ℂ | σ₀ < w.re} ⊆ {w : ℂ | θ < w.re} := fun _ hw ↦ hθσ.trans hw
  have hdiff_on : DifferentiableOn ℂ (standardLogSeries S α) {w : ℂ | σ₀ < w.re} :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun p ↦ (differentiableOn_satakeLogPrimeTerm_of_isBoundedExponentSatake
        S hα p.prop).mono hsub)
      (isOpen_re_gt σ₀) fun p _ hw ↦
        norm_satakeLogPrimeTerm_le_uniform S hα p.prop hθσ (le_of_lt hw)
  exact (hdiff_on.differentiableAt ((isOpen_re_gt σ₀).mem_nhds hσs₀)).differentiableWithinAt

/-- Holomorphicity of `standardEulerProd S α` on $\{\mathrm{Re}(s) > 1 + \theta\}$ under
`IsBoundedExponentSatake θ α`. -/
theorem differentiableOn_standardEulerProd_of_isBoundedExponentSatake {n : ℕ} (S : Finset ℕ)
    {θ : ℝ} {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α) :
    DifferentiableOn ℂ (standardEulerProd S α) {s : ℂ | 1 + θ < s.re} :=
  (differentiableOn_standardLogSeries_of_isBoundedExponentSatake S hα).cexp

/-- Holomorphicity of `standardLogSeries S α` on $\{\mathrm{Re}(s) > 1\}$ under
`IsTemperedSatake α`. -/
theorem differentiableOn_standardLogSeries_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) :
    DifferentiableOn ℂ (standardLogSeries S α) {s : ℂ | 1 < s.re} := by
  have hb := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp hα
  have hset : {s : ℂ | 1 < s.re} = {s : ℂ | 1 + (0 : ℝ) < s.re} := by simp
  rw [hset]
  exact differentiableOn_standardLogSeries_of_isBoundedExponentSatake S hb

/-- Holomorphicity of `standardEulerProd S α` on $\{\mathrm{Re}(s) > 1\}$ under
`IsTemperedSatake α`. -/
theorem differentiableOn_standardEulerProd_of_isTemperedSatake {n : ℕ} (S : Finset ℕ)
    {α : ℕ → Fin n → ℂ} (hα : IsTemperedSatake α) :
    DifferentiableOn ℂ (standardEulerProd S α) {s : ℂ | 1 < s.re} :=
  (differentiableOn_standardLogSeries_of_isTemperedSatake S hα).cexp

/-- Stripping any prime $p$ splits `standardLogSeries S α s` into `satakeLogPrimeTerm S α p s`
plus `standardLogSeries (insert p S) α s`. -/
theorem standardLogSeries_eq_add_insert {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 + θ < s.re) :
    standardLogSeries S α s =
      satakeLogPrimeTerm S α p s + standardLogSeries (insert p S) α s := by
  have hsum := summable_satakeLogPrimeTerm_of_isBoundedExponentSatake S hα hs
  let p₀ : Nat.Primes := ⟨p, hp⟩
  rw [standardLogSeries_def, standardLogSeries_def, hsum.tsum_eq_add_tsum_ite p₀]
  congr 1
  refine tsum_congr fun q ↦ ?_
  by_cases hqp : q = p₀
  · subst hqp
    rw [ite_eq_left rfl, satakeLogPrimeTerm_of_mem α (Finset.mem_insert_self p S)]
  · rw [ite_eq_right hqp]
    have hval : q.1 ≠ p := fun hv ↦ hqp (Subtype.ext hv)
    by_cases hqS : q.1 ∈ S
    · rw [satakeLogPrimeTerm_of_mem α hqS,
        satakeLogPrimeTerm_of_mem α (Finset.mem_insert_of_mem hqS)]
    · have hnot_ins : q.1 ∉ insert p S := by simp [hval, hqS]
      rw [satakeLogPrimeTerm_of_notMem α hqS, satakeLogPrimeTerm_of_notMem α hnot_ins]

/-- Stripping any prime $p$ factors `standardEulerProd S α s` into `satakeLocalFactor S α p s`
times `standardEulerProd (insert p S) α s`. -/
theorem standardEulerProd_eq_mul_insert {n : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α : ℕ → Fin n → ℂ} (hα : IsBoundedExponentSatake θ α)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 + θ < s.re) :
    standardEulerProd S α s =
      satakeLocalFactor S α p s * standardEulerProd (insert p S) α s := by
  have hθs : θ < s.re := by linarith
  rw [standardEulerProd_def, standardLogSeries_eq_add_insert S hα hp hs,
    Complex.exp_add, cexp_satakeLogPrimeTerm_eq_satakeLocalFactor S hα hp hθs,
    ← standardEulerProd_def]

/-! ### Contragredient conjugation symmetry and isobaric direct-sum multiplicativity -/

/-- Contragredient conjugation identity for `satakeLogPrimeTerm`. -/
theorem satakeLogPrimeTerm_conjSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (p : ℕ) (s : ℂ) :
    satakeLogPrimeTerm S (conjSatake α) p (starRingEnd ℂ s) =
      starRingEnd ℂ (satakeLogPrimeTerm S α p s) := by
  by_cases hpS : p ∈ S
  · rw [satakeLogPrimeTerm_of_mem _ hpS, satakeLogPrimeTerm_of_mem _ hpS, map_zero]
  · rw [satakeLogPrimeTerm_of_notMem _ hpS, satakeLogPrimeTerm_of_notMem _ hpS, Complex.conj_tsum]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm, map_div₀, map_mul, Complex.conj_natCast,
        satakePowerSum_conjSatake]
      congr 2
      have hexp : -(m : ℂ) * (starRingEnd ℂ) s = starRingEnd ℂ (-(m : ℂ) * s) := by simp
      rw [hexp, natCast_cpow_conj]

/-- Contragredient conjugation symmetry for `standardLogSeries`:
$\log L^S(\bar{s}, \tilde{\alpha}) = \overline{\log L^S(s, \alpha)}$. -/
theorem standardLogSeries_conjSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardLogSeries S (conjSatake α) (starRingEnd ℂ s) =
      starRingEnd ℂ (standardLogSeries S α s) := by
  rw [standardLogSeries_def, standardLogSeries_def, Complex.conj_tsum]
  exact tsum_congr fun p ↦ satakeLogPrimeTerm_conjSatake S α p.1 s

/-- Contragredient conjugation symmetry for `standardEulerProd`:
$L^S(\bar{s}, \tilde{\alpha}) = \overline{L^S(s, \alpha)}$. -/
theorem standardEulerProd_conjSatake {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerProd S (conjSatake α) (starRingEnd ℂ s) =
      starRingEnd ℂ (standardEulerProd S α s) := by
  rw [standardEulerProd_def, standardEulerProd_def, standardLogSeries_conjSatake, Complex.exp_conj]

private lemma conj_ofReal_add_I_mul (σ t : ℝ) :
    (σ : ℂ) - Complex.I * (t : ℂ) = starRingEnd ℂ ((σ : ℂ) + Complex.I * (t : ℂ)) := by
  simp [sub_eq_add_neg]

/-- Vertical-line contragredient conjugation for `standardLogSeries`:
$\log L^S(\sigma - i t, \tilde{\alpha}) = \overline{\log L^S(\sigma + i t, \alpha)}$. -/
theorem standardLogSeries_conjSatake_sub_mul_I {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (σ t : ℝ) :
    standardLogSeries S (conjSatake α) ((σ : ℂ) - Complex.I * (t : ℂ)) =
      starRingEnd ℂ (standardLogSeries S α ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  rw [conj_ofReal_add_I_mul σ t, standardLogSeries_conjSatake]

/-- Vertical-line contragredient conjugation for `standardEulerProd`:
$L^S(\sigma - i t, \tilde{\alpha}) = \overline{L^S(\sigma + i t, \alpha)}$. -/
theorem standardEulerProd_conjSatake_sub_mul_I {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (σ t : ℝ) :
    standardEulerProd S (conjSatake α) ((σ : ℂ) - Complex.I * (t : ℂ)) =
      starRingEnd ℂ (standardEulerProd S α ((σ : ℂ) + Complex.I * (t : ℂ))) := by
  rw [conj_ofReal_add_I_mul σ t, standardEulerProd_conjSatake]

/-- Equality of norms $\|L^S(\sigma - i t, \tilde{\alpha})\| = \|L^S(\sigma + i t, \alpha)\|$
along vertical lines. -/
theorem norm_standardEulerProd_conjSatake_sub_mul_I {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (σ t : ℝ) :
    ‖standardEulerProd S (conjSatake α) ((σ : ℂ) - Complex.I * (t : ℂ))‖ =
      ‖standardEulerProd S α ((σ : ℂ) + Complex.I * (t : ℂ))‖ := by
  rw [standardEulerProd_conjSatake_sub_mul_I, Complex.norm_conj]

/-- Multiplying `standardEulerProd S α s` by its contragredient partner at $\bar{s}$ gives
$\|L^S(s, \alpha)\|^2$. -/
theorem standardEulerProd_mul_conjSatake_eq_norm_sq {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerProd S α s * standardEulerProd S (conjSatake α) (starRingEnd ℂ s) =
      ((‖standardEulerProd S α s‖ ^ 2 : ℝ) : ℂ) := by
  rw [standardEulerProd_conjSatake, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Additivity of `satakeLogPrimeTerm` under `isobaricSumSatake` for $\theta < \mathrm{Re}(s)$. -/
theorem satakeLogPrimeTerm_isobaricSumSatake {n₁ n₂ : ℕ} (S : Finset ℕ) {θ : ℝ}
    {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsBoundedExponentSatake θ α₁) (h₂ : IsBoundedExponentSatake θ α₂)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : θ < s.re) :
    satakeLogPrimeTerm S (isobaricSumSatake α₁ α₂) p s =
      satakeLogPrimeTerm S α₁ p s + satakeLogPrimeTerm S α₂ p s := by
  by_cases hpS : p ∈ S
  · simp [satakeLogPrimeTerm_of_mem, hpS]
  · rw [satakeLogPrimeTerm_eq_sum_neg_clog S (h₁.isobaricSumSatake h₂) hp hs,
      satakeLogPrimeTerm_eq_sum_neg_clog S h₁ hp hs,
      satakeLogPrimeTerm_eq_sum_neg_clog S h₂ hp hs,
      ite_eq_right hpS, ite_eq_right hpS, ite_eq_right hpS, Fin.sum_univ_add]
    simp [isobaricSumSatake]

/-- Additivity of `standardLogSeries` under `isobaricSumSatake` on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem standardLogSeries_isobaricSumSatake_of_isBoundedExponentSatake {n₁ n₂ : ℕ}
    (S : Finset ℕ) {θ : ℝ} {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsBoundedExponentSatake θ α₁) (h₂ : IsBoundedExponentSatake θ α₂)
    {s : ℂ} (hs : 1 + θ < s.re) :
    standardLogSeries S (isobaricSumSatake α₁ α₂) s =
      standardLogSeries S α₁ s + standardLogSeries S α₂ s := by
  have hθs : θ < s.re := by linarith
  have hsum₁ := summable_satakeLogPrimeTerm_of_isBoundedExponentSatake S h₁ hs
  have hsum₂ := summable_satakeLogPrimeTerm_of_isBoundedExponentSatake S h₂ hs
  rw [standardLogSeries_def, standardLogSeries_def, standardLogSeries_def, ← hsum₁.tsum_add hsum₂]
  exact tsum_congr fun p ↦ satakeLogPrimeTerm_isobaricSumSatake S h₁ h₂ p.prop hθs

/-- Isobaric direct-sum multiplicativity of `standardEulerProd` on $\mathrm{Re}(s) > 1 + \theta$. -/
theorem standardEulerProd_isobaricSumSatake_of_isBoundedExponentSatake {n₁ n₂ : ℕ}
    (S : Finset ℕ) {θ : ℝ} {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsBoundedExponentSatake θ α₁) (h₂ : IsBoundedExponentSatake θ α₂)
    {s : ℂ} (hs : 1 + θ < s.re) :
    standardEulerProd S (isobaricSumSatake α₁ α₂) s =
      standardEulerProd S α₁ s * standardEulerProd S α₂ s := by
  rw [standardEulerProd_def, standardEulerProd_def, standardEulerProd_def,
    standardLogSeries_isobaricSumSatake_of_isBoundedExponentSatake S h₁ h₂ hs, Complex.exp_add]

/-- Additivity of `standardLogSeries` under `isobaricSumSatake` on $\mathrm{Re}(s) > 1$ for
tempered Satake families. -/
theorem standardLogSeries_isobaricSumSatake_of_isTemperedSatake {n₁ n₂ : ℕ}
    (S : Finset ℕ) {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) {s : ℂ} (hs : 1 < s.re) :
    standardLogSeries S (isobaricSumSatake α₁ α₂) s =
      standardLogSeries S α₁ s + standardLogSeries S α₂ s := by
  have hb₁ := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp h₁
  have hb₂ := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp h₂
  have hs0 : 1 + (0 : ℝ) < s.re := by simpa using hs
  exact standardLogSeries_isobaricSumSatake_of_isBoundedExponentSatake S hb₁ hb₂ hs0

/-- Isobaric direct-sum multiplicativity of `standardEulerProd` on $\mathrm{Re}(s) > 1$ for
tempered families: $L^S(s, \alpha_1 \boxplus \alpha_2) = L^S(s, \alpha_1) L^S(s, \alpha_2)$. -/
theorem standardEulerProd_isobaricSumSatake_of_isTemperedSatake {n₁ n₂ : ℕ}
    (S : Finset ℕ) {α₁ : ℕ → Fin n₁ → ℂ} {α₂ : ℕ → Fin n₂ → ℂ}
    (h₁ : IsTemperedSatake α₁) (h₂ : IsTemperedSatake α₂) {s : ℂ} (hs : 1 < s.re) :
    standardEulerProd S (isobaricSumSatake α₁ α₂) s =
      standardEulerProd S α₁ s * standardEulerProd S α₂ s := by
  rw [standardEulerProd_def, standardEulerProd_def, standardEulerProd_def,
    standardLogSeries_isobaricSumSatake_of_isTemperedSatake S h₁ h₂ hs, Complex.exp_add]

/-! ### Higher-rank automorphic witnesses and $\mathrm{Re}(s) = 1$ divergence sharpness -/

/-- Degree-$2$ antipodal unitary Satake family $\alpha_2(p) = (i, -i)$ with trace $0$,
determinant $+1$, and local polynomial $1 + p^{-2s}$. -/
def antipodalUnitarySatake (_p : ℕ) : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- First coordinate `antipodalUnitarySatake p 0 = i`. -/
@[scoped simp]
theorem antipodalUnitarySatake_zero (p : ℕ) : antipodalUnitarySatake p 0 = Complex.I := rfl

/-- Second coordinate `antipodalUnitarySatake p 1 = -i`. -/
@[scoped simp]
theorem antipodalUnitarySatake_one (p : ℕ) : antipodalUnitarySatake p 1 = -Complex.I := rfl

/-- Degree-$3$ non-self-dual unitary Satake family
$\alpha_3(p) = (1, e^{2 \pi i / 3}, e^{2 \pi i / 5})$. -/
noncomputable def nonSelfDualUnitarySatake (_p : ℕ) : Fin 3 → ℂ :=
  ![1, Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (2 * Real.pi * Complex.I / 5)]

/-- First coordinate `nonSelfDualUnitarySatake p 0 = 1`. -/
@[scoped simp]
theorem nonSelfDualUnitarySatake_zero (p : ℕ) : nonSelfDualUnitarySatake p 0 = 1 := rfl

/-- Second coordinate `nonSelfDualUnitarySatake p 1 = exp(2 π i / 3)`. -/
@[scoped simp] theorem nonSelfDualUnitarySatake_one (p : ℕ) :
    nonSelfDualUnitarySatake p 1 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

/-- Third coordinate `nonSelfDualUnitarySatake p 2 = exp(2 π i / 5)`. -/
@[scoped simp] theorem nonSelfDualUnitarySatake_two (p : ℕ) :
    nonSelfDualUnitarySatake p 2 = Complex.exp (2 * Real.pi * Complex.I / 5) := rfl

/-- Trivial rank-$2$ Satake family $\alpha(p) = (1, 1)$ corresponding to $1 \boxplus 1$. -/
def trivialRankTwoSatake (_p : ℕ) : Fin 2 → ℂ := ![1, 1]

/-- First coordinate of `trivialRankTwoSatake`. -/
@[scoped simp] theorem trivialRankTwoSatake_zero (p : ℕ) : trivialRankTwoSatake p 0 = 1 := rfl

/-- Second coordinate of `trivialRankTwoSatake`. -/
@[scoped simp] theorem trivialRankTwoSatake_one (p : ℕ) : trivialRankTwoSatake p 1 = 1 := rfl

/-- Vanishing Hecke trace $\alpha_{p,1} + \alpha_{p,2} = 0$ for `antipodalUnitarySatake`. -/
theorem satakePowerSum_antipodalUnitarySatake_one (p : ℕ) :
    satakePowerSum antipodalUnitarySatake p 1 = 0 := by
  simp [satakePowerSum, Fin.sum_univ_two, antipodalUnitarySatake]

/-- Second Newton power sum $\alpha_{p,1}^2 + \alpha_{p,2}^2 = -2$ for `antipodalUnitarySatake`. -/
theorem satakePowerSum_antipodalUnitarySatake_two (p : ℕ) :
    satakePowerSum antipodalUnitarySatake p 2 = -2 := by
  simp [satakePowerSum, Fin.sum_univ_two, antipodalUnitarySatake]
  norm_num

/-- Unit Satake determinant $\alpha_{p,1} \alpha_{p,2} = 1$ for `antipodalUnitarySatake`. -/
theorem prod_antipodalUnitarySatake (p : ℕ) : (∏ j : Fin 2, antipodalUnitarySatake p j) = 1 := by
  simp [Fin.prod_univ_two, antipodalUnitarySatake]

/-- Exact local Euler polynomial $P_p^\emptyset(s, \alpha_2) = 1 + p^{-2s}$ for
`antipodalUnitarySatake`. -/
theorem satakeLocalPoly_antipodalUnitarySatake (p : ℕ) (s : ℂ) :
    satakeLocalPoly ∅ antipodalUnitarySatake p s = 1 + (p : ℂ) ^ (-(2 : ℂ) * s) := by
  rw [satakeLocalPoly_of_notMem _ (Finset.notMem_empty p), Fin.prod_univ_two]
  rw [antipodalUnitarySatake_zero, antipodalUnitarySatake_one]
  have hp2 : (p : ℂ) ^ (-(2 : ℂ) * s) = ((p : ℂ) ^ (-s)) ^ (2 : ℕ) := by
    simpa using cpow_neg_natCast_mul_eq_pow p 2 s
  rw [hp2]
  calc
    (1 - Complex.I * (p : ℂ) ^ (-s)) * (1 - -Complex.I * (p : ℂ) ^ (-s))
        = 1 - Complex.I ^ 2 * ((p : ℂ) ^ (-s)) ^ 2 := by ring
    _ = 1 + ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [Complex.I_sq]
      ring

/-- Temperedness of `antipodalUnitarySatake`. -/
theorem isTemperedSatake_antipodalUnitarySatake : IsTemperedSatake antipodalUnitarySatake := by
  intro p _ j
  fin_cases j
  · simp [antipodalUnitarySatake]
  · simp [antipodalUnitarySatake]

/-- Subcriticality of `antipodalUnitarySatake`. -/
theorem isSubcriticalSatake_antipodalUnitarySatake : IsSubcriticalSatake antipodalUnitarySatake :=
  isTemperedSatake_antipodalUnitarySatake.isSubcriticalSatake

/-- Global Euler product convergence of `antipodalUnitarySatake` on $\mathrm{Re}(s) > 1$. -/
theorem hasProd_antipodalUnitarySatake {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ satakeLocalFactor ∅ antipodalUnitarySatake p.1 s)
      (standardEulerProd ∅ antipodalUnitarySatake s) :=
  hasProd_satakeLocalFactor_of_isTemperedSatake ∅ isTemperedSatake_antipodalUnitarySatake hs

/-- Nonvanishing of `standardEulerProd ∅ antipodalUnitarySatake s` on $\mathrm{Re}(s) > 1$. -/
theorem standardEulerProd_antipodalUnitarySatake_ne_zero {s : ℂ} (_hs : 1 < s.re) :
    standardEulerProd ∅ antipodalUnitarySatake s ≠ 0 :=
  standardEulerProd_ne_zero ∅ antipodalUnitarySatake s

private lemma norm_cexp_two_pi_div_nat (k : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))‖ = 1 := by
  have hexp : 2 * Real.pi * Complex.I / (k : ℂ) =
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (k : ℝ))

private lemma im_cexp_two_pi_div_nat (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))).im = Real.sin (2 * Real.pi / (k : ℝ)) := by
  have hexp : 2 * Real.pi * Complex.I / (k : ℂ) =
      ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp]
  exact Complex.exp_ofReal_mul_I_im (2 * Real.pi / (k : ℝ))

/-- Temperedness of `nonSelfDualUnitarySatake`. -/
theorem isTemperedSatake_nonSelfDualUnitarySatake :
    IsTemperedSatake nonSelfDualUnitarySatake := by
  intro p _ j
  fin_cases j
  · simp [nonSelfDualUnitarySatake]
  · simpa [nonSelfDualUnitarySatake] using (norm_cexp_two_pi_div_nat 3).le
  · simpa [nonSelfDualUnitarySatake] using (norm_cexp_two_pi_div_nat 5).le

/-- Subcriticality of `nonSelfDualUnitarySatake`. -/
theorem isSubcriticalSatake_nonSelfDualUnitarySatake :
    IsSubcriticalSatake nonSelfDualUnitarySatake :=
  isTemperedSatake_nonSelfDualUnitarySatake.isSubcriticalSatake

/-- Strictly positive imaginary part of the Hecke trace of `nonSelfDualUnitarySatake`. -/
theorem satakePowerSum_nonSelfDualUnitarySatake_one_im_pos (p : ℕ) :
    0 < (satakePowerSum nonSelfDualUnitarySatake p 1).im := by
  rw [satakePowerSum_one, Fin.sum_univ_three,
    nonSelfDualUnitarySatake_zero, nonSelfDualUnitarySatake_one, nonSelfDualUnitarySatake_two]
  simp only [Complex.add_im, Complex.one_im, zero_add]
  have hi3 : (Complex.exp (2 * Real.pi * Complex.I / 3)).im = Real.sin (2 * Real.pi / 3) := by
    simpa using im_cexp_two_pi_div_nat 3
  have hi5 : (Complex.exp (2 * Real.pi * Complex.I / 5)).im = Real.sin (2 * Real.pi / 5) := by
    simpa using im_cexp_two_pi_div_nat 5
  rw [hi3, hi5]
  have hsin3 : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin5 : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

/-- Non-self-duality of unordered Hecke traces for `nonSelfDualUnitarySatake`. -/
theorem satakePowerSum_conjSatake_nonSelfDualUnitarySatake_ne (p : ℕ) :
    satakePowerSum (conjSatake nonSelfDualUnitarySatake) p 1 ≠
      satakePowerSum nonSelfDualUnitarySatake p 1 := by
  intro heq
  rw [satakePowerSum_conjSatake] at heq
  have him := congr_arg Complex.im heq
  rw [Complex.conj_im] at him
  have hpos := satakePowerSum_nonSelfDualUnitarySatake_one_im_pos p
  linarith

/-- Contragredient non-self-duality `conjSatake nonSelfDualUnitarySatake ≠`
`nonSelfDualUnitarySatake`. -/
theorem conjSatake_nonSelfDualUnitarySatake_ne :
    conjSatake nonSelfDualUnitarySatake ≠ nonSelfDualUnitarySatake := by
  intro heq
  have htr : satakePowerSum (conjSatake nonSelfDualUnitarySatake) 2 1 =
      satakePowerSum nonSelfDualUnitarySatake 2 1 := by rw [heq]
  exact satakePowerSum_conjSatake_nonSelfDualUnitarySatake_ne 2 htr

/-- Global Euler product convergence of `nonSelfDualUnitarySatake` on $\mathrm{Re}(s) > 1$. -/
theorem hasProd_nonSelfDualUnitarySatake {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ satakeLocalFactor ∅ nonSelfDualUnitarySatake p.1 s)
      (standardEulerProd ∅ nonSelfDualUnitarySatake s) :=
  hasProd_satakeLocalFactor_of_isTemperedSatake ∅ isTemperedSatake_nonSelfDualUnitarySatake hs

/-- Nonvanishing of `standardEulerProd ∅ nonSelfDualUnitarySatake s` on $\mathrm{Re}(s) > 1$. -/
theorem standardEulerProd_nonSelfDualUnitarySatake_ne_zero {s : ℂ} (_hs : 1 < s.re) :
    standardEulerProd ∅ nonSelfDualUnitarySatake s ≠ 0 :=
  standardEulerProd_ne_zero ∅ nonSelfDualUnitarySatake s

/-- Temperedness of `trivialRankTwoSatake`. -/
theorem isTemperedSatake_trivialRankTwoSatake : IsTemperedSatake trivialRankTwoSatake := by
  intro p _ j
  fin_cases j
  · simp [trivialRankTwoSatake]
  · simp [trivialRankTwoSatake]

/-- Every Newton power sum of `trivialRankTwoSatake` equals $2$. -/
theorem satakePowerSum_trivialRankTwoSatake (p m : ℕ) :
    satakePowerSum trivialRankTwoSatake p m = 2 := by
  simp [satakePowerSum, Fin.sum_univ_two, trivialRankTwoSatake]
  norm_num

/-- Divergence of the degree-$2$ stage-$1$ prime reciprocal series $\sum_p 2 / p$. -/
theorem not_summable_two_div_primes : ¬ Summable (fun p : Nat.Primes ↦ (2 : ℝ) / (p.1 : ℝ)) := by
  intro hsum
  have hone : Summable (fun p : Nat.Primes ↦ (1 : ℝ) / (p.1 : ℝ)) := by
    refine (hsum.mul_left ((1 : ℝ) / 2)).congr fun p ↦ ?_
    ring
  exact Nat.Primes.not_summable_one_div hone

/-- Evaluation of the stage-$1$ ($m = 1$) logarithmic Satake term of `trivialRankTwoSatake` at
$s = 1$. -/
theorem stageOne_trivialRankTwoSatake_at_one (p : ℕ) :
    satakePowerSum trivialRankTwoSatake p 1 * (p : ℂ) ^ (-(1 : ℂ) * (1 : ℂ)) / (1 : ℂ) =
      2 / (p : ℂ) := by
  rw [satakePowerSum_trivialRankTwoSatake]
  simp [Complex.cpow_neg_one, div_eq_mul_inv]

/-- Failure of summability over `Nat.Primes` of the stage-$1$ logarithmic Satake terms of
`trivialRankTwoSatake` at $s = 1$. -/
theorem not_summable_stageOne_trivialRankTwoSatake_at_one : ¬ Summable (fun p : Nat.Primes ↦
      satakePowerSum trivialRankTwoSatake p.1 1 *
        (p.1 : ℂ) ^ (-(1 : ℂ) * (1 : ℂ)) / (1 : ℂ)) := by
  intro hsum
  refine not_summable_two_div_primes (hsum.norm.congr fun p ↦ ?_)
  rw [stageOne_trivialRankTwoSatake_at_one, norm_div, Complex.norm_ofNat, Complex.norm_natCast]

/-- Lower bound $\|\mathrm{satakeLogPrimeTerm}\,\emptyset\,\alpha_{\mathrm{triv}}\,p\,1\| \ge 2 / p$
at every prime $p$. -/
theorem two_div_le_norm_satakeLogPrimeTerm_trivialRankTwoSatake_one (p : Nat.Primes) :
    (2 : ℝ) / (p.1 : ℝ) ≤ ‖satakeLogPrimeTerm ∅ trivialRankTwoSatake p.1 1‖ := by
  have hb := isTemperedSatake_iff_isBoundedExponentSatake_zero.mp
    isTemperedSatake_trivialRankTwoSatake
  have hs1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have hsum_c := summable_satakePowerSum_term_norm hb p.prop hs1
  have hsum_re := (Complex.hasSum_re hsum_c.of_norm.hasSum).summable
  have hterm_re : ∀ m : ℕ, (if m = 0 then (0 : ℂ)
        else satakePowerSum trivialRankTwoSatake p.1 m *
          (p.1 : ℂ) ^ (-(m : ℂ) * (1 : ℂ)) / (m : ℂ)).re =
      if m = 0 then (0 : ℝ) else 2 * ((p.1 : ℝ)⁻¹) ^ m / (m : ℝ) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right hm, satakePowerSum_trivialRankTwoSatake,
        cpow_neg_natCast_mul_eq_pow, Complex.cpow_neg_one]
      have hcast : (2 : ℂ) * ((p.1 : ℂ)⁻¹) ^ m / (m : ℂ) =
          (((2 * ((p.1 : ℝ)⁻¹) ^ m / (m : ℝ) : ℝ)) : ℂ) := by
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re]
  have hnonneg : ∀ m : ℕ, 0 ≤ (if m = 0 then (0 : ℂ)
        else satakePowerSum trivialRankTwoSatake p.1 m *
          (p.1 : ℂ) ^ (-(m : ℂ) * (1 : ℂ)) / (m : ℂ)).re := by
    intro m
    rw [hterm_re m]
    split_ifs
    · exact le_rfl
    · positivity
  have h1_le : (2 : ℝ) / (p.1 : ℝ) ≤ (satakeLogPrimeTerm ∅ trivialRankTwoSatake p.1 1).re := by
    rw [satakeLogPrimeTerm_of_notMem _ (Finset.notMem_empty p.1)]
    rw [Complex.re_tsum hsum_c.of_norm]
    refine (le_of_eq ?_).trans (hsum_re.le_tsum 1 fun k _ ↦ hnonneg k)
    rw [hterm_re 1]
    simp [div_eq_mul_inv]
  exact h1_le.trans (Complex.re_le_norm _)

/-- Sharpness on $\mathrm{Re}(s) = 1$: `satakeLogPrimeTerm` fails to be norm-summable over
`Nat.Primes` at $s = 1$ for `trivialRankTwoSatake`. -/
theorem not_summable_norm_satakeLogPrimeTerm_trivialRankTwoSatake_one :
    ¬ Summable (fun p : Nat.Primes ↦ ‖satakeLogPrimeTerm ∅ trivialRankTwoSatake p.1 1‖) := by
  intro hsum
  exact not_summable_two_div_primes (hsum.of_nonneg_of_le (fun _ ↦ by positivity)
      two_div_le_norm_satakeLogPrimeTerm_trivialRankTwoSatake_one)

/-- Sharpness on $\mathrm{Re}(s) = 1$: `satakeLogPrimeTerm` fails to be summable over `Nat.Primes`
at $s = 1$ for `trivialRankTwoSatake`. -/
theorem not_summable_satakeLogPrimeTerm_trivialRankTwoSatake_one :
    ¬ Summable (fun p : Nat.Primes ↦ satakeLogPrimeTerm ∅ trivialRankTwoSatake p.1 1) := by
  intro hsum
  exact not_summable_norm_satakeLogPrimeTerm_trivialRankTwoSatake_one hsum.norm

end Automorphic.EdgeLineNonvanishing
