module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Jacquet–Shalika Unitary Satake Bounds and Nonvanishing Rankin–Selberg Euler Convergence

This module establishes Jacquet and Shalika's universal strict half-exponent bound
$q_v^{-1/2} < |\alpha_{v,j}| < q_v^{1/2}$ for local unramified unitary Satake parameters of
$\mathrm{GL}_n(\mathbb{A}_E)$ over an arbitrary number field $E$, together with absolute
nonvanishing convergence of global unramified Rankin–Selberg Euler products on $\mathrm{Re}(s) > 1$.

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, Proposition 2.3 and Corollary 2.5.
* Z. Rudnick and P. Sarnak, *Zeros of principal L-functions and random matrix theory*, Duke Math.
  J. 81 (1996), 269–322, Sections 2.2–2.4.
-/

@[expose] public section

open Complex Filter Finset Function Topology
open scoped BigOperators NumberField

namespace NumberTheory.LFunctions.HalfExponentBound

/-! ### 1. Newton Power Sums, Complete Homogeneous Evaluations, and Unitary Satake Symmetry -/

private theorem mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem norm_prod_fin {m : ℕ} (f : Fin m → ℂ) :
    ‖∏ i : Fin m, f i‖ = ∏ i : Fin m, ‖f i‖ := by
  induction m with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_succ, Fin.prod_univ_succ, norm_mul, ih]

/-- Newton power sum $p_k(\alpha) = \sum_{j=0}^{n-1} \alpha_j^k$ of a rank-$n$ Satake tuple. -/
def powerSum {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ j : Fin n, α j ^ k

/-- At exponent $0$, the Newton power sum $p_0(\alpha)$ equals the rank $n$. -/
@[scoped simp] theorem powerSum_zero {n : ℕ} (α : Fin n → ℂ) : powerSum α 0 = (n : ℂ) := by
  simp [powerSum]

/-- At exponent $1$, the Newton power sum $p_1(\alpha)$ is the trace $\sum_j \alpha_j$. -/
@[scoped simp] theorem powerSum_one {n : ℕ} (α : Fin n → ℂ) : powerSum α 1 = ∑ j : Fin n, α j := by
  simp [powerSum]

/-- Positive-exponent Newton power sums of the identically zero tuple vanish. -/
@[scoped simp] theorem powerSum_zero_tuple {n k : ℕ} : powerSum (0 : Fin n → ℂ) (k + 1) = 0 := by
  simp [powerSum, zero_pow (Nat.succ_ne_zero k)]

/-- Complex conjugation commutes with `powerSum`. -/
theorem powerSum_conj {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    powerSum (fun j ↦ star (α j)) k = star (powerSum α k) := by simp [powerSum]

/-- Permutation of Satake coordinates leaves `powerSum` invariant. -/
theorem powerSum_perm {n : ℕ} (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    powerSum (α ∘ σ) k = powerSum α k := Equiv.sum_comp σ (fun j ↦ α j ^ k)

/-- Product of $p_k(\alpha)$ with $p_k(\overline{\alpha})$ equals $\|p_k(\alpha)\|^2$. -/
theorem powerSum_mul_conj {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    powerSum α k * powerSum (fun j ↦ star (α j)) k = ((‖powerSum α k‖ ^ 2 : ℝ) : ℂ) := by
  rw [powerSum_conj, mul_star_self_eq]

/-- Triangle inequality bound $\|p_k(\alpha)\| \le \sum_j \|\alpha_j\|^k$. -/
theorem norm_powerSum_le {n : ℕ} (α : Fin n → ℂ) (k : ℕ) :
    ‖powerSum α k‖ ≤ ∑ j : Fin n, ‖α j‖ ^ k :=
  (norm_sum_le univ (fun j ↦ α j ^ k)).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_pow])

/-- Complete homogeneous symmetric evaluation $h_d(\alpha)$ via Pascal recursion. -/
def completeHomog : {n : ℕ} → (Fin n → ℂ) → ℕ → ℂ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | _ + 1, α, d + 1 => α 0 * completeHomog α d + completeHomog (Fin.tail α) (d + 1)

/-- Degree-$0$ normalization $h_0(\alpha) = 1$ for every rank $n$. -/
@[scoped simp] theorem completeHomog_zero {n : ℕ} (α : Fin n → ℂ) : completeHomog α 0 = 1 := by
  rcases n with _ | m
  · simp [completeHomog]
  · simp [completeHomog]

/-- Pascal recurrence $h_{d+1}(\alpha) = \alpha_0 h_d(\alpha) + h_{d+1}(\mathrm{tail}\,\alpha)$. -/
theorem completeHomog_succ {n : ℕ} (α : Fin (n + 1) → ℂ) (d : ℕ) :
    completeHomog α (d + 1) = α 0 * completeHomog α d + completeHomog (Fin.tail α) (d + 1) := by
  simp [completeHomog]

/-- Head difference $h_{d+1}(\alpha) - \alpha_0 h_d(\alpha) = h_{d+1}(\mathrm{tail}\,\alpha)$. -/
@[scoped simp] theorem completeHomog_sub_head {n : ℕ} (α : Fin (n + 1) → ℂ) (d : ℕ) :
    completeHomog α (d + 1) - α 0 * completeHomog α d = completeHomog (Fin.tail α) (d + 1) := by
  rw [completeHomog_succ]
  exact add_sub_cancel_left _ _

/-- Degree-$1$ agreement $h_1(\alpha) = p_1(\alpha) = \sum_j \alpha_j$. -/
theorem completeHomog_one {n : ℕ} (α : Fin n → ℂ) : completeHomog α 1 = powerSum α 1 := by
  induction n with
  | zero => simp [powerSum, completeHomog]
  | succ m ih =>
    rw [completeHomog_succ, completeHomog_zero, mul_one, ih (Fin.tail α),
      powerSum_one, powerSum_one, Fin.sum_univ_succ]
    rfl

/-- Antidiagonal convolution separating $\alpha_0$ from $\mathrm{tail}\,\alpha$. -/
theorem completeHomog_eq_antidiagonal {n : ℕ} (α : Fin (n + 1) → ℂ) (d : ℕ) :
    completeHomog α d =
      ∑ p ∈ Finset.antidiagonal d, α 0 ^ p.1 * completeHomog (Fin.tail α) p.2 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [completeHomog_succ, ih, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Hermitian unitarity pairing symmetry of an unramified $\mathrm{GL}_n$ Satake tuple. -/
def IsUnitarySatake {n : ℕ} (α : Fin n → ℂ) : Prop :=
  ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, α (τ j) * star (α j) = 1

/-- Every coordinate of a unitary Satake tuple is nonzero. -/
theorem isUnitarySatake_ne_zero {n : ℕ} {α : Fin n → ℂ} (hu : IsUnitarySatake α) (j : Fin n) :
    α j ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hu
  intro hj
  have h1 := hτ j
  rw [hj, star_zero, mul_zero] at h1
  exact zero_ne_one h1

/-- Paired reciprocal moduli $\|\alpha(\tau(j))\| = \|\alpha(j)\|^{-1}$ under unitarity. -/
theorem exists_norm_inv_of_isUnitary {n : ℕ} {α : Fin n → ℂ} (hu : IsUnitarySatake α)
    (j : Fin n) : ∃ i : Fin n, ‖α i‖ = ‖α j‖⁻¹ := by
  obtain ⟨τ, hτ⟩ := hu
  exact ⟨τ j, eq_inv_of_mul_eq_one_left (by rw [← norm_star (α j), ← norm_mul, hτ j, norm_one])⟩

/-- Central-character unitarity: `IsUnitarySatake α` gives $\bigl\|\prod_j \alpha_j\bigr\| = 1$. -/
theorem norm_prod_eq_one_of_isUnitary {n : ℕ} {α : Fin n → ℂ} (hu : IsUnitarySatake α) :
    ‖∏ j : Fin n, α j‖ = 1 := by
  obtain ⟨τ, hτ⟩ := hu
  let P : ℝ := ∏ j : Fin n, ‖α j‖
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ norm_nonneg (α j)
  have hP_sq : P * P = 1 := by
    calc P * P = (∏ j : Fin n, ‖α (τ j)‖) * P := by rw [Equiv.prod_comp τ (fun j ↦ ‖α j‖)]
      _ = ∏ j : Fin n, (‖α (τ j)‖ * ‖α j‖) := Finset.prod_mul_distrib.symm
      _ = ∏ _j : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun j _ ↦ by
          rw [← norm_star (α j), ← norm_mul, hτ j, norm_one]
      _ = 1 := Finset.prod_const_one
  rw [norm_prod_fin]
  nlinarith

/-- Contragredient power-sum duality $p_k(\alpha^{-1}) = \overline{p_k(\alpha)}$ under unitarity. -/
theorem powerSum_inv_eq_conj_of_isUnitary {n : ℕ} {α : Fin n → ℂ} (hu : IsUnitarySatake α)
    (k : ℕ) : powerSum (fun j ↦ (α j)⁻¹) k = star (powerSum α k) := by
  obtain ⟨τ, hτ⟩ := hu
  rw [← powerSum_conj, ← powerSum_perm _ τ]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Function.comp_apply, inv_eq_of_mul_eq_one_right (hτ j)]

/-- `IsUnitarySatake` is invariant under coordinate permutations. -/
theorem isUnitarySatake_perm {n : ℕ} {α : Fin n → ℂ} (hu : IsUnitarySatake α)
    (σ : Equiv.Perm (Fin n)) : IsUnitarySatake (α ∘ σ) := by
  obtain ⟨τ, hτ⟩ := hu
  exact ⟨σ.symm * τ * σ, fun j ↦ by simpa [Equiv.Perm.mul_apply] using hτ (σ j)⟩

/-- Temperedness predicate requiring $\|\alpha_j\| = 1$ for every coordinate $j$. -/
def IsTemperedSatake {n : ℕ} (α : Fin n → ℂ) : Prop := ∀ j : Fin n, ‖α j‖ = 1

/-- Every tempered Satake tuple satisfies `IsUnitarySatake` via the identity permutation. -/
theorem isUnitary_of_isTempered {n : ℕ} {α : Fin n → ℂ} (ht : IsTemperedSatake α) :
    IsUnitarySatake α :=
  ⟨Equiv.refl (Fin n), fun j ↦ by
    rw [Equiv.refl_apply, mul_star_self_eq, ht j, one_pow, ofReal_one]⟩

/-- Non-strict half-exponent bound $\|\alpha_j\| \le q^{1/2}$ at local residue cardinality $q$. -/
def HasHalfBound {n : ℕ} (α : Fin n → ℂ) (q : ℕ) : Prop :=
  ∀ j : Fin n, ‖α j‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ)

/-- Jacquet–Shalika two-sided strict bound $q^{-1/2} < \|\alpha_j\| < q^{1/2}$. -/
def HasStrictBound {n : ℕ} (α : Fin n → ℂ) (q : ℕ) : Prop :=
  ∀ j : Fin n, (q : ℝ) ^ (-(1 / 2 : ℝ)) < ‖α j‖ ∧ ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ)

/-- `HasStrictBound` implies `HasHalfBound`. -/
theorem hasHalfBound_of_hasStrictBound {n : ℕ} {α : Fin n → ℂ} {q : ℕ}
    (hs : HasStrictBound α q) : HasHalfBound α q := fun j ↦ (hs j).2.le

/-- Every coordinate satisfying `HasStrictBound` at $q \ge 2$ is nonzero. -/
theorem ne_zero_of_hasStrictBound {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hs : HasStrictBound α q) (j : Fin n) : α j ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  exact norm_pos_iff.mp ((Real.rpow_pos_of_pos hq_pos _).trans (hs j).1)

/-- Hermitian unitarity upgrades $\|\alpha_j\| < q^{1/2}$ to $q^{-1/2} < \|\alpha_j\| < q^{1/2}$. -/
theorem hasStrictBound_of_isUnitary_of_lt {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hu : IsUnitarySatake α) (hub : ∀ j : Fin n, ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ)) :
    HasStrictBound α q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  intro j
  obtain ⟨i, hi⟩ := exists_norm_inv_of_isUnitary hu j
  have hi_pos : 0 < ‖α i‖ := norm_pos_iff.mpr (isUnitarySatake_ne_zero hu i)
  refine ⟨?_, hub j⟩
  rw [show ‖α j‖ = ‖α i‖⁻¹ by rw [hi, inv_inv], Real.rpow_neg hq_pos.le]
  exact inv_strictAnti₀ hi_pos (hub i)

/-- Every tempered Satake tuple satisfies `HasStrictBound` for every local norm $q \ge 2$. -/
theorem hasStrictBound_of_isTempered {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (ht : IsTemperedSatake α) : HasStrictBound α q := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  refine hasStrictBound_of_isUnitary_of_lt hq (isUnitary_of_isTempered ht) (fun j ↦ ?_)
  rw [ht j]
  exact Real.one_lt_rpow hq1 (by norm_num)

/-- Absolute residue norm $\mathrm{N}(\mathfrak{p})$ of a prime ideal in $\mathcal{O}_E$. -/
noncomputable def idealNorm {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) : ℕ := Ideal.absNorm v.asIdeal

/-- Every nonzero prime ideal of $\mathcal{O}_E$ has residue cardinality $\mathrm{N}(v) \ge 2$. -/
theorem two_le_idealNorm {E : Type*} [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) : 2 ≤ idealNorm v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm v

/-! ### 2. Local Rankin–Selberg Euler Factors and Logarithmic Power-Sum Series -/

/-- Inverse local Rankin–Selberg Euler factor $\prod_{i,j} (1 - \alpha_i \beta_j q^{-s})$. -/
noncomputable def invEulerFactor {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (q : ℕ) (s : ℂ) : ℂ := ∏ i : Fin n₁, ∏ j : Fin n₂, (1 - α i * β j * (q : ℂ) ^ (-s))

/-- Local Rankin–Selberg Euler factor $\prod_{i,j} (1 - \alpha_i \beta_j q^{-s})^{-1}$. -/
noncomputable def eulerFactor {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (q : ℕ) (s : ℂ) : ℂ := (invEulerFactor α β q s)⁻¹

/-- $k$-th logarithmic Euler term $\frac{p_{k+1}(\alpha) p_{k+1}(\beta)}{k + 1} (q^{-s})^{k+1}$. -/
noncomputable def logEulerTerm {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (q : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  powerSum α (k + 1) * powerSum β (k + 1) / ((k + 1 : ℕ) : ℂ) * ((q : ℂ) ^ (-s)) ^ (k + 1)

/-- Closed local logarithmic Rankin–Selberg sum $\sum_{i,j} -\log(1 - \alpha_i \beta_j q^{-s})$. -/
noncomputable def logEulerSum {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (q : ℕ) (s : ℂ) : ℂ := ∑ i : Fin n₁, ∑ j : Fin n₂, -Complex.log (1 - α i * β j * (q : ℂ) ^ (-s))

/-- Nonnegative $k$-th self-log term $\frac{\|p_{k+1}(\alpha)\|^2}{k + 1} (q^{-\sigma})^{k+1}$. -/
noncomputable def selfLogTerm {n : ℕ} (α : Fin n → ℂ) (q : ℕ) (σ : ℝ) (k : ℕ) : ℝ :=
  ‖powerSum α (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) * ((q : ℝ) ^ (-σ)) ^ (k + 1)

/-- Closed real self-log sum $\sum_{i,j} -\log\|1 - \alpha_i \overline{\alpha_j} q^{-\sigma}\|$. -/
noncomputable def selfLogSum {n : ℕ} (α : Fin n → ℂ) (q : ℕ) (σ : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, -Real.log ‖1 - α i * star (α j) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖

/-- Nonnegativity of every self-Rankin–Selberg logarithmic coefficient. -/
theorem selfLogTerm_nonneg {n : ℕ} (α : Fin n → ℂ) (q : ℕ) (σ : ℝ) (k : ℕ) :
    0 ≤ selfLogTerm α q σ k := by
  unfold selfLogTerm
  positivity

/-- Antotonicity of `selfLogTerm` in the real abscissa $\sigma_1 \le \sigma_2$ for $q \ge 2$. -/
theorem selfLogTerm_anti {n : ℕ} (α : Fin n → ℂ) {q : ℕ} (hq : 2 ≤ q)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (k : ℕ) : selfLogTerm α q σ₂ k ≤ selfLogTerm α q σ₁ k := by
  unfold selfLogTerm
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_trans (by norm_num) hq)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hq_nn _)
    (Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hσ)) (k + 1)) (by positivity)

/-- Nonvanishing of `invEulerFactor` when every Satake root product has norm below $1$. -/
theorem invEulerFactor_ne_zero {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} {s : ℂ} (h : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    invEulerFactor α β q s ≠ 0 := by
  unfold invEulerFactor
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ hsub ↦ ?_
  exact (h i j).ne (by rw [(sub_eq_zero.mp hsub).symm, norm_one])

/-- Nonvanishing of `eulerFactor` and inversion with `invEulerFactor` in the contraction regime. -/
theorem eulerFactor_ne_zero {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} {s : ℂ} (h : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    eulerFactor α β q s ≠ 0 ∧ invEulerFactor α β q s * eulerFactor α β q s = 1 :=
  ⟨inv_ne_zero (invEulerFactor_ne_zero h), mul_inv_cancel₀ (invEulerFactor_ne_zero h)⟩

private theorem sum_mul_pow_eq_powerSum {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    (w : ℂ) (m : ℕ) : (∑ i : Fin n₁, ∑ j : Fin n₂, (α i * β j * w) ^ m) =
      powerSum α m * powerSum β m * w ^ m := by
  have h1 : ∀ i : Fin n₁, (∑ j : Fin n₂, (α i * β j * w) ^ m) =
      α i ^ m * ((∑ j : Fin n₂, β j ^ m) * w ^ m) := fun i ↦ by
    trans ∑ j : Fin n₂, α i ^ m * (β j ^ m * w ^ m)
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [h1, ← Finset.sum_mul]
  unfold powerSum
  ring

/-- Exact Taylor summation `HasSum (logEulerTerm α β q s) (logEulerSum α β q s)`. -/
theorem hasSum_logEulerTerm {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} {s : ℂ} (h : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    HasSum (logEulerTerm α β q s) (logEulerSum α β q s) := by
  have hpair : ∀ i : Fin n₁, ∀ j : Fin n₂,
      HasSum (fun k : ℕ ↦ (α i * β j * (q : ℂ) ^ (-s)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
        (-Complex.log (1 - α i * β j * (q : ℂ) ^ (-s))) := fun i j ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' (h i j)
  refine (hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hpair i j).congr_fun fun k ↦ ?_
  simp only [← Finset.sum_div]
  rw [sum_mul_pow_eq_powerSum]
  unfold logEulerTerm
  ring

/-- Absolute summability of `logEulerTerm` when $\|\alpha_i \beta_j q^{-s}\| < 1$ for all $i, j$. -/
theorem summable_norm_logEulerTerm {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} {s : ℂ} (h : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    Summable (fun k : ℕ ↦ ‖logEulerTerm α β q s k‖) := by
  have hdom : Summable (fun k : ℕ ↦
      ∑ i : Fin n₁, ∑ j : Fin n₂, ‖α i * β j * (q : ℂ) ^ (-s)‖ ^ (k + 1)) :=
    summable_sum fun i _ ↦ summable_sum fun j _ ↦ by
      simpa [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg _) (h i j)).mul_right _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  have hid : logEulerTerm α β q s k =
      (∑ i : Fin n₁, ∑ j : Fin n₂, (α i * β j * (q : ℂ) ^ (-s)) ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) := by
    rw [sum_mul_pow_eq_powerSum]
    unfold logEulerTerm
    ring
  rw [hid, norm_div, Complex.norm_natCast]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  refine (div_le_self (norm_nonneg _) hk1).trans ((norm_sum_le _ _).trans ?_)
  exact Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_pow])

/-- Exponential identity relating `logEulerSum` to `eulerFactor` and `invEulerFactor`. -/
theorem cexp_logEulerSum {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} {s : ℂ} (h : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1) :
    Complex.exp (logEulerSum α β q s) = eulerFactor α β q s ∧
      Complex.exp (-logEulerSum α β q s) = invEulerFactor α β q s := by
  have hneg : Complex.exp (-logEulerSum α β q s) = invEulerFactor α β q s := by
    have hsum_neg : -logEulerSum α β q s =
        ∑ i : Fin n₁, ∑ j : Fin n₂, Complex.log (1 - α i * β j * (q : ℂ) ^ (-s)) := by
      unfold logEulerSum
      simp [Finset.sum_neg_distrib]
    rw [hsum_neg]
    unfold invEulerFactor
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ Complex.exp_log fun h0 ↦
      (h i j).ne (by rw [(sub_eq_zero.mp h0).symm, norm_one])
  refine ⟨?_, hneg⟩
  unfold eulerFactor
  rw [← hneg, Complex.exp_neg, inv_inv]

/-- Compatibility of complex and real self-Rankin–Selberg log terms at real $\sigma$. -/
theorem logEulerTerm_conj_eq_selfLogTerm {n : ℕ} (α : Fin n → ℂ) (q : ℕ) (σ : ℝ) (k : ℕ) :
    logEulerTerm α (fun j ↦ star (α j)) q (σ : ℂ) k = (selfLogTerm α q σ k : ℂ) := by
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = (((q : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg q)]
  unfold logEulerTerm selfLogTerm
  rw [powerSum_mul_conj, hcpow]
  push_cast
  rfl

private theorem mul_mul_lt_one_of_sq {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h1 : a ^ 2 * r < 1) (h2 : b ^ 2 * r < 1) : a * b * r < 1 := by
  have hprod := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
  have hnn : 0 ≤ a * b * r := by positivity
  nlinarith [show (a * b * r) ^ 2 = (a ^ 2 * r) * (b ^ 2 * r) by ring]

/-- Exact real Taylor summation `HasSum (selfLogTerm α q σ) (selfLogSum α q σ)` for $q \ge 2$. -/
theorem hasSum_selfLogTerm {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q) {σ : ℝ}
    (h : ∀ i : Fin n, ‖α i‖ ^ 2 * (q : ℝ) ^ (-σ) < 1) :
    HasSum (selfLogTerm α q σ) (selfLogSum α q σ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hcpow : (q : ℂ) ^ (-(σ : ℂ)) = (((q : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hq_pos.le]
  have hpair : ∀ i j : Fin n, ‖α i * star (α j) * (q : ℂ) ^ (-(σ : ℂ))‖ < 1 := fun i j ↦ by
    rw [norm_mul, norm_mul, norm_star, Complex.norm_natCast_cpow_of_pos (by omega),
      Complex.neg_re, Complex.ofReal_re]
    exact mul_mul_lt_one_of_sq (norm_nonneg _) (norm_nonneg _)
      (Real.rpow_nonneg hq_pos.le _) (h i) (h j)
  have hre := Complex.reCLM.hasSum (hasSum_logEulerTerm hpair)
  have hfun : (fun k : ℕ ↦ Complex.reCLM (logEulerTerm α (fun j ↦ star (α j)) q (σ : ℂ) k)) =
      selfLogTerm α q σ := funext fun k ↦ by
    rw [logEulerTerm_conj_eq_selfLogTerm α q σ k]
    rfl
  have hval : Complex.reCLM (logEulerSum α (fun j ↦ star (α j)) q (σ : ℂ)) =
      selfLogSum α q σ := by
    unfold logEulerSum selfLogSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (-Complex.log (1 - α i * star (α j) * (q : ℂ) ^ (-(σ : ℂ)))).re =
      -Real.log ‖1 - α i * star (α j) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖
    rw [hcpow, Complex.neg_re, Complex.log_re]
  rwa [hfun, hval] at hre

/-- Diagonal pole lower bound $-\log(1 - \|\alpha_{j_0}\|^2 q^{-\sigma}) - n^2 \log 2$. -/
theorem neg_log_diag_le_selfLogSum {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q) {σ : ℝ}
    (h : ∀ i : Fin n, ‖α i‖ ^ 2 * (q : ℝ) ^ (-σ) < 1) (j₀ : Fin n) :
    -Real.log (1 - ‖α j₀‖ ^ 2 * (q : ℝ) ^ (-σ)) - ((n ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
      selfLogSum α q σ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hr_pos : 0 < (q : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hq_pos _
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hterm_ge : ∀ p : Fin n × Fin n, -Real.log 2 +
        (if p = (j₀, j₀) then -Real.log (1 - ‖α j₀‖ ^ 2 * (q : ℝ) ^ (-σ)) else 0) ≤
        -Real.log ‖1 - α p.1 * star (α p.2) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := by
    intro ⟨i, j⟩
    split_ifs with hp
    · cases hp
      have hdiag : 1 - α j₀ * star (α j₀) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ) =
          (((1 - ‖α j₀‖ ^ 2 * (q : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
        rw [mul_star_self_eq]
        push_cast
        ring
      rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr (h j₀)).le]
      linarith
    · have hlt1 : ‖α i * star (α j) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖ < 1 := by
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact mul_mul_lt_one_of_sq (norm_nonneg _) (norm_nonneg _) hr_pos.le (h i) (h j)
      have hnorm_pos : 0 < ‖1 - α i * star (α j) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hlt1.ne (by rw [(sub_eq_zero.mp h0).symm, norm_one])
      have htri := norm_sub_le (1 : ℂ) (α i * star (α j) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ))
      rw [norm_one] at htri
      rw [add_zero]
      exact neg_le_neg (Real.log_le_log hnorm_pos (by linarith))
  have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin n × Fin n))) ↦ hterm_ge p
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq'] at hsum_le
  have hcard : (((univ : Finset (Fin n × Fin n)).card : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) := by simp [sq]
  have hprod_sum : selfLogSum α q σ = ∑ p : Fin n × Fin n,
        -Real.log ‖1 - α p.1 * star (α p.2) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖ := by
    unfold selfLogSum
    exact (Fintype.sum_prod_type fun p : Fin n × Fin n ↦
      -Real.log ‖1 - α p.1 * star (α p.2) * (((q : ℝ) ^ (-σ) : ℝ) : ℂ)‖).symm
  simp only [mem_univ, ↓reduceIte] at hsum_le
  rw [hcard, ← hprod_sum] at hsum_le
  linarith

/-! ### 3. Spectral-Radius Bounds from Nonnegative Self-Rankin–Selberg Log-Series -/

private theorem rpow_log_div_log {q y : ℝ} (hq : 1 < q) (hy : 0 < y) :
    q ^ (Real.log y / Real.log q) = y := by
  have hq0 : 0 < q := by linarith
  have hlog : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  rw [Real.rpow_def_of_pos hq0, show Real.log q * (Real.log y / Real.log q) = Real.log y by
    field_simp [hlog], Real.exp_log hy]

private theorem exp_lt_of_rpow_lt {q x y : ℝ} (hq : 1 < q) (h : q ^ x < q ^ y) : x < y := by
  by_contra hnot
  linarith [Real.rpow_le_rpow_of_exponent_le hq.le (not_lt.mp hnot)]

/-- Summability of `selfLogTerm α q σ₁` forces $\|\alpha_j\|^2 \le q^{\sigma_1}$. -/
theorem norm_sq_le_rpow_of_summable_selfLog {n : ℕ} {α : Fin n → ℂ} {q : ℕ}
    (hq : 2 ≤ q) {σ₁ : ℝ} (hsum : Summable (selfLogTerm α q σ₁)) (j : Fin n) :
    ‖α j‖ ^ 2 ≤ (q : ℝ) ^ σ₁ := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.not_lt_zero j.1 j.2).elim
  · have hne : (univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact univ_nonempty
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image univ (fun i : Fin n ↦ ‖α i‖ ^ 2) hne
    by_contra hnot
    have hR_gt := (not_le.mp hnot).trans_le (hj₀_max j (mem_univ j))
    have hR_pos : 0 < ‖α j₀‖ ^ 2 := (Real.rpow_pos_of_pos hq_pos σ₁).trans hR_gt
    set M : ℝ := ∑' k : ℕ, selfLogTerm α q σ₁ k
    set B : ℝ := max (M + ((n ^ 2 : ℕ) : ℝ) * Real.log 2) 0 + 1
    have hB_pos : 0 < B := by positivity
    have h1sub_pos : 0 < 1 - Real.exp (-B) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have h1sub_lt1 : 1 - Real.exp (-B) < 1 := by linarith [Real.exp_pos (-B)]
    set x : ℝ := (1 - Real.exp (-B)) / ‖α j₀‖ ^ 2
    have hx_pos : 0 < x := div_pos h1sub_pos hR_pos
    set σ : ℝ := -Real.log x / Real.log (q : ℝ)
    have hq_neg_σ : (q : ℝ) ^ (-σ) = x := by
      rw [show -σ = Real.log x / Real.log (q : ℝ) by
        dsimp [σ]
        ring]
      exact rpow_log_div_log hq1 hx_pos
    have hx_lt_q : (q : ℝ) ^ (-σ) < (q : ℝ) ^ (-σ₁) := by
      rw [hq_neg_σ, Real.rpow_neg hq_pos.le]
      exact (div_lt_div_of_pos_right h1sub_lt1 hR_pos).trans
        ((one_div _).trans_lt (inv_strictAnti₀ (Real.rpow_pos_of_pos hq_pos σ₁) hR_gt))
    have hσ₁_le_σ : σ₁ ≤ σ := by linarith [exp_lt_of_rpow_lt hq1 hx_lt_q]
    have hall_lt1 : ∀ i : Fin n, ‖α i‖ ^ 2 * (q : ℝ) ^ (-σ) < 1 := fun i ↦ by
      rw [hq_neg_σ]
      exact (mul_le_mul_of_nonneg_right (hj₀_max i (mem_univ i)) hx_pos.le).trans_lt
        ((mul_div_cancel₀ _ hR_pos.ne').trans_lt h1sub_lt1)
    have hhas := hasSum_selfLogTerm hq hall_lt1
    have htsum_le : selfLogSum α q σ ≤ M := hhas.tsum_eq ▸
      Summable.tsum_le_tsum (fun k ↦ selfLogTerm_anti α hq hσ₁_le_σ k) hhas.summable hsum
    have hlow := neg_log_diag_le_selfLogSum hq hall_lt1 j₀
    rw [show 1 - ‖α j₀‖ ^ 2 * (q : ℝ) ^ (-σ) = Real.exp (-B) by
      rw [hq_neg_σ, mul_div_cancel₀ _ hR_pos.ne', sub_sub_cancel], Real.log_exp, neg_neg] at hlow
    have hMB : M + ((n ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ B - 1 := by
      dsimp [B]
      linarith [le_max_left (M + ((n ^ 2 : ℕ) : ℝ) * Real.log 2) 0]
    linarith

/-- Open-half-line `selfLogTerm` summability implies $\|\alpha_j\| \le q^{\sigma_0 / 2}$. -/
theorem norm_le_rpow_of_summable_selfLog_gt {n : ℕ} {α : Fin n → ℂ} {q : ℕ}
    (hq : 2 ≤ q) {σ₀ : ℝ} (hsum : ∀ σ : ℝ, σ₀ < σ → Summable (selfLogTerm α q σ))
    (j : Fin n) : ‖α j‖ ≤ (q : ℝ) ^ (σ₀ / 2) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  by_contra hnot
  have hgt : (q : ℝ) ^ (σ₀ / 2) < ‖α j‖ := not_le.mp hnot
  have hsq_gt : (q : ℝ) ^ σ₀ < ‖α j‖ ^ 2 := by
    have hsq_eq : ((q : ℝ) ^ (σ₀ / 2)) ^ 2 = (q : ℝ) ^ σ₀ := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (σ₀ / 2)) 2, ← Real.rpow_mul hq_pos.le]
      ring_nf
    nlinarith [Real.rpow_pos_of_pos hq_pos (σ₀ / 2)]
  have hnorm_sq_pos : 0 < ‖α j‖ ^ 2 := (Real.rpow_pos_of_pos hq_pos σ₀).trans hsq_gt
  set σ_bad : ℝ := Real.log (‖α j‖ ^ 2) / Real.log (q : ℝ)
  have hq_σ_bad : (q : ℝ) ^ σ_bad = ‖α j‖ ^ 2 := rpow_log_div_log hq1 hnorm_sq_pos
  have hσ₀_lt : σ₀ < σ_bad := exp_lt_of_rpow_lt hq1 (hq_σ_bad.symm ▸ hsq_gt)
  have hle_σ₁ := norm_sq_le_rpow_of_summable_selfLog hq
    (hsum ((σ₀ + σ_bad) / 2) (by linarith)) j
  have hlt_bad := Real.rpow_lt_rpow_of_exponent_lt hq1
    (show (σ₀ + σ_bad) / 2 < σ_bad by linarith)
  linarith

/-- Local self-Rankin–Selberg summability on $\sigma > 1$ implies `HasHalfBound α q`. -/
theorem hasHalfBound_of_summable_gt_one {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hsum : ∀ σ : ℝ, 1 < σ → Summable (selfLogTerm α q σ)) : HasHalfBound α q :=
  fun j ↦ norm_le_rpow_of_summable_selfLog_gt hq hsum j

/-- Single-place extraction from a global nonnegative self-Rankin–Selberg series on `ι × ℕ`. -/
theorem hasHalfBound_of_global_selfLog {ι : Type*} {n : ℕ} {α : ι → Fin n → ℂ} {q : ι → ℕ}
    (hq : ∀ v : ι, 2 ≤ q v)
    (hglob : ∀ σ : ℝ, 1 < σ → Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) σ p.2))
    (v : ι) : (∀ σ : ℝ, 1 < σ → Summable (fun k : ℕ ↦ selfLogTerm (α v) (q v) σ k)) ∧
      HasHalfBound (α v) (q v) := by
  have hloc : ∀ σ : ℝ, 1 < σ → Summable (fun k : ℕ ↦ selfLogTerm (α v) (q v) σ k) :=
    fun σ hσ ↦ (hglob σ hσ).prod_factor v
  exact ⟨hloc, hasHalfBound_of_summable_gt_one (hq v) hloc⟩

/-- Uniformly bounded `selfLogTerm` sum on $(1, \sigma_1]$ forces $\|\alpha_j\| < q^{1/2}$. -/
theorem norm_lt_rpow_half_of_selfLog_bounded {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    {σ₁ C : ℝ} (hσ₁ : 1 < σ₁)
    (hsum : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ → Summable (fun k : ℕ ↦ selfLogTerm α q σ k))
    (hbdd : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ → (∑' k : ℕ, selfLogTerm α q σ k) ≤ C)
    (j : Fin n) : ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hall_sum : ∀ σ : ℝ, 1 < σ → Summable (selfLogTerm α q σ) := fun σ hσ ↦ by
    rcases le_or_gt σ σ₁ with hle | hgt
    · exact hsum σ hσ hle
    · exact Summable.of_nonneg_of_le (fun k ↦ selfLogTerm_nonneg α q σ k)
        (fun k ↦ selfLogTerm_anti α hq hgt.le k) (hsum σ₁ hσ₁ le_rfl)
  have hhalf := hasHalfBound_of_summable_gt_one hq hall_sum
  by_contra hnot
  have heq : ‖α j‖ = (q : ℝ) ^ (1 / 2 : ℝ) := le_antisymm (hhalf j) (not_lt.mp hnot)
  have hhalf_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
  set B : ℝ := max (C + ((n ^ 2 : ℕ) : ℝ) * Real.log 2) 0 + 1
  set δ : ℝ := min ((σ₁ - 1) / 2) (Real.exp (-B) / Real.log (q : ℝ))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (Real.exp_pos (-B)) hlogq_pos)
  have h1_lt : 1 < 1 + δ := by linarith
  have hle_σ₁ : 1 + δ ≤ σ₁ := by linarith [min_le_left ((σ₁ - 1) / 2) (Real.exp (-B) / Real.log q)]
  have hpow_neg : ∀ x : ℝ, (q : ℝ) * (q : ℝ) ^ x = (q : ℝ) ^ (1 + x) := fun x ↦ by
    rw [Real.rpow_add hq_pos 1 x, Real.rpow_one]
  have hall_lt1 : ∀ i : Fin n, ‖α i‖ ^ 2 * (q : ℝ) ^ (-(1 + δ)) < 1 := fun i ↦ by
    have hi_le : ‖α i‖ ^ 2 ≤ (q : ℝ) := hhalf_sq ▸ pow_le_pow_left₀ (norm_nonneg _) (hhalf i) 2
    calc ‖α i‖ ^ 2 * (q : ℝ) ^ (-(1 + δ))
        ≤ (q : ℝ) * (q : ℝ) ^ (-(1 + δ)) :=
          mul_le_mul_of_nonneg_right hi_le (Real.rpow_nonneg hq_pos.le _)
      _ = (q : ℝ) ^ (-δ) := by rw [hpow_neg, neg_add, add_neg_cancel_left]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hhas := hasSum_selfLogTerm hq hall_lt1
  have hlow := neg_log_diag_le_selfLogSum hq hall_lt1 j
  have hup : selfLogSum α q (1 + δ) ≤ C := hhas.tsum_eq ▸ hbdd (1 + δ) h1_lt hle_σ₁
  have hdiag_val : ‖α j‖ ^ 2 * (q : ℝ) ^ (-(1 + δ)) = (q : ℝ) ^ (-δ) := by
    rw [heq, hhalf_sq, hpow_neg, neg_add, add_neg_cancel_left]
  have h1sub_pos : 0 < 1 - (q : ℝ) ^ (-δ) := hdiag_val ▸ sub_pos.mpr (hall_lt1 j)
  have h1sub_le : 1 - (q : ℝ) ^ (-δ) ≤ Real.exp (-B) := by
    rw [Real.rpow_def_of_pos hq_pos]
    have hexp_ge := Real.add_one_le_exp (Real.log (q : ℝ) * -δ)
    have hδ_log_le : δ * Real.log (q : ℝ) ≤ Real.exp (-B) :=
      (le_div_iff₀ hlogq_pos).mp (min_le_right _ _)
    nlinarith
  have hlog_le := (Real.log_le_log h1sub_pos h1sub_le).trans_eq (Real.log_exp (-B))
  rw [hdiag_val] at hlow
  have hC_lt : C + ((n ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ B - 1 := by
    dsimp [B]
    linarith [le_max_left (C + ((n ^ 2 : ℕ) : ℝ) * Real.log 2) 0]
  linarith

/-- Summability of `selfLogTerm α q 1` right at $\sigma = 1$ implies $\|\alpha_j\| < q^{1/2}$. -/
theorem norm_lt_rpow_half_of_summable_at_one {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hsum : Summable (selfLogTerm α q 1)) (j : Fin n) : ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ) := by
  refine norm_lt_rpow_half_of_selfLog_bounded hq (σ₁ := 2) (C := ∑' k : ℕ, selfLogTerm α q 1 k)
    (by norm_num) (fun σ hσ _ ↦ ?_) (fun σ hσ _ ↦ ?_) j
  · exact Summable.of_nonneg_of_le (fun k ↦ selfLogTerm_nonneg α q σ k)
      (fun k ↦ selfLogTerm_anti α hq hσ.le k) hsum
  · exact Summable.tsum_le_tsum (fun k ↦ selfLogTerm_anti α hq hσ.le k)
      (Summable.of_nonneg_of_le (fun k ↦ selfLogTerm_nonneg α q σ k)
        (fun k ↦ selfLogTerm_anti α hq hσ.le k) hsum) hsum

/-- Boundary summability at $\sigma = 1$ plus `IsUnitarySatake` yields `HasStrictBound α q`. -/
theorem hasStrictBound_of_summable_at_one {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hu : IsUnitarySatake α) (hsum : Summable (selfLogTerm α q 1)) : HasStrictBound α q :=
  hasStrictBound_of_isUnitary_of_lt hq hu (norm_lt_rpow_half_of_summable_at_one hq hsum)

/-! ### 4. Global Simple-Pole Pinching and Local Kirillov Proofs of Jacquet–Shalika's Bound -/

private theorem tsum_fiber_add_compl_le {ι : Type*} (f : ι × ℕ → ℝ)
    (hf_nn : ∀ p, 0 ≤ f p) (hf_sum : Summable f) (v₀ : ι) :
    (∑' k : ℕ, f (v₀, k)) + (∑' p : {v : ι // v ≠ v₀} × ℕ, f (p.1.1, p.2)) ≤
      ∑' p : ι × ℕ, f p := by
  classical
  set M : ℝ := ∑' p : ι × ℕ, f p
  have hinj₁ : Function.Injective (fun k : ℕ ↦ (v₀, k)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hinj₂ : Function.Injective (fun p : {v : ι // v ≠ v₀} × ℕ ↦ (p.1.1, p.2)) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hfin : ∀ (s₁ : Finset ℕ) (s₂ : Finset ({v : ι // v ≠ v₀} × ℕ)),
      (∑ k ∈ s₁, f (v₀, k)) + (∑ p ∈ s₂, f (p.1.1, p.2)) ≤ M := by
    intro s₁ s₂
    let u₁ : Finset (ι × ℕ) := s₁.image (fun k : ℕ ↦ (v₀, k))
    let u₂ : Finset (ι × ℕ) := s₂.image (fun p : {v : ι // v ≠ v₀} × ℕ ↦ (p.1.1, p.2))
    have hdisj : Disjoint u₁ u₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨⟨⟨_, hv⟩, _⟩, _, hvm⟩ := Finset.mem_image.mp hx₂
      exact hv (Prod.mk.inj hvm).1
    rw [← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ hinj₁ h),
      ← Finset.sum_image (f := f) (fun _ _ _ _ h ↦ hinj₂ h), ← Finset.sum_union hdisj]
    exact hf_sum.sum_le_tsum (u₁ ∪ u₂) (fun p _ ↦ hf_nn p)
  have hstep₁ : ∀ s₂ : Finset ({v : ι // v ≠ v₀} × ℕ),
      (∑' k : ℕ, f (v₀, k)) ≤ M - ∑ p ∈ s₂, f (p.1.1, p.2) := fun s₂ ↦
    Real.tsum_le_of_sum_le (fun k ↦ hf_nn (v₀, k)) (fun s₁ ↦ by linarith [hfin s₁ s₂])
  have hstep₂ : (∑' p : {v : ι // v ≠ v₀} × ℕ, f (p.1.1, p.2)) ≤ M - ∑' k : ℕ, f (v₀, k) :=
    Real.tsum_le_of_sum_le (fun p ↦ hf_nn (p.1.1, p.2)) (fun s₂ ↦ by linarith [hstep₁ s₂])
  linarith

/-- **Jacquet–Shalika / Rudnick–Sarnak Global Simple-Pole Pinching Theorem**: pinching the global
and $v_0$-punctured self-log series against $-\log(\sigma - 1)$ forces `HasStrictBound` at $v_0$. -/
theorem hasStrictBound_of_simple_pole_pinch {ι : Type*} {n : ℕ}
    {α : ι → Fin n → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v) (v₀ : ι)
    (hu : IsUnitarySatake (α v₀)) {σ₁ C_up C_lo : ℝ} (hσ₁ : 1 < σ₁)
    (hglob_sum : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ →
      Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) σ p.2))
    (hglob_up : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ →
      (∑' p : ι × ℕ, selfLogTerm (α p.1) (q p.1) σ p.2) ≤ -Real.log (σ - 1) + C_up)
    (hpunct_lo : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ → -Real.log (σ - 1) - C_lo ≤
        ∑' p : {v : ι // v ≠ v₀} × ℕ, selfLogTerm (α p.1.1) (q p.1.1) σ p.2) :
    HasStrictBound (α v₀) (q v₀) := by
  refine hasStrictBound_of_isUnitary_of_lt (hq v₀) hu (fun j ↦ ?_)
  refine norm_lt_rpow_half_of_selfLog_bounded (α := α v₀) (hq v₀) (C := C_up + C_lo) hσ₁
    (fun σ h1 h2 ↦ (hglob_sum σ h1 h2).prod_factor v₀) (fun σ h1 h2 ↦ ?_) j
  have hsplit := tsum_fiber_add_compl_le
    (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) σ p.2)
    (fun p ↦ selfLogTerm_nonneg (α p.1) (q p.1) σ p.2) (hglob_sum σ h1 h2) v₀
  linarith [hglob_up σ h1 h2, hpunct_lo σ h1 h2]

/-- Number-field simple-pole pinching across unramified prime ideals of $\mathcal{O}_E$. -/
theorem hasStrictBound_numberField_of_simple_pole {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    (α : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} → Fin n → ℂ)
    (v₀ : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S})
    (hu : IsUnitarySatake (α v₀)) {σ₁ C_up C_lo : ℝ} (hσ₁ : 1 < σ₁)
    (hglob_sum : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ →
      Summable (fun p : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} × ℕ ↦
        selfLogTerm (α p.1) (idealNorm p.1.1) σ p.2))
    (hglob_up : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ →
      (∑' p : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} × ℕ,
        selfLogTerm (α p.1) (idealNorm p.1.1) σ p.2) ≤ -Real.log (σ - 1) + C_up)
    (hpunct_lo : ∀ σ : ℝ, 1 < σ → σ ≤ σ₁ → -Real.log (σ - 1) - C_lo ≤
        ∑' p : {w : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} // w ≠ v₀} × ℕ,
          selfLogTerm (α p.1.1) (idealNorm p.1.1.1) σ p.2) :
    HasStrictBound (α v₀) (idealNorm v₀.1) :=
  hasStrictBound_of_simple_pole_pinch (α := α) (q := fun v ↦ idealNorm v.1)
    (fun v ↦ two_le_idealNorm v.1) v₀ hu hσ₁ hglob_sum hglob_up hpunct_lo

/-- Rational generating series of `completeHomog` on the disk $\|\alpha_j z\| < 1$. -/
theorem hasSum_completeHomog_mul_pow {n : ℕ} {α : Fin n → ℂ} {z : ℂ}
    (hz : ∀ j : Fin n, ‖α j * z‖ < 1) :
    HasSum (fun d : ℕ ↦ completeHomog α d * z ^ d) (∏ j : Fin n, (1 - α j * z)⁻¹) ∧
      Summable (fun d : ℕ ↦ ‖completeHomog α d * z ^ d‖) := by
  induction n with
  | zero =>
    have hfun : (fun d : ℕ ↦ completeHomog α d * z ^ d) = fun d : ℕ ↦ if d = 0 then 1 else 0 :=
      funext fun | 0 => by simp | _ + 1 => by simp [completeHomog]
    have hnorm : (fun d : ℕ ↦ ‖completeHomog α d * z ^ d‖) =
        fun d : ℕ ↦ if d = 0 then (1 : ℝ) else 0 :=
      funext fun | 0 => by simp | _ + 1 => by simp [completeHomog]
    refine ⟨?_, hnorm ▸ (hasSum_ite_eq 0 (1 : ℝ)).summable⟩
    rw [hfun, Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | succ m ih =>
    have h0 : ‖α 0 * z‖ < 1 := hz 0
    obtain ⟨hih_sum, hih_norm⟩ := ih (α := Fin.tail α) (fun i ↦ hz i.succ)
    have hgeom_has : HasSum (fun k : ℕ ↦ (α 0 * z) ^ k) (1 - α 0 * z)⁻¹ :=
      hasSum_geometric_of_norm_lt_one h0
    have hgeom_norm : Summable (fun k : ℕ ↦ ‖(α 0 * z) ^ k‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h0
    have hconv_eq : ∀ d : ℕ, completeHomog α d * z ^ d = ∑ p ∈ Finset.antidiagonal d,
          (α 0 * z) ^ p.1 * (completeHomog (Fin.tail α) p.2 * z ^ p.2) := fun d ↦ by
      rw [completeHomog_eq_antidiagonal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hp, pow_add]
      ring
    have hconv_summable : Summable (fun d : ℕ ↦ completeHomog α d * z ^ d) :=
      (summable_sum_mul_antidiagonal_of_summable_norm'
        hgeom_norm hgeom_has.summable hih_norm hih_sum.summable).congr fun d ↦ (hconv_eq d).symm
    have hconv_norm : Summable (fun d : ℕ ↦ ‖completeHomog α d * z ^ d‖) := by
      have hdom := summable_sum_mul_antidiagonal_of_summable_norm'
        (by simpa using hgeom_norm) hgeom_norm (by simpa using hih_norm) hih_norm
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hdom
      rw [hconv_eq d]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_mul])
    have hcauchy_val := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgeom_norm hih_norm
    rw [hgeom_has.tsum_eq, hih_sum.tsum_eq] at hcauchy_val
    have htsum_eq : (∑' d : ℕ, completeHomog α d * z ^ d) =
        ∏ j : Fin (m + 1), (1 - α j * z)⁻¹ := by
      rw [← tsum_congr fun d ↦ (hconv_eq d).symm, ← hcauchy_val, Fin.prod_univ_succ]
      rfl
    exact ⟨htsum_eq ▸ hconv_summable.hasSum, hconv_norm⟩

/-- Converse Kirillov summability from $\|\alpha_j\| < q^{1/2}$ ($q \ge 2$). -/
theorem kirillov_summable_of_lt_rpow_half {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hlt : ∀ j : Fin n, ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ)) :
    Summable (fun d : ℕ ↦ ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  set r : ℝ := (q : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hz_lt1 : ∀ j : Fin n, ‖α j * (r : ℂ)‖ < 1 := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc ‖α j‖ * r < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_right (hlt j) hr_pos
      _ = (q : ℝ) ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
      _ = 1 := by norm_num
  have hl1_real : Summable (fun d : ℕ ↦ ‖completeHomog α d‖ * r ^ d) :=
    (hasSum_completeHomog_mul_pow hz_lt1).2.congr fun d ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  set S : ℝ := ∑' d : ℕ, ‖completeHomog α d‖ * r ^ d
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun d ↦ ?_) (hl1_real.mul_left S)
  have hle_S : ‖completeHomog α d‖ * r ^ d ≤ S := by
    simpa using hl1_real.sum_le_tsum {d} (fun k _ ↦ by positivity)
  have hr_sq : r ^ 2 = (q : ℝ) ^ (-(1 : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
  calc ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d
      = (‖completeHomog α d‖ * r ^ d) * (‖completeHomog α d‖ * r ^ d) := by
        rw [← hr_sq, ← pow_mul, mul_comm 2 d, pow_mul]
        ring
    _ ≤ S * (‖completeHomog α d‖ * r ^ d) := mul_le_mul_of_nonneg_right hle_S (by positivity)

private theorem tsum_mul_sq_le_tsum_sq_mul_sq {κ : Type*} {u v : κ → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_sum : Summable (fun x ↦ u x ^ 2)) (hv_sum : Summable (fun x ↦ v x ^ 2)) :
    (∑' x : κ, u x * v x) ^ 2 ≤ (∑' x : κ, u x ^ 2) * (∑' x : κ, v x ^ 2) := by
  set U : ℝ := ∑' x : κ, u x ^ 2
  set V : ℝ := ∑' x : κ, v x ^ 2
  have hU_nn : 0 ≤ U := tsum_nonneg fun x ↦ sq_nonneg (u x)
  have hV_nn : 0 ≤ V := tsum_nonneg fun x ↦ sq_nonneg (v x)
  have hprod_nn : 0 ≤ U * V := mul_nonneg hU_nn hV_nn
  have hfin : ∀ s : Finset κ, ∑ x ∈ s, u x * v x ≤ Real.sqrt (U * V) := fun s ↦ by
    have hmul_le := mul_le_mul (hu_sum.sum_le_tsum s fun x _ ↦ sq_nonneg (u x))
      (hv_sum.sum_le_tsum s fun x _ ↦ sq_nonneg (v x))
      (Finset.sum_nonneg fun x _ ↦ sq_nonneg (v x)) hU_nn
    have hsq_le : (∑ x ∈ s, u x * v x) ^ 2 ≤ (Real.sqrt (U * V)) ^ 2 :=
      (Real.sq_sqrt hprod_nn).symm ▸ (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans hmul_le
    nlinarith [Finset.sum_nonneg fun x (_ : x ∈ s) ↦ mul_nonneg (hu_nn x) (hv_nn x),
      Real.sqrt_nonneg (U * V)]
  have htsum_le := Real.tsum_le_of_sum_le (fun x ↦ mul_nonneg (hu_nn x) (hv_nn x)) hfin
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun x ↦ mul_nonneg (hu_nn x) (hv_nn x)) htsum_le 2
  rwa [Real.sq_sqrt hprod_nn] at hsq

/-- **Jacquet–Shalika Local Kirillov $L^2$-Norm Spectral Theorem**: summability of the Kirillov
series $\sum_{d \ge 0} \|h_d(\alpha)\|^2 q^{-d}$ forces $\|\alpha_j\| < q^{1/2}$ for every $j$. -/
theorem norm_lt_rpow_half_of_kirillov_summable {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hkir : Summable (fun d : ℕ ↦ ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d))
    (j : Fin n) : ‖α j‖ < (q : ℝ) ^ (1 / 2 : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.not_lt_zero j.1 j.2).elim
  · have hne : (univ : Finset (Fin n)).Nonempty := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      exact univ_nonempty
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image univ (fun i : Fin n ↦ ‖α i‖) hne
    by_contra hnot
    set R : ℝ := ‖α j₀‖
    have hR_ge : (q : ℝ) ^ (1 / 2 : ℝ) ≤ R := (not_lt.mp hnot).trans (hj₀_max j (mem_univ j))
    have hR_pos : 0 < R := (Real.rpow_pos_of_pos hq_pos _).trans_le hR_ge
    have hαj₀_ne : α j₀ ≠ 0 := norm_pos_iff.mp hR_pos
    have hR_inv_le : R⁻¹ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (Real.rpow_neg hq_pos.le (1 / 2 : ℝ)).symm ▸ inv_anti₀ (Real.rpow_pos_of_pos hq_pos _) hR_ge
    set M : ℝ := ∑' d : ℕ, ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
    set K : ℝ := (4 : ℝ) ^ n * (M + 2)
    have hK_gt1 : 1 < K := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := n)]
    set t : ℝ := 1 - K⁻¹
    have ht_pos : 0 < t := sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hK_gt1)
    have ht_lt1 : t < 1 := by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < K)]
    have h1sub_inv : (1 - t)⁻¹ = K := by rw [sub_sub_cancel, inv_inv]
    set z : ℂ := (t : ℂ) * (α j₀)⁻¹
    have hz_norm : ‖z‖ = t * R⁻¹ := by
      dsimp [z, R]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, norm_inv]
    have hall_lt1 : ∀ i : Fin n, ‖α i * z‖ < 1 := fun i ↦ by
      rw [norm_mul, hz_norm]
      calc ‖α i‖ * (t * R⁻¹)
          ≤ R * (t * R⁻¹) := mul_le_mul_of_nonneg_right (hj₀_max i (mem_univ i)) (by positivity)
        _ = t := by rw [mul_left_comm, mul_inv_cancel₀ hR_pos.ne', mul_one]
        _ < 1 := ht_lt1
    obtain ⟨hgen_has, hgen_norm⟩ := hasSum_completeHomog_mul_pow hall_lt1
    have hlhs_ge : K * ((2 : ℝ)⁻¹) ^ n ≤ ‖∏ i : Fin n, (1 - α i * z)⁻¹‖ := by
      rw [norm_prod_fin]
      have hterm : ∀ i : Fin n,
          (if i = j₀ then K else 1) * (2 : ℝ)⁻¹ ≤ ‖(1 - α i * z)⁻¹‖ := fun i ↦ by
        split_ifs with hi
        · subst hi
          have hmul : α i * z = (t : ℂ) := by
            dsimp [z]
            rw [mul_comm (t : ℂ), ← mul_assoc, mul_inv_cancel₀ hαj₀_ne, one_mul]
          rw [hmul, norm_inv, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), h1sub_inv]
          linarith
        · rw [one_mul, norm_inv]
          have htri := norm_sub_le (1 : ℂ) (α i * z)
          rw [norm_one] at htri
          have hpos_i : 0 < ‖1 - α i * z‖ :=
            norm_pos_iff.mpr fun h0 ↦ (hall_lt1 i).ne (by rw [(sub_eq_zero.mp h0).symm, norm_one])
          exact inv_anti₀ hpos_i (by linarith [hall_lt1 i])
      have hprod := Finset.prod_le_prod₀ (s := univ)
        (fun i _ ↦ mul_nonneg (ite_nonneg (by linarith) zero_le_one) (by positivity))
        (fun i _ ↦ hterm i)
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const, Finset.card_fin] at hprod
      simpa using hprod
    have hrhs_sq : ‖∏ i : Fin n, (1 - α i * z)⁻¹‖ ^ 2 ≤ M * K := by
      rw [← hgen_has.tsum_eq]
      let u : ℕ → ℝ := fun d ↦ ‖completeHomog α d‖ * ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ d
      let v : ℕ → ℝ := fun d ↦ t ^ d
      have hu_nn : ∀ d, 0 ≤ u d := fun d ↦
        mul_nonneg (norm_nonneg _) (pow_nonneg (Real.rpow_nonneg hq_pos.le _) d)
      have hv_nn : ∀ d, 0 ≤ v d := fun d ↦ pow_nonneg ht_pos.le d
      have hu_sq_eq : (fun d : ℕ ↦ u d ^ 2) =
          fun d : ℕ ↦ ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d := funext fun d ↦ by
        dsimp [u]
        have hq_sq : (((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) = (q : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hq_pos.le]
          norm_num
        rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, hq_sq]
      have hu_sum : Summable (fun d : ℕ ↦ u d ^ 2) := hu_sq_eq.symm ▸ hkir
      have hv_has : HasSum (fun d : ℕ ↦ v d ^ 2) (1 - t ^ 2)⁻¹ :=
        (funext fun d ↦ (pow_right_comm t d 2).symm : (fun d ↦ (t ^ 2) ^ d) = fun d ↦ v d ^ 2) ▸
          hasSum_geometric_of_lt_one (sq_nonneg t) (by nlinarith)
      have huv_dom : ∀ d : ℕ, ‖completeHomog α d * z ^ d‖ ≤ u d * v d := fun d ↦ by
        have huv_eq : u d * v d =
            ‖completeHomog α d‖ * (((q : ℝ) ^ (-(1 / 2 : ℝ))) * t) ^ d := by
          dsimp [u, v]
          rw [mul_pow, mul_assoc]
        rw [norm_mul, norm_pow, hz_norm, huv_eq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left hR_inv_le ht_pos.le]) d) (norm_nonneg _)
      have huv_sum : Summable (fun d : ℕ ↦ u d * v d) :=
        Summable.of_nonneg_of_le (fun d ↦ mul_nonneg (hu_nn d) (hv_nn d))
          (fun d ↦ by nlinarith [sq_nonneg (u d - v d)]) (hu_sum.add hv_has.summable)
      have hchain := (norm_tsum_le_tsum_norm hgen_norm).trans
        (Summable.tsum_le_tsum huv_dom hgen_norm huv_sum)
      have hcs := tsum_mul_sq_le_tsum_sq_mul_sq hu_nn hv_nn hu_sum hv_has.summable
      rw [hu_sq_eq, hv_has.tsum_eq] at hcs
      have hinv_le : (1 - t ^ 2)⁻¹ ≤ K :=
        h1sub_inv ▸ inv_anti₀ (by linarith) (by nlinarith : 1 - t ≤ 1 - t ^ 2)
      exact ((pow_le_pow_left₀ (norm_nonneg _) hchain 2).trans hcs).trans
        (mul_le_mul_of_nonneg_left hinv_le hM_nn)
    have hlhs_sq := (pow_le_pow_left₀ (by positivity) hlhs_ge 2).trans hrhs_sq
    have h4_inv : (((2 : ℝ)⁻¹) ^ n) ^ 2 * (4 : ℝ) ^ n = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
      norm_num
    have hmul4 := mul_le_mul_of_nonneg_right hlhs_sq (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
    rw [mul_pow, mul_assoc, h4_inv, mul_one] at hmul4
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    nlinarith [show K = (4 : ℝ) ^ n * (M + 2) from rfl]

/-- **Jacquet–Shalika Universal Satake Theorem (Corollary 2.5)**: Kirillov equivalence. -/
theorem hasStrictBound_iff_kirillov_summable {n : ℕ} {α : Fin n → ℂ} {q : ℕ} (hq : 2 ≤ q)
    (hu : IsUnitarySatake α) : HasStrictBound α q ↔
      Summable (fun d : ℕ ↦ ‖completeHomog α d‖ ^ 2 * ((q : ℝ) ^ (-(1 : ℝ))) ^ d) :=
  ⟨fun hs ↦ kirillov_summable_of_lt_rpow_half hq (fun j ↦ (hs j).2),
    fun hkir ↦ hasStrictBound_of_isUnitary_of_lt hq hu
      (norm_lt_rpow_half_of_kirillov_summable hq hkir)⟩

/-- Number-field Kirillov equivalence at a prime ideal of $\mathcal{O}_E$. -/
theorem hasStrictBound_numberField_iff_kirillov {E : Type*} [Field E] [NumberField E] {n : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) {α : Fin n → ℂ} (hu : IsUnitarySatake α) :
    HasStrictBound α (idealNorm v) ↔ Summable (fun d : ℕ ↦
      ‖completeHomog α d‖ ^ 2 * ((idealNorm v : ℝ) ^ (-(1 : ℝ))) ^ d) :=
  hasStrictBound_iff_kirillov_summable (two_le_idealNorm v) hu

/-! ### 5. Global Nonvanishing Rankin–Selberg Euler Convergence on $\mathrm{Re}(s) > 1$ -/

/-- Local root-product bound $\|\alpha_i \beta_j q^{-s}\| < q^{1 - \mathrm{Re}(s)}$. -/
theorem norm_satake_prod_lt_rpow {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} (hq : 2 ≤ q) (hα : HasStrictBound α q) (hβ : HasStrictBound β q)
    (s : ℂ) (i : Fin n₁) (j : Fin n₂) : ‖α i * β j * (q : ℂ) ^ (-s)‖ < (q : ℝ) ^ (1 - s.re) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have hprod_lt : ‖α i‖ * ‖β j‖ < (q : ℝ) := by
    calc ‖α i‖ * ‖β j‖ < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul'' (hα i).2 (hβ j).2 (norm_nonneg _) (norm_nonneg _)
      _ = (q : ℝ) ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hq_pos _ _).symm
      _ = (q : ℝ) := by norm_num
  calc ‖α i‖ * ‖β j‖ * (q : ℝ) ^ (-s.re)
      < (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-s.re) := by
        rw [Real.rpow_one]
        exact mul_lt_mul_of_pos_right hprod_lt (Real.rpow_pos_of_pos hq_pos _)
    _ = (q : ℝ) ^ (1 - s.re) := (Real.rpow_add hq_pos 1 (-s.re)).symm

/-- Contraction $\|\alpha_i \beta_j q^{-s}\| < 1$ on $\mathrm{Re}(s) > 1$ under `HasStrictBound`. -/
theorem norm_satake_prod_lt_one_of_re_gt_one {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} (hq : 2 ≤ q) (hα : HasStrictBound α q) (hβ : HasStrictBound β q)
    {s : ℂ} (hs : 1 < s.re) (i : Fin n₁) (j : Fin n₂) : ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq_le : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrpow_le := Real.rpow_le_rpow_of_nonpos (by norm_num) hq_le (by linarith : 1 - s.re ≤ 0)
  have h2_lt1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    (by linarith : 1 - s.re < 0)
  exact (norm_satake_prod_lt_rpow hq hα hβ s i j).trans (hrpow_le.trans_lt h2_lt1)

/-- Local nonvanishing and log-series identity for `eulerFactor` on $\mathrm{Re}(s) > 1$. -/
theorem local_eulerFactor_of_re_gt_one {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} (hq : 2 ≤ q) (hα : HasStrictBound α q) (hβ : HasStrictBound β q)
    {s : ℂ} (hs : 1 < s.re) :
    eulerFactor α β q s ≠ 0 ∧ HasSum (logEulerTerm α β q s) (logEulerSum α β q s) ∧
      Complex.exp (logEulerSum α β q s) = eulerFactor α β q s := by
  have hlt1 := norm_satake_prod_lt_one_of_re_gt_one hq hα hβ hs
  exact ⟨(eulerFactor_ne_zero hlt1).1, hasSum_logEulerTerm hlt1, (cexp_logEulerSum hlt1).1⟩

/-- Tempered-twist nonvanishing of $L_v(s, \alpha \times \beta)$ on $\mathrm{Re}(s) \ge 1/2$. -/
theorem local_eulerFactor_of_tempered_right {n₁ n₂ : ℕ} {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    {q : ℕ} (hq : 2 ≤ q) (hα : HasStrictBound α q) (hβ : IsTemperedSatake β)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    eulerFactor α β q s ≠ 0 ∧ HasSum (logEulerTerm α β q s) (logEulerSum α β q s) ∧
      Complex.exp (logEulerSum α β q s) = eulerFactor α β q s := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlt1 : ∀ i j, ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 := fun i j ↦ by
    rw [norm_mul, norm_mul, hβ j, mul_one,
      Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    calc ‖α i‖ * (q : ℝ) ^ (-s.re) < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-s.re) :=
          mul_lt_mul_of_pos_right (hα i).2 (Real.rpow_pos_of_pos hq_pos _)
      _ = (q : ℝ) ^ ((1 / 2 : ℝ) - s.re) := (Real.rpow_add hq_pos (1 / 2) (-s.re)).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1.le (by linarith)
  exact ⟨(eulerFactor_ne_zero hlt1).1, hasSum_logEulerTerm hlt1, (cexp_logEulerSum hlt1).1⟩

/-- Pointwise AM–GM bound on $\|\mathrm{logEulerTerm}\|$ via `selfLogTerm`. -/
theorem norm_logEulerTerm_le_avg_selfLog {n₁ n₂ : ℕ} (α : Fin n₁ → ℂ) (β : Fin n₂ → ℂ)
    {q : ℕ} (hq : 2 ≤ q) (s : ℂ) (k : ℕ) :
    ‖logEulerTerm α β q s k‖ ≤ (selfLogTerm α q s.re k + selfLogTerm β q s.re k) / 2 := by
  unfold logEulerTerm selfLogTerm
  rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow,
    Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hr_nn : 0 ≤ ((q : ℝ) ^ (-s.re)) ^ (k + 1) := by positivity
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hamgm := two_mul_le_add_sq ‖powerSum α (k + 1)‖ ‖powerSum β (k + 1)‖
  have hdiv : ‖powerSum α (k + 1)‖ * ‖powerSum β (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ≤
      (‖powerSum α (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) +
        ‖powerSum β (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ)) / 2 := by
    rw [← add_div, div_div, div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_right hdiv hr_nn,
    show ((‖powerSum α (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) +
      ‖powerSum β (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ)) / 2) * ((q : ℝ) ^ (-s.re)) ^ (k + 1) =
      (‖powerSum α (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (k + 1) +
        ‖powerSum β (k + 1)‖ ^ 2 / ((k + 1 : ℕ) : ℝ) * ((q : ℝ) ^ (-s.re)) ^ (k + 1)) / 2 by ring]

/-- Global absolute summability of `logEulerTerm` over `ι × ℕ` from self-log summability. -/
theorem summable_norm_global_logEulerTerm {ι : Type*} {n₁ n₂ : ℕ}
    {α : ι → Fin n₁ → ℂ} {β : ι → Fin n₂ → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v) {s : ℂ}
    (hα_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2))
    (hβ_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2)) :
    Summable (fun p : ι × ℕ ↦ ‖logEulerTerm (α p.1) (β p.1) (q p.1) s p.2‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_logEulerTerm_le_avg_selfLog (α p.1) (β p.1) (hq p.1) s p.2)
    ((hα_sum.add hβ_sum).div_const 2)

/-- **Global Rankin–Selberg Cauchy–Schwarz Inequality** over `ι × ℕ`. -/
theorem tsum_norm_global_logEuler_sq_le {ι : Type*} {n₁ n₂ : ℕ}
    {α : ι → Fin n₁ → ℂ} {β : ι → Fin n₂ → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v) {s : ℂ}
    (hα_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2))
    (hβ_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2)) :
    (∑' p : ι × ℕ, ‖logEulerTerm (α p.1) (β p.1) (q p.1) s p.2‖) ^ 2 ≤
      (∑' p : ι × ℕ, selfLogTerm (α p.1) (q p.1) s.re p.2) *
        (∑' p : ι × ℕ, selfLogTerm (β p.1) (q p.1) s.re p.2) := by
  let u : ι × ℕ → ℝ := fun p ↦ Real.sqrt (selfLogTerm (α p.1) (q p.1) s.re p.2)
  let v : ι × ℕ → ℝ := fun p ↦ Real.sqrt (selfLogTerm (β p.1) (q p.1) s.re p.2)
  have hu_sq : (fun p : ι × ℕ ↦ u p ^ 2) = fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2 :=
    funext fun p ↦ Real.sq_sqrt (selfLogTerm_nonneg (α p.1) (q p.1) s.re p.2)
  have hv_sq : (fun p : ι × ℕ ↦ v p ^ 2) = fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2 :=
    funext fun p ↦ Real.sq_sqrt (selfLogTerm_nonneg (β p.1) (q p.1) s.re p.2)
  have huv_eq : (fun p : ι × ℕ ↦ ‖logEulerTerm (α p.1) (β p.1) (q p.1) s p.2‖) =
      fun p : ι × ℕ ↦ u p * v p := by
    ext ⟨w, k⟩
    dsimp [u, v]
    rw [← Real.sqrt_mul (selfLogTerm_nonneg (α w) (q w) s.re k)]
    unfold logEulerTerm selfLogTerm
    have hqw : 0 < q w := lt_of_lt_of_le (by norm_num) (hq w)
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow,
      Complex.norm_natCast_cpow_of_pos hqw, Complex.neg_re]
    have hq_pos : (0 : ℝ) < (q w : ℝ) := by exact_mod_cast hqw
    exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by ring)).symm
  rw [huv_eq, ← hu_sq, ← hv_sq]
  exact tsum_mul_sq_le_tsum_sq_mul_sq (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (hu_sq.symm ▸ hα_sum) (hv_sq.symm ▸ hβ_sum)

/-- Place-by-place absolute summability of `logEulerSum` on $\mathrm{Re}(s) > 1$. -/
theorem summable_norm_global_logEulerSum {ι : Type*} {n₁ n₂ : ℕ}
    {α : ι → Fin n₁ → ℂ} {β : ι → Fin n₂ → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v)
    (hα : ∀ v : ι, HasStrictBound (α v) (q v)) (hβ : ∀ v : ι, HasStrictBound (β v) (q v))
    {s : ℂ} (hs : 1 < s.re)
    (hα_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2))
    (hβ_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2)) :
    Summable (fun v : ι ↦ ‖logEulerSum (α v) (β v) (q v) s‖) := by
  have hdouble := summable_norm_global_logEulerTerm hq hα_sum hβ_sum
  have hfiber : ∀ v : ι, HasSum (fun k : ℕ ↦ ‖logEulerTerm (α v) (β v) (q v) s k‖)
        (∑' k : ℕ, ‖logEulerTerm (α v) (β v) (q v) s k‖) := fun v ↦ (hdouble.prod_factor v).hasSum
  have hbase := (hdouble.hasSum.prod_fiberwise hfiber).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hbase
  rw [← (local_eulerFactor_of_re_gt_one (hq v) (hα v) (hβ v) hs).2.1.tsum_eq]
  exact norm_tsum_le_tsum_norm (hfiber v).summable

/-- **Global Nonvanishing Rankin–Selberg Euler Product Convergence on $\mathrm{Re}(s) > 1$**:
both Euler products converge to the nonzero reciprocals $\exp(G)$ and $\exp(-G)$. -/
theorem exists_hasProd_global_eulerFactor {ι : Type*} {n₁ n₂ : ℕ}
    {α : ι → Fin n₁ → ℂ} {β : ι → Fin n₂ → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v)
    (hα : ∀ v : ι, HasStrictBound (α v) (q v)) (hβ : ∀ v : ι, HasStrictBound (β v) (q v))
    {s : ℂ} (hs : 1 < s.re)
    (hα_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2))
    (hβ_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2)) :
    ∃ G : ℂ, HasSum (fun v : ι ↦ logEulerSum (α v) (β v) (q v) s) G ∧
      HasProd (fun v : ι ↦ eulerFactor (α v) (β v) (q v) s) (Complex.exp G) ∧
      HasProd (fun v : ι ↦ invEulerFactor (α v) (β v) (q v) s) (Complex.exp (-G)) := by
  have hsum := (summable_norm_global_logEulerSum hq hα hβ hs hα_sum hβ_sum).of_norm
  refine ⟨∑' v : ι, logEulerSum (α v) (β v) (q v) s, hsum.hasSum, ?_, ?_⟩
  · exact hsum.hasSum.cexp.congr_fun fun v ↦
      (local_eulerFactor_of_re_gt_one (hq v) (hα v) (hβ v) hs).2.2.symm
  · exact hsum.hasSum.neg.cexp.congr_fun fun v ↦
      (cexp_logEulerSum (norm_satake_prod_lt_one_of_re_gt_one (hq v) (hα v) (hβ v) hs)).2.symm

/-- Strict nonvanishing of the global Rankin–Selberg Euler product limit on $\mathrm{Re}(s) > 1$. -/
theorem exists_nonvanishing_global_eulerProd {ι : Type*} {n₁ n₂ : ℕ}
    {α : ι → Fin n₁ → ℂ} {β : ι → Fin n₂ → ℂ} {q : ι → ℕ} (hq : ∀ v : ι, 2 ≤ q v)
    (hα : ∀ v : ι, HasStrictBound (α v) (q v)) (hβ : ∀ v : ι, HasStrictBound (β v) (q v))
    {s : ℂ} (hs : 1 < s.re)
    (hα_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (α p.1) (q p.1) s.re p.2))
    (hβ_sum : Summable (fun p : ι × ℕ ↦ selfLogTerm (β p.1) (q p.1) s.re p.2)) :
    ∃ L : ℂ, L ≠ 0 ∧ HasProd (fun v : ι ↦ eulerFactor (α v) (β v) (q v) s) L := by
  obtain ⟨G, _, hprod, _⟩ := exists_hasProd_global_eulerFactor hq hα hβ hs hα_sum hβ_sum
  exact ⟨Complex.exp G, Complex.exp_ne_zero G, hprod⟩

/-- Concrete number-field unramified Rankin–Selberg Euler convergence on $\mathrm{Re}(s) > 1$. -/
theorem exists_nonvanishing_numberField_euler {E : Type*} [Field E] [NumberField E]
    {n₁ n₂ : ℕ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E)))
    {α : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} → Fin n₁ → ℂ}
    {β : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} → Fin n₂ → ℂ}
    (hα : ∀ v, HasStrictBound (α v) (idealNorm v.1))
    (hβ : ∀ v, HasStrictBound (β v) (idealNorm v.1)) {s : ℂ} (hs : 1 < s.re)
    (hα_sum : Summable (fun p : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} × ℕ ↦
      selfLogTerm (α p.1) (idealNorm p.1.1) s.re p.2))
    (hβ_sum : Summable (fun p : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 E) // v ∉ S} × ℕ ↦
      selfLogTerm (β p.1) (idealNorm p.1.1) s.re p.2)) :
    ∃ L : ℂ, L ≠ 0 ∧ HasProd (fun v ↦ eulerFactor (α v) (β v) (idealNorm v.1) s) L :=
  exists_nonvanishing_global_eulerProd (α := α) (β := β) (q := fun v ↦ idealNorm v.1)
    (fun v ↦ two_le_idealNorm v.1) hα hβ hs hα_sum hβ_sum

/-! ### 6. Closed Ground Realizations Across Ranks 2, 3, 4 and Number Fields -/

/-- Closed rank-$2$ tempered Satake tuple $(i, -i) \in \mathbb{C}^2$. -/
def rankTwoTempered : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Closed rank-$2$ non-tempered complementary-series Satake tuple $(3/2, 2/3)$ at $q = 3$. -/
noncomputable def rankTwoComp : Fin 2 → ℂ := ![(3 / 2 : ℂ), (2 / 3 : ℂ)]

/-- Closed rank-$3$ mixed unitary Satake tuple $(4/3, 3/4, i)$ at $q = 2$. -/
noncomputable def rankThreeMixed : Fin 3 → ℂ := ![(4 / 3 : ℂ), (3 / 4 : ℂ), Complex.I]

/-- Closed rank-$4$ mixed unitary Satake tuple $(4/3, 3/4, i, -i)$ at $q = 2$. -/
noncomputable def rankFourUnitary : Fin 4 → ℂ := ![(4 / 3 : ℂ), (3 / 4 : ℂ), Complex.I, -Complex.I]

/-- `rankTwoTempered` satisfies `IsTemperedSatake`. -/
theorem isTempered_rankTwoTempered : IsTemperedSatake rankTwoTempered := fun j ↦ by
  fin_cases j
  · simp [rankTwoTempered]
  · simp [rankTwoTempered]

/-- `rankTwoTempered` satisfies `IsUnitarySatake`, `HasStrictBound` at $q = 2$, and nonvanishing. -/
theorem hasStrictBound_rankTwoTempered :
    IsUnitarySatake rankTwoTempered ∧ HasStrictBound rankTwoTempered 2 ∧
      eulerFactor rankTwoTempered rankTwoTempered 2 2 ≠ 0 := by
  have hs := hasStrictBound_of_isTempered (q := 2) (by norm_num) isTempered_rankTwoTempered
  exact ⟨isUnitary_of_isTempered isTempered_rankTwoTempered, hs,
    (local_eulerFactor_of_re_gt_one (s := 2) (by norm_num) hs hs (by norm_num)).1⟩

/-- Exact evaluation $p_2(i, -i) = -2$ and local log-series convergence at $q = 2$, $s = 2$. -/
theorem powerSum_and_logEuler_rankTwoTempered :
    powerSum rankTwoTempered 2 = -2 ∧
      HasSum (logEulerTerm rankTwoTempered rankTwoTempered 2 2)
        (logEulerSum rankTwoTempered rankTwoTempered 2 2) ∧
      HasSum (selfLogTerm rankTwoTempered 2 2) (selfLogSum rankTwoTempered 2 2) := by
  have hp2 : powerSum rankTwoTempered 2 = -2 := by
    simp [powerSum, Fin.sum_univ_two, rankTwoTempered]
    norm_num
  have hlog := (local_eulerFactor_of_re_gt_one (s := 2) (by norm_num)
    hasStrictBound_rankTwoTempered.2.1 hasStrictBound_rankTwoTempered.2.1 (by norm_num)).2.1
  refine ⟨hp2, hlog, hasSum_selfLogTerm (by norm_num) (fun i ↦ ?_)⟩
  rw [isTempered_rankTwoTempered i, one_pow, one_mul]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- `rankTwoComp` is non-tempered yet satisfies `IsUnitarySatake`. -/
theorem isUnitary_and_not_tempered_rankTwoComp :
    IsUnitarySatake rankTwoComp ∧ ¬ IsTemperedSatake rankTwoComp := by
  refine ⟨⟨Equiv.swap 0 1, fun j ↦ ?_⟩, fun ht ↦ ?_⟩
  · fin_cases j
    · simp [rankTwoComp]
    · simp [rankTwoComp]
  · have h0 := ht 0
    simp [rankTwoComp] at h0
    norm_num at h0

/-- `rankTwoComp` satisfies both `HasStrictBound rankTwoComp 3` and `HasHalfBound rankTwoComp 3`. -/
theorem hasStrictBound_rankTwoComp :
    HasStrictBound rankTwoComp 3 ∧ HasHalfBound rankTwoComp 3 := by
  have hsq3 : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h32 : (3 / 2 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := by
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / 2 : ℝ)]
  have hlt : ∀ j : Fin 2, ‖rankTwoComp j‖ < (3 : ℝ) ^ (1 / 2 : ℝ) := fun j ↦ by
    fin_cases j
    · simpa [rankTwoComp] using h32
    · simpa [rankTwoComp] using (by linarith : (2 / 3 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ))
  have hs := hasStrictBound_of_isUnitary_of_lt (by norm_num)
    isUnitary_and_not_tempered_rankTwoComp.1 hlt
  exact ⟨hs, hasHalfBound_of_hasStrictBound hs⟩

/-- Closed boundary `selfLogTerm` and Kirillov summability for `rankTwoComp` at $q = 3$. -/
theorem summable_selfLog_and_kirillov_rankTwoComp :
    Summable (selfLogTerm rankTwoComp 3 1) ∧
      Summable (fun d : ℕ ↦ ‖completeHomog rankTwoComp d‖ ^ 2 * ((3 : ℝ) ^ (-(1 : ℝ))) ^ d) := by
  have hsq3 : (((3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 3 := by
    rw [Nat.cast_ofNat, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt1 : ∀ i : Fin 2, ‖rankTwoComp i‖ ^ 2 * ((3 : ℕ) : ℝ) ^ (-(1 : ℝ)) < 1 := fun i ↦ by
    have hsq := pow_lt_pow_left₀ (hasStrictBound_rankTwoComp.1 i).2
      (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [hsq3] at hsq
    rw [Nat.cast_ofNat, Real.rpow_neg_one]
    linarith
  exact ⟨(hasSum_selfLogTerm (by norm_num) hlt1).summable,
    (hasStrictBound_iff_kirillov_summable (by norm_num)
      isUnitary_and_not_tempered_rankTwoComp.1).mp hasStrictBound_rankTwoComp.1⟩

private theorem four_thirds_lt_sqrt_two : (4 / 3 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
  have hsq2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]

/-- Closed verification of unitarity, `HasStrictBound`, and `completeHomog` for `rankThreeMixed`. -/
theorem hasStrictBound_rankThreeMixed :
    IsUnitarySatake rankThreeMixed ∧ HasStrictBound rankThreeMixed 2 ∧
      completeHomog rankThreeMixed 1 = (25 / 12 : ℂ) + Complex.I := by
  have hu : IsUnitarySatake rankThreeMixed := ⟨Equiv.swap 0 1, fun j ↦ by
    fin_cases j
    · simp [rankThreeMixed]
    · simp [rankThreeMixed]
    · simp [rankThreeMixed, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]⟩
  have h43 := four_thirds_lt_sqrt_two
  have hlt : ∀ j : Fin 3, ‖rankThreeMixed j‖ < (2 : ℝ) ^ (1 / 2 : ℝ) := fun j ↦ by
    fin_cases j
    · simpa [rankThreeMixed] using h43
    · simpa [rankThreeMixed] using (by linarith : (3 / 4 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ))
    · simpa [rankThreeMixed] using (by linarith : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ))
  have hch1 : completeHomog rankThreeMixed 1 = (25 / 12 : ℂ) + Complex.I := by
    rw [completeHomog_one, powerSum_one, Fin.sum_univ_three]
    change (4 / 3 : ℂ) + (3 / 4 : ℂ) + Complex.I = (25 / 12 : ℂ) + Complex.I
    ring
  exact ⟨hu, hasStrictBound_of_isUnitary_of_lt (by norm_num) hu hlt, hch1⟩

/-- Closed verification of `IsUnitarySatake`, `HasStrictBound`, and rank-$3 \times 4$ Euler
nonvanishing for `rankFourUnitary` at $q = 2$, $s = 3/2$. -/
theorem hasStrictBound_rankFourUnitary :
    IsUnitarySatake rankFourUnitary ∧ HasStrictBound rankFourUnitary 2 ∧
      eulerFactor rankThreeMixed rankFourUnitary 2 (3 / 2 : ℂ) ≠ 0 := by
  have hu : IsUnitarySatake rankFourUnitary := ⟨Equiv.swap 0 1, fun j ↦ by
    fin_cases j
    · simp [rankFourUnitary]
    · simp [rankFourUnitary]
    · simp [rankFourUnitary, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]
    · simp [rankFourUnitary, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]⟩
  have h43 := four_thirds_lt_sqrt_two
  have hlt : ∀ j : Fin 4, ‖rankFourUnitary j‖ < (2 : ℝ) ^ (1 / 2 : ℝ) := fun j ↦ by
    fin_cases j
    · simpa [rankFourUnitary] using h43
    · simpa [rankFourUnitary] using (by linarith : (3 / 4 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ))
    · simpa [rankFourUnitary] using (by linarith : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ))
    · simpa [rankFourUnitary] using (by linarith : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ))
  have hsb4 := hasStrictBound_of_isUnitary_of_lt (by norm_num) hu hlt
  exact ⟨hu, hsb4, (local_eulerFactor_of_re_gt_one (s := (3 / 2 : ℂ)) (by norm_num)
    hasStrictBound_rankThreeMixed.2.1 hsb4 (by norm_num)).1⟩

/-- Prime ideal of $\mathcal{O}_{\mathbb{Q}}$ of norm $3$ realizing `HasStrictBound rankTwoComp`. -/
theorem exists_rat_prime_strictBound :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      idealNorm v = 3 ∧ HasStrictBound rankTwoComp (idealNorm v) := by
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_three
  refine ⟨v, hv, ?_⟩
  unfold idealNorm
  rw [hv]
  exact hasStrictBound_rankTwoComp.1

/-! ### 7. Hypothesis-Drop Sharpness Counterexamples -/

/-- Satake tuple $(q^{1/2}, q^{-1/2})$ of the trivial representation of $\mathrm{GL}_2$. -/
noncomputable def trivialSatake (q : ℕ) : Fin 2 → ℂ :=
  ![(((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ), (((q : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)]

/-- **Sharpness Counterexample 1 (Trivial Representation of $\mathrm{GL}_2$)**: `trivialSatake q`
is unitary with `HasHalfBound`, yet fails `HasStrictBound` and boundary summability at $s = 1$. -/
theorem sharpness_trivialSatake {q : ℕ} (hq : 2 ≤ q) :
    IsUnitarySatake (trivialSatake q) ∧ HasHalfBound (trivialSatake q) q ∧
      invEulerFactor (trivialSatake q) (fun j ↦ star (trivialSatake q j)) q 1 = 0 ∧
      ¬ Summable (selfLogTerm (trivialSatake q) q 1) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hprod_r : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hq_pos]
    norm_num
  have hu : IsUnitarySatake (trivialSatake q) := ⟨Equiv.swap 0 1, fun j ↦ by
    fin_cases j
    · dsimp
      rw [Equiv.swap_apply_left]
      dsimp [trivialSatake]
      rw [Complex.conj_ofReal]
      norm_cast
      rw [mul_comm]
      exact hprod_r
    · dsimp
      rw [Equiv.swap_apply_right]
      dsimp [trivialSatake]
      rw [Complex.conj_ofReal]
      norm_cast⟩
  have hnorm0 : ‖trivialSatake q 0‖ = (q : ℝ) ^ (1 / 2 : ℝ) := by
    simp [trivialSatake, Real.rpow_nonneg hq_pos.le]
  have hnorm1 : ‖trivialSatake q 1‖ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    simp [trivialSatake, Real.rpow_nonneg hq_pos.le]
  have hhalf : HasHalfBound (trivialSatake q) q := fun j ↦ by
    fin_cases j
    · exact hnorm0.le
    · exact hnorm1.trans_le (Real.rpow_le_rpow_of_exponent_le hq1.le (by norm_num))
  have hzero_at_one :
      invEulerFactor (trivialSatake q) (fun j ↦ star (trivialSatake q j)) q 1 = 0 := by
    unfold invEulerFactor
    refine Finset.prod_eq_zero (mem_univ (0 : Fin 2))
      (Finset.prod_eq_zero (mem_univ (0 : Fin 2)) ?_)
    have hsq_c : trivialSatake q 0 * star (trivialSatake q 0) = (q : ℂ) := by
      rw [mul_star_self_eq, hnorm0]
      have hsq_r : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hq_pos.le]
        norm_num
      rw [hsq_r]
      norm_cast
    rw [hsq_c, Complex.cpow_neg_one, mul_inv_cancel₀ (by exact_mod_cast (by omega : q ≠ 0)),
      sub_self]
  exact ⟨hu, hhalf, hzero_at_one, fun hsum1 ↦
    lt_irrefl _ (hnorm0 ▸ norm_lt_rpow_half_of_summable_at_one hq hsum1 0)⟩

/-- Closed ground Kirillov divergence and boundary sharpness for `trivialSatake 2`. -/
theorem not_summable_kirillov_trivial_two :
    HasHalfBound (trivialSatake 2) 2 ∧ ¬ HasStrictBound (trivialSatake 2) 2 ∧
      invEulerFactor (trivialSatake 2) (fun j ↦ star (trivialSatake 2 j)) 2 1 = 0 ∧
      ¬ Summable (fun d : ℕ ↦
        ‖completeHomog (trivialSatake 2) d‖ ^ 2 * ((2 : ℝ) ^ (-(1 : ℝ))) ^ d) := by
  have htriv := sharpness_trivialSatake (q := 2) (by norm_num)
  have hnot_strict : ¬ HasStrictBound (trivialSatake 2) 2 := fun hs ↦ by
    have hnorm0 : ‖trivialSatake 2 0‖ = ((2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp [trivialSatake]
      exact (Complex.norm_real _).trans (Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _))
    exact lt_irrefl _ (hnorm0 ▸ (hs 0).2)
  exact ⟨htriv.2.1, hnot_strict, htriv.2.2.1, fun hkir ↦
    hnot_strict ((hasStrictBound_iff_kirillov_summable (by norm_num) htriv.1).mpr hkir)⟩

/-- Degenerate Eisenstein Satake tuple $(q, q^{-1})$ at residue cardinality $q$. -/
noncomputable def eisensteinSatake (q : ℕ) : Fin 2 → ℂ := ![(q : ℂ), ((q : ℂ))⁻¹]

/-- **Sharpness Counterexample 2 (Degenerate Eisenstein Tuple)**: `eisensteinSatake q` is unitary
yet violates `HasHalfBound`, with a pole at $s = 2$ and divergence at $\sigma = 3/2 > 1$. -/
theorem sharpness_eisensteinSatake {q : ℕ} (hq : 2 ≤ q) :
    IsUnitarySatake (eisensteinSatake q) ∧ ¬ HasHalfBound (eisensteinSatake q) q ∧
      invEulerFactor (eisensteinSatake q) (fun j ↦ star (eisensteinSatake q j)) q 2 = 0 ∧
      ¬ Summable (selfLogTerm (eisensteinSatake q) q (3 / 2)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hu : IsUnitarySatake (eisensteinSatake q) := ⟨Equiv.swap 0 1, fun j ↦ by
    fin_cases j
    · simp [eisensteinSatake, hq_ne]
    · simp [eisensteinSatake, hq_ne]⟩
  have hnorm0 : ‖eisensteinSatake q 0‖ = (q : ℝ) := by simp [eisensteinSatake]
  have hnot_half : ¬ HasHalfBound (eisensteinSatake q) q := fun hhalf ↦ by
    have h0 := hhalf 0
    rw [hnorm0] at h0
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Real.rpow_one] at hlt
    linarith
  have hzero_at_two :
      invEulerFactor (eisensteinSatake q) (fun j ↦ star (eisensteinSatake q j)) q 2 = 0 := by
    unfold invEulerFactor
    refine Finset.prod_eq_zero (mem_univ (0 : Fin 2))
      (Finset.prod_eq_zero (mem_univ (0 : Fin 2)) ?_)
    have h0_mul : eisensteinSatake q 0 * star (eisensteinSatake q 0) = (q : ℂ) ^ 2 := by
      simp [eisensteinSatake, sq]
    have hcpow2 : (q : ℂ) ^ (-(2 : ℂ)) = ((q : ℂ) ^ 2)⁻¹ := by
      rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two,
        ← sq]
    rw [h0_mul, hcpow2, mul_inv_cancel₀ (pow_ne_zero 2 hq_ne), sub_self]
  have hnot_sum : ¬ Summable (selfLogTerm (eisensteinSatake q) q (3 / 2)) := fun hsum ↦ by
    have hle := norm_sq_le_rpow_of_summable_selfLog hq hsum 0
    rw [hnorm0, ← Real.rpow_two] at hle
    linarith [Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num : (3 / 2 : ℝ) < 2)]
  exact ⟨hu, hnot_half, hzero_at_two, hnot_sum⟩

/-- Non-unitary subnorm Satake tuple $(q^{-1}, q^{-1})$ at residue cardinality $q$. -/
noncomputable def subnormSatake (q : ℕ) : Fin 2 → ℂ := ![((q : ℂ))⁻¹, ((q : ℂ))⁻¹]

/-- **Sharpness Counterexample 3 (Dropping Unitarity)**: `subnormSatake q` satisfies
$\|\alpha_j\| < q^{1/2}$ and summability at $\sigma = 1$, yet fails `HasStrictBound`. -/
theorem sharpness_subnormSatake {q : ℕ} (hq : 2 ≤ q) :
    (∀ j : Fin 2, ‖subnormSatake q j‖ < (q : ℝ) ^ (1 / 2 : ℝ)) ∧
      Summable (selfLogTerm (subnormSatake q) q 1) ∧
      ¬ IsUnitarySatake (subnormSatake q) ∧ ¬ HasStrictBound (subnormSatake q) q := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hq)
  have hnorm_eq : ∀ j : Fin 2, ‖subnormSatake q j‖ = (q : ℝ)⁻¹ := fun j ↦ by
    fin_cases j
    · simp [subnormSatake]
    · simp [subnormSatake]
  have hlt_half : ∀ j : Fin 2, ‖subnormSatake q j‖ < (q : ℝ) ^ (1 / 2 : ℝ) := fun j ↦ by
    rw [hnorm_eq j]
    exact (inv_lt_one_of_one_lt₀ hq1).trans (Real.one_lt_rpow hq1 (by norm_num))
  have hsum1 : Summable (selfLogTerm (subnormSatake q) q 1) := by
    refine (hasSum_selfLogTerm hq (fun i ↦ ?_)).summable
    rw [hnorm_eq i, Real.rpow_neg_one]
    have hinv_lt1 := inv_lt_one_of_one_lt₀ hq1
    calc ((q : ℝ)⁻¹) ^ 2 * (q : ℝ)⁻¹ = ((q : ℝ)⁻¹) ^ 3 := by ring
      _ < 1 := by simpa using pow_lt_pow_left₀ hinv_lt1 (by positivity) (by norm_num : 3 ≠ 0)
  have hnot_strict : ¬ HasStrictBound (subnormSatake q) q := fun hs ↦ by
    have hlo := (hs 0).1
    rw [hnorm_eq 0, ← Real.rpow_neg_one] at hlo
    linarith [Real.rpow_lt_rpow_of_exponent_lt hq1 (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))]
  exact ⟨hlt_half, hsum1, fun hu ↦ hnot_strict (hasStrictBound_of_isUnitary_of_lt hq hu hlt_half),
    hnot_strict⟩

/-- **Sharpness Counterexample 4 (Dropping Global Self-Log Summability)**: over constant $q_v = 2$,
even tempered `rankTwoTempered` at $s = 2$ fails global logarithmic Euler summability. -/
theorem not_summable_const_logEulerSum :
    logEulerSum rankTwoTempered rankTwoTempered 2 2 ≠ 0 ∧
      ¬ Summable (fun _ : ℕ ↦ ‖logEulerSum rankTwoTempered rankTwoTempered 2 2‖) := by
  have hlt1 := norm_satake_prod_lt_one_of_re_gt_one (s := 2) (by norm_num)
    hasStrictBound_rankTwoTempered.2.1 hasStrictBound_rankTwoTempered.2.1 (by norm_num)
  have hexp := (cexp_logEulerSum hlt1).2
  have hne0 : logEulerSum rankTwoTempered rankTwoTempered 2 2 ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, Complex.exp_zero] at hexp
    have hcpow : (2 : ℂ) ^ (-(2 : ℂ)) = (1 / 4 : ℂ) := by
      rw [show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg, zpow_two]
      norm_num
    have hval : invEulerFactor rankTwoTempered rankTwoTempered 2 2 = (225 / 256 : ℂ) := by
      simp [invEulerFactor, Fin.prod_univ_two, rankTwoTempered, hcpow]
      norm_num
    rw [hval] at hexp
    norm_num at hexp
  refine ⟨hne0, fun hsum ↦ ?_⟩
  have heq0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  exact hne0 (norm_eq_zero.mp heq0)

end NumberTheory.LFunctions.HalfExponentBound

end
