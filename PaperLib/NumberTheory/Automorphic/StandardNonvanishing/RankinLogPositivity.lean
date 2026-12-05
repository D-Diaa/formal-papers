module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convolution

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Jacquet–Shalika Isobaric Square Positivity and Auxiliary Rankin–Selberg L-Series

Logarithmic positivity, Dirichlet-convolution exponential calculus, four-factor Euler product
identity on $\mathrm{Re}(s) > 1$, prime-window divergence transfer, and higher-rank Satake
witnesses for Jacquet–Shalika nonvanishing of $\mathrm{GL}_n$ standard $L$-functions on
$\mathrm{Re}(s) = 1$ (H. Jacquet and J. A. Shalika 1976, *Invent. Math.* 38, 1–16, §2–3,
R. Godement and H. Jacquet 1972, *Lecture Notes in Math.* 260).

## Main declarations

- `Automorphic.EdgeLineNonvanishing.rankinTensorPowerSum`,
  `Automorphic.EdgeLineNonvanishing.rankinTensorPowerSum_eq_norm_sq`,
  `Automorphic.EdgeLineNonvanishing.norm_sq_one_add_twist_powerSum`
- `Automorphic.EdgeLineNonvanishing.jsIsobaricLogCoeff`,
  `Automorphic.EdgeLineNonvanishing.jsIsobaricLogCoeff_prime_pow`,
  `Automorphic.EdgeLineNonvanishing.jsIsobaricLogCoeff_prime_pow_le`
- `Automorphic.EdgeLineNonvanishing.dirichletExp`,
  `Automorphic.EdgeLineNonvanishing.apply_le_dirichletExp`,
  `Automorphic.EdgeLineNonvanishing.lSeries_dirichletExp_eq_exp_lSeries`
- `Automorphic.EdgeLineNonvanishing.rankinZetaAway`,
  `Automorphic.EdgeLineNonvanishing.standardEulerAway`,
  `Automorphic.EdgeLineNonvanishing.rankinEulerAway`,
  `Automorphic.EdgeLineNonvanishing.jsAuxDirichletSeq`,
  `Automorphic.EdgeLineNonvanishing.lSeries_jsAuxDirichletSeq_eq_four_euler_prod`,
  `Automorphic.EdgeLineNonvanishing.not_summable_jsAuxDirichletSeq_of_prime_window`
- `Automorphic.EdgeLineNonvanishing.unitaryPairSatake`,
  `Automorphic.EdgeLineNonvanishing.asymmetricTripleSatake`,
  `Automorphic.EdgeLineNonvanishing.negPairSatake`
-/

@[expose] public section

open Complex Finset

namespace Automorphic.EdgeLineNonvanishing

/-! ### Section 1: Rankin–Selberg Tensor Power Sums and Isobaric Square Positivity -/

/-- Degree-`n` local Satake `m`-th power sum $\sum_{j=0}^{n-1} v_j^m$. -/
def rankinRootSum {n : ℕ} (v : Fin n → ℂ) (m : ℕ) : ℂ := ∑ j : Fin n, v j ^ m

/-- Unfolding formula for `rankinRootSum`. -/
lemma rankinRootSum_def {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    rankinRootSum v m = ∑ j : Fin n, v j ^ m := rfl

/-- At exponent `m = 0`, the degree-`n` Satake power sum equals `n`. -/
@[scoped simp] lemma rankinRootSum_zero {n : ℕ} (v : Fin n → ℂ) :
    rankinRootSum v 0 = (n : ℂ) := by
  simp [rankinRootSum]

/-- Complex conjugation commutes with `rankinRootSum`. -/
lemma rankinRootSum_conj {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    rankinRootSum (fun j ↦ starRingEnd ℂ (v j)) m = starRingEnd ℂ (rankinRootSum v m) := by
  simp [rankinRootSum, map_sum, map_pow]

/-- Twisting every local Satake parameter by `w` scales the `m`-th power sum by `w ^ m`. -/
lemma rankinRootSum_mul_const {n : ℕ} (v : Fin n → ℂ) (w : ℂ) (m : ℕ) :
    rankinRootSum (fun j ↦ v j * w) m = rankinRootSum v m * w ^ m := by
  rw [rankinRootSum, rankinRootSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_pow (v j) w m

/-- If every Satake parameter satisfies `‖v j‖ ≤ 1`, then `‖rankinRootSum v m‖ ≤ n`. -/
lemma norm_rankinRootSum_le {n : ℕ} (v : Fin n → ℂ) (m : ℕ) (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    ‖rankinRootSum v m‖ ≤ (n : ℝ) := by
  calc
    ‖rankinRootSum v m‖ ≤ ∑ j : Fin n, ‖v j ^ m‖ := norm_sum_le univ _
    _ = ∑ j : Fin n, ‖v j‖ ^ m := Finset.sum_congr rfl fun j _ ↦ norm_pow (v j) m
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (norm_nonneg (v j)) (hv j)
    _ = (n : ℝ) := by simp

/-- Local Rankin–Selberg `n × n` tensor `m`-th power sum
$\sum_{j=0}^{n-1} \sum_{k=0}^{n-1} (v_j \overline{v_k})^m$. -/
def rankinTensorPowerSum {n : ℕ} (v : Fin n → ℂ) (m : ℕ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, (v j * starRingEnd ℂ (v k)) ^ m

/-- Unfolding formula for `rankinTensorPowerSum`. -/
lemma rankinTensorPowerSum_def {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    rankinTensorPowerSum v m = ∑ j : Fin n, ∑ k : Fin n, (v j * starRingEnd ℂ (v k)) ^ m := rfl

/-- At exponent `m = 0`, the Rankin–Selberg tensor power sum equals `n ^ 2`. -/
@[scoped simp] lemma rankinTensorPowerSum_zero {n : ℕ} (v : Fin n → ℂ) :
    rankinTensorPowerSum v 0 = (n : ℂ) ^ 2 := by
  simp [rankinTensorPowerSum, sq]

/-- **Rankin–Selberg Power-Sum Norm-Square Identity** (Jacquet–Shalika 1976, §2):
$\sum_{j, k} (v_j \overline{v_k})^m = \|\sum_j v_j^m\|^2$. -/
theorem rankinTensorPowerSum_eq_norm_sq {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    rankinTensorPowerSum v m = (‖∑ j : Fin n, v j ^ m‖ ^ 2 : ℂ) := by
  have hfact : rankinTensorPowerSum v m =
      (∑ j : Fin n, v j ^ m) * starRingEnd ℂ (∑ k : Fin n, v k ^ m) := by
    rw [rankinTensorPowerSum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, map_pow]
  rw [hfact, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- Real part of `rankinTensorPowerSum` equals `‖rankinRootSum v m‖ ^ 2`. -/
lemma rankinTensorPowerSum_re_eq_norm_sq {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    (rankinTensorPowerSum v m).re = ‖rankinRootSum v m‖ ^ 2 := by
  rw [rankinTensorPowerSum_eq_norm_sq, rankinRootSum]
  norm_cast

/-- Imaginary part of `rankinTensorPowerSum` vanishes identically. -/
lemma rankinTensorPowerSum_im_eq_zero {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    (rankinTensorPowerSum v m).im = 0 := by
  rw [rankinTensorPowerSum_eq_norm_sq]
  norm_cast

/-- Nonnegativity of the real part of `rankinTensorPowerSum`. -/
lemma rankinTensorPowerSum_re_nonneg {n : ℕ} (v : Fin n → ℂ) (m : ℕ) :
    0 ≤ (rankinTensorPowerSum v m).re := by
  rw [rankinTensorPowerSum_re_eq_norm_sq]
  exact sq_nonneg _

/-- Under the local bound `∀ j, ‖v j‖ ≤ 1`, `‖rankinTensorPowerSum v m‖ ≤ n ^ 2`. -/
lemma norm_rankinTensorPowerSum_le {n : ℕ} (v : Fin n → ℂ) (m : ℕ) (hv : ∀ j : Fin n, ‖v j‖ ≤ 1) :
    ‖rankinTensorPowerSum v m‖ ≤ (n : ℝ) ^ 2 := by
  rw [rankinTensorPowerSum_eq_norm_sq, ← Complex.ofReal_pow, Complex.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rankinRootSum_le v m hv) 2

/-- **Jacquet–Shalika Isobaric Square Identity**:
for every `z : ℂ`, `1 + z + z̄ + ‖z‖ ^ 2 = ‖1 + z‖ ^ 2` and `0 ≤ ‖1 + z‖ ^ 2`. -/
theorem norm_sq_one_add_twist_powerSum (z : ℂ) :
    1 + z + starRingEnd ℂ z + (‖z‖ ^ 2 : ℂ) = (‖1 + z‖ ^ 2 : ℂ) ∧ 0 ≤ ‖1 + z‖ ^ 2 := by
  refine ⟨?_, sq_nonneg _⟩
  have h1 : (‖1 + z‖ ^ 2 : ℂ) = (1 + z) * starRingEnd ℂ (1 + z) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have h2 : (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [h1, h2, map_add, map_one]
  ring

/-- Unit-circle norm of the archimedean vertical shift factor `p ^ (-i t)` for `0 < p`. -/
lemma norm_natCast_cpow_neg_I_mul_ofReal {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp]
  have hre : (-(Complex.I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

/-- Isobaric four-sum identity specialized to twisted local Satake power sums at `0 < p`. -/
theorem isobaricFourSum_eq_norm_sq {n : ℕ} (v : Fin n → ℂ) {p : ℕ} (hp : 0 < p)
    (t : ℝ) (m : ℕ) :
    1 + (∑ j : Fin n, (v j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m) +
        starRingEnd ℂ (∑ j : Fin n, (v j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m) +
        rankinTensorPowerSum v m =
      (‖1 + ∑ j : Fin n, (v j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 : ℂ) := by
  set w : ℂ := (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  set z : ℂ := ∑ j : Fin n, (v j * w) ^ m
  have hw : ‖w‖ = 1 := norm_natCast_cpow_neg_I_mul_ofReal hp t
  have hzf : z = (∑ j : Fin n, v j ^ m) * w ^ m := rankinRootSum_mul_const v w m
  have hnz : ‖z‖ = ‖∑ j : Fin n, v j ^ m‖ := by
    rw [hzf, norm_mul, norm_pow, hw, one_pow, mul_one]
  rw [rankinTensorPowerSum_eq_norm_sq, ← hnz]
  exact (norm_sq_one_add_twist_powerSum z).1

/-- Prime-power logarithmic sequence of the Jacquet–Shalika isobaric auxiliary product away from
`S`, equal to `‖1 + ∑ j, (α p j * p ^ (-i t)) ^ m‖ ^ 2 / m` at `k = p ^ m` (`p ∉ S`), else `0`. -/
noncomputable def jsIsobaricLogCoeff {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (k : ℕ) : ℝ :=
  if IsPrimePow k ∧ k.minFac ∉ S then
    ‖1 + ∑ j : Fin n,
      (α k.minFac j * (k.minFac : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ (k.factorization k.minFac)‖ ^ 2 /
      (k.factorization k.minFac : ℝ)
  else 0

/-- Unfolding formula for `jsIsobaricLogCoeff`. -/
lemma jsIsobaricLogCoeff_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) (k : ℕ) :
    jsIsobaricLogCoeff S α t k = if IsPrimePow k ∧ k.minFac ∉ S then
        ‖1 + ∑ j : Fin n, (α k.minFac j * (k.minFac : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^
          (k.factorization k.minFac)‖ ^ 2 / (k.factorization k.minFac : ℝ)
      else 0 := rfl

/-- `jsIsobaricLogCoeff` vanishes at `0`. -/
@[scoped simp] lemma jsIsobaricLogCoeff_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    jsIsobaricLogCoeff S α t 0 = 0 := by
  simp [jsIsobaricLogCoeff, not_isPrimePow_zero]

/-- `jsIsobaricLogCoeff` vanishes at `1`. -/
@[scoped simp] lemma jsIsobaricLogCoeff_one {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    jsIsobaricLogCoeff S α t 1 = 0 := by
  simp [jsIsobaricLogCoeff, not_isPrimePow_one]

/-- `jsIsobaricLogCoeff` vanishes outside prime powers. -/
lemma jsIsobaricLogCoeff_of_not_isPrimePow {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    {k : ℕ} (hk : ¬ IsPrimePow k) : jsIsobaricLogCoeff S α t k = 0 := by
  simp [jsIsobaricLogCoeff, hk]

/-- `jsIsobaricLogCoeff` vanishes at prime powers `p ^ m` for `p ∈ S`. -/
lemma jsIsobaricLogCoeff_prime_pow_of_mem {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    {p m : ℕ} (hp : p.Prime) (hpS : p ∈ S) (hm : 1 ≤ m) :
    jsIsobaricLogCoeff S α t (p ^ m) = 0 := by
  have hmin : (p ^ m).minFac = p := hp.pow_minFac (Nat.one_le_iff_ne_zero.mp hm)
  simp [jsIsobaricLogCoeff, hmin, hpS]

/-- Exact evaluation of `jsIsobaricLogCoeff` at prime powers `p ^ m` away from `S`. -/
theorem jsIsobaricLogCoeff_prime_pow {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    {p m : ℕ} (hp : p.Prime) (hpS : p ∉ S) (hm : 1 ≤ m) :
    jsIsobaricLogCoeff S α t (p ^ m) =
      ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 / (m : ℝ) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hpp : IsPrimePow (p ^ m) := hp.isPrimePow.pow hm0
  have hmin : (p ^ m).minFac = p := hp.pow_minFac hm0
  have hfac : (p ^ m).factorization p = m := by rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [jsIsobaricLogCoeff, ite_eq_left ⟨hpp, hmin.symm ▸ hpS⟩, hmin, hfac]

/-- Pointwise nonnegativity `0 ≤ jsIsobaricLogCoeff S α t k` for all `k : ℕ`. -/
theorem jsIsobaricLogCoeff_nonneg {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) (k : ℕ) :
    0 ≤ jsIsobaricLogCoeff S α t k := by
  rw [jsIsobaricLogCoeff]
  split_ifs
  · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Under `∀ j, ‖α p j‖ ≤ 1`, `jsIsobaricLogCoeff S α t (p ^ m) ≤ ((n + 1 : ℝ) ^ 2) / m`. -/
theorem jsIsobaricLogCoeff_prime_pow_le {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hα : ∀ j : Fin n, ‖α p j‖ ≤ 1) :
    jsIsobaricLogCoeff S α t (p ^ m) ≤ ((n + 1 : ℝ) ^ 2) / (m : ℝ) := by
  by_cases hpS : p ∈ S
  · rw [jsIsobaricLogCoeff_prime_pow_of_mem S α t hp hpS hm]
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)
  · rw [jsIsobaricLogCoeff_prime_pow S α t hp hpS hm]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have hw : ‖(p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 :=
      norm_natCast_cpow_neg_I_mul_ofReal hp.pos t
    have hv : ∀ j : Fin n, ‖α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 1 := by
      intro j
      rw [norm_mul, hw, mul_one]
      exact hα j
    have hsum : ‖∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ≤ (n : ℝ) :=
      norm_rankinRootSum_le _ m hv
    have htri :
        ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ≤ (n + 1 : ℝ) := by
      calc
        ‖1 + ∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ≤
            ‖(1 : ℂ)‖ + ‖∑ j : Fin n, (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ :=
          norm_add_le _ _
        _ ≤ 1 + (n : ℝ) := by
          rw [norm_one]
          exact add_le_add_right hsum 1
        _ = (n + 1 : ℝ) := add_comm 1 (n : ℝ)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Global uniform bound `jsIsobaricLogCoeff S α t k ≤ (n + 1) ^ 2` under bounded Satake norms. -/
lemma jsIsobaricLogCoeff_le_sq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) (k : ℕ) :
    jsIsobaricLogCoeff S α t k ≤ (n + 1 : ℝ) ^ 2 := by
  by_cases h : IsPrimePow k ∧ k.minFac ∉ S
  · set p : ℕ := k.minFac
    set m : ℕ := k.factorization p
    have hp : p.Prime := Nat.minFac_prime h.1.ne_one
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.factorization_minFac_ne_zero h.1.one_lt)
    rw [← h.1.minFac_pow_factorization_eq]
    exact le_trans (jsIsobaricLogCoeff_prime_pow_le S α t hp hm1 (hα p hp))
      (div_le_self (sq_nonneg _) (Nat.one_le_cast.mpr hm1))
  · rw [jsIsobaricLogCoeff, ite_eq_right h]
    exact sq_nonneg _

/-! ### Section 2: Dirichlet-Convolution Exponential and `LSeries` Exponential Law -/

/-- Support lower bound: if `b 1 = 0`, then `(b ^ r) k = 0` whenever `k < 2 ^ r`. -/
theorem pow_apply_eq_zero_of_lt_two_pow (b : ArithmeticFunction ℝ) (hb₁ : b 1 = 0) :
    ∀ {r k : ℕ}, k < 2 ^ r → (b ^ r) k = 0
  | 0, k, hk => by rw [Nat.lt_one_iff.mp hk, pow_zero, ArithmeticFunction.map_zero]
  | r + 1, k, hk => by
    rw [pow_succ, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hmul : x.1 * x.2 = k := (Nat.mem_divisorsAntidiagonal.mp hx).1
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2, ArithmeticFunction.map_zero, mul_zero]
    · rcases eq_or_ne x.2 1 with hx21 | hx21
      · rw [hx21, hb₁, mul_zero]
      · have hx2ge : 2 ≤ x.2 := by omega
        have hx1lt : x.1 < 2 ^ r := by
          by_contra hge
          have h2 : 2 ^ (r + 1) ≤ k := by
            calc
              2 ^ (r + 1) = 2 ^ r * 2 := pow_succ 2 r
              _ ≤ x.1 * x.2 := Nat.mul_le_mul (Nat.le_of_not_lt hge) hx2ge
              _ = k := hmul
          exact (not_lt_of_ge h2) hk
        rw [pow_apply_eq_zero_of_lt_two_pow b hb₁ hx1lt, zero_mul]

/-- Every convolution power `b ^ r` with `r > k` vanishes at `k` when `b 1 = 0`. -/
lemma pow_apply_eq_zero_of_lt (b : ArithmeticFunction ℝ) (hb₁ : b 1 = 0) {r k : ℕ} (hkr : k < r) :
    (b ^ r) k = 0 :=
  pow_apply_eq_zero_of_lt_two_pow b hb₁ (lt_trans hkr Nat.lt_two_pow_self)

/-- Nonnegative arithmetic functions have nonnegative Dirichlet convolution powers. -/
lemma pow_apply_nonneg (b : ArithmeticFunction ℝ) (hb₀ : ∀ k : ℕ, 0 ≤ b k) :
    ∀ (r k : ℕ), 0 ≤ (b ^ r) k
  | 0, k => by
    rw [pow_zero, ArithmeticFunction.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | r + 1, k => by
    rw [pow_succ, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (pow_apply_nonneg b hb₀ r x.1) (hb₀ x.2)

/-- At a prime `p`, every convolution power `b ^ r` with `2 ≤ r` and `b 1 = 0` vanishes. -/
lemma pow_apply_prime_eq_zero (b : ArithmeticFunction ℝ) (hb₁ : b 1 = 0)
    {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) : (b ^ r) p = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := Nat.exists_eq_add_of_le' hr
  rw [pow_succ, ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hmul : x.1 * x.2 = p := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hdvd : x.2 ∣ p := ⟨x.1, by rw [mul_comm, hmul]⟩
  rcases hp.eq_one_or_self_of_dvd x.2 hdvd with hx2 | hx2
  · rw [hx2, hb₁, mul_zero]
  · have hx1 : x.1 = 1 := by
      have h1 : x.1 * p = 1 * p := by
        calc
          x.1 * p = x.1 * x.2 := by rw [hx2]
          _ = p := hmul
          _ = 1 * p := (one_mul p).symm
      exact Nat.eq_of_mul_eq_mul_right hp.pos h1
    have hlt : (1 : ℕ) < 2 ^ (m + 1) := by
      calc
        (1 : ℕ) < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 m)
    rw [hx1, pow_apply_eq_zero_of_lt_two_pow b hb₁ hlt, zero_mul]

/-- Exact finite-sum Dirichlet-convolution exponential of `b : ArithmeticFunction ℝ`:
`0` at `k = 0`, and `∑ r ∈ range (k + 1), (b ^ r) k / r!` for `k ≥ 1`. -/
noncomputable def dirichletExp (b : ArithmeticFunction ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ∑ r ∈ Finset.range (k + 1), ((b ^ r) k) / (r.factorial : ℝ)

/-- Unfolding formula for `dirichletExp`. -/
lemma dirichletExp_def (b : ArithmeticFunction ℝ) (k : ℕ) : dirichletExp b k =
      if k = 0 then 0 else ∑ r ∈ Finset.range (k + 1), ((b ^ r) k) / (r.factorial : ℝ) := rfl

/-- `dirichletExp` vanishes at `0`. -/
@[scoped simp] theorem dirichletExp_zero (b : ArithmeticFunction ℝ) : dirichletExp b 0 = 0 := rfl

/-- Normalization `dirichletExp b 1 = 1` when `b 1 = 0`. -/
theorem dirichletExp_one {b : ArithmeticFunction ℝ} (hb₁ : b 1 = 0) : dirichletExp b 1 = 1 := by
  rw [dirichletExp, ite_eq_right one_ne_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hb₁]

/-- At any prime `p`, `dirichletExp b p = b p` when `b 1 = 0`. -/
theorem dirichletExp_prime {b : ArithmeticFunction ℝ} (hb₁ : b 1 = 0) {p : ℕ} (hp : p.Prime) :
    dirichletExp b p = b p := by
  rw [dirichletExp, ite_eq_right hp.ne_zero]
  have hsub : ({1} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro r hr
    rw [Finset.mem_singleton.mp hr, Finset.mem_range]
    exact lt_trans hp.one_lt (Nat.lt_succ_self p)
  rw [← Finset.sum_subset hsub]
  · simp
  · intro r _ hr1
    have hne1 : r ≠ 1 := by simpa using hr1
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [pow_zero, ArithmeticFunction.one_apply_ne hp.ne_one, zero_div]
    · rw [pow_apply_prime_eq_zero b hb₁ hp (by omega), zero_div]

/-- Infinite-series representation of `dirichletExp b k` over all `r : ℕ` when `b 1 = 0`. -/
lemma hasSum_dirichletExp_coeff {b : ArithmeticFunction ℝ} (hb₁ : b 1 = 0) (k : ℕ) :
    HasSum (fun r : ℕ ↦ ((b ^ r) k) / (r.factorial : ℝ)) (dirichletExp b k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [dirichletExp_zero]
    have hzero : (fun r : ℕ ↦ ((b ^ r) 0) / (r.factorial : ℝ)) = 0 := by
      ext r
      simp
    rw [hzero]
    exact hasSum_zero
  · rw [dirichletExp, ite_eq_right hk]
    refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [pow_apply_eq_zero_of_lt b hb₁ (by omega), zero_div]

/-- Nonnegativity of `dirichletExp b k` for all `k : ℕ` when `∀ k, 0 ≤ b k`. -/
theorem dirichletExp_nonneg {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k) (k : ℕ) :
    0 ≤ dirichletExp b k := by
  rw [dirichletExp]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun r _ ↦
      div_nonneg (pow_apply_nonneg b hb₀ r k) (Nat.cast_nonneg r.factorial)

/-- Nonnegativity of `dirichletExp b k` for `1 ≤ k` when `∀ k, 0 ≤ b k`. -/
lemma dirichletExp_nonneg_of_one_le {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    {k : ℕ} (_hk : 1 ≤ k) : 0 ≤ dirichletExp b k :=
  dirichletExp_nonneg hb₀ k

/-- **Linear Lower Bound for `dirichletExp`**: when `∀ k, 0 ≤ b k`, every `k ≥ 2`
satisfies `b k ≤ dirichletExp b k` via the `r = 1` summand `(b ^ 1) k / 1! = b k`. -/
theorem apply_le_dirichletExp {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (_hb₁ : b 1 = 0) {k : ℕ} (hk : 2 ≤ k) : b k ≤ dirichletExp b k := by
  rw [dirichletExp, ite_eq_right (by omega : k ≠ 0)]
  have hmem : (1 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (fun r _ ↦ div_nonneg (pow_apply_nonneg b hb₀ r k) (Nat.cast_nonneg r.factorial)) hmem
  simpa using hle

private def toComplexArith (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ where
  toFun k := (f k : ℂ)
  map_zero' := by simp

private lemma toComplexArith_apply (f : ArithmeticFunction ℝ) (k : ℕ) :
    toComplexArith f k = (f k : ℂ) := rfl

private lemma toComplexArith_one : toComplexArith 1 = 1 := by
  ext k
  by_cases hk : k = 1
  · simp [toComplexArith, hk]
  · simp [toComplexArith, ArithmeticFunction.one_apply, hk]

private lemma toComplexArith_mul (f g : ArithmeticFunction ℝ) :
    toComplexArith (f * g) = toComplexArith f * toComplexArith g := by
  ext k
  rw [ArithmeticFunction.mul_apply, toComplexArith_apply, ArithmeticFunction.mul_apply,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.ofReal_mul, toComplexArith_apply, toComplexArith_apply]

private lemma toComplexArith_pow (f : ArithmeticFunction ℝ) :
    ∀ r : ℕ, toComplexArith (f ^ r) = (toComplexArith f) ^ r
  | 0 => by rw [pow_zero, pow_zero, toComplexArith_one]
  | r + 1 => by rw [pow_succ, pow_succ, toComplexArith_mul, toComplexArith_pow f r]

/-- Iterated `LSeriesHasSum` law for real arithmetic functions:
`LSeries (b ^ r) s = (LSeries b s) ^ r` with absolute summability at `s`. -/
theorem lSeriesHasSum_pow_ofReal (b : ArithmeticFunction ℝ) {s : ℂ}
    (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) s) :
    ∀ r : ℕ, LSeriesHasSum (fun k : ℕ ↦ (((b ^ r) k : ℝ) : ℂ)) s
      ((LSeries (fun k : ℕ ↦ (b k : ℂ)) s) ^ r)
  | 0 => by
    rw [pow_zero]
    have hcongr : ∀ {k : ℕ}, k ≠ 0 → (((b ^ 0) k : ℝ) : ℂ) = LSeries.delta k := by
      intro k _hk
      by_cases hk1 : k = 1
      · simp [LSeries.delta, hk1]
      · simp [LSeries.delta, hk1]
    refine (LSeriesHasSum_congr s 1 hcongr).mpr ?_
    rw [LSeriesHasSum, funext (LSeries.term_delta s)]
    exact hasSum_ite_eq 1 (1 : ℂ)
  | r + 1 => by
    have ih : LSeriesHasSum (fun k : ℕ ↦ ((toComplexArith b ^ r) k : ℂ)) s
        ((LSeries (fun k : ℕ ↦ (b k : ℂ)) s) ^ r) := by
      have heq : (fun k : ℕ ↦ ((toComplexArith b ^ r) k : ℂ)) =
          fun k : ℕ ↦ (((b ^ r) k : ℝ) : ℂ) := by
        ext k
        rw [← toComplexArith_pow, toComplexArith_apply]
      rw [heq]
      exact lSeriesHasSum_pow_ofReal b hs r
    have hmul : LSeriesHasSum (fun k ↦ ((toComplexArith b ^ r * toComplexArith b) k : ℂ)) s
        ((LSeries (fun k ↦ (b k : ℂ)) s) ^ r * LSeries (fun k ↦ (b k : ℂ)) s) :=
      ArithmeticFunction.LSeriesHasSum_mul ih hs.LSeriesHasSum
    have heq2 : (fun k : ℕ ↦ (((b ^ (r + 1)) k : ℝ) : ℂ)) =
        fun k : ℕ ↦ ((toComplexArith b ^ r * toComplexArith b) k : ℂ) := by
      ext k
      rw [← pow_succ, ← toComplexArith_pow, toComplexArith_apply]
    rw [heq2, pow_succ]
    exact hmul

private lemma term_ofReal_re_eq_norm_term {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 ≤ f k) (s : ℂ) (k : ℕ) :
    LSeries.term (fun m : ℕ ↦ (f m : ℂ)) (s.re : ℂ) k =
      ((‖LSeries.term (fun m : ℕ ↦ (f m : ℂ)) s k‖ : ℝ) : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [LSeries.norm_term_eq, ite_eq_right hk, LSeries.term_of_ne_zero hk]
    have hcpow : ((k : ℂ) ^ (s.re : ℂ)) = (((k : ℝ) ^ s.re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg k)]
    rw [Complex.norm_of_nonneg (hf k), hcpow, Complex.ofReal_div]

/-- **Convergent `LSeriesHasSum` Exponential Theorem**: for `b : ArithmeticFunction ℝ` with
`∀ k, 0 ≤ b k`, `b 1 = 0`, and `LSeriesSummable b s`, the `LSeries` of `dirichletExp b`
has sum `Complex.exp (LSeries b s)`. -/
theorem lSeriesHasSum_dirichletExp {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (hb₁ : b 1 = 0) {s : ℂ} (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) s) :
    LSeriesHasSum (fun k : ℕ ↦ (dirichletExp b k : ℂ)) s
      (Complex.exp (LSeries (fun k : ℕ ↦ (b k : ℂ)) s)) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    LSeries.term (fun m : ℕ ↦ (((b ^ p.1) m : ℝ) : ℂ)) s p.2 / (p.1.factorial : ℂ)
  set R : ℝ := ∑' k : ℕ, ‖LSeries.term (fun m : ℕ ↦ (b m : ℂ)) s k‖
  have hs_re_hasSum : LSeriesHasSum (fun m : ℕ ↦ (b m : ℂ)) (s.re : ℂ) (R : ℂ) := by
    rw [LSeriesHasSum, funext (term_ofReal_re_eq_norm_term hb₀ s)]
    exact Complex.hasSum_ofReal.mpr hs.norm.hasSum
  have hpow_re : ∀ r : ℕ,
      HasSum (fun k : ℕ ↦ ‖LSeries.term (fun m : ℕ ↦ (((b ^ r) m : ℝ) : ℂ)) s k‖) (R ^ r) := by
    intro r
    have h1 := lSeriesHasSum_pow_ofReal b hs_re_hasSum.LSeriesSummable r
    rw [hs_re_hasSum.LSeries_eq, ← Complex.ofReal_pow, LSeriesHasSum,
      funext (term_ofReal_re_eq_norm_term (pow_apply_nonneg b hb₀ r) s)] at h1
    exact Complex.hasSum_ofReal.mp h1
  have hnorm_row : ∀ r : ℕ, HasSum (fun k : ℕ ↦ ‖F (r, k)‖) (R ^ r / (r.factorial : ℝ)) := by
    intro r
    have hdiv : (fun k : ℕ ↦ ‖F (r, k)‖) = fun k : ℕ ↦
        ‖LSeries.term (fun m : ℕ ↦ (((b ^ r) m : ℝ) : ℂ)) s k‖ / (r.factorial : ℝ) := by
      ext k
      simp [F]
    rw [hdiv]
    exact (hpow_re r).div_const (r.factorial : ℝ)
  have hF_norm_sum : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun r ↦ (hnorm_row r).summable, ?_⟩
    rw [show (fun r : ℕ ↦ ∑' k : ℕ, ‖F (r, k)‖) = fun r : ℕ ↦ R ^ r / (r.factorial : ℝ) from
      funext fun r ↦ (hnorm_row r).tsum_eq]
    exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).summable
  have hF_sum : Summable F := hF_norm_sum.of_norm
  set L : ℂ := LSeries (fun k : ℕ ↦ (b k : ℂ)) s
  have hrow_c : ∀ r : ℕ, HasSum (fun k : ℕ ↦ F (r, k)) (L ^ r / (r.factorial : ℂ)) :=
    fun r ↦ (lSeriesHasSum_pow_ofReal b hs r).div_const (r.factorial : ℂ)
  have hexp_c : HasSum (fun r : ℕ ↦ L ^ r / (r.factorial : ℂ)) (Complex.exp L) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) L
  have hF_total : HasSum F (Complex.exp L) := by
    rw [← (HasSum.prod_fiberwise hF_sum.hasSum hrow_c).unique hexp_c]
    exact hF_sum.hasSum
  have hF_swap : HasSum (fun p : ℕ × ℕ ↦ F (p.2, p.1)) (Complex.exp L) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF_total
  refine HasSum.prod_fiberwise hF_swap fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [F, LSeries.term_zero, zero_div]
    exact hasSum_zero
  · rw [LSeries.term_of_ne_zero hk]
    have hterm_eq : (fun r : ℕ ↦ F (r, k)) =
        fun r : ℕ ↦ ((((b ^ r) k / (r.factorial : ℝ) : ℝ) : ℂ)) / (k : ℂ) ^ s := by
      ext r
      simp [F, LSeries.term_of_ne_zero hk, div_right_comm]
    rw [hterm_eq]
    exact (Complex.hasSum_ofReal.mpr (hasSum_dirichletExp_coeff hb₁ k)).div_const ((k : ℂ) ^ s)

/-- Summability of `LSeries (dirichletExp b) s` whenever `LSeries b s` is summable. -/
theorem lSeriesSummable_dirichletExp {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (hb₁ : b 1 = 0) {s : ℂ} (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) s) :
    LSeriesSummable (fun k : ℕ ↦ (dirichletExp b k : ℂ)) s :=
  (lSeriesHasSum_dirichletExp hb₀ hb₁ hs).LSeriesSummable

/-- **Convergent `LSeries` Exponential Identity**:
`LSeries (dirichletExp b) s = Complex.exp (LSeries b s)`. -/
theorem lSeries_dirichletExp_eq_exp_lSeries {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (hb₁ : b 1 = 0) {s : ℂ} (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) s) :
    LSeries (fun k : ℕ ↦ (dirichletExp b k : ℂ)) s =
      Complex.exp (LSeries (fun k : ℕ ↦ (b k : ℂ)) s) :=
  (lSeriesHasSum_dirichletExp hb₀ hb₁ hs).LSeries_eq

/-- On the real axis `s = σ`, `1 ≤ (LSeries (dirichletExp b) σ).re`. -/
theorem one_le_re_lSeries_dirichletExp {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (hb₁ : b 1 = 0) (σ : ℝ) (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) (σ : ℂ)) :
    1 ≤ (LSeries (fun k : ℕ ↦ (dirichletExp b k : ℂ)) (σ : ℂ)).re := by
  have hexp := lSeriesHasSum_dirichletExp hb₀ hb₁ hs
  have hre : HasSum (fun k : ℕ ↦ (LSeries.term (fun m : ℕ ↦ (dirichletExp b m : ℂ)) (σ : ℂ) k).re)
      (LSeries (fun k : ℕ ↦ (dirichletExp b k : ℂ)) (σ : ℂ)).re :=
    Complex.hasSum_re hexp.LSeriesSummable.LSeriesHasSum
  have hterm_nonneg :
      ∀ k : ℕ, 0 ≤ (LSeries.term (fun m : ℕ ↦ (dirichletExp b m : ℂ)) (σ : ℂ) k).re := by
    intro k
    have htk := congrArg Complex.re
      (term_ofReal_re_eq_norm_term (dirichletExp_nonneg hb₀) (σ : ℂ) k)
    simp only [Complex.ofReal_re] at htk
    rw [htk]
    exact norm_nonneg _
  have h1 : (LSeries.term (fun m : ℕ ↦ (dirichletExp b m : ℂ)) (σ : ℂ) 1).re = 1 := by
    simp [dirichletExp_one hb₁]
  rw [← hre.tsum_eq, ← h1]
  exact hre.summable.le_tsum 1 fun k _ ↦ hterm_nonneg k

/-- On the real axis `s = σ`, `1 ≤ ‖LSeries (dirichletExp b) σ‖`. -/
theorem one_le_norm_lSeries_dirichletExp {b : ArithmeticFunction ℝ} (hb₀ : ∀ k : ℕ, 0 ≤ b k)
    (hb₁ : b 1 = 0) (σ : ℝ) (hs : LSeriesSummable (fun k : ℕ ↦ (b k : ℂ)) (σ : ℂ)) :
    1 ≤ ‖LSeries (fun k : ℕ ↦ (dirichletExp b k : ℂ)) (σ : ℂ)‖ :=
  le_trans (one_le_re_lSeries_dirichletExp hb₀ hb₁ σ hs)
    (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))

/-! ### Section 3: Four-Factor Jacquet–Shalika Identity and Divergence Transfer -/

/-- Prime-power logarithmic sequence of the Riemann zeta Euler product away from `S`. -/
noncomputable def zetaLogCoeffAway (S : Finset ℕ) (k : ℕ) : ℂ :=
  if IsPrimePow k ∧ k.minFac ∉ S then 1 / (k.factorization k.minFac : ℂ) else 0

/-- Unfolding formula for `zetaLogCoeffAway`. -/
lemma zetaLogCoeffAway_def (S : Finset ℕ) (k : ℕ) : zetaLogCoeffAway S k =
      if IsPrimePow k ∧ k.minFac ∉ S then 1 / (k.factorization k.minFac : ℂ) else 0 := rfl

/-- Partial Riemann zeta Euler product away from `S`. -/
noncomputable def rankinZetaAway (S : Finset ℕ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (zetaLogCoeffAway S) s)

/-- Unfolding formula for `rankinZetaAway`. -/
lemma rankinZetaAway_def (S : Finset ℕ) (s : ℂ) :
    rankinZetaAway S s = Complex.exp (LSeries (zetaLogCoeffAway S) s) := rfl

/-- Prime-power logarithmic sequence of the degree-`n` standard Euler product away from `S`. -/
noncomputable def standardLogCoeffAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (k : ℕ) : ℂ :=
  if IsPrimePow k ∧ k.minFac ∉ S then
    rankinRootSum (α k.minFac) (k.factorization k.minFac) / (k.factorization k.minFac : ℂ)
  else 0

/-- Unfolding formula for `standardLogCoeffAway`. -/
lemma standardLogCoeffAway_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (k : ℕ) :
    standardLogCoeffAway S α k = if IsPrimePow k ∧ k.minFac ∉ S then
        rankinRootSum (α k.minFac) (k.factorization k.minFac) / (k.factorization k.minFac : ℂ)
      else 0 := rfl

/-- Partial degree-`n` standard Euler product away from `S`. -/
noncomputable def standardEulerAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (standardLogCoeffAway S α) s)

/-- Unfolding formula for `standardEulerAway`. -/
lemma standardEulerAway_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerAway S α s = Complex.exp (LSeries (standardLogCoeffAway S α) s) := rfl

/-- Prime-power logarithmic sequence of the `n × n` Rankin–Selberg Euler product away from `S`. -/
noncomputable def rankinLogCoeffAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (k : ℕ) : ℂ :=
  if IsPrimePow k ∧ k.minFac ∉ S then
    rankinTensorPowerSum (α k.minFac) (k.factorization k.minFac) / (k.factorization k.minFac : ℂ)
  else 0

/-- Unfolding formula for `rankinLogCoeffAway`. -/
lemma rankinLogCoeffAway_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (k : ℕ) :
    rankinLogCoeffAway S α k = if IsPrimePow k ∧ k.minFac ∉ S then
        rankinTensorPowerSum (α k.minFac) (k.factorization k.minFac) /
          (k.factorization k.minFac : ℂ)
      else 0 := rfl

/-- Partial `n × n` Rankin–Selberg Euler product away from `S`. -/
noncomputable def rankinEulerAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) : ℂ :=
  Complex.exp (LSeries (rankinLogCoeffAway S α) s)

/-- Unfolding formula for `rankinEulerAway`. -/
lemma rankinEulerAway_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    rankinEulerAway S α s = Complex.exp (LSeries (rankinLogCoeffAway S α) s) := rfl

/-- Auxiliary Jacquet–Shalika Dirichlet coefficient sequence `jsAuxDirichletSeq S α t`,
defined as the Dirichlet exponential of `jsIsobaricLogCoeff S α t`. -/
noncomputable def jsAuxDirichletSeq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) : ℕ → ℝ :=
  dirichletExp ⟨jsIsobaricLogCoeff S α t, jsIsobaricLogCoeff_zero S α t⟩

/-- Unfolding formula for `jsAuxDirichletSeq`. -/
lemma jsAuxDirichletSeq_def {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    jsAuxDirichletSeq S α t =
      dirichletExp ⟨jsIsobaricLogCoeff S α t, jsIsobaricLogCoeff_zero S α t⟩ := rfl

private lemma lSeriesSummable_of_bounded {f : ℕ → ℂ} (C : ℝ) (hC : ∀ k : ℕ, k ≠ 0 → ‖f k‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨max C 0, fun k hk ↦ ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  exact le_trans (hC k hk) (le_max_left C 0)

/-- Summability of `LSeries (zetaLogCoeffAway S) s` on `1 < s.re`. -/
theorem lSeriesSummable_zetaLogCoeffAway (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (zetaLogCoeffAway S) s := by
  refine lSeriesSummable_of_bounded 1 (fun k _hk ↦ ?_) hs
  rw [zetaLogCoeffAway]
  split_ifs with h
  · have hm1 : 1 ≤ k.factorization k.minFac :=
      Nat.one_le_iff_ne_zero.mpr (Nat.factorization_minFac_ne_zero h.1.one_lt)
    rw [norm_div, norm_one, Complex.norm_natCast]
    exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hm1) (Nat.cast_nonneg _)
  · simp

/-- Summability of `LSeries (standardLogCoeffAway S α) s` on `1 < s.re` under Satake bounds. -/
theorem lSeriesSummable_standardLogCoeffAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (standardLogCoeffAway S α) s := by
  refine lSeriesSummable_of_bounded (n : ℝ) (fun k _hk ↦ ?_) hs
  rw [standardLogCoeffAway]
  split_ifs with h
  · have hp : k.minFac.Prime := Nat.minFac_prime h.1.ne_one
    have hm1 : 1 ≤ k.factorization k.minFac :=
      Nat.one_le_iff_ne_zero.mpr (Nat.factorization_minFac_ne_zero h.1.one_lt)
    rw [norm_div, Complex.norm_natCast]
    exact le_trans
      (div_le_div_of_nonneg_right (norm_rankinRootSum_le _ _ (hα k.minFac hp))
        (Nat.cast_nonneg _))
      (div_le_self (Nat.cast_nonneg n) (Nat.one_le_cast.mpr hm1))
  · simp

/-- Summability of `LSeries (rankinLogCoeffAway S α) s` on `1 < s.re` under Satake bounds. -/
theorem lSeriesSummable_rankinLogCoeffAway {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (rankinLogCoeffAway S α) s := by
  refine lSeriesSummable_of_bounded ((n : ℝ) ^ 2) (fun k _hk ↦ ?_) hs
  rw [rankinLogCoeffAway]
  split_ifs with h
  · have hp : k.minFac.Prime := Nat.minFac_prime h.1.ne_one
    have hm1 : 1 ≤ k.factorization k.minFac :=
      Nat.one_le_iff_ne_zero.mpr (Nat.factorization_minFac_ne_zero h.1.one_lt)
    rw [norm_div, Complex.norm_natCast]
    exact le_trans
      (div_le_div_of_nonneg_right (norm_rankinTensorPowerSum_le _ _ (hα k.minFac hp))
        (Nat.cast_nonneg _))
      (div_le_self (sq_nonneg _) (Nat.one_le_cast.mpr hm1))
  · simp

private lemma natCast_pow_cpow_eq {p m : ℕ} (hp : 0 < p) (w : ℂ) :
    ((p ^ m : ℕ) : ℂ) ^ w = ((p : ℂ) ^ w) ^ m := by
  have hpm0 : ((p ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.ne')
  have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Complex.cpow_def_of_ne_zero hpm0, Complex.cpow_def_of_ne_zero hpc0, ← Complex.exp_nat_mul]
  congr 1
  have hlog1 : Complex.log ((p ^ m : ℕ) : ℂ) = (Real.log ((p : ℝ) ^ m) : ℂ) := by
    rw [← Complex.ofReal_natCast, Nat.cast_pow,
      Complex.ofReal_log (pow_nonneg (Nat.cast_nonneg p) m)]
  have hlog2 : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [hlog1, hlog2, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private lemma div_natCast_pow_cpow_eq {p m : ℕ} (hp : 0 < p) (c : ℂ) (s : ℂ) :
    c / ((p ^ m : ℕ) : ℂ) ^ s = c * ((p : ℂ) ^ (-s)) ^ m := by
  rw [div_eq_mul_inv, ← Complex.cpow_neg, natCast_pow_cpow_eq hp (-s)]

private lemma conj_natCast_cpow_neg_I_mul {p : ℕ} (hp : 0 < p) (t : ℝ) :
    starRingEnd ℂ ((p : ℂ) ^ (-(Complex.I * (t : ℂ)))) = (p : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hlog : Complex.log (p : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  rw [Complex.cpow_def_of_ne_zero hpc0, Complex.cpow_def_of_ne_zero hpc0, hlog, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

private lemma norm_natCast_cpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hp.one_lt)
    (neg_lt_zero.mpr (lt_trans zero_lt_one hs))

private lemma exp_neg_log_one_sub_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.exp (-Complex.log (1 - z)) = (1 - z)⁻¹ := by
  have hne : 1 - z ≠ 0 := by
    intro h0
    have hn1 : (1 : ℝ) = ‖z‖ := by rw [← sub_eq_zero.mp h0, norm_one]
    exact (ne_of_lt hz) hn1.symm
  rw [Complex.exp_neg, Complex.exp_log hne]

private lemma exp_lSeries_primePow_eq_tprod {ι : Type*} [Fintype ι] (S : Finset ℕ)
    (u : ℕ → ι → ℂ) {f : ℕ → ℂ} {s : ℂ} (hvan : ∀ k : ℕ, ¬ IsPrimePow k → f k = 0)
    (hmem : ∀ (p : Nat.Primes) (e : ℕ), p.1 ∈ S → f (p.1 ^ (e + 1)) = 0)
    (hnmem : ∀ (p : Nat.Primes) (e : ℕ), p.1 ∉ S →
      f (p.1 ^ (e + 1)) = (∑ i : ι, (u p.1 i) ^ (e + 1)) / ((e : ℂ) + 1))
    (hu : ∀ (p : Nat.Primes) (i : ι), ‖u p.1 i * (p.1 : ℂ) ^ (-s)‖ < 1)
    (hs : LSeriesSummable f s) :
    Complex.exp (LSeries f s) =
      ∏' p : Nat.Primes, if p.1 ∈ S then 1 else ∏ i : ι, (1 - u p.1 i * (p.1 : ℂ) ^ (-s))⁻¹ := by
  have hsub_sum : Summable (fun x : {k : ℕ // IsPrimePow k} ↦ LSeries.term f s x.1) :=
    hs.subtype IsPrimePow
  have hcz : ∀ x : ↑({k : ℕ | IsPrimePow k}ᶜ), LSeries.term f s x.1 = 0 := by
    intro x
    rcases eq_or_ne x.1 0 with h0 | h0
    · rw [h0]
      exact LSeries.term_zero f s
    · rw [LSeries.term_of_ne_zero h0, hvan x.1 x.2, zero_div]
  have hcompl : (∑' x : ↑({k : ℕ | IsPrimePow k}ᶜ), LSeries.term f s x.1) = 0 := by
    simp only [hcz, tsum_zero]
  have hsub_hasSum :
      HasSum (fun x : {k : ℕ // IsPrimePow k} ↦ LSeries.term f s x.1) (LSeries f s) := by
    have heq : LSeries f s = ∑' x : {k : ℕ | IsPrimePow k}, LSeries.term f s x.1 := by
      rw [LSeries, ← hs.tsum_subtype_add_tsum_subtype_compl {k : ℕ | IsPrimePow k},
        hcompl, add_zero]
    rw [heq]
    exact hsub_sum.hasSum
  have hprod_hasSum :
      HasSum (fun pe : Nat.Primes × ℕ ↦ LSeries.term f s (pe.1.1 ^ (pe.2 + 1))) (LSeries f s) := by
    have h0 := Nat.Primes.prodNatEquiv.hasSum_iff.mpr hsub_hasSum
    have hfn : ((fun x : {k : ℕ // IsPrimePow k} ↦ LSeries.term f s x.1) ∘
        ⇑Nat.Primes.prodNatEquiv) =
        fun pe : Nat.Primes × ℕ ↦ LSeries.term f s (pe.1.1 ^ (pe.2 + 1)) := by
      ext ⟨p, e⟩
      rfl
    rwa [hfn] at h0
  let g : Nat.Primes → ℂ := fun p ↦
    if p.1 ∈ S then 0 else ∑ i : ι, -Complex.log (1 - u p.1 i * (p.1 : ℂ) ^ (-s))
  have hg : ∀ p : Nat.Primes, HasSum (fun e : ℕ ↦ LSeries.term f s (p.1 ^ (e + 1))) (g p) := by
    intro p
    by_cases hpS : p.1 ∈ S
    · dsimp only [g]
      rw [ite_eq_left hpS]
      have hzero : (fun e : ℕ ↦ LSeries.term f s (p.1 ^ (e + 1))) = fun _ ↦ 0 := by
        ext e
        rw [LSeries.term_of_ne_zero (pow_ne_zero (e + 1) p.prop.ne_zero), hmem p e hpS, zero_div]
      rw [hzero]
      exact hasSum_zero
    · dsimp only [g]
      rw [ite_eq_right hpS]
      have hterm : (fun e : ℕ ↦ LSeries.term f s (p.1 ^ (e + 1))) =
          fun e : ℕ ↦ ∑ i : ι, (u p.1 i * (p.1 : ℂ) ^ (-s)) ^ (e + 1) / ((e : ℂ) + 1) := by
        ext e
        rw [LSeries.term_of_ne_zero (pow_ne_zero (e + 1) p.prop.ne_zero), hnmem p e hpS,
          div_natCast_pow_cpow_eq p.prop.pos, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_pow]
      rw [hterm]
      exact hasSum_sum fun i _ ↦ Complex.hasSum_taylorSeries_neg_log' (hu p i)
  have hgs : HasSum g (LSeries f s) := HasSum.prod_fiberwise hprod_hasSum hg
  rw [← hgs.cexp.tprod_eq]
  refine tprod_congr fun p ↦ ?_
  dsimp only [Function.comp_apply, g]
  by_cases hpS : p.1 ∈ S
  · rw [ite_eq_left hpS, ite_eq_left hpS, Complex.exp_zero]
  · rw [ite_eq_right hpS, ite_eq_right hpS, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ exp_neg_log_one_sub_of_norm_lt_one (hu p i)

private lemma primePow_if_mem {α₀ : Type*} (S : Finset ℕ) (F : ℕ → ℕ → α₀) (z : α₀)
    (p : Nat.Primes) (e : ℕ) (hpS : p.1 ∈ S) :
    (if IsPrimePow (p.1 ^ (e + 1)) ∧ (p.1 ^ (e + 1)).minFac ∉ S then
      F (p.1 ^ (e + 1)).minFac ((p.1 ^ (e + 1)).factorization (p.1 ^ (e + 1)).minFac)
     else z) = z := by
  have hmin : (p.1 ^ (e + 1)).minFac = p.1 := p.prop.pow_minFac (Nat.succ_ne_zero e)
  simp [hmin, hpS]

private lemma primePow_if_eval {α₀ : Type*} (S : Finset ℕ) (F : ℕ → ℕ → α₀) (z : α₀)
    (p : Nat.Primes) (e : ℕ) (hpS : p.1 ∉ S) :
    (if IsPrimePow (p.1 ^ (e + 1)) ∧ (p.1 ^ (e + 1)).minFac ∉ S then
      F (p.1 ^ (e + 1)).minFac ((p.1 ^ (e + 1)).factorization (p.1 ^ (e + 1)).minFac)
     else z) = F p.1 (e + 1) := by
  have hm0 : e + 1 ≠ 0 := Nat.succ_ne_zero e
  have hpp : IsPrimePow (p.1 ^ (e + 1)) := p.prop.isPrimePow.pow hm0
  have hmin : (p.1 ^ (e + 1)).minFac = p.1 := p.prop.pow_minFac hm0
  have hfac : (p.1 ^ (e + 1)).factorization p.1 = e + 1 := by
    rw [p.prop.factorization_pow, Finsupp.single_eq_same]
  rw [ite_eq_left ⟨hpp, hmin.symm ▸ hpS⟩, hmin, hfac]

/-- Infinite Euler product representation of `rankinZetaAway S s` on `1 < s.re`. -/
theorem rankinZetaAway_eq_tprod (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) : rankinZetaAway S s =
      ∏' p : Nat.Primes, if p.1 ∈ S then 1 else (1 - (p.1 : ℂ) ^ (-s))⁻¹ := by
  have heq := exp_lSeries_primePow_eq_tprod (ι := Unit) S (fun _ _ ↦ 1)
    (fun k hk ↦ by simp [zetaLogCoeffAway, hk])
    (fun p e hpS ↦ primePow_if_mem S (fun _ m ↦ 1 / (m : ℂ)) 0 p e hpS)
    (fun p e hpS ↦ by
      rw [zetaLogCoeffAway, primePow_if_eval S (fun _ m ↦ 1 / (m : ℂ)) 0 p e hpS]
      simp)
    (fun p _ ↦ by simpa using norm_natCast_cpow_neg_lt_one p.prop hs)
    (lSeriesSummable_zetaLogCoeffAway S hs)
  rw [rankinZetaAway, heq]
  exact tprod_congr fun p ↦ by simp

/-- Infinite Euler product representation of `standardEulerAway S α s` on `1 < s.re`. -/
theorem standardEulerAway_eq_tprod {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    standardEulerAway S α s = ∏' p : Nat.Primes,
        if p.1 ∈ S then 1 else ∏ j : Fin n, (1 - α p.1 j * (p.1 : ℂ) ^ (-s))⁻¹ := by
  rw [standardEulerAway]
  exact exp_lSeries_primePow_eq_tprod S α
    (fun k hk ↦ by simp [standardLogCoeffAway, hk])
    (fun p e hpS ↦ primePow_if_mem S (fun q m ↦ rankinRootSum (α q) m / (m : ℂ)) 0 p e hpS)
    (fun p e hpS ↦ by
      rw [standardLogCoeffAway,
        primePow_if_eval S (fun q m ↦ rankinRootSum (α q) m / (m : ℂ)) 0 p e hpS, rankinRootSum]
      push_cast
      rfl)
    (fun p j ↦ by
      calc
        ‖α p.1 j * (p.1 : ℂ) ^ (-s)‖ = ‖α p.1 j‖ * ‖(p.1 : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p.1 : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right (hα p.1 p.prop j) (norm_nonneg _)
        _ < 1 := by simpa using norm_natCast_cpow_neg_lt_one p.prop hs)
    (lSeriesSummable_standardLogCoeffAway S α hα hs)

/-- Infinite Euler product representation of `rankinEulerAway S α s` on `1 < s.re`. -/
theorem rankinEulerAway_eq_tprod {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    rankinEulerAway S α s = ∏' p : Nat.Primes,
        if p.1 ∈ S then 1
        else ∏ j : Fin n, ∏ l : Fin n,
          (1 - α p.1 j * starRingEnd ℂ (α p.1 l) * (p.1 : ℂ) ^ (-s))⁻¹ := by
  have heq := exp_lSeries_primePow_eq_tprod (ι := Fin n × Fin n) S
    (fun p jl ↦ α p jl.1 * starRingEnd ℂ (α p jl.2))
    (fun k hk ↦ by simp [rankinLogCoeffAway, hk])
    (fun p e hpS ↦ primePow_if_mem S (fun q m ↦ rankinTensorPowerSum (α q) m / (m : ℂ)) 0 p e hpS)
    (fun p e hpS ↦ by
      rw [rankinLogCoeffAway,
        primePow_if_eval S (fun q m ↦ rankinTensorPowerSum (α q) m / (m : ℂ)) 0 p e hpS,
        rankinTensorPowerSum, ← Finset.univ_product_univ, Finset.sum_product]
      push_cast
      rfl)
    (fun p jl ↦ by
      have hprod_le : ‖α p.1 jl.1 * starRingEnd ℂ (α p.1 jl.2)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        calc
          ‖α p.1 jl.1‖ * ‖α p.1 jl.2‖ ≤ 1 * 1 :=
            mul_le_mul (hα p.1 p.prop jl.1) (hα p.1 p.prop jl.2) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      calc
        ‖α p.1 jl.1 * starRingEnd ℂ (α p.1 jl.2) * (p.1 : ℂ) ^ (-s)‖ =
            ‖α p.1 jl.1 * starRingEnd ℂ (α p.1 jl.2)‖ * ‖(p.1 : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p.1 : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
        _ < 1 := by simpa using norm_natCast_cpow_neg_lt_one p.prop hs)
    (lSeriesSummable_rankinLogCoeffAway S α hα hs)
  rw [rankinEulerAway, heq]
  refine tprod_congr fun p ↦ ?_
  by_cases hpS : p.1 ∈ S
  · simp [hpS]
  · rw [ite_eq_right hpS, ite_eq_right hpS, ← Finset.univ_product_univ, Finset.prod_product]

/-- Nonvanishing of `rankinZetaAway S s`. -/
lemma rankinZetaAway_ne_zero (S : Finset ℕ) (s : ℂ) : rankinZetaAway S s ≠ 0 :=
  Complex.exp_ne_zero _

/-- Nonvanishing of `standardEulerAway S α s`. -/
lemma standardEulerAway_ne_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    standardEulerAway S α s ≠ 0 := Complex.exp_ne_zero _

/-- Nonvanishing of `rankinEulerAway S α s`. -/
lemma rankinEulerAway_ne_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (s : ℂ) :
    rankinEulerAway S α s ≠ 0 := Complex.exp_ne_zero _

/-- `jsAuxDirichletSeq` vanishes at `0`. -/
@[scoped simp] lemma jsAuxDirichletSeq_zero {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    jsAuxDirichletSeq S α t 0 = 0 := rfl

/-- `jsAuxDirichletSeq` equals `1` at `1`. -/
@[scoped simp] lemma jsAuxDirichletSeq_one {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) :
    jsAuxDirichletSeq S α t 1 = 1 :=
  dirichletExp_one (jsIsobaricLogCoeff_one S α t)

/-- At any prime `p`, `jsAuxDirichletSeq S α t p = jsIsobaricLogCoeff S α t p`. -/
lemma jsAuxDirichletSeq_prime {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    {p : ℕ} (hp : p.Prime) : jsAuxDirichletSeq S α t p = jsIsobaricLogCoeff S α t p :=
  dirichletExp_prime (jsIsobaricLogCoeff_one S α t) hp

/-- Pointwise nonnegativity `0 ≤ jsAuxDirichletSeq S α t k` for all `k : ℕ`. -/
theorem jsAuxDirichletSeq_nonneg {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ) (k : ℕ) :
    0 ≤ jsAuxDirichletSeq S α t k :=
  dirichletExp_nonneg (jsIsobaricLogCoeff_nonneg S α t) k

/-- Linear comparison `jsIsobaricLogCoeff S α t k ≤ jsAuxDirichletSeq S α t k` for `2 ≤ k`. -/
theorem jsIsobaricLogCoeff_le_jsAuxDirichletSeq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) {k : ℕ} (hk : 2 ≤ k) : jsIsobaricLogCoeff S α t k ≤ jsAuxDirichletSeq S α t k := by
  let b : ArithmeticFunction ℝ := ⟨jsIsobaricLogCoeff S α t, jsIsobaricLogCoeff_zero S α t⟩
  exact apply_le_dirichletExp (b := b) (jsIsobaricLogCoeff_nonneg S α t)
    (jsIsobaricLogCoeff_one S α t) hk

/-- Summability of `LSeries (jsIsobaricLogCoeff S α t) s` on `1 < s.re` under Satake bounds. -/
theorem lSeriesSummable_jsIsobaricLogCoeff {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun k : ℕ ↦ (jsIsobaricLogCoeff S α t k : ℂ)) s := by
  refine lSeriesSummable_of_bounded ((n + 1 : ℝ) ^ 2) (fun k _hk ↦ ?_) hs
  rw [Complex.norm_of_nonneg (jsIsobaricLogCoeff_nonneg S α t k)]
  exact jsIsobaricLogCoeff_le_sq S α t hα k

private lemma term_jsIsobaricLogCoeff_eq_four_sum {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ)
    (t : ℝ) (s : ℂ) (k : ℕ) :
    LSeries.term (fun r : ℕ ↦ (jsIsobaricLogCoeff S α t r : ℂ)) s k =
      LSeries.term (zetaLogCoeffAway S) s k + LSeries.term (rankinLogCoeffAway S α) s k +
        LSeries.term (standardLogCoeffAway S α) (s + Complex.I * (t : ℂ)) k +
        LSeries.term (standardLogCoeffAway S (fun p j ↦ starRingEnd ℂ (α p j)))
          (s - Complex.I * (t : ℂ)) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [LSeries.term_of_ne_zero hk0, LSeries.term_of_ne_zero hk0,
      LSeries.term_of_ne_zero hk0, LSeries.term_of_ne_zero hk0, LSeries.term_of_ne_zero hk0]
    by_cases h : IsPrimePow k ∧ k.minFac ∉ S
    · set p : ℕ := k.minFac
      set m : ℕ := k.factorization p
      have hp : p.Prime := Nat.minFac_prime h.1.ne_one
      have hpc0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hkp : p ^ m = k := h.1.minFac_pow_factorization_eq
      rw [jsIsobaricLogCoeff, zetaLogCoeffAway, rankinLogCoeffAway, standardLogCoeffAway,
        standardLogCoeffAway, ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h,
        ite_eq_left h]
      change (((‖1 + ∑ j : Fin n,
          (α p j * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) ^ m‖ ^ 2 / (m : ℝ) : ℝ) : ℂ)) / (k : ℂ) ^ s =
        (1 / (m : ℂ)) / (k : ℂ) ^ s + (rankinTensorPowerSum (α p) m / (m : ℂ)) / (k : ℂ) ^ s +
          (rankinRootSum (α p) m / (m : ℂ)) / (k : ℂ) ^ (s + Complex.I * (t : ℂ)) +
          (rankinRootSum (fun j ↦ starRingEnd ℂ (α p j)) m / (m : ℂ)) /
            (k : ℂ) ^ (s - Complex.I * (t : ℂ))
      rw [← hkp, div_natCast_pow_cpow_eq hp.pos, div_natCast_pow_cpow_eq hp.pos,
        div_natCast_pow_cpow_eq hp.pos, div_natCast_pow_cpow_eq hp.pos,
        div_natCast_pow_cpow_eq hp.pos]
      set w : ℂ := (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
      have hshift1 :
          ((p : ℂ) ^ (-(s + Complex.I * (t : ℂ)))) ^ m = ((p : ℂ) ^ (-s)) ^ m * w ^ m := by
        rw [neg_add, Complex.cpow_add _ _ hpc0, mul_pow]
      have hshift2 : ((p : ℂ) ^ (-(s - Complex.I * (t : ℂ)))) ^ m =
          ((p : ℂ) ^ (-s)) ^ m * (starRingEnd ℂ w) ^ m := by
        have hsub : -(s - Complex.I * (t : ℂ)) = -s + Complex.I * (t : ℂ) := by ring
        rw [hsub, Complex.cpow_add _ _ hpc0, mul_pow, conj_natCast_cpow_neg_I_mul hp.pos t]
      rw [hshift1, hshift2]
      set z : ℂ := ∑ j : Fin n, (α p j * w) ^ m
      have hz1 : rankinRootSum (α p) m * w ^ m = z := (rankinRootSum_mul_const (α p) w m).symm
      have hz2 : rankinRootSum (fun j ↦ starRingEnd ℂ (α p j)) m * (starRingEnd ℂ w) ^ m =
          starRingEnd ℂ z := by
        rw [rankinRootSum_conj, ← map_pow, ← map_mul, hz1]
      have hiso : 1 + z + starRingEnd ℂ z + rankinTensorPowerSum (α p) m = (‖1 + z‖ ^ 2 : ℂ) :=
        isobaricFourSum_eq_norm_sq (α p) hp.pos t m
      rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, ← hiso]
      set W : ℂ := ((p : ℂ) ^ (-s)) ^ m
      set R : ℂ := rankinTensorPowerSum (α p) m
      calc
        ((1 + z + starRingEnd ℂ z + R) / (m : ℂ)) * W = (1 / (m : ℂ)) * W + (R / (m : ℂ)) * W +
              (z / (m : ℂ)) * W + (starRingEnd ℂ z / (m : ℂ)) * W := by ring
        _ = (1 / (m : ℂ)) * W + (R / (m : ℂ)) * W +
              (rankinRootSum (α p) m / (m : ℂ)) * (W * w ^ m) +
              (rankinRootSum (fun j ↦ starRingEnd ℂ (α p j)) m / (m : ℂ)) *
                (W * (starRingEnd ℂ w) ^ m) := by
          rw [← hz2, ← hz1]
          ring
    · rw [jsIsobaricLogCoeff, ite_eq_right h, zetaLogCoeffAway, ite_eq_right h,
        rankinLogCoeffAway, ite_eq_right h, standardLogCoeffAway, ite_eq_right h,
        standardLogCoeffAway, ite_eq_right h]
      simp

/-- Four-sum logarithmic `LSeries` decomposition on `1 < s.re`. -/
theorem lSeries_jsIsobaricLogCoeff_eq_four_sum {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ ↦ (jsIsobaricLogCoeff S α t k : ℂ)) s =
      LSeries (zetaLogCoeffAway S) s + LSeries (rankinLogCoeffAway S α) s +
        LSeries (standardLogCoeffAway S α) (s + Complex.I * (t : ℂ)) +
        LSeries (standardLogCoeffAway S (fun p j ↦ starRingEnd ℂ (α p j)))
          (s - Complex.I * (t : ℂ)) := by
  have hs_add : 1 < (s + Complex.I * (t : ℂ)).re := by simpa using hs
  have hs_sub : 1 < (s - Complex.I * (t : ℂ)).re := by simpa using hs
  have hα_conj : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖starRingEnd ℂ (α p j)‖ ≤ 1 := by
    intro p hp j
    rw [Complex.norm_conj]
    exact hα p hp j
  have h1 : HasSum (LSeries.term (zetaLogCoeffAway S) s) (LSeries (zetaLogCoeffAway S) s) :=
    (lSeriesSummable_zetaLogCoeffAway S hs).LSeriesHasSum
  have h2 : HasSum (LSeries.term (rankinLogCoeffAway S α) s) (LSeries (rankinLogCoeffAway S α) s) :=
    (lSeriesSummable_rankinLogCoeffAway S α hα hs).LSeriesHasSum
  have h3 : HasSum (LSeries.term (standardLogCoeffAway S α) (s + Complex.I * (t : ℂ)))
      (LSeries (standardLogCoeffAway S α) (s + Complex.I * (t : ℂ))) :=
    (lSeriesSummable_standardLogCoeffAway S α hα hs_add).LSeriesHasSum
  have h4 : HasSum
      (LSeries.term (standardLogCoeffAway S (fun p j ↦ starRingEnd ℂ (α p j)))
        (s - Complex.I * (t : ℂ)))
      (LSeries (standardLogCoeffAway S (fun p j ↦ starRingEnd ℂ (α p j)))
        (s - Complex.I * (t : ℂ))) :=
    (lSeriesSummable_standardLogCoeffAway S (fun p j ↦ starRingEnd ℂ (α p j))
      hα_conj hs_sub).LSeriesHasSum
  have hsum4 := ((HasSum.add h1 h2).add h3).add h4
  rw [LSeries, funext (term_jsIsobaricLogCoeff_eq_four_sum S α t s)]
  exact hsum4.tsum_eq

/-- Summability of `LSeries (jsAuxDirichletSeq S α t) s` on `1 < s.re` under Satake bounds. -/
theorem lSeriesSummable_jsAuxDirichletSeq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s :=
  lSeriesSummable_dirichletExp (jsIsobaricLogCoeff_nonneg S α t)
    (jsIsobaricLogCoeff_one S α t) (lSeriesSummable_jsIsobaricLogCoeff S α t hα hs)

/-- **Four-Factor Jacquet–Shalika Auxiliary Identity on `1 < s.re`**:
`LSeries (jsAuxDirichletSeq S α t) s = ζ^S(s) L^S(s, π × π̃) L^S(s + i t, π) L^S(s - i t, π̃)`. -/
theorem lSeries_jsAuxDirichletSeq_eq_four_euler_prod {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s =
      rankinZetaAway S s * rankinEulerAway S α s *
        standardEulerAway S α (s + Complex.I * (t : ℂ)) *
        standardEulerAway S (fun p j ↦ starRingEnd ℂ (α p j)) (s - Complex.I * (t : ℂ)) := by
  have hexp := lSeries_dirichletExp_eq_exp_lSeries
    (b := ⟨jsIsobaricLogCoeff S α t, jsIsobaricLogCoeff_zero S α t⟩)
    (jsIsobaricLogCoeff_nonneg S α t) (jsIsobaricLogCoeff_one S α t)
    (lSeriesSummable_jsIsobaricLogCoeff S α t hα hs)
  change LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s =
    Complex.exp (LSeries (fun k : ℕ ↦ (jsIsobaricLogCoeff S α t k : ℂ)) s) at hexp
  rw [hexp, lSeries_jsIsobaricLogCoeff_eq_four_sum S α t hα hs,
    Complex.exp_add, Complex.exp_add, Complex.exp_add,
    ← rankinZetaAway_def, ← rankinEulerAway_def, ← standardEulerAway_def, ← standardEulerAway_def]

/-- Real-line lower bound `1 ≤ (LSeries (jsAuxDirichletSeq S α t) σ).re` for `1 < σ`. -/
theorem one_le_re_lSeries_jsAuxDirichletSeq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) (σ : ℝ) (hσ : 1 < σ) :
    1 ≤ (LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) (σ : ℂ)).re :=
  one_le_re_lSeries_dirichletExp (jsIsobaricLogCoeff_nonneg S α t) (jsIsobaricLogCoeff_one S α t)
    σ (lSeriesSummable_jsIsobaricLogCoeff S α t hα (by simpa using hσ))

/-- Real-line norm lower bound `1 ≤ ‖LSeries (jsAuxDirichletSeq S α t) σ‖` for `1 < σ`. -/
theorem one_le_norm_lSeries_jsAuxDirichletSeq {n : ℕ} (S : Finset ℕ) (α : ℕ → Fin n → ℂ) (t : ℝ)
    (hα : ∀ p : ℕ, p.Prime → ∀ j : Fin n, ‖α p j‖ ≤ 1) (σ : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) (σ : ℂ)‖ :=
  one_le_norm_lSeries_dirichletExp (jsIsobaricLogCoeff_nonneg S α t) (jsIsobaricLogCoeff_one S α t)
    σ (lSeriesSummable_jsIsobaricLogCoeff S α t hα (by simpa using hσ))

/-- **Prime-Window Divergence Transfer**: if a truncated prime-power window `1 ≤ m ≤ M`
of `jsIsobaricLogCoeff` diverges at exponent `σ > 0`, then the auxiliary Dirichlet series
`∑_k jsAuxDirichletSeq S α t k * k ^ (-σ)` also diverges. -/
theorem not_summable_jsAuxDirichletSeq_of_prime_window {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (M : ℕ) (_hM : 1 ≤ M) (σ : ℝ) (_hσ : 0 < σ)
    (hdiv : ¬ Summable (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ)
      else ∑ m ∈ Finset.Icc 1 M,
        jsIsobaricLogCoeff S α t (p.1 ^ m) * ((p.1 : ℝ) ^ (-(m : ℝ) * σ)))) :
    ¬ Summable (fun k : ℕ ↦ jsAuxDirichletSeq S α t k * (k : ℝ) ^ (-σ)) := by
  intro hsum
  apply hdiv
  have hrewrite : (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ) else ∑ m ∈ Finset.Icc 1 M,
          jsIsobaricLogCoeff S α t (p.1 ^ m) * ((p.1 : ℝ) ^ (-(m : ℝ) * σ))) =
      fun p : Nat.Primes ↦ ∑ m ∈ Finset.Icc 1 M, (if p.1 ∈ S then (0 : ℝ) else
          jsIsobaricLogCoeff S α t (p.1 ^ m) * ((p.1 : ℝ) ^ (-(m : ℝ) * σ))) := by
    ext p
    split_ifs
    · simp
    · rfl
  rw [hrewrite]
  refine summable_sum fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hinj : Function.Injective (fun p : Nat.Primes ↦ p.1 ^ m) := fun _ _ hpq ↦
    Subtype.ext (Nat.pow_left_injective (Nat.one_le_iff_ne_zero.mp hm1) hpq)
  refine Summable.of_nonneg_of_le ?_ ?_ (hsum.comp_injective hinj)
  · intro p
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (jsIsobaricLogCoeff_nonneg S α t (p.1 ^ m))
        (Real.rpow_nonneg (Nat.cast_nonneg p.1) _)
  · intro p
    have hrpow_nonneg : 0 ≤ ((p.1 ^ m : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    split_ifs
    · exact mul_nonneg (jsAuxDirichletSeq_nonneg S α t (p.1 ^ m)) hrpow_nonneg
    · have hpm2 : 2 ≤ p.1 ^ m := by
        calc
          2 ≤ p.1 ^ 1 := by simpa using p.prop.two_le
          _ ≤ p.1 ^ m := Nat.pow_le_pow_right p.prop.pos hm1
      have hrpow_eq : (p.1 : ℝ) ^ (-(m : ℝ) * σ) = ((p.1 ^ m : ℕ) : ℝ) ^ (-σ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p.1)]
        congr 1
        ring
      rw [hrpow_eq]
      exact mul_le_mul_of_nonneg_right
        (jsIsobaricLogCoeff_le_jsAuxDirichletSeq S α t hpm2) hrpow_nonneg

/-- `LSeriesSummable` form of prime-window divergence transfer on `s.re = σ > 0`. -/
theorem not_lSeriesSummable_jsAuxDirichletSeq_of_prime_window {n : ℕ} (S : Finset ℕ)
    (α : ℕ → Fin n → ℂ) (t : ℝ) (M : ℕ) (hM : 1 ≤ M) (σ : ℝ) (hσ : 0 < σ)
    (s : ℂ) (hs : s.re = σ)
    (hdiv : ¬ Summable (fun p : Nat.Primes ↦ if p.1 ∈ S then (0 : ℝ)
      else ∑ m ∈ Finset.Icc 1 M,
        jsIsobaricLogCoeff S α t (p.1 ^ m) * ((p.1 : ℝ) ^ (-(m : ℝ) * σ)))) :
    ¬ LSeriesSummable (fun k : ℕ ↦ (jsAuxDirichletSeq S α t k : ℂ)) s := by
  intro hLs
  apply not_summable_jsAuxDirichletSeq_of_prime_window S α t M hM σ hσ hdiv
  have hnorm := hLs.norm
  have hcongr : (fun k : ℕ ↦ ‖LSeries.term (fun r : ℕ ↦ (jsAuxDirichletSeq S α t r : ℂ)) s k‖) =
        fun k : ℕ ↦ jsAuxDirichletSeq S α t k * (k : ℝ) ^ (-σ) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [jsAuxDirichletSeq_zero]
    · rw [LSeries.norm_term_eq, ite_eq_right hk, hs,
        Complex.norm_of_nonneg (jsAuxDirichletSeq_nonneg S α t k),
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg k)]
  rwa [hcongr] at hnorm

/-! ### Section 4: Concrete Higher-Rank Satake Witnesses and Sharpness -/

/-- Rank-`2` unitary Satake family `α₂(p) = (i, -i)`. -/
def unitaryPairSatake : ℕ → Fin 2 → ℂ := fun _ ↦ ![Complex.I, -Complex.I]

/-- Unfolding formula for `unitaryPairSatake`. -/
lemma unitaryPairSatake_def (p : ℕ) : unitaryPairSatake p = ![Complex.I, -Complex.I] := rfl

/-- Every coordinate of `unitaryPairSatake` has norm `1`. -/
lemma norm_unitaryPairSatake_eq_one (p : ℕ) (j : Fin 2) : ‖unitaryPairSatake p j‖ = 1 := by
  fin_cases j
  · simp [unitaryPairSatake]
  · simp [unitaryPairSatake]

/-- Bound `‖unitaryPairSatake p j‖ ≤ 1` for all `p` and `j`. -/
lemma norm_unitaryPairSatake_le_one (p : ℕ) (j : Fin 2) : ‖unitaryPairSatake p j‖ ≤ 1 :=
  (norm_unitaryPairSatake_eq_one p j).le

/-- At `m = 1` and `t = 0`, `jsIsobaricLogCoeff ∅ unitaryPairSatake 0 (p ^ 1) = 1`. -/
theorem jsIsobaricLogCoeff_unitaryPairSatake_prime {p : ℕ} (hp : p.Prime) :
    jsIsobaricLogCoeff ∅ unitaryPairSatake 0 (p ^ 1) = 1 := by
  rw [jsIsobaricLogCoeff_prime_pow ∅ unitaryPairSatake 0 hp (Finset.notMem_empty p) le_rfl,
    Fin.sum_univ_two]
  simp [unitaryPairSatake]

/-- At `m = 2` and `t = 0`, `jsIsobaricLogCoeff ∅ unitaryPairSatake 0 (p ^ 2) = 1 / 2`. -/
theorem jsIsobaricLogCoeff_unitaryPairSatake_prime_sq {p : ℕ} (hp : p.Prime) :
    jsIsobaricLogCoeff ∅ unitaryPairSatake 0 (p ^ 2) = 1 / 2 := by
  rw [jsIsobaricLogCoeff_prime_pow ∅ unitaryPairSatake 0 hp (Finset.notMem_empty p) (by norm_num),
    Fin.sum_univ_two]
  simp only [Complex.ofReal_zero]
  have hsum : (1 : ℂ) + ((unitaryPairSatake p 0 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 2 +
      (unitaryPairSatake p 1 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 2) = -1 := by
    simp [unitaryPairSatake]
  rw [hsum]
  norm_num

/-- At every prime `p`, `1 ≤ jsAuxDirichletSeq ∅ unitaryPairSatake 0 p`. -/
theorem one_le_jsAuxDirichletSeq_unitaryPairSatake_prime {p : ℕ} (hp : p.Prime) :
    1 ≤ jsAuxDirichletSeq ∅ unitaryPairSatake 0 p := by
  rw [jsAuxDirichletSeq_prime ∅ unitaryPairSatake 0 hp, ← pow_one p,
    jsIsobaricLogCoeff_unitaryPairSatake_prime hp]

/-- Lower bound `1 ≤ ‖LSeries (jsAuxDirichletSeq ∅ unitaryPairSatake 0) 2‖`. -/
theorem one_le_norm_lSeries_unitaryPairSatake_two :
    1 ≤ ‖LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq ∅ unitaryPairSatake 0 k : ℂ)) 2‖ := by
  simpa using one_le_norm_lSeries_jsAuxDirichletSeq ∅ unitaryPairSatake 0
    (fun p _hp j ↦ norm_unitaryPairSatake_le_one p j) 2 (by norm_num)

/-- Rank-`3` non-self-dual Satake family `α₃(p) = (1, i, 0)`. -/
def asymmetricTripleSatake : ℕ → Fin 3 → ℂ := fun _ ↦ ![1, Complex.I, 0]

/-- Unfolding formula for `asymmetricTripleSatake`. -/
lemma asymmetricTripleSatake_def (p : ℕ) : asymmetricTripleSatake p = ![1, Complex.I, 0] := rfl

/-- Every coordinate of `asymmetricTripleSatake` has norm at most `1`. -/
lemma norm_asymmetricTripleSatake_le_one (p : ℕ) (j : Fin 3) :
    ‖asymmetricTripleSatake p j‖ ≤ 1 := by
  fin_cases j
  · simp [asymmetricTripleSatake]
  · simp [asymmetricTripleSatake]
  · simp [asymmetricTripleSatake]

/-- Non-self-duality of `asymmetricTripleSatake`: trace `1 + i` differs from `1 - i`. -/
theorem rankinRootSum_asymmetricTripleSatake_ne_conj (p : ℕ) :
    rankinRootSum (asymmetricTripleSatake p) 1 ≠
      starRingEnd ℂ (rankinRootSum (asymmetricTripleSatake p) 1) := by
  intro heq
  have him := congrArg Complex.im heq
  rw [rankinRootSum, Fin.sum_univ_three] at him
  simp [asymmetricTripleSatake] at him
  linarith

/-- At every prime `p`, `jsIsobaricLogCoeff ∅ asymmetricTripleSatake 0 p = 5`. -/
theorem jsIsobaricLogCoeff_asymmetricTripleSatake_prime {p : ℕ} (hp : p.Prime) :
    jsIsobaricLogCoeff ∅ asymmetricTripleSatake 0 p = 5 := by
  rw [← pow_one p,
    jsIsobaricLogCoeff_prime_pow ∅ asymmetricTripleSatake 0 hp (Finset.notMem_empty p) le_rfl,
    Fin.sum_univ_three]
  simp only [Complex.ofReal_zero]
  have hval : (1 : ℂ) + ((asymmetricTripleSatake p 0 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 1 +
      (asymmetricTripleSatake p 1 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 1 +
      (asymmetricTripleSatake p 2 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 1) = 2 + Complex.I := by
    simp [asymmetricTripleSatake]
    ring
  rw [hval, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  norm_num

/-- Strictly positive auxiliary Dirichlet coefficient at every prime `p` for `α₃`. -/
theorem jsAuxDirichletSeq_asymmetricTripleSatake_prime_pos {p : ℕ} (hp : p.Prime) :
    0 < jsAuxDirichletSeq ∅ asymmetricTripleSatake 0 p := by
  rw [jsAuxDirichletSeq_prime ∅ asymmetricTripleSatake 0 hp,
    jsIsobaricLogCoeff_asymmetricTripleSatake_prime hp]
  norm_num

/-- Strictly positive auxiliary Dirichlet coefficient at every prime square `p ^ 2` for `α₃`. -/
theorem jsAuxDirichletSeq_asymmetricTripleSatake_prime_sq_pos {p : ℕ} (hp : p.Prime) :
    0 < jsAuxDirichletSeq ∅ asymmetricTripleSatake 0 (p ^ 2) := by
  have hp2 : 2 ≤ p ^ 2 := by
    calc
      2 ≤ p ^ 1 := by simpa using hp.two_le
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by norm_num)
  have hle := jsIsobaricLogCoeff_le_jsAuxDirichletSeq ∅ asymmetricTripleSatake 0 hp2
  have hlog : jsIsobaricLogCoeff ∅ asymmetricTripleSatake 0 (p ^ 2) = 1 / 2 := by
    rw [jsIsobaricLogCoeff_prime_pow ∅ asymmetricTripleSatake 0 hp
      (Finset.notMem_empty p) (by norm_num), Fin.sum_univ_three]
    simp only [Complex.ofReal_zero]
    have hval : (1 : ℂ) + ((asymmetricTripleSatake p 0 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 2 +
        (asymmetricTripleSatake p 1 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 2 +
        (asymmetricTripleSatake p 2 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 2) = 1 := by
      simp [asymmetricTripleSatake]
    rw [hval]
    norm_num
  linarith

/-- Summability of `LSeries (jsAuxDirichletSeq ∅ asymmetricTripleSatake 0) 2`. -/
theorem lSeriesSummable_asymmetricTripleSatake_two :
    LSeriesSummable (fun k : ℕ ↦ (jsAuxDirichletSeq ∅ asymmetricTripleSatake 0 k : ℂ)) 2 :=
  lSeriesSummable_jsAuxDirichletSeq ∅ asymmetricTripleSatake 0
    (fun p _hp j ↦ norm_asymmetricTripleSatake_le_one p j) (by norm_num)

/-- Norm lower bound `1 ≤ ‖LSeries (jsAuxDirichletSeq ∅ asymmetricTripleSatake 0) 2‖`. -/
theorem one_le_norm_lSeries_asymmetricTripleSatake_two :
    1 ≤ ‖LSeries (fun k : ℕ ↦ (jsAuxDirichletSeq ∅ asymmetricTripleSatake 0 k : ℂ)) 2‖ := by
  simpa using one_le_norm_lSeries_jsAuxDirichletSeq ∅ asymmetricTripleSatake 0
    (fun p _hp j ↦ norm_asymmetricTripleSatake_le_one p j) 2 (by norm_num)

/-- Truncated Rankin–Selberg-free linear term `1 + 2 Re(z)`. -/
def truncatedLinearIsobaric (z : ℂ) : ℝ := 1 + 2 * z.re

/-- Unfolding formula for `truncatedLinearIsobaric`. -/
lemma truncatedLinearIsobaric_def (z : ℂ) : truncatedLinearIsobaric z = 1 + 2 * z.re := rfl

/-- `truncatedLinearIsobaric z` equals `Re(1 + z + z̄)`. -/
lemma truncatedLinearIsobaric_eq_re (z : ℂ) :
    truncatedLinearIsobaric z = (1 + z + starRingEnd ℂ z).re := by
  simp [truncatedLinearIsobaric]
  ring

/-- At `z = -2`, the Rankin–Selberg-free combination equals `-3`. -/
theorem truncatedLinearIsobaric_neg_two_eq : truncatedLinearIsobaric (-2 : ℂ) = -3 := by
  simp [truncatedLinearIsobaric]
  norm_num

/-- Strict negativity `1 + 2 Re(-2) < 0` when omitting the Rankin–Selberg term. -/
theorem truncatedLinearIsobaric_neg_two_lt_zero : truncatedLinearIsobaric (-2 : ℂ) < 0 := by
  rw [truncatedLinearIsobaric_neg_two_eq]
  norm_num

/-- Rank-`2` negative unitary Satake family `![-1, -1]` witnessing sharpness. -/
def negPairSatake : ℕ → Fin 2 → ℂ := fun _ ↦ ![-1, -1]

/-- Unfolding formula for `negPairSatake`. -/
lemma negPairSatake_def (p : ℕ) : negPairSatake p = ![-1, -1] := rfl

/-- Every coordinate of `negPairSatake` is unitary (`‖negPairSatake p j‖ = 1`). -/
lemma norm_negPairSatake_eq_one (p : ℕ) (j : Fin 2) : ‖negPairSatake p j‖ = 1 := by
  fin_cases j
  · simp [negPairSatake]
  · simp [negPairSatake]

/-- At `m = 1`, the local trace of `negPairSatake` equals `-2`. -/
lemma rankinRootSum_negPairSatake_one (p : ℕ) : rankinRootSum (negPairSatake p) 1 = -2 := by
  rw [rankinRootSum, Fin.sum_univ_two]
  simp [negPairSatake]
  norm_num

/-- **Rankin–Selberg Sharpness Counterexample (`n = 2`)**: for `α_p = (-1, -1)` at `t = 0` and
`m = 1`, `1 + 2 Re(z) = -3 < 0`, proving `L(s, π × π̃)` is indispensable for positivity. -/
theorem truncatedLinearIsobaric_negPairSatake_lt_zero (p : ℕ) :
    truncatedLinearIsobaric (rankinRootSum (negPairSatake p) 1) < 0 := by
  rw [rankinRootSum_negPairSatake_one]
  exact truncatedLinearIsobaric_neg_two_lt_zero

/-- Restoring the Rankin–Selberg term `|-2| ^ 2 = 4` turns `-3` into `+1 > 0`. -/
theorem jsIsobaricLogCoeff_negPairSatake_prime {p : ℕ} (hp : p.Prime) :
    jsIsobaricLogCoeff ∅ negPairSatake 0 p = 1 := by
  rw [← pow_one p,
    jsIsobaricLogCoeff_prime_pow ∅ negPairSatake 0 hp (Finset.notMem_empty p) le_rfl,
    Fin.sum_univ_two]
  simp only [Complex.ofReal_zero]
  have hval : (1 : ℂ) + ((negPairSatake p 0 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 1 +
      (negPairSatake p 1 * (p : ℂ) ^ (-(Complex.I * (0 : ℂ)))) ^ 1) = -1 := by
    simp [negPairSatake]
  rw [hval]
  norm_num

end Automorphic.EdgeLineNonvanishing
