module

public import PaperLib.NumberTheory.JensenPolynomial.AppellHermite
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Appell--Hermite Scaling Limits and Eventual Hyperbolicity of Jensen Polynomials

This module proves the general Appell scaling limit, the Gaussian log-ratio Hermite limit (in both
higher-cumulant and pure quadratic forms), and the resulting eventual hyperbolicity criterion for
Jensen polynomials:

1. **General Appell Scaling Limit (`tendstoUniformlyOn_renormalizedJensenPoly_appell`)**:
   Whenever $\frac{\alpha(n+j)}{\alpha(n)} E(n)^{-j} = \sum_{i=0}^d C_i(n) \delta(n)^i j^i +
   o(\delta(n)^d)$ with $\delta(n) \to 0$ and $C_i(n) \to c_i$, the renormalized Jensen polynomials
   converge coefficientwise and uniformly on compact subsets of $\mathbb{R}$ to $H_{F, d}(X)$.
2. **Gaussian Log-Ratio Hermite Limit and Eventual Hyperbolicity
   (`tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite_of_log_shift`,
   `tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite`,
   `eventually_isHyperbolic_jensenPoly`)**:
   Proved both in the generalized higher-cumulant form
   $\log(\alpha(n+j)/\alpha(n)) = A(n) j - \delta(n)^2 j^2 + \sum_{i=3}^d g_i(n) j^i +
   o(\delta(n)^d)$ with $g_i(n) = o(\delta(n)^i)$ and in the pure quadratic $g_i \equiv 0$
   specialization.

## Main declarations

- `Polynomial.coeff_renormalizedJensenPoly`
- `Polynomial.tendsto_coeff_renormalizedJensenPoly_appell`,
  `Polynomial.tendstoUniformlyOn_renormalizedJensenPoly_appell`
- `Polynomial.tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift`,
  `Polynomial.tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite_of_log_shift`,
  `Polynomial.tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite`
- `Polynomial.eventually_isHyperbolic_jensenPoly_of_log_shift`,
  `Polynomial.eventually_isHyperbolic_jensenPoly`
-/

@[expose] public section

open Asymptotics Filter Finset Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Coefficient Expansion of Renormalized Jensen Polynomials and Appell Scaling Limit -/

/-- Exact finite-difference coefficient formula for `renormalizedJensenPoly`:
for $k \le d$, $E(n) \ne 0$, and $\alpha(n) \ne 0$,
$$[X^k]\,\widehat{J}_\alpha^{d, n}(X) = \binom{d}{k}\, \delta(n)^{k - d}
  \sum_{r=0}^{d - k} (-1)^r \binom{d - k}{r} \frac{\alpha(n + k + r)}{\alpha(n)\, E(n)^{k + r}}.$$
-/
theorem coeff_renormalizedJensenPoly {α E δ : ℕ → ℝ} {d n k : ℕ}
    (hE : E n ≠ 0) (hδ : δ n ≠ 0) (hk : k ≤ d) :
    (renormalizedJensenPoly α E δ d n).coeff k =
      (d.choose k : ℝ) * (δ n) ^ ((k : ℤ) - (d : ℤ)) *
        ∑ r ∈ Finset.range (d - k + 1),
          (-1 : ℝ) ^ r * ((d - k).choose r : ℝ) *
            (α (n + k + r) / (α n * (E n) ^ (k + r))) := by
  by_cases hα0 : α n = 0
  · simp [renormalizedJensenPoly_def, hα0]
  -- Now `α n ≠ 0`, `E n ≠ 0`, and `δ n ≠ 0`.
  rw [renormalizedJensenPoly_def, coeff_C_mul, jensenPoly_def, sum_comp, finsetSum_coeff]
  -- Expand `(monomial j c).comp (C a * X - C b)` using binomial theorem!
  have hterm : ∀ j ∈ Finset.range (d + 1),
      ((monomial j ((d.choose j : ℝ) * α (n + j))).comp
        (C (δ n / E n) * X - C (1 / E n))).coeff k =
        if k ≤ j then
          (d.choose k : ℝ) * ((d - k).choose (j - k) : ℝ) * α (n + j) *
            (δ n) ^ k * (-1 : ℝ) ^ (j - k) / (E n) ^ j
        else 0 := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [monomial_comp, coeff_C_mul]
    -- Compute `((C a * X - C b) ^ j).coeff k` via `sub_eq_add_neg` and `add_pow`.
    have hpow : ((C (δ n / E n) * X - C (1 / E n)) ^ j).coeff k =
        if k ≤ j then (j.choose k : ℝ) * (δ n / E n) ^ k * (-1 / E n) ^ (j - k) else 0 := by
      have hrew : C (δ n / E n) * X - C (1 / E n) =
          C (δ n / E n) * X + C (-1 / E n) := by
        rw [sub_eq_add_neg, ← C_neg]
        congr 2; ring
      have hsummand : ∀ m : ℕ,
          ((C (δ n / E n) * X) ^ m * C (-1 / E n) ^ (j - m) * (j.choose m : ℝ[X])).coeff k =
            if k = m then (j.choose m : ℝ) * (δ n / E n) ^ m * (-1 / E n) ^ (j - m) else 0 := by
        intro m
        have hpoly : (C (δ n / E n) * X) ^ m * C (-1 / E n) ^ (j - m) * (j.choose m : ℝ[X]) =
            C ((j.choose m : ℝ) * (δ n / E n) ^ m * (-1 / E n) ^ (j - m)) * X ^ m := by
          rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
          calc
            C ((δ n / E n) ^ m) * X ^ m * C ((-1 / E n) ^ (j - m)) * C (j.choose m : ℝ)
              = C (j.choose m : ℝ) * C ((δ n / E n) ^ m) * C ((-1 / E n) ^ (j - m)) * X ^ m := by
                  ring
            _ = C ((j.choose m : ℝ) * (δ n / E n) ^ m * (-1 / E n) ^ (j - m)) * X ^ m := by
                  rw [← C_mul, ← C_mul]
        rw [hpoly, coeff_C_mul, coeff_X_pow]
        split_ifs <;> ring
      rw [hrew, add_pow, finsetSum_coeff]
      simp only [hsummand]
      split_ifs with hkj
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; exact ite_eq_right_iff.mpr fun hkm ↦ False.elim (hmk hkm.symm)
        · intro hk_not; exact False.elim (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)))
      · refine Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun hkm ↦ ?_
        have := Finset.mem_range.mp hm
        omega
    rw [hpow]
    split_ifs with hkj
    · -- Binomial identity: `choose d j * choose j k = choose d k * choose (d - k) (j - k)`.
      have hbin_nat : d.choose j * j.choose k = d.choose k * (d - k).choose (j - k) :=
        Nat.choose_mul hkj
      have hbin_R : (d.choose j : ℝ) * (j.choose k : ℝ) =
          (d.choose k : ℝ) * ((d - k).choose (j - k) : ℝ) := by exact_mod_cast hbin_nat
      have hE_split : (E n) ^ j = (E n) ^ k * (E n) ^ (j - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkj]
      rw [div_pow, div_pow, hE_split]
      calc
        (d.choose j : ℝ) * α (n + j) *
            ((j.choose k : ℝ) * ((δ n) ^ k / (E n) ^ k) * ((-1 : ℝ) ^ (j - k) / (E n) ^ (j - k)))
          = ((d.choose j : ℝ) * (j.choose k : ℝ)) * α (n + j) *
              (δ n) ^ k * (-1 : ℝ) ^ (j - k) / ((E n) ^ k * (E n) ^ (j - k)) := by
              field_simp [hE]
        _ = (d.choose k : ℝ) * ((d - k).choose (j - k) : ℝ) * α (n + j) *
              (δ n) ^ k * (-1 : ℝ) ^ (j - k) / ((E n) ^ k * (E n) ^ (j - k)) := by
              rw [hbin_R]
    · ring
  rw [Finset.sum_congr rfl hterm]
  -- Reindex `j ∈ range (d + 1)` with `k ≤ j` to `r = j - k ∈ range (d - k + 1)`!
  have hsum_shift : (∑ j ∈ Finset.range (d + 1),
      if k ≤ j then
        (d.choose k : ℝ) * ((d - k).choose (j - k) : ℝ) * α (n + j) *
          (δ n) ^ k * (-1 : ℝ) ^ (j - k) / (E n) ^ j
      else 0) =
      ∑ r ∈ Finset.range (d - k + 1),
        (d.choose k : ℝ) * ((d - k).choose r : ℝ) * α (n + (k + r)) *
          (δ n) ^ k * (-1 : ℝ) ^ r / (E n) ^ (k + r) := by
    have hsplit : d + 1 = k + (d - k + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hleft : (∑ j ∈ Finset.range k,
        if k ≤ j then
          (d.choose k : ℝ) * ((d - k).choose (j - k) : ℝ) * α (n + j) *
            (δ n) ^ k * (-1 : ℝ) ^ (j - k) / (E n) ^ j
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun hkj ↦ ?_
      have := Finset.mem_range.mp hj
      omega
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hkr : k ≤ k + r := Nat.le_add_right k r
    simp [hkr]
  rw [hsum_shift]
  have hzpow : (δ n) ^ (- (d : ℤ)) * (δ n) ^ k = (δ n) ^ ((k : ℤ) - (d : ℤ)) := by
    rw [← zpow_natCast (δ n) k, ← zpow_add₀ hδ]
    congr 1; omega
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show n + (k + r) = n + k + r by omega]
  calc
    (δ n) ^ (- (d : ℤ)) / α n *
        ((d.choose k : ℝ) * ((d - k).choose r : ℝ) * α (n + k + r) *
          (δ n) ^ k * (-1 : ℝ) ^ r / (E n) ^ (k + r))
      = (d.choose k : ℝ) * ((δ n) ^ (- (d : ℤ)) * (δ n) ^ k) *
          ((-1 : ℝ) ^ r * ((d - k).choose r : ℝ) *
            (α (n + k + r) / (α n * (E n) ^ (k + r)))) := by
          field_simp [hα0, hE]
    _ = (d.choose k : ℝ) * (δ n) ^ ((k : ℤ) - (d : ℤ)) *
          ((-1 : ℝ) ^ r * ((d - k).choose r : ℝ) *
            (α (n + k + r) / (α n * (E n) ^ (k + r)))) := by rw [hzpow]

private lemma tendsto_finset_sum_complex {ι : Type*} {l : Filter ι} (m : ℕ)
    {f : ℕ → ι → ℂ} {g : ℕ → ℂ}
    (hf : ∀ i < m, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range m, f i n) l (𝓝 (∑ i ∈ Finset.range m, g i)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self m))

private lemma coeff_renormalizedJensenPoly_eventuallyEq_appell
    {α E δ : ℕ → ℝ} {d k : ℕ} (hkd : k ≤ d) {Cseq : ℕ → ℕ → ℂ}
    (hα : ∀ᶠ n in atTop, α n ≠ 0)
    (hE : ∀ᶠ n in atTop, 0 < E n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n) :
    let rem : ℕ → ℕ → ℂ := fun j n ↦
      ((α (n + j) / (α n * (E n) ^ j) : ℝ) : ℂ) -
        ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i
    (fun n ↦ (((renormalizedJensenPoly α E δ d n).coeff k : ℝ) : ℂ)) =ᶠ[atTop]
      fun n ↦ (d.choose k : ℂ) *
        ((∑ i ∈ Finset.range (d + 1),
            Cseq i n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ i *
              ∑ r ∈ Finset.range (d - k + 1),
                (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i) +
          ∑ r ∈ Finset.range (d - k + 1),
            (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) *
              (rem (k + r) n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ))) := by
  intro rem
  filter_upwards [hα, hE, hδ_pos] with n _hαn hEn hδn
  rw [coeff_renormalizedJensenPoly hEn.ne' hδn.ne' hkd]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast]
  have hinner : ∀ r ∈ Finset.range (d - k + 1),
      ((α (n + k + r) / (α n * (E n) ^ (k + r)) : ℝ) : ℂ) =
        (∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * ((k + r : ℕ) : ℂ) ^ i) +
          rem (k + r) n := by
    intro r _; dsimp only [rem]; rw [show n + (k + r) = n + k + r by omega]; ring
  have h1 : (∑ r ∈ Finset.range (d - k + 1),
      (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) *
        ((α (n + k + r) / (α n * (E n) ^ (k + r)) : ℝ) : ℂ)) =
      (∑ r ∈ Finset.range (d - k + 1),
        ∑ i ∈ Finset.range (d + 1),
          Cseq i n * (δ n : ℂ) ^ i *
            ((-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i)) +
      ∑ r ∈ Finset.range (d - k + 1),
        (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * rem (k + r) n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hinner r hr, mul_add, Finset.mul_sum]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hswap : (∑ r ∈ Finset.range (d - k + 1),
      ∑ i ∈ Finset.range (d + 1),
        Cseq i n * (δ n : ℂ) ^ i *
          ((-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i)) =
      ∑ i ∈ Finset.range (d + 1),
        Cseq i n * (δ n : ℂ) ^ i *
          ∑ r ∈ Finset.range (d - k + 1),
            (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, hswap]
  have hmul_add : (d.choose k : ℂ) * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) *
      ((∑ i ∈ Finset.range (d + 1),
          Cseq i n * (δ n : ℂ) ^ i *
            ∑ r ∈ Finset.range (d - k + 1),
              (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i) +
        ∑ r ∈ Finset.range (d - k + 1),
          (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * rem (k + r) n) =
      (d.choose k : ℂ) *
        ((((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) *
          (∑ i ∈ Finset.range (d + 1),
            Cseq i n * (δ n : ℂ) ^ i *
              ∑ r ∈ Finset.range (d - k + 1),
                (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i) +
        (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) *
          ∑ r ∈ Finset.range (d - k + 1),
            (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * rem (k + r) n) := by ring
  rw [hmul_add]
  congr 1; congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- **General Appell Scaling Limit (Coefficient Form)**:
Let $\alpha : \mathbb{N} \to \mathbb{R}$, let $E, \delta : \mathbb{N} \to \mathbb{R}$ be eventually
positive sequences with $\delta(n) \to 0$, let $F(t) = \sum_{i \ge 0} c_i t^i \in
\mathbb{C}\llbracket t \rrbracket$, and suppose that for fixed $d \ge 1$ there exist sequences
$C_0, \dots, C_d : \mathbb{N} \to \mathbb{C}$ with $\lim_{n \to \infty} C_i(n) = c_i$ such that for
every $0 \le j \le d$,
$$\frac{\alpha(n + j)}{\alpha(n)}\,E(n)^{-j} - \sum_{i=0}^d C_i(n)\,\delta(n)^i j^i
  = o\bigl(\delta(n)^d\bigr) \qquad (n \to \infty).$$
Then for every $k$, the $k$-th coefficient of $\widehat{J}_\alpha^{d, n}(X)$ converges to
$[X^k] H_{F, d}(X)$. -/
theorem tendsto_coeff_renormalizedJensenPoly_appell
    {α E δ : ℕ → ℝ} {F : PowerSeries ℂ} {d : ℕ}
    {Cseq : ℕ → ℕ → ℂ}
    (hα : ∀ᶠ n in atTop, α n ≠ 0)
    (hE : ∀ᶠ n in atTop, 0 < E n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hC : ∀ i ≤ d, Tendsto (Cseq i) atTop (𝓝 (PowerSeries.coeff i F)))
    (hasymp : ∀ j ≤ d,
      (fun n ↦ ((α (n + j) / (α n * (E n) ^ j) : ℝ) : ℂ) -
        ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i)
        =o[atTop] (fun n ↦ (δ n : ℂ) ^ d)) :
    ∀ k : ℕ,
      Tendsto (fun n ↦ (((renormalizedJensenPoly α E δ d n).coeff k : ℝ) : ℂ))
        atTop (𝓝 ((appellJensenPoly F d).coeff k)) := by
  intro k
  by_cases hkd : k ≤ d
  · let rem : ℕ → ℕ → ℂ := fun j n ↦
      ((α (n + j) / (α n * (E n) ^ j) : ℝ) : ℂ) -
        ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i
    have hrem_div : ∀ j ≤ d,
        Tendsto (fun n ↦ rem j n * ((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ)) atTop (𝓝 0) := by
      intro j hj
      have ho := (hasymp j hj).tendsto_div_nhds_zero
      have hδk : Tendsto (fun n ↦ ((δ n : ℂ) ^ k)) atTop (𝓝 ((0 : ℂ) ^ k)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim).pow k
      have hprod := ho.mul hδk
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hδ_pos] with n hn
      have hnC : (δ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hzpow : (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) =
          (δ n : ℂ) ^ k / (δ n : ℂ) ^ d := by
        rw [sub_eq_add_neg, zpow_add₀ hn.ne', zpow_natCast, zpow_neg, zpow_natCast]
        push_cast; ring
      dsimp only [rem]; rw [hzpow]; field_simp [hnC]
    have hev_eq := coeff_renormalizedJensenPoly_eventuallyEq_appell hkd (Cseq := Cseq) hα hE hδ_pos
    refine Tendsto.congr' hev_eq.symm ?_
    -- Evaluate limit of each `i` term:
    let lim_i : ℕ → ℂ := fun i ↦
      if i = d - k then
        PowerSeries.coeff (d - k) F * (-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ)
      else 0
    have hmain : Tendsto (fun n ↦ ∑ i ∈ Finset.range (d + 1),
        Cseq i n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ i *
          ∑ r ∈ Finset.range (d - k + 1),
            (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i)
        atTop (𝓝 (∑ i ∈ Finset.range (d + 1), lim_i i)) := by
      refine tendsto_finset_sum_complex (d + 1) fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp hi
      rcases lt_trichotomy i (d - k) with hlt | rfl | hgt
      · have hzero := sum_alternating_choose_add_pow_eq_zero (R := ℂ) k hlt
        simp only [lim_i, hlt.ne, ↓reduceIte, hzero, mul_zero]
        exact tendsto_const_nhds
      · simp only [lim_i, ↓reduceIte, sum_alternating_choose_add_pow_self (R := ℂ) k (d - k)]
        have hev_one : (fun n ↦ Cseq (d - k) n *
            (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ (d - k) *
            ((-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ))) =ᶠ[atTop]
            fun n ↦ Cseq (d - k) n * ((-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ)) := by
          filter_upwards [hδ_pos] with n hn
          have hnC : (δ n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
          have h1 : (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ (d - k) = 1 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← zpow_natCast (δ n) (d - k),
              ← zpow_add₀ hn.ne', show (k : ℤ) - (d : ℤ) + ((d - k : ℕ) : ℤ) = 0 by omega,
              zpow_zero, Complex.ofReal_one]
          calc
            Cseq (d - k) n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) *
                (δ n : ℂ) ^ (d - k) * ((-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ))
              = Cseq (d - k) n *
                  ((((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ (d - k)) *
                  ((-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ)) := by ring
            _ = Cseq (d - k) n * ((-1 : ℂ) ^ (d - k) * ((d - k).factorial : ℂ)) := by
                rw [h1, mul_one]
        refine Tendsto.congr' hev_one.symm ?_
        simpa [mul_assoc] using (hC (d - k) (Nat.sub_le d k)).mul_const _
      · -- `i > d - k`: `δ^(k - d + i) = δ^(i - (d - k)) → 0` since `1 ≤ i - (d - k)`!
        simp only [lim_i, hgt.ne', ↓reduceIte]
        set e : ℕ := i - (d - k)
        have he_pos : 1 ≤ e := by omega
        have hev_pow : (fun n ↦ Cseq i n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) *
            (δ n : ℂ) ^ i *
            ∑ r ∈ Finset.range (d - k + 1),
              (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i) =ᶠ[atTop]
            fun n ↦ Cseq i n * (δ n : ℂ) ^ e *
              ∑ r ∈ Finset.range (d - k + 1),
                (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i := by
          filter_upwards [hδ_pos] with n hn
          have h1 : (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ) * (δ n : ℂ) ^ i =
              (δ n : ℂ) ^ e := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← zpow_natCast (δ n) i,
              ← zpow_add₀ hn.ne', show (k : ℤ) - (d : ℤ) + (i : ℤ) = (e : ℤ) by omega,
              zpow_natCast, Complex.ofReal_pow]
          rw [mul_assoc (Cseq i n), h1]
        refine Tendsto.congr' hev_pow.symm ?_
        have hδe : Tendsto (fun n ↦ (δ n : ℂ) ^ e) atTop (𝓝 0) := by
          have h0 : (0 : ℂ) ^ e = 0 := zero_pow (by omega)
          rw [← h0]
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hδ_lim).pow e
        have hlim0 := ((hC i hid).mul hδe).mul_const
          (∑ r ∈ Finset.range (d - k + 1),
            (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) * ((k + r : ℕ) : ℂ) ^ i)
        simpa using hlim0
    have hrem_sum : Tendsto (fun n ↦ ∑ r ∈ Finset.range (d - k + 1),
        (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) *
          (rem (k + r) n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ))) atTop (𝓝 0) := by
      have h := tendsto_finset_sum_complex (d - k + 1)
        (f := fun r n ↦ (-1 : ℂ) ^ r * ((d - k).choose r : ℂ) *
          (rem (k + r) n * (((δ n) ^ ((k : ℤ) - (d : ℤ)) : ℝ) : ℂ)))
        (g := fun _ ↦ 0)
        fun r hr ↦ by
          have hkr : k + r ≤ d := by omega
          simpa using (hrem_div (k + r) hkr).const_mul _
      simpa using h
    have htot := (hmain.add hrem_sum).const_mul (d.choose k : ℂ)
    -- Match the limit value with `(appellJensenPoly F d).coeff k`!
    have hval : (d.choose k : ℂ) * ((∑ i ∈ Finset.range (d + 1), lim_i i) + 0) =
        (appellJensenPoly F d).coeff k := by
      rw [add_zero, Finset.sum_eq_single (d - k)]
      · simp only [lim_i, ↓reduceIte, coeff_appellJensenPoly, hkd]
        have hch := Nat.choose_mul_factorial_mul_factorial hkd
        have hchC : (d.choose k : ℂ) * (k.factorial : ℂ) * ((d - k).factorial : ℂ) =
            (d.factorial : ℂ) := by exact_mod_cast hch
        have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hkf_ne]
        rw [← hchC]
        ring
      · intro b _ hb; simp [lim_i, hb]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rwa [hval] at htot
  · -- `k > d`: both sides are identically `0`!
    have h1 : ∀ n, ((renormalizedJensenPoly α E δ d n).coeff k : ℂ) = 0 := by
      intro n
      have hzero : (renormalizedJensenPoly α E δ d n).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt
          ((natDegree_renormalizedJensenPoly_le α E δ d n).trans_lt (not_le.mp hkd))
      simp [hzero]
    simp [h1, coeff_appellJensenPoly, hkd]

/-- Helper: coefficientwise convergence of degree-bounded polynomials implies uniform convergence
on every compact subset of `ℝ`. -/
theorem tendstoUniformlyOn_eval_of_tendsto_coeff_complex
    {P : ℕ → ℝ[X]} {Q : ℂ[X]} {d : ℕ}
    (hdegP : ∀ n, (P n).natDegree ≤ d) (hdegQ : Q.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, Tendsto (fun n ↦ ((P n).coeff k : ℂ)) atTop (𝓝 (Q.coeff k)))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (x : ℝ) ↦ aeval (x : ℂ) (P n))
      (fun x : ℝ ↦ Q.eval (x : ℂ)) atTop K := by
  obtain ⟨M, hM_sub⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set B : ℝ := max M 1
  have hB_pos : 1 ≤ B := le_max_right M 1
  have hx_le : ∀ x ∈ K, |x| ≤ B := fun x hx ↦ by
    have h1 : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM_sub hx)
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.trans (le_max_left M 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hden_pos : 0 < ((d + 1 : ℕ) : ℝ) * B ^ d := by positivity
  set η : ℝ := ε / (((d + 1 : ℕ) : ℝ) * B ^ d)
  have hη_pos : 0 < η := div_pos hε hden_pos
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (d + 1),
      ‖((P n).coeff k : ℂ) - Q.coeff k‖ < η := by
    rw [eventually_all_finset]
    intro k hk
    have hlim := Metric.tendsto_nhds.mp (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      η hη_pos
    exact hlim.mono fun n hn ↦ by simpa [dist_eq_norm] using hn
  filter_upwards [hall] with n hn x hxK
  rw [dist_eq_norm]
  -- Expand both `aeval (x : ℂ) (P n)` and `Q.eval (x : ℂ)` over `Finset.range (d + 1)`.
  have hP_eval : aeval (x : ℂ) (P n) =
      ∑ k ∈ Finset.range (d + 1), ((P n).coeff k : ℂ) * (x : ℂ) ^ k := by
    have hmap : aeval (x : ℂ) (P n) = ((P n).map (algebraMap ℝ ℂ)).eval (x : ℂ) := by
      rw [aeval_def, eval_map]
    rw [hmap, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans (hdegP n)))]
    simp [Complex.coe_algebraMap]
  have hQ_eval : Q.eval (x : ℂ) = ∑ k ∈ Finset.range (d + 1), Q.coeff k * (x : ℂ) ^ k :=
    eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ) (x : ℂ)
  rw [hP_eval, hQ_eval]
  calc
    ‖(∑ k ∈ Finset.range (d + 1), Q.coeff k * (x : ℂ) ^ k) -
        ∑ k ∈ Finset.range (d + 1), ((P n).coeff k : ℂ) * (x : ℂ) ^ k‖
      = ‖∑ k ∈ Finset.range (d + 1), (Q.coeff k - ((P n).coeff k : ℂ)) * (x : ℂ) ^ k‖ := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range (d + 1), ‖(Q.coeff k - ((P n).coeff k : ℂ)) * (x : ℂ) ^ k‖ :=
          norm_sum_le _ _
    _ < ∑ _k ∈ Finset.range (d + 1), η * B ^ d := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
          intro k hk
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_mul, norm_sub_rev, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have hpow_le : |x| ^ k ≤ B ^ d := by
            calc
              |x| ^ k ≤ B ^ k := pow_le_pow_left₀ (abs_nonneg x) (hx_le x hxK) k
              _ ≤ B ^ d := pow_le_pow_right₀ hB_pos hkd
          calc
            ‖((P n).coeff k : ℂ) - Q.coeff k‖ * |x| ^ k
              ≤ ‖((P n).coeff k : ℂ) - Q.coeff k‖ * B ^ d :=
                mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
            _ < η * B ^ d := mul_lt_mul_of_pos_right (hn k hk) (by positivity)
    _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [η]
          field_simp [hden_pos.ne']

/-- **General Appell Scaling Limit (Uniform Convergence on Compact Sets)**:
Uniform convergence on compact subsets of $\mathbb{R}$ of the renormalized Jensen polynomials to
$H_{F, d}(X)$. -/
theorem tendstoUniformlyOn_renormalizedJensenPoly_appell
    {α E δ : ℕ → ℝ} {F : PowerSeries ℂ} {d : ℕ}
    {Cseq : ℕ → ℕ → ℂ}
    (hα : ∀ᶠ n in atTop, α n ≠ 0)
    (hE : ∀ᶠ n in atTop, 0 < E n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hC : ∀ i ≤ d, Tendsto (Cseq i) atTop (𝓝 (PowerSeries.coeff i F)))
    (hasymp : ∀ j ≤ d,
      (fun n ↦ ((α (n + j) / (α n * (E n) ^ j) : ℝ) : ℂ) -
        ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i)
        =o[atTop] (fun n ↦ (δ n : ℂ) ^ d))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦ aeval (x : ℂ) (renormalizedJensenPoly α E δ d n))
      (fun x : ℝ ↦ (appellJensenPoly F d).eval (x : ℂ)) atTop K := by
  have hcoeff := tendsto_coeff_renormalizedJensenPoly_appell hα hE hδ_pos hδ_lim hC hasymp
  exact tendstoUniformlyOn_eval_of_tendsto_coeff_complex
    (fun n ↦ natDegree_renormalizedJensenPoly_le α E δ d n)
    (natDegree_appellJensenPoly_le F d)
    (fun k _ ↦ hcoeff k) hK

/-! ### 2. Gaussian Log-Ratio Hermite Limit and Eventual Hyperbolicity -/

/-- Helper: real polynomial uniform convergence on compact sets from coefficientwise convergence. -/
theorem tendstoUniformlyOn_eval_of_tendsto_coeff_real
    {P : ℕ → ℝ[X]} {Q : ℝ[X]} {d : ℕ}
    (hdegP : ∀ n, (P n).natDegree ≤ d) (hdegQ : Q.natDegree ≤ d)
    (hcoeff : ∀ k ≤ d, Tendsto (fun n ↦ (P n).coeff k) atTop (𝓝 (Q.coeff k)))
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (x : ℝ) ↦ (P n).eval x)
      (fun x : ℝ ↦ Q.eval x) atTop K := by
  obtain ⟨M, hM_sub⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set B : ℝ := max M 1
  have hB_pos : 1 ≤ B := le_max_right M 1
  have hx_le : ∀ x ∈ K, |x| ≤ B := fun x hx ↦ by
    have h1 : dist x 0 ≤ M := Metric.mem_closedBall.mp (hM_sub hx)
    rw [Real.dist_eq, sub_zero] at h1
    exact h1.trans (le_max_left M 1)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hden_pos : 0 < ((d + 1 : ℕ) : ℝ) * B ^ d := by positivity
  set η : ℝ := ε / (((d + 1 : ℕ) : ℝ) * B ^ d)
  have hη_pos : 0 < η := div_pos hε hden_pos
  have hall : ∀ᶠ n in atTop, ∀ k ∈ Finset.range (d + 1),
      |(P n).coeff k - Q.coeff k| < η := by
    rw [eventually_all_finset]
    intro k hk
    have hlim := Metric.tendsto_nhds.mp (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      η hη_pos
    exact hlim.mono fun n hn ↦ by simpa [Real.dist_eq] using hn
  filter_upwards [hall] with n hn x hxK
  rw [Real.dist_eq, eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ) x,
    eval_eq_sum_range' (Nat.lt_succ_of_le (hdegP n)) x]
  calc
    |(∑ k ∈ Finset.range (d + 1), Q.coeff k * x ^ k) -
        ∑ k ∈ Finset.range (d + 1), (P n).coeff k * x ^ k|
      = |∑ k ∈ Finset.range (d + 1), (Q.coeff k - (P n).coeff k) * x ^ k| := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k ∈ Finset.range (d + 1), |(Q.coeff k - (P n).coeff k) * x ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _k ∈ Finset.range (d + 1), η * B ^ d := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
          intro k hk
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_sub_comm, abs_pow]
          have hpow_le : |x| ^ k ≤ B ^ d :=
            (pow_le_pow_left₀ (abs_nonneg x) (hx_le x hxK) k).trans (pow_le_pow_right₀ hB_pos hkd)
          calc
            |(P n).coeff k - Q.coeff k| * |x| ^ k
              ≤ |(P n).coeff k - Q.coeff k| * B ^ d :=
                mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
            _ < η * B ^ d := mul_lt_mul_of_pos_right (hn k hk) (by positivity)
    _ = ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [η]
          field_simp [hden_pos.ne']

/-- Exponential Taylor bound on `|x| ≤ 1`:
`|Real.exp x - ∑ m ∈ range (d + 1), x ^ m / m!| ≤ 4 * |x| ^ (d + 1)`. -/
private lemma abs_exp_sub_sum_range_le {x : ℝ} (hx : |x| ≤ 1) (d : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range (d + 1), x ^ m / (m.factorial : ℝ)| ≤
      4 * |x| ^ (d + 1) := by
  have hbound := Complex.exp_bound (x := (x : ℂ)) (n := d + 1) (by simpa using hx) (by omega)
  have hre : ((x : ℂ).exp - ∑ m ∈ Finset.range (d + 1), (x : ℂ) ^ m / (m.factorial : ℂ)) =
      (((Real.exp x - ∑ m ∈ Finset.range (d + 1), x ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hre, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hfac : ((d + 1).succ : ℝ) * (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ))⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv]
    have hdf : (1 : ℝ) ≤ ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    have hd1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    have hnum : ((d + 1).succ : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc
      ((d + 1).succ : ℝ) / (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ))
        ≤ (2 * ((d + 1 : ℕ) : ℝ)) / (1 * ((d + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = 2 := by field_simp
      _ ≤ 4 := by norm_num
  calc
    |Real.exp x - ∑ m ∈ Finset.range (d + 1), x ^ m / (m.factorial : ℝ)|
      ≤ |x| ^ (d + 1) * (((d + 1).succ : ℝ) * (((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ))⁻¹) :=
        hbound
    _ ≤ |x| ^ (d + 1) * 4 := mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg x) _)
    _ = 4 * |x| ^ (d + 1) := mul_comm _ _

/-- Continuity of polynomial operations: if each coefficient of $P_n \in \mathbb{R}[X]$ of degree
at most $d$ converges to the corresponding coefficient of $P_0 \in \mathbb{R}[X]$, then every
coefficient of $\sum_{m=0}^d P_n^m / m!$ converges to the corresponding coefficient of
$\sum_{m=0}^d P_0^m / m!$. -/
private lemma tendsto_coeff_truncatedExp_poly {P : ℕ → ℝ[X]} {P₀ : ℝ[X]} {d : ℕ}
    (hdegP : ∀ n, (P n).natDegree ≤ d) (hdegP₀ : P₀.natDegree ≤ d)
    (hcoeff : ∀ i ≤ d, Tendsto (fun n ↦ (P n).coeff i) atTop (𝓝 (P₀.coeff i))) :
    ∀ k : ℕ,
      Tendsto
        (fun n ↦ (∑ m ∈ Finset.range (d + 1), C (1 / (m.factorial : ℝ)) * (P n) ^ m).coeff k)
        atTop
        (𝓝 ((∑ m ∈ Finset.range (d + 1), C (1 / (m.factorial : ℝ)) * P₀ ^ m).coeff k)) := by
  -- First prove by induction on `m` that `(P n ^ m).coeff k → (P₀ ^ m).coeff k` for all `k`!
  have hpow : ∀ (m k : ℕ),
      Tendsto (fun n ↦ ((P n) ^ m).coeff k) atTop (𝓝 ((P₀ ^ m).coeff k)) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      simp only [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      -- Each summand `((P n)^m).coeff r * (P n).coeff (k - r)` converges!
      have hterm : ∀ r < k + 1,
          Tendsto (fun n ↦ ((P n) ^ m).coeff r * (P n).coeff (k - r)) atTop
            (𝓝 ((P₀ ^ m).coeff r * P₀.coeff (k - r))) := by
        intro r _
        refine (ih r).mul ?_
        by_cases hkr : k - r ≤ d
        · exact hcoeff (k - r) hkr
        · have h1 : ∀ n, (P n).coeff (k - r) = 0 := fun n ↦
            coeff_eq_zero_of_natDegree_lt ((hdegP n).trans_lt (not_le.mp hkr))
          have h2 : P₀.coeff (k - r) = 0 :=
            coeff_eq_zero_of_natDegree_lt (hdegP₀.trans_lt (not_le.mp hkr))
          simp [h1, h2]
      -- Sum over `Finset.range (k + 1)`.
      have hind : ∀ K : ℕ, (∀ r < K,
          Tendsto (fun n ↦ ((P n) ^ m).coeff r * (P n).coeff (k - r)) atTop
            (𝓝 ((P₀ ^ m).coeff r * P₀.coeff (k - r)))) →
          Tendsto (fun n ↦ ∑ r ∈ Finset.range K, ((P n) ^ m).coeff r * (P n).coeff (k - r))
            atTop (𝓝 (∑ r ∈ Finset.range K, (P₀ ^ m).coeff r * P₀.coeff (k - r))) := by
        intro K hK
        induction K with
        | zero => simp
        | succ K ihK =>
          simp only [Finset.sum_range_succ]
          exact (ihK fun r hr ↦ hK r (Nat.lt_succ_of_lt hr)).add (hK K (Nat.lt_succ_self K))
      exact hind (k + 1) hterm
  intro k
  simp only [finsetSum_coeff, coeff_C_mul]
  have hind : ∀ M : ℕ,
      Tendsto (fun n ↦ ∑ m ∈ Finset.range M, (1 / (m.factorial : ℝ)) * ((P n) ^ m).coeff k)
        atTop (𝓝 (∑ m ∈ Finset.range M, (1 / (m.factorial : ℝ)) * (P₀ ^ m).coeff k)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      simp only [Finset.sum_range_succ]
      exact ihM.add ((hpow M k).const_mul _)
  exact hind (d + 1)

/-- Coefficient of $X^i$ ($i \le d$) in $\sum_{m=0}^d \frac{(-X^2)^m}{m!}$ equals
`PowerSeries.coeff i (gaussianPowerSeries ℝ)`. -/
private lemma coeff_truncatedExp_neg_X_sq {d i : ℕ} (hid : i ≤ d) :
    (∑ m ∈ Finset.range (d + 1), C (1 / (m.factorial : ℝ)) * (-(X : ℝ[X]) ^ 2) ^ m).coeff i =
      PowerSeries.coeff i (gaussianPowerSeries ℝ) := by
  rw [finsetSum_coeff, coeff_gaussianPowerSeries]
  have hterm : ∀ m : ℕ,
      (C (1 / (m.factorial : ℝ)) * (-(X : ℝ[X]) ^ 2) ^ m).coeff i =
        if i = 2 * m then (-1 : ℝ) ^ m / (m.factorial : ℝ) else 0 := by
    intro m
    have hpow : (-(X : ℝ[X]) ^ 2) ^ m = C ((-1 : ℝ) ^ m) * X ^ (2 * m) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow, ← pow_mul]
    rw [hpow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  simp only [hterm]
  split_ifs with hev
  · obtain ⟨r, rfl⟩ := hev
    have hrd : r ≤ d := by omega
    rw [Finset.sum_eq_single r]
    · have h2r : r + r = 2 * r := (two_mul r).symm
      simp [h2r]
    · intro b _ hbr
      have hne : r + r ≠ 2 * b := by omega
      simp [hne]
    · intro hr_not
      exact False.elim (hr_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hrd)))
  · refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun him ↦ ?_
    exact False.elim (hev ⟨m, by omega⟩)

private lemma isLittleO_poly_eval_sub_prefix
    {Q : ℕ → ℝ[X]} {Q₀ : ℝ[X]} {δ : ℕ → ℝ} {d M_deg : ℕ} (j : ℕ)
    (hle_M : d + 1 ≤ M_deg + 1)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hQ_deg : ∀ n, (Q n).natDegree ≤ M_deg)
    (hQ_lim : ∀ k : ℕ, Tendsto (fun n ↦ (Q n).coeff k) atTop (𝓝 (Q₀.coeff k))) :
    (fun n ↦ (Q n).eval (δ n * (j : ℝ)) -
      ∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n) ^ i * (j : ℝ) ^ i) =o[atTop]
      fun n ↦ (δ n) ^ d := by
  have htail_eq : ∀ n, (Q n).eval (δ n * (j : ℝ)) -
      ∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n) ^ i * (j : ℝ) ^ i =
      ∑ i ∈ Finset.Ico (d + 1) (M_deg + 1), (Q n).coeff i * (δ n * (j : ℝ)) ^ i := by
    intro n
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hQ_deg n)) (δ n * (j : ℝ)),
      ← Finset.sum_range_add_sum_Ico _ hle_M]
    have h1 : (∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n * (j : ℝ)) ^ i) =
        ∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n) ^ i * (j : ℝ) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
    rw [h1, add_sub_cancel_left]
  suffices hsum_o : ∀ M : ℕ, d + 1 ≤ M →
      (fun n ↦ ∑ i ∈ Finset.Ico (d + 1) M, (Q n).coeff i * (δ n * (j : ℝ)) ^ i)
        =o[atTop] fun n ↦ (δ n) ^ d from
    (hsum_o (M_deg + 1) hle_M).congr'
      (Eventually.of_forall fun n ↦ (htail_eq n).symm) EventuallyEq.rfl
  intro M hM
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction K with
  | zero => simp
  | succ K ihK =>
    have hstep : Finset.Ico (d + 1) (d + 1 + (K + 1)) =
        insert (d + 1 + K) (Finset.Ico (d + 1) (d + 1 + K)) := by
      ext m; simp; omega
    have hnot_mem : d + 1 + K ∉ Finset.Ico (d + 1) (d + 1 + K) := by simp
    have hterm_o : (fun n ↦ (Q n).coeff (d + 1 + K) * (δ n * (j : ℝ)) ^ (d + 1 + K))
        =o[atTop] fun n ↦ (δ n) ^ d := by
      have hQ_bd : IsBigO atTop (fun n ↦ (Q n).coeff (d + 1 + K)) (fun _ : ℕ ↦ (1 : ℝ)) := by
        rw [isBigO_iff]
        refine ⟨|Q₀.coeff (d + 1 + K)| + 1, ?_⟩
        filter_upwards [Metric.tendsto_nhds.mp (hQ_lim (d + 1 + K)) 1 one_pos] with n hn
        rw [Real.dist_eq] at hn
        simp only [Real.norm_eq_abs, abs_one, mul_one]
        linarith [abs_sub_abs_le_abs_sub ((Q n).coeff (d + 1 + K)) (Q₀.coeff (d + 1 + K))]
      have hpow_o : (fun n ↦ (δ n * (j : ℝ)) ^ (d + 1 + K)) =o[atTop]
          fun n ↦ (δ n) ^ d := by
        rw [isLittleO_iff]
        intro c hc
        have hlim0 : Tendsto (fun n ↦ |δ n| ^ (K + 1) * |(j : ℝ)| ^ (d + 1 + K))
            atTop (𝓝 0) := by
          have h0 : |(0 : ℝ)| ^ (K + 1) = 0 := by rw [abs_zero, zero_pow (by omega)]
          have h1 := ((continuous_abs.continuousAt.tendsto.comp hδ_lim).pow (K + 1)).mul_const
            (|(j : ℝ)| ^ (d + 1 + K))
          simpa [h0] using h1
        filter_upwards [Metric.tendsto_nhds.mp hlim0 c hc] with n hn
        simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_pow, abs_mul, abs_abs] at hn ⊢
        calc
          (|δ n| * |(j : ℝ)|) ^ (d + 1 + K)
            = (|δ n| ^ (K + 1) * |(j : ℝ)| ^ (d + 1 + K)) * |δ n| ^ d := by
                rw [mul_pow, show d + 1 + K = (K + 1) + d by omega, pow_add]; ring
          _ ≤ c * |δ n| ^ d := mul_le_mul_of_nonneg_right hn.le (by positivity)
      simpa using hQ_bd.mul_isLittleO hpow_o
    have hsum_add := hterm_o.add (ihK (Nat.le_add_right _ _))
    refine hsum_add.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hstep, Finset.sum_insert hnot_mem]

private lemma isLittleO_exp_cumulant_sub_truncExp
    {δ : ℕ → ℝ} {η : ℕ → ℕ → ℝ} {ε_seq : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) (j : ℕ)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hη_lim : ∀ i : ℕ, Tendsto (η i) atTop (𝓝 0))
    (hε_o : ε_seq =o[atTop] fun n ↦ (δ n) ^ d) :
    let P : ℕ → ℝ[X] := fun n ↦ -(X : ℝ[X]) ^ 2 + ∑ i ∈ Finset.Icc 3 d, monomial i (η i n)
    let Q : ℕ → ℝ[X] := fun n ↦
      ∑ m ∈ Finset.range (max d 2 + 1), C (1 / (m.factorial : ℝ)) * (P n) ^ m
    (fun n ↦ Real.exp ((P n).eval (δ n * (j : ℝ))) * (Real.exp (ε_seq n) - 1) +
      (Real.exp ((P n).eval (δ n * (j : ℝ))) - (Q n).eval (δ n * (j : ℝ)))) =o[atTop]
      fun n ↦ (δ n) ^ d := by
  intro P Q
  set D : ℕ := max d 2
  let u : ℕ → ℝ := fun n ↦ (P n).eval (δ n * (j : ℝ))
  have hu_O : u =O[atTop] fun n ↦ (δ n) ^ 2 := by
    have hη_le : ∀ᶠ n in atTop, ∀ i ∈ Finset.Icc 3 d, |η i n| ≤ 1 := by
      rw [eventually_all_finset]; intro i _
      exact (Metric.tendsto_nhds.mp (hη_lim i) 1 one_pos).mono fun n hn ↦ by
        simpa [Real.dist_eq] using hn.le
    have hδj_le : ∀ᶠ n in atTop, |δ n * (j : ℝ)| ≤ 1 := by
      have hlim0 : Tendsto (fun n ↦ δ n * (j : ℝ)) atTop (𝓝 0) := by
        simpa using hδ_lim.mul_const (j : ℝ)
      exact (Metric.tendsto_nhds.mp hlim0 1 one_pos).mono fun n hn ↦ by
        simpa [Real.dist_eq] using hn.le
    rw [isBigO_iff]
    refine ⟨((j : ℝ) ^ 2) + ((d + 1 : ℕ) : ℝ) * (j : ℝ) ^ 2, ?_⟩
    filter_upwards [hη_le, hδj_le] with n hηn hδjn
    dsimp only [u, P]
    rw [eval_add, eval_neg, eval_pow, eval_X, eval_finsetSum, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsum_bd : |∑ i ∈ Finset.Icc 3 d, (monomial i (η i n)).eval (δ n * (j : ℝ))| ≤
        ((d + 1 : ℕ) : ℝ) * (j : ℝ) ^ 2 * |(δ n) ^ 2| := by
      calc
        |∑ i ∈ Finset.Icc 3 d, (monomial i (η i n)).eval (δ n * (j : ℝ))|
          ≤ ∑ i ∈ Finset.Icc 3 d, |(monomial i (η i n)).eval (δ n * (j : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc 3 d, |δ n * (j : ℝ)| ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi3 : 2 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
            rw [eval_monomial, abs_mul, abs_pow]
            calc
              |η i n| * |δ n * (j : ℝ)| ^ i ≤ 1 * |δ n * (j : ℝ)| ^ i :=
                mul_le_mul_of_nonneg_right (hηn i hi) (by positivity)
              _ = |δ n * (j : ℝ)| ^ i := one_mul _
              _ ≤ |δ n * (j : ℝ)| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hδjn hi3
        _ ≤ ((d + 1 : ℕ) : ℝ) * (|δ n * (j : ℝ)| ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc 3 d).card ≤ d + 1 := by rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) * (j : ℝ) ^ 2 * |(δ n) ^ 2| := by
            simp only [abs_mul, mul_pow, sq_abs, abs_of_nonneg (sq_nonneg (δ n))]; ring
    calc
      |-(δ n * (j : ℝ)) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, (monomial i (η i n)).eval (δ n * (j : ℝ))|
        ≤ |-(δ n * (j : ℝ)) ^ 2| +
            |∑ i ∈ Finset.Icc 3 d, (monomial i (η i n)).eval (δ n * (j : ℝ))| := abs_add_le _ _
      _ ≤ (j : ℝ) ^ 2 * |(δ n) ^ 2| + ((d + 1 : ℕ) : ℝ) * (j : ℝ) ^ 2 * |(δ n) ^ 2| := by
          rw [abs_neg, mul_pow, abs_mul, abs_of_nonneg (sq_nonneg (j : ℝ)), mul_comm]
          linarith [hsum_bd]
      _ = ((j : ℝ) ^ 2 + ((d + 1 : ℕ) : ℝ) * (j : ℝ) ^ 2) * |(δ n) ^ 2| := by ring
  have hu_lim : Tendsto u atTop (𝓝 0) := hu_O.trans_tendsto (by simpa using hδ_lim.pow 2)
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) :=
    hε_o.trans_tendsto (by rw [← zero_pow (by omega : d ≠ 0)]; exact hδ_lim.pow d)
  have hu_le1 : ∀ᶠ n in atTop, |u n| ≤ 1 :=
    (Metric.tendsto_nhds.mp hu_lim 1 one_pos).mono fun n hn ↦ by simpa [Real.dist_eq] using hn.le
  have hpiece1 : (fun n ↦ Real.exp (u n) * (Real.exp (ε_seq n) - 1)) =o[atTop]
      fun n ↦ (δ n) ^ d := by
    have hexp_ε : (fun n ↦ Real.exp (ε_seq n) - 1) =O[atTop] ε_seq := by
      rw [isBigO_iff]; refine ⟨4, ?_⟩
      filter_upwards [(Metric.tendsto_nhds.mp hε_lim 1 one_pos).mono fun n hn ↦ by
        simpa [Real.dist_eq] using hn.le] with n hn
      simpa [Real.norm_eq_abs] using abs_exp_sub_sum_range_le hn 0
    have hexp_u_bd : IsBigO atTop (fun n ↦ Real.exp (u n)) (fun _ : ℕ ↦ (1 : ℝ)) := by
      rw [isBigO_iff]; refine ⟨Real.exp 1, ?_⟩
      filter_upwards [hu_le1] with n hn
      simp only [Real.norm_eq_abs, abs_one, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_of_abs_le hn)
    simpa using hexp_u_bd.mul_isLittleO (hexp_ε.trans_isLittleO hε_o)
  have hpiece2 : (fun n ↦ Real.exp (u n) - (Q n).eval (δ n * (j : ℝ))) =o[atTop]
      fun n ↦ (δ n) ^ d := by
    have hQ_eval : ∀ n, (Q n).eval (δ n * (j : ℝ)) =
        ∑ m ∈ Finset.range (D + 1), (u n) ^ m / (m.factorial : ℝ) := fun n ↦ by
      dsimp only [Q, u, D]; rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_mul, eval_C, eval_pow]; ring
    have hbigO : (fun n ↦ Real.exp (u n) - (Q n).eval (δ n * (j : ℝ))) =O[atTop]
        fun n ↦ (u n) ^ (D + 1) := by
      rw [isBigO_iff]; refine ⟨4, ?_⟩
      filter_upwards [hu_le1] with n hn
      rw [hQ_eval n, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact abs_exp_sub_sum_range_le hn D
    have hu_pow_O : (fun n ↦ (u n) ^ (D + 1)) =O[atTop] fun n ↦ (δ n) ^ (2 * (D + 1)) := by
      simpa [pow_mul] using hu_O.pow (D + 1)
    have hδ_little : (fun n ↦ (δ n) ^ (2 * (D + 1))) =o[atTop] fun n ↦ (δ n) ^ d := by
      have hgt : d < 2 * (D + 1) := by dsimp [D]; omega
      rw [isLittleO_iff]; intro c hc
      have hlim_rem : Tendsto (fun n ↦ |δ n| ^ (2 * (D + 1) - d)) atTop (𝓝 0) := by
        have h0 : |(0 : ℝ)| ^ (2 * (D + 1) - d) = 0 := by rw [abs_zero, zero_pow (by omega)]
        rw [← h0]; exact (continuous_abs.continuousAt.tendsto.comp hδ_lim).pow _
      filter_upwards [(Metric.tendsto_nhds.mp hlim_rem c hc)] with n hn
      simp only [Real.dist_eq, sub_zero, abs_pow, abs_abs] at hn
      simp only [Real.norm_eq_abs, abs_pow]
      rw [show 2 * (D + 1) = (2 * (D + 1) - d) + d by omega, pow_add]
      exact mul_le_mul_of_nonneg_right hn.le (by positivity)
    exact (hbigO.trans hu_pow_O).trans_isLittleO hδ_little
  exact hpiece1.add hpiece2

/-- **Higher-Cumulant Log-Shift Hermite Limit (Coefficient Form)**:
Suppose $\alpha, A, \delta : \mathbb{N} \to \mathbb{R}$ satisfy $\alpha(n) > 0$ and $\delta(n) > 0$
eventually, $\delta(n) \to 0$, and for $3 \le i \le d$ there exist $g_i(n) = o(\delta(n)^i)$
such that for all $0 \le j \le d$,
$$\log\!\left(\frac{\alpha(n + j)}{\alpha(n)}\right) -
  \left(A(n) j - \delta(n)^2 j^2 + \sum_{i \in \mathrm{Icc}\, 3\, d} g_i(n) j^i\right)
  = o\bigl(\delta(n)^d\bigr).$$
Then the coefficientwise Hermite limit
$\lim_{n \to \infty} [X^k] \widehat{J}_\alpha^{d, n}(X) = [X^k] H_d(X)$ holds for every $k$. -/
theorem tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift
    {α A δ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) {g : ℕ → ℕ → ℝ}
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hg : ∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ n) ^ i)
    (hlog : ∀ j ≤ d,
      (fun n ↦ Real.log (α (n + j) / α n) -
        (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i))
        =o[atTop] fun n ↦ (δ n) ^ d) :
    ∀ k : ℕ,
      Tendsto
        (fun n ↦ (renormalizedJensenPoly α (fun m ↦ Real.exp (A m)) δ d n).coeff k)
        atTop (𝓝 ((jensenHermite d).coeff k)) := by
  let η : ℕ → ℕ → ℝ := fun i n ↦ if i ∈ Finset.Icc 3 d then g i n / (δ n) ^ i else 0
  have hη_lim : ∀ i : ℕ, Tendsto (η i) atTop (𝓝 0) := fun i ↦ by
    dsimp only [η]; by_cases hi : i ∈ Finset.Icc 3 d
    · simp only [hi, ↓reduceIte]; exact (hg i hi).tendsto_div_nhds_zero
    · simp [hi]
  let P : ℕ → ℝ[X] := fun n ↦ -(X : ℝ[X]) ^ 2 + ∑ i ∈ Finset.Icc 3 d, monomial i (η i n)
  let P₀ : ℝ[X] := -(X : ℝ[X]) ^ 2
  set D : ℕ := max d 2
  have hdegP : ∀ n, (P n).natDegree ≤ D := fun n ↦ by
    dsimp only [P]; refine (natDegree_add_le _ _).trans (max_le (by simp [D]) ?_)
    exact natDegree_sum_le_of_forall_le (Finset.Icc 3 d) _ fun i hi ↦
      (natDegree_monomial_le _).trans ((Finset.mem_Icc.mp hi).2.trans (le_max_left d 2))
  have hdegP₀ : P₀.natDegree ≤ D := by simp [P₀, D]
  have hcoeffP : ∀ i ≤ D, Tendsto (fun n ↦ (P n).coeff i) atTop (𝓝 (P₀.coeff i)) := by
    intro i _; simp only [P, P₀, coeff_add, finsetSum_coeff, coeff_monomial_apply]
    by_cases hi : i ∈ Finset.Icc 3 d
    · have hsum_eq : ∀ n, (∑ b ∈ Finset.Icc 3 d, if b = i then η b n else 0) = η i n := fun n ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · exact fun b _ hbi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hbi h)
        · exact fun hnot ↦ False.elim (hnot hi)
      simp only [hsum_eq]
      have h := (tendsto_const_nhds (x := (-if i = 2 then (1 : ℝ) else 0))).add (hη_lim i)
      rw [add_zero] at h; simpa [coeff_X_pow] using h
    · have hsum_zero : ∀ n, (∑ b ∈ Finset.Icc 3 d, if b = i then η b n else 0) = 0 := fun n ↦
        Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hbi ↦ by
          subst hbi; exact False.elim (hi hb)
      simp [hsum_zero]
  let Q : ℕ → ℝ[X] := fun n ↦ ∑ m ∈ Finset.range (D + 1), C (1 / (m.factorial : ℝ)) * (P n) ^ m
  let Q₀ : ℝ[X] := ∑ m ∈ Finset.range (D + 1), C (1 / (m.factorial : ℝ)) * P₀ ^ m
  have hQ_lim : ∀ k : ℕ, Tendsto (fun n ↦ (Q n).coeff k) atTop (𝓝 (Q₀.coeff k)) :=
    tendsto_coeff_truncatedExp_poly hdegP hdegP₀ hcoeffP
  have hQ_deg : ∀ n, (Q n).natDegree ≤ D * D := fun n ↦ by
    dsimp only [Q]
    refine natDegree_sum_le_of_forall_le (Finset.range (D + 1)) _ fun m hm ↦ ?_
    exact (natDegree_mul_le.trans (by
      have := (natDegree_C (1 / (m.factorial : ℝ))).le
      have := @natDegree_pow_le ℝ _ (P n) m
      omega)).trans (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (hdegP n))
  let Cseq : ℕ → ℕ → ℂ := fun i n ↦ (((Q n).coeff i : ℝ) : ℂ)
  have hC_lim : ∀ i ≤ d,
      Tendsto (Cseq i) atTop (𝓝 (PowerSeries.coeff i (gaussianPowerSeries ℂ))) := by
    intro i hid
    have hQ0_eq : Q₀.coeff i = PowerSeries.coeff i (gaussianPowerSeries ℝ) :=
      coeff_truncatedExp_neg_X_sq (hid.trans (le_max_left d 2))
    have hgaussC : PowerSeries.coeff i (gaussianPowerSeries ℂ) =
        ((PowerSeries.coeff i (gaussianPowerSeries ℝ) : ℝ) : ℂ) := by
      simp only [coeff_gaussianPowerSeries]; split_ifs <;> push_cast <;> rfl
    rw [hgaussC, ← hQ0_eq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hQ_lim i)
  have hasymp : ∀ j ≤ d,
      (fun n ↦ ((α (n + j) / (α n * (Real.exp (A n)) ^ j) : ℝ) : ℂ) -
        ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i)
        =o[atTop] (fun n ↦ (δ n : ℂ) ^ d) := by
    intro j hj
    suffices hreal :
        (fun n ↦ α (n + j) / (α n * (Real.exp (A n)) ^ j) -
          ∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n) ^ i * (j : ℝ) ^ i)
          =o[atTop] (fun n ↦ (δ n) ^ d) by
      rw [isLittleO_iff] at hreal ⊢; intro c hc
      filter_upwards [hreal hc] with n hn
      have hcast : ((α (n + j) / (α n * (Real.exp (A n)) ^ j) : ℝ) : ℂ) -
          ∑ i ∈ Finset.range (d + 1), Cseq i n * (δ n : ℂ) ^ i * (j : ℂ) ^ i =
          (((α (n + j) / (α n * (Real.exp (A n)) ^ j) -
            ∑ i ∈ Finset.range (d + 1), (Q n).coeff i * (δ n) ^ i * (j : ℝ) ^ i) : ℝ) : ℂ) := by
        dsimp only [Cseq]; push_cast; rfl
      rwa [hcast, ← Complex.ofReal_pow, Complex.norm_real, Complex.norm_real]
    let u : ℕ → ℝ := fun n ↦ (P n).eval (δ n * (j : ℝ))
    let ε_seq : ℕ → ℝ := fun n ↦
      Real.log (α (n + j) / α n) -
        (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2 + ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i)
    have h12 := isLittleO_exp_cumulant_sub_truncExp hd j hδ_lim hη_lim (hlog j hj)
    have hle_dd : d + 1 ≤ D * D + 1 := by
      have hdD : d ≤ D := le_max_left d 2
      have h1D : 1 ≤ D := le_trans hd hdD
      nlinarith
    have h3 := isLittleO_poly_eval_sub_prefix j hle_dd hδ_lim hQ_deg hQ_lim
    refine (h12.add h3).congr' ?_ EventuallyEq.rfl
    filter_upwards [hα, (tendsto_add_atTop_nat j).eventually hα, hδ_pos] with n hαn hαnj hδn
    have hu_eq : u n = -(δ n) ^ 2 * (j : ℝ) ^ 2 + ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i := by
      dsimp only [u, P, η]; rw [eval_add, eval_neg, eval_pow, eval_X, eval_finsetSum]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [eval_monomial]; simp only [hi, ↓reduceIte, mul_pow]; field_simp [hδn.ne']
    have hexp_id : α (n + j) / (α n * (Real.exp (A n)) ^ j) = Real.exp (u n + ε_seq n) := by
      have hexpA : (Real.exp (A n)) ^ j = Real.exp (A n * (j : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_comm]
      have hsum_exp : u n + ε_seq n = Real.log (α (n + j) / α n) - A n * (j : ℝ) := by
        dsimp only [ε_seq]; rw [hu_eq]; ring
      rw [hsum_exp, Real.exp_sub, Real.exp_log (div_pos hαnj hαn), hexpA, div_div]
    dsimp only [P, Q, D] at hexp_id ⊢
    rw [hexp_id, Real.exp_add]; ring
  intro k
  have hC_tendsto := tendsto_coeff_renormalizedJensenPoly_appell
    (hα.mono fun _ hn ↦ hn.ne') (Eventually.of_forall fun n ↦ Real.exp_pos (A n))
    hδ_pos hδ_lim hC_lim hasymp k
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC_tendsto
  have hlim_re : ((appellJensenPoly (gaussianPowerSeries ℂ) d).coeff k).re =
      (jensenHermite d).coeff k := by
    have hneg_pow : ∀ m : ℕ, (-1 : ℂ) ^ m = (((-1 : ℝ) ^ m : ℝ) : ℂ) := fun m ↦ by push_cast; rfl
    rw [← appellJensenPoly_gaussianPowerSeries_eq_jensenHermite]
    simp only [coeff_appellJensenPoly, coeff_gaussianPowerSeries]
    split_ifs
    · have hcast : ((d.factorial : ℂ) / (k.factorial : ℂ)) * (-1 : ℂ) ^ (d - k) *
          ((-1 : ℂ) ^ ((d - k) / 2) / (((d - k) / 2).factorial : ℂ)) =
          (((((d.factorial : ℝ) / (k.factorial : ℝ)) * (-1 : ℝ) ^ (d - k) *
            ((-1 : ℝ) ^ ((d - k) / 2) / (((d - k) / 2).factorial : ℝ))) : ℝ) : ℂ) := by
        rw [hneg_pow, hneg_pow]; push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    · simp
    · simp
  simpa [Function.comp_def, hlim_re] using hre

/-- **Higher-Cumulant Log-Shift Hermite Limit (Compact Uniform Convergence)**:
Uniform convergence on compact subsets $K \subseteq \mathbb{R}$ of $\widehat{J}_\alpha^{d, n}(X)$
to the Hermite polynomial $H_d(X)$ under the higher-cumulant log-ratio expansion. -/
theorem tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite_of_log_shift
    {α A δ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) {g : ℕ → ℕ → ℝ}
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hg : ∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ n) ^ i)
    (hlog : ∀ j ≤ d,
      (fun n ↦ Real.log (α (n + j) / α n) -
        (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i))
        =o[atTop] fun n ↦ (δ n) ^ d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (renormalizedJensenPoly α (fun m ↦ Real.exp (A m)) δ d n).eval x)
      (fun x : ℝ ↦ (jensenHermite d).eval x) atTop K := by
  have hcoeff := tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift
    hd hα hδ_pos hδ_lim hg hlog
  exact tendstoUniformlyOn_eval_of_tendsto_coeff_real
    (fun n ↦ natDegree_renormalizedJensenPoly_le α (fun m ↦ Real.exp (A m)) δ d n)
    (natDegree_jensenHermite d).le
    (fun k _ ↦ hcoeff k) hK

/-- **Gaussian Log-Ratio Hermite Limit (Pure Quadratic Specialization)**:
If $\alpha, A, \delta : \mathbb{N} \to \mathbb{R}$ are positive sequences with $\delta(n) \to 0$
with $\log(\alpha(n + j) / \alpha(n)) = A(n) j - \delta(n)^2 j^2 + o(\delta(n)^d)$ ($0 \le j \le d$
and $d \ge 1$), then $\widehat{J}_\alpha^{d, n}(X) \to H_d(X)$ uniformly on compact subsets of
$\mathbb{R}$. -/
theorem tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite
    {α A δ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hα : ∀ n, 0 < α n) (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hlog : ∀ j ≤ d,
      (fun n ↦ Real.log (α (n + j) / α n) - (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2))
        =o[atTop] fun n ↦ (δ n) ^ d)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (renormalizedJensenPoly α (fun m ↦ Real.exp (A m)) δ d n).eval x)
      (fun x : ℝ ↦ (jensenHermite d).eval x) atTop K := by
  refine tendstoUniformlyOn_renormalizedJensenPoly_jensenHermite_of_log_shift
    hd (Eventually.of_forall hα) (Eventually.of_forall hδ_pos) hδ_lim (g := fun _ _ ↦ 0)
    (fun _ _ ↦ by simp) (fun j hj ↦ ?_) hK
  simpa using hlog j hj

/-- **Eventual Hyperbolicity under Higher-Cumulant Log-Shift Asymptotics**:
Under the hypotheses of `tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift`,
$J_\alpha^{d, n}(X)$ is hyperbolic (and separable of degree $d$) for all sufficiently large $n$. -/
theorem eventually_isHyperbolic_jensenPoly_of_log_shift
    {α A δ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d) {g : ℕ → ℕ → ℝ}
    (hα : ∀ᶠ n in atTop, 0 < α n)
    (hδ_pos : ∀ᶠ n in atTop, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hg : ∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ n) ^ i)
    (hlog : ∀ j ≤ d,
      (fun n ↦ Real.log (α (n + j) / α n) -
        (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2 +
          ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i))
        =o[atTop] fun n ↦ (δ n) ^ d) :
    ∀ᶠ n in atTop, (jensenPoly α d n).IsHyperbolic := by
  have hcoeff := tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift
    hd hα hδ_pos hδ_lim hg hlog
  have hev_ren := eventually_isHyperbolic_of_tendsto_coeff
    (isHyperbolic_jensenHermite d) (natDegree_jensenHermite d) (separable_jensenHermite d)
    (Eventually.of_forall fun n ↦
      natDegree_renormalizedJensenPoly_le α (fun m ↦ Real.exp (A m)) δ d n)
    (fun i _ ↦ hcoeff i)
  filter_upwards [hev_ren, hα, hδ_pos] with n hn hαn hδn
  exact (isHyperbolic_renormalizedJensenPoly_iff hαn.ne' (Real.exp_pos (A n)).ne' hδn.ne').mp hn.1

/-- **Eventual Hyperbolicity under Quadratic Log-Ratio Asymptotics**:
For any positive sequence $\alpha : \mathbb{N} \to \mathbb{R}$ satisfying the pure quadratic
log-ratio expansion, the Jensen polynomials $J_\alpha^{d, n}(X)$ are hyperbolic for all
sufficiently large $n$. -/
theorem eventually_isHyperbolic_jensenPoly
    {α A δ : ℕ → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hα : ∀ n, 0 < α n) (hδ_pos : ∀ n, 0 < δ n)
    (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hlog : ∀ j ≤ d,
      (fun n ↦ Real.log (α (n + j) / α n) - (A n * (j : ℝ) - (δ n) ^ 2 * (j : ℝ) ^ 2))
        =o[atTop] fun n ↦ (δ n) ^ d) :
    ∀ᶠ n in atTop, (jensenPoly α d n).IsHyperbolic := by
  refine eventually_isHyperbolic_jensenPoly_of_log_shift (A := A)
    hd (Eventually.of_forall hα) (Eventually.of_forall hδ_pos) hδ_lim (g := fun _ _ ↦ 0)
    (fun _ _ ↦ by simp) (fun j hj ↦ ?_)
  simpa using hlog j hj

end Polynomial
