module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Zero-Range Process Partition Function, Mean Density, and Inverse Fugacity

This module develops the single-site grand-canonical equilibrium functions for the zero-range
process on $\mathbb{Z}^d$ with a site jump-rate function $\lambda : \mathbb{N} \to \mathbb{R}$,
proved under standard Lean axioms:

1. Sublinear Lipschitz growth (`JumpRateSublinear`) and uniform spectral-gap drift
   (`JumpRateSpectralGap`, implying $\lambda(k) \to \infty$).
2. The factorial rate $\lambda(k)! = \prod_{l=1}^k \lambda(l)$, the partition function
   $Z(\varphi) = \sum_{k=0}^\infty \varphi^k / \lambda(k)!$, its summability with arbitrary
   polynomial weights, and termwise differentiation.
3. The mean density $R(\varphi) = \varphi Z'(\varphi) / Z(\varphi)$, the density variance
   $\mathrm{Var}_\varphi(K) = \varphi R'(\varphi)$, strict monotonicity, surjectivity onto
   $[0, \infty)$, continuity, and the unique inverse fugacity $\varphi(\rho)$.
-/

open Filter Topology
open scoped BigOperators

namespace ProbabilityTheory.ZeroRange

public section

/-! ### Section 1: Jump-Rate Hypotheses -/

/-- Sublinear Lipschitz growth condition on a zero-range jump rate: $\lambda(0) = 0$,
$\lambda(k) > 0$ for all $k > 0$, and $\lambda(k') - \lambda(k) \le c (k' - k)$ for all
$k \le k'$ and some constant $c \ge 0$. -/
@[expose] def JumpRateSublinear (lam : ℕ → ℝ) : Prop :=
  lam 0 = 0 ∧ (∀ k : ℕ, 0 < k → 0 < lam k) ∧
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k k' : ℕ, k ≤ k' → lam k' - lam k ≤ c * ((k' : ℝ) - (k : ℝ))

theorem jumpRateSublinear_def :
    JumpRateSublinear = fun lam : ℕ → ℝ ↦
      lam 0 = 0 ∧ (∀ k : ℕ, 0 < k → 0 < lam k) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ k k' : ℕ, k ≤ k' → lam k' - lam k ≤ c * ((k' : ℝ) - (k : ℝ)) :=
  rfl

theorem jumpRateSublinear_iff (lam : ℕ → ℝ) :
    JumpRateSublinear lam ↔
      lam 0 = 0 ∧ (∀ k : ℕ, 0 < k → 0 < lam k) ∧
        ∃ c : ℝ, 0 ≤ c ∧ ∀ k k' : ℕ, k ≤ k' → lam k' - lam k ≤ c * ((k' : ℝ) - (k : ℝ)) :=
  Iff.rfl

theorem JumpRateSublinear.zero {lam : ℕ → ℝ} (h : JumpRateSublinear lam) : lam 0 = 0 :=
  h.1

theorem JumpRateSublinear.pos {lam : ℕ → ℝ} (h : JumpRateSublinear lam) {k : ℕ} (hk : 0 < k) :
    0 < lam k :=
  h.2.1 k hk

theorem JumpRateSublinear.exists_lipschitz {lam : ℕ → ℝ} (h : JumpRateSublinear lam) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k k' : ℕ, k ≤ k' → lam k' - lam k ≤ c * ((k' : ℝ) - (k : ℝ)) :=
  h.2.2

theorem JumpRateSublinear.nonneg {lam : ℕ → ℝ} (h : JumpRateSublinear lam) (k : ℕ) :
    0 ≤ lam k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h.zero]
  · exact (h.pos hk).le

theorem JumpRateSublinear.le_mul {lam : ℕ → ℝ} (h : JumpRateSublinear lam) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, lam k ≤ c * (k : ℝ) := by
  obtain ⟨c, hc, hlip⟩ := h.exists_lipschitz
  refine ⟨c, hc, fun k ↦ ?_⟩
  have hk := hlip 0 k (Nat.zero_le k)
  rw [h.zero] at hk
  simpa using hk

/-- Spectral-gap drift condition on a zero-range jump rate: $\lambda$ is monotone nondecreasing
and increases by at least $\delta > 0$ over every fixed step $k \in \mathbb{N}$. -/
@[expose] def JumpRateSpectralGap (lam : ℕ → ℝ) : Prop :=
  Monotone lam ∧ ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n : ℕ, lam n + δ ≤ lam (n + k)

theorem jumpRateSpectralGap_def :
    JumpRateSpectralGap = fun lam : ℕ → ℝ ↦
      Monotone lam ∧ ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n : ℕ, lam n + δ ≤ lam (n + k) :=
  rfl

theorem jumpRateSpectralGap_iff (lam : ℕ → ℝ) :
    JumpRateSpectralGap lam ↔
      Monotone lam ∧ ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n : ℕ, lam n + δ ≤ lam (n + k) :=
  Iff.rfl

theorem JumpRateSpectralGap.monotone {lam : ℕ → ℝ} (h : JumpRateSpectralGap lam) :
    Monotone lam :=
  h.1

theorem JumpRateSpectralGap.exists_step_gap {lam : ℕ → ℝ} (h : JumpRateSpectralGap lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n : ℕ, lam n + δ ≤ lam (n + k) :=
  h.2

theorem JumpRateSpectralGap.exists_pos_step_gap {lam : ℕ → ℝ} (h : JumpRateSpectralGap lam) :
    ∃ (k : ℕ) (δ : ℝ), 0 < k ∧ 0 < δ ∧ ∀ n : ℕ, lam n + δ ≤ lam (n + k) := by
  obtain ⟨k, δ, hδ, hstep⟩ := h.exists_step_gap
  have hk : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
    have h0 := hstep 0
    rw [hk', Nat.add_zero] at h0
    linarith
  exact ⟨k, δ, hk, hδ, hstep⟩

theorem JumpRateSpectralGap.tendsto_atTop {lam : ℕ → ℝ} (h : JumpRateSpectralGap lam) :
    Tendsto lam atTop atTop := by
  obtain ⟨k, δ, hk, hδ, hstep⟩ := h.exists_pos_step_gap
  have hmul : ∀ m : ℕ, lam 0 + (m : ℝ) * δ ≤ lam (m * k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep (m * k)
      have h2 : (m + 1) * k = m * k + k := Nat.succ_mul m k
      rw [h2]
      push_cast
      linarith
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - lam 0) / δ)
  refine ⟨m * k, fun n hn ↦ ?_⟩
  have hM : M ≤ lam 0 + (m : ℝ) * δ := by
    have h1 : (M - lam 0) < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    linarith
  exact le_trans hM (le_trans (hmul m) (h.monotone hn))

/-! ### Section 2: Factorial Rate and Partition Function -/

/-- The generalized factorial $\lambda(k)! = \prod_{l=1}^k \lambda(l)$ associated with a jump
rate $\lambda : \mathbb{N} \to \mathbb{R}$. -/
@[expose] noncomputable def factorialRate (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ l ∈ Finset.Icc 1 k, lam l

theorem factorialRate_def :
    factorialRate = fun lam k ↦ ∏ l ∈ Finset.Icc 1 k, lam l :=
  rfl

theorem factorialRate_apply (lam : ℕ → ℝ) (k : ℕ) :
    factorialRate lam k = ∏ l ∈ Finset.Icc 1 k, lam l :=
  rfl

@[simp] theorem factorialRate_zero (lam : ℕ → ℝ) : factorialRate lam 0 = 1 := by
  simp [factorialRate]

@[simp] theorem factorialRate_one (lam : ℕ → ℝ) : factorialRate lam 1 = lam 1 := by
  simp [factorialRate]

theorem factorialRate_succ (lam : ℕ → ℝ) (k : ℕ) :
    factorialRate lam (k + 1) = factorialRate lam k * lam (k + 1) := by
  simp only [factorialRate]
  rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

theorem factorialRate_pos {lam : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (k : ℕ) :
    0 < factorialRate lam k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [factorialRate_succ]
    exact mul_pos ih (hpos (k + 1) (Nat.succ_pos k))

/-- The $k$-th summand $\varphi^k / \lambda(k)!$ of the zero-range partition function. -/
@[expose] noncomputable def partitionTerm (lam : ℕ → ℝ) (φ : ℝ) (k : ℕ) : ℝ :=
  φ ^ k / factorialRate lam k

theorem partitionTerm_def :
    partitionTerm = fun lam φ k ↦ φ ^ k / factorialRate lam k :=
  rfl

theorem partitionTerm_apply (lam : ℕ → ℝ) (φ : ℝ) (k : ℕ) :
    partitionTerm lam φ k = φ ^ k / factorialRate lam k :=
  rfl

@[simp] theorem partitionTerm_zero (lam : ℕ → ℝ) (φ : ℝ) : partitionTerm lam φ 0 = 1 := by
  simp [partitionTerm]

theorem partitionTerm_succ (lam : ℕ → ℝ) (φ : ℝ) (k : ℕ) :
    partitionTerm lam φ (k + 1) = partitionTerm lam φ k * φ / lam (k + 1) := by
  simp only [partitionTerm, pow_succ, factorialRate_succ]
  ring

theorem partitionTerm_zero_of_pos (lam : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    partitionTerm lam 0 k = 0 := by
  simp [partitionTerm, zero_pow hk.ne']

theorem partitionTerm_nonneg {lam : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < k → 0 < lam k)
    {φ : ℝ} (hφ : 0 ≤ φ) (k : ℕ) : 0 ≤ partitionTerm lam φ k :=
  div_nonneg (pow_nonneg hφ k) (factorialRate_pos hpos k).le

theorem partitionTerm_pos {lam : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < k → 0 < lam k)
    {φ : ℝ} (hφ : 0 < φ) (k : ℕ) : 0 < partitionTerm lam φ k :=
  div_pos (pow_pos hφ k) (factorialRate_pos hpos k)

theorem mul_lam_partitionTerm_succ {lam : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < k → 0 < lam k)
    (φ : ℝ) (k : ℕ) :
    lam (k + 1) * partitionTerm lam φ (k + 1) = φ * partitionTerm lam φ k := by
  rw [partitionTerm_succ, mul_div_cancel₀ _ (hpos (k + 1) (Nat.succ_pos k)).ne']
  ring

/-- The grand-canonical partition function $Z(\varphi) = \sum_{k=0}^\infty \varphi^k / \lambda(k)!$
of the zero-range process. -/
@[expose] noncomputable def partitionFunction (lam : ℕ → ℝ) (φ : ℝ) : ℝ :=
  ∑' k : ℕ, partitionTerm lam φ k

theorem partitionFunction_def :
    partitionFunction = fun lam φ ↦ ∑' k : ℕ, partitionTerm lam φ k :=
  rfl

theorem partitionFunction_apply (lam : ℕ → ℝ) (φ : ℝ) :
    partitionFunction lam φ = ∑' k : ℕ, partitionTerm lam φ k :=
  rfl

private lemma summable_partitionTerm_nonneg_aux {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {R : ℝ} (hR : 0 ≤ R) : Summable (fun k : ℕ ↦ partitionTerm lam R k) := by
  rw [tendsto_atTop_atTop] at hinf
  obtain ⟨K, hK⟩ := hinf (2 * R)
  have hle : ∀ j : ℕ,
      partitionTerm lam R (K + j) ≤ partitionTerm lam R K * (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, partitionTerm_succ, pow_succ, ← mul_assoc]
      have hlam_ge : 2 * R ≤ lam (K + j + 1) := hK (K + j + 1) (by omega)
      have hlam_pos : 0 < lam (K + j + 1) := hpos (K + j + 1) (Nat.succ_pos _)
      have hstep : R / lam (K + j + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hlam_pos (by positivity : (0 : ℝ) < 2)]
        linarith
      calc
        partitionTerm lam R (K + j) * R / lam (K + j + 1)
            = partitionTerm lam R (K + j) * (R / lam (K + j + 1)) := by ring
        _ ≤ partitionTerm lam R K * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) := by
          gcongr
          exact mul_nonneg (partitionTerm_nonneg hpos hR K) (by positivity)
  have hgeom : Summable (fun j : ℕ ↦ partitionTerm lam R K * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hshift : Summable (fun j : ℕ ↦ partitionTerm lam R (j + K)) := by
    have h0 := Summable.of_nonneg_of_le (fun j ↦ partitionTerm_nonneg hpos hR (K + j)) hle hgeom
    simpa [Nat.add_comm] using h0
  exact (summable_nat_add_iff K).mp hshift

/-- Polynomial-weighted absolute summability of the partition series for every
$\varphi \in \mathbb{R}$ and exponent $m \in \mathbb{N}$. -/
theorem summable_pow_mul_abs_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (m : ℕ) (φ : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * |partitionTerm lam φ k|) := by
  let R : ℝ := 2 * |φ| + 2
  have hR_pos : 0 < R := by positivity
  have hsumR : Summable (fun k : ℕ ↦ partitionTerm lam R k) :=
    summable_partitionTerm_nonneg_aux hpos hinf hR_pos.le
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one m (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ m * (1 / 2 : ℝ) ^ k ≤ 1 := by
    have hlt := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact hlt.mono fun k hk ↦ hk.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have hle : ∀ j : ℕ, ((K + j : ℕ) : ℝ) ^ m * |partitionTerm lam φ (K + j)| ≤
      partitionTerm lam R (K + j) := by
    intro j
    set n := K + j
    have hfac_pos : 0 < factorialRate lam n := factorialRate_pos hpos n
    have hratio : |φ| / R ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    have habs : |partitionTerm lam φ n| = (|φ| / R) ^ n * partitionTerm lam R n := by
      simp only [partitionTerm, abs_div, abs_pow, abs_of_pos hfac_pos]
      rw [div_pow, div_mul_div_comm, mul_comm (|φ| ^ n)]
      exact (mul_div_mul_left _ _ (pow_ne_zero n hR_pos.ne')).symm
    rw [habs, ← mul_assoc]
    have h1 : (n : ℝ) ^ m * (|φ| / R) ^ n ≤ 1 := by
      calc
        (n : ℝ) ^ m * (|φ| / R) ^ n ≤ (n : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
          gcongr
        _ ≤ 1 := hK n (Nat.le_add_right K j)
    calc
      (n : ℝ) ^ m * (|φ| / R) ^ n * partitionTerm lam R n
          ≤ 1 * partitionTerm lam R n := by
        gcongr
        exact partitionTerm_nonneg hpos hR_pos.le n
      _ = partitionTerm lam R n := one_mul _
  have hshift : Summable (fun j : ℕ ↦ ((j + K : ℕ) : ℝ) ^ m * |partitionTerm lam φ (j + K)|) := by
    have h0 := Summable.of_nonneg_of_le (fun j ↦ by positivity) hle
      (by simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hsumR)
    simpa [Nat.add_comm] using h0
  exact (summable_nat_add_iff K).mp hshift

theorem summable_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ : ℝ) :
    Summable (fun k : ℕ ↦ partitionTerm lam φ k) := by
  have h := summable_pow_mul_abs_partitionTerm hpos hinf 0 φ
  simp only [pow_zero, one_mul] at h
  exact h.of_abs

theorem summable_pow_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (m : ℕ) (φ : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * partitionTerm lam φ k) := by
  have h := summable_pow_mul_abs_partitionTerm hpos hinf m φ
  refine Summable.of_abs ?_
  convert h using 1
  ext k
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) m)]

theorem summable_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) * partitionTerm lam φ k) := by
  simpa using summable_pow_mul_partitionTerm hpos hinf 1 φ

theorem summable_sq_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ : ℝ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * partitionTerm lam φ k) :=
  summable_pow_mul_partitionTerm hpos hinf 2 φ

@[simp] theorem partitionFunction_zero (lam : ℕ → ℝ) : partitionFunction lam 0 = 1 := by
  rw [partitionFunction_apply, tsum_eq_single 0]
  · simp
  · intro k hk
    exact partitionTerm_zero_of_pos lam (Nat.pos_of_ne_zero hk)

theorem one_le_partitionFunction {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) : 1 ≤ partitionFunction lam φ := by
  rw [partitionFunction_apply]
  have h0 : partitionTerm lam φ 0 = 1 := partitionTerm_zero lam φ
  rw [← h0]
  exact (summable_partitionTerm hpos hinf φ).le_tsum 0
    (fun k _ ↦ partitionTerm_nonneg hpos hφ k)

theorem partitionFunction_pos {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) : 0 < partitionFunction lam φ :=
  lt_of_lt_of_le zero_lt_one (one_le_partitionFunction hpos hinf hφ)

/-- Termwise differentiation of polynomial-weighted partition sums on all of $\mathbb{R}$. -/
theorem hasDerivAt_tsum_pow_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    (m : ℕ) (φ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ m * partitionTerm lam y k)
      (∑' k : ℕ, (k : ℝ) ^ (m + 1) * φ ^ (k - 1) / factorialRate lam k) φ := by
  let R : ℝ := |φ| + 1
  have hR1 : 1 ≤ R := by linarith [abs_nonneg φ]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hmem : φ ∈ Set.Ioo (-R) R := by
    constructor <;> linarith [neg_abs_le φ, le_abs_self φ]
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by
    constructor <;> linarith
  have hu : Summable (fun k : ℕ ↦ (k : ℝ) ^ (m + 1) * partitionTerm lam R k) :=
    summable_pow_mul_partitionTerm hpos hinf (m + 1) R
  have hg : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      HasDerivAt (fun z : ℝ ↦ (k : ℝ) ^ m * partitionTerm lam z k)
        ((k : ℝ) ^ (m + 1) * y ^ (k - 1) / factorialRate lam k) y := by
    intro k y _
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ k) ((k : ℝ) * y ^ (k - 1)) y := hasDerivAt_pow k y
    have h2 : HasDerivAt (fun z : ℝ ↦ z ^ k / factorialRate lam k)
        ((k : ℝ) * y ^ (k - 1) / factorialRate lam k) y := h1.div_const (factorialRate lam k)
    have h3 := h2.const_mul ((k : ℝ) ^ m)
    have hfun : (fun z : ℝ ↦ (k : ℝ) ^ m * partitionTerm lam z k) =
        fun z : ℝ ↦ (k : ℝ) ^ m * (z ^ k / factorialRate lam k) := rfl
    have hval : (k : ℝ) ^ (m + 1) * y ^ (k - 1) / factorialRate lam k =
        (k : ℝ) ^ m * ((k : ℝ) * y ^ (k - 1) / factorialRate lam k) := by
      rw [pow_succ]; ring
    rwa [hfun, hval]
  have hg' : ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (-R) R →
      ‖(k : ℝ) ^ (m + 1) * y ^ (k - 1) / factorialRate lam k‖ ≤
        (k : ℝ) ^ (m + 1) * partitionTerm lam R k := by
    intro k y hy
    have hfac : 0 < factorialRate lam k := factorialRate_pos hpos k
    have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hfac]
    simp only [partitionTerm]
    rw [← mul_div_assoc]
    gcongr
    exact le_trans (pow_le_pow_left₀ (abs_nonneg y) hyR (k - 1))
      (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
  have hg0 : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * partitionTerm lam 0 k) :=
    summable_pow_mul_partitionTerm hpos hinf m 0
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0mem hg0 hmem

theorem hasDerivAt_partitionFunction {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ : ℝ) :
    HasDerivAt (partitionFunction lam)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * φ ^ k / factorialRate lam (k + 1)) φ := by
  have h0 := hasDerivAt_tsum_pow_mul_partitionTerm hpos hinf 0 φ
  have hfun : (fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 0 * partitionTerm lam y k) =
      partitionFunction lam := by
    ext y
    simp [partitionFunction_apply]
  rw [hfun] at h0
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * φ ^ (k - 1) / factorialRate lam k) := by
    let R : ℝ := |φ| + 1
    have hR1 : 1 ≤ R := by linarith [abs_nonneg φ]
    refine Summable.of_norm_bounded (summable_pow_mul_partitionTerm hpos hinf 1 R) (fun k ↦ ?_)
    have hfac : 0 < factorialRate lam k := factorialRate_pos hpos k
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hfac]
    simp only [partitionTerm, ← mul_div_assoc]
    gcongr
    exact le_trans (pow_le_pow_left₀ (abs_nonneg φ) (by linarith) (k - 1))
      (pow_le_pow_right₀ hR1 (Nat.sub_le k 1))
  have heq : (∑' k : ℕ, (k : ℝ) ^ (0 + 1) * φ ^ (k - 1) / factorialRate lam k) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * φ ^ k / factorialRate lam (k + 1) := by
    rw [hsum.tsum_eq_zero_add]
    simp
  rwa [heq] at h0

/-! ### Section 3: Mean Density, Variance, and Inverse Fugacity -/

/-- The mean particle density $R(\varphi) = Z(\varphi)^{-1} \sum_{k=0}^\infty k \varphi^k /
\lambda(k)!$ at fugacity $\varphi$. -/
@[expose] noncomputable def meanDensity (lam : ℕ → ℝ) (φ : ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) / partitionFunction lam φ

theorem meanDensity_def :
    meanDensity = fun lam φ ↦
      (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) / partitionFunction lam φ :=
  rfl

theorem meanDensity_apply (lam : ℕ → ℝ) (φ : ℝ) :
    meanDensity lam φ = (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) / partitionFunction lam φ :=
  rfl

/-- The variance of single-site occupancy under the equilibrium measure at fugacity $\varphi$. -/
@[expose] noncomputable def varianceDensity (lam : ℕ → ℝ) (φ : ℝ) : ℝ :=
  (∑' k : ℕ, ((k : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ k) /
    partitionFunction lam φ

theorem varianceDensity_def :
    varianceDensity = fun lam φ ↦
      (∑' k : ℕ, ((k : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ k) /
        partitionFunction lam φ :=
  rfl

theorem varianceDensity_apply (lam : ℕ → ℝ) (φ : ℝ) :
    varianceDensity lam φ =
      (∑' k : ℕ, ((k : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ k) /
        partitionFunction lam φ :=
  rfl

@[simp] theorem meanDensity_zero (lam : ℕ → ℝ) : meanDensity lam 0 = 0 := by
  rw [meanDensity_apply, partitionFunction_zero, div_one]
  convert tsum_zero with k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [partitionTerm_zero_of_pos lam hk]

theorem meanDensity_nonneg {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ meanDensity lam φ := by
  rw [meanDensity_apply]
  refine div_nonneg ?_ (partitionFunction_pos hpos hinf hφ).le
  exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (partitionTerm_nonneg hpos hφ k)

theorem meanDensity_pos {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 < φ) : 0 < meanDensity lam φ := by
  rw [meanDensity_apply]
  refine div_pos ?_ (partitionFunction_pos hpos hinf hφ.le)
  have h1 : 0 < (1 : ℝ) * partitionTerm lam φ 1 := by
    rw [one_mul]
    exact partitionTerm_pos hpos hφ 1
  have hle : (1 : ℝ) * partitionTerm lam φ 1 ≤ ∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k := by
    simpa using (summable_mul_partitionTerm hpos hinf φ).le_tsum 1
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg k) (partitionTerm_nonneg hpos hφ.le k))
  exact lt_of_lt_of_le h1 hle

private lemma summable_sub_sq_mul_partitionTerm {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (φ c : ℝ) :
    Summable (fun k : ℕ ↦ ((k : ℝ) - c) ^ 2 * partitionTerm lam φ k) := by
  have h0 := summable_partitionTerm hpos hinf φ
  have h1 := summable_mul_partitionTerm hpos hinf φ
  have h2 := summable_sq_mul_partitionTerm hpos hinf φ
  have hcomb := (h2.sub (h1.mul_left (2 * c))).add (h0.mul_left (c ^ 2))
  convert hcomb using 1
  ext k
  ring

theorem varianceDensity_eq_second_moment_sub_sq {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) :
    varianceDensity lam φ =
      (∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k) / partitionFunction lam φ -
        (meanDensity lam φ) ^ 2 := by
  set R := meanDensity lam φ
  set Z := partitionFunction lam φ
  have hZ : Z ≠ 0 := (partitionFunction_pos hpos hinf hφ).ne'
  have h0 := summable_partitionTerm hpos hinf φ
  have h1 := summable_mul_partitionTerm hpos hinf φ
  have h2 := summable_sq_mul_partitionTerm hpos hinf φ
  have hnum : (∑' k : ℕ, ((k : ℝ) - R) ^ 2 * partitionTerm lam φ k) =
      (∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k) -
        2 * R * (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) + R ^ 2 * Z := by
    have heq : (fun k : ℕ ↦ ((k : ℝ) - R) ^ 2 * partitionTerm lam φ k) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 * partitionTerm lam φ k -
          2 * R * ((k : ℝ) * partitionTerm lam φ k)) + R ^ 2 * partitionTerm lam φ k := by
      ext k; ring
    rw [heq, (h2.sub (h1.mul_left (2 * R))).tsum_add (h0.mul_left (R ^ 2)),
      h2.tsum_sub (h1.mul_left (2 * R)), tsum_mul_left, tsum_mul_left]
    rfl
  rw [varianceDensity_apply, hnum]
  have hRZ : ∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k = R * Z := by
    rw [show R = (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) / Z from rfl, div_mul_cancel₀ _ hZ]
  have hnum' : (∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k) -
      2 * R * (∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k) + R ^ 2 * Z =
      (∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k) - R ^ 2 * Z := by
    rw [hRZ]; ring
  rw [hnum', sub_div, mul_div_cancel_right₀ _ hZ]

theorem varianceDensity_nonneg {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) : 0 ≤ varianceDensity lam φ := by
  rw [varianceDensity_apply]
  refine div_nonneg ?_ (partitionFunction_pos hpos hinf hφ).le
  exact tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (partitionTerm_nonneg hpos hφ k)

theorem varianceDensity_pos {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 < φ) : 0 < varianceDensity lam φ := by
  rw [varianceDensity_apply]
  refine div_pos ?_ (partitionFunction_pos hpos hinf hφ.le)
  have hsum := summable_sub_sq_mul_partitionTerm hpos hinf φ (meanDensity lam φ)
  have hnn : ∀ k : ℕ, 0 ≤ ((k : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ k :=
    fun k ↦ mul_nonneg (sq_nonneg _) (partitionTerm_nonneg hpos hφ.le k)
  by_cases hR : meanDensity lam φ = 0
  · have h1 : 0 < ((1 : ℕ) : ℝ) - meanDensity lam φ := by simp [hR]
    have ht1 : 0 < (((1 : ℕ) : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ 1 :=
      mul_pos (sq_pos_of_pos h1) (partitionTerm_pos hpos hφ 1)
    exact lt_of_lt_of_le ht1 (hsum.le_tsum 1 fun k _ ↦ hnn k)
  · have ht0 : 0 < (((0 : ℕ) : ℝ) - meanDensity lam φ) ^ 2 * partitionTerm lam φ 0 := by
      rw [Nat.cast_zero, zero_sub, neg_sq, partitionTerm_zero, mul_one]
      exact sq_pos_of_ne_zero hR
    exact lt_of_lt_of_le ht0 (hsum.le_tsum 0 fun k _ ↦ hnn k)

theorem hasDerivAt_meanDensity_zero {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    HasDerivAt (meanDensity lam) (1 / lam 1) 0 := by
  have hN := hasDerivAt_tsum_pow_mul_partitionTerm hpos hinf 1 0
  have hZ := hasDerivAt_tsum_pow_mul_partitionTerm hpos hinf 0 0
  have hN_val : (∑' k : ℕ, (k : ℝ) ^ 1 * partitionTerm lam 0 k) = 0 := by
    convert tsum_zero with k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp [partitionTerm_zero_of_pos lam hk]
  have hZ_val : (∑' k : ℕ, (k : ℝ) ^ 0 * partitionTerm lam 0 k) = 1 := by
    simpa [partitionFunction_apply] using partitionFunction_zero lam
  have hN_deriv : (∑' k : ℕ, (k : ℝ) ^ (1 + 1) * (0 : ℝ) ^ (k - 1) / factorialRate lam k) =
      1 / lam 1 := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · simp [zero_pow (Nat.succ_ne_zero k)]
  have hdiv := hN.div hZ (by rw [hZ_val]; exact one_ne_zero)
  have hfun : ((fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 1 * partitionTerm lam y k) /
      (fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 0 * partitionTerm lam y k)) = meanDensity lam := by
    ext y
    simp [meanDensity_apply, partitionFunction_apply]
  rw [hfun, hN_val, hZ_val, hN_deriv] at hdiv
  simpa using hdiv

theorem hasDerivAt_meanDensity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 < φ) :
    HasDerivAt (meanDensity lam) (varianceDensity lam φ / φ) φ := by
  have hN := hasDerivAt_tsum_pow_mul_partitionTerm hpos hinf 1 φ
  have hZ := hasDerivAt_tsum_pow_mul_partitionTerm hpos hinf 0 φ
  have hZ_pos : 0 < partitionFunction lam φ := partitionFunction_pos hpos hinf hφ.le
  have hZ_ne : (∑' k : ℕ, (k : ℝ) ^ 0 * partitionTerm lam φ k) ≠ 0 := by
    simpa [partitionFunction_apply] using hZ_pos.ne'
  have hmul_deriv : ∀ m : ℕ,
      (∑' k : ℕ, (k : ℝ) ^ (m + 1) * φ ^ (k - 1) / factorialRate lam k) =
        (∑' k : ℕ, (k : ℝ) ^ (m + 1) * partitionTerm lam φ k) / φ := by
    intro m
    rw [eq_div_iff hφ.ne', ← tsum_mul_right]
    congr 1
    ext k
    rcases k with _ | k
    · simp
    · simp only [partitionTerm, Nat.add_sub_cancel, pow_succ]
      ring
  have hdiv := hN.div hZ hZ_ne
  have hfun : ((fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 1 * partitionTerm lam y k) /
      (fun y : ℝ ↦ ∑' k : ℕ, (k : ℝ) ^ 0 * partitionTerm lam y k)) = meanDensity lam := by
    ext y
    simp [meanDensity_apply, partitionFunction_apply]
  rw [hfun, hmul_deriv 1, hmul_deriv 0] at hdiv
  convert hdiv using 1
  rw [varianceDensity_eq_second_moment_sub_sq hpos hinf hφ.le, meanDensity_apply,
    partitionFunction_apply]
  simp only [zero_add, pow_zero, one_mul, pow_one]
  set Z := ∑' k : ℕ, partitionTerm lam φ k
  set M1 := ∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k
  set M2 := ∑' k : ℕ, (k : ℝ) ^ 2 * partitionTerm lam φ k
  have hZ' : Z ≠ 0 := by simpa [Z, partitionFunction_apply] using hZ_pos.ne'
  field_simp [hZ', hφ.ne']

theorem continuousOn_meanDensity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    ContinuousOn (meanDensity lam) (Set.Ici 0) := by
  intro φ hφ
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hφ) with rfl | hφ_pos
  · exact (hasDerivAt_meanDensity_zero hpos hinf).continuousAt.continuousWithinAt
  · exact (hasDerivAt_meanDensity hpos hinf hφ_pos).continuousAt.continuousWithinAt

theorem strictMonoOn_meanDensity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    StrictMonoOn (meanDensity lam) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_meanDensity hpos hinf) ?_
  intro φ hφ
  rw [interior_Ici] at hφ
  have hφ_pos : 0 < φ := hφ
  rw [(hasDerivAt_meanDensity hpos hinf hφ_pos).deriv]
  exact div_pos (varianceDensity_pos hpos hinf hφ_pos) hφ_pos

theorem tendsto_meanDensity_atTop {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    Tendsto (meanDensity lam) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (max B 0)
  have hB : B ≤ (M : ℝ) := le_trans (le_max_left B 0) hM.le
  have hratio_zero : ∀ k ∈ Finset.range (M + 1),
      Tendsto (fun φ : ℝ ↦ partitionTerm lam φ k / partitionTerm lam φ (M + 1)) atTop (𝓝 0) := by
    intro k hk
    have hk_lt : k < M + 1 := Finset.mem_range.mp hk
    have hsub_pos : 0 < M + 1 - k := Nat.sub_pos_of_lt hk_lt
    let c : ℝ := factorialRate lam (M + 1) / factorialRate lam k
    have hinv : Tendsto (fun φ : ℝ ↦ c * (φ ^ (M + 1 - k))⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun φ : ℝ ↦ φ ^ (M + 1 - k)) atTop atTop :=
        tendsto_pow_atTop hsub_pos.ne'
      simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul c
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with φ hφ
    have hfac1 : factorialRate lam (M + 1) ≠ 0 := (factorialRate_pos hpos (M + 1)).ne'
    have hfac2 : factorialRate lam k ≠ 0 := (factorialRate_pos hpos k).ne'
    have hpow_eq : φ ^ (M + 1) = φ ^ k * φ ^ (M + 1 - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
    simp only [partitionTerm, c]
    rw [hpow_eq]
    field_simp [hfac1, hfac2, (pow_pos hφ k).ne', (pow_pos hφ (M + 1 - k)).ne']
  have hsum_zero : Tendsto (fun φ : ℝ ↦
      ∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k / partitionTerm lam φ (M + 1))
      atTop (𝓝 0) := by
    have hfin : ∀ s : Finset ℕ,
        (∀ k ∈ s, Tendsto (fun φ : ℝ ↦ partitionTerm lam φ k / partitionTerm lam φ (M + 1))
          atTop (𝓝 0)) →
        Tendsto (fun φ : ℝ ↦ ∑ k ∈ s, partitionTerm lam φ k / partitionTerm lam φ (M + 1))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp_rw [Finset.sum_insert ha]
        simpa using (hs a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hfin (Finset.range (M + 1)) hratio_zero
  have hε : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hev := hsum_zero.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Φ₀, hΦ₀⟩ := hev
  refine ⟨max Φ₀ 1, fun φ hφ ↦ ?_⟩
  have hφ_pos : 0 < φ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right Φ₀ 1) hφ)
  have hΦ_le : Φ₀ ≤ φ := le_trans (le_max_left Φ₀ 1) hφ
  have hZ_pos : 0 < partitionFunction lam φ := partitionFunction_pos hpos hinf hφ_pos.le
  have hterm_le_Z : partitionTerm lam φ (M + 1) ≤ partitionFunction lam φ := by
    rw [partitionFunction_apply]
    exact (summable_partitionTerm hpos hinf φ).le_tsum (M + 1)
      (fun k _ ↦ partitionTerm_nonneg hpos hφ_pos.le k)
  have hhead_le : (∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) / partitionFunction lam φ ≤
      1 / ((M : ℝ) + 1) := by
    have h1 : (∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) / partitionFunction lam φ ≤
        (∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) / partitionTerm lam φ (M + 1) := by
      gcongr
      · exact Finset.sum_nonneg fun k _ ↦ partitionTerm_nonneg hpos hφ_pos.le k
      · exact partitionTerm_pos hpos hφ_pos (M + 1)
    rw [Finset.sum_div (Finset.range (M + 1)) _ (partitionTerm lam φ (M + 1))] at h1
    exact le_trans h1 (hΦ₀ φ hΦ_le).le
  have htail_eq : ∑' k : ℕ, partitionTerm lam φ (k + (M + 1)) =
      partitionFunction lam φ - ∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k := by
    rw [partitionFunction_apply,
      ← (summable_partitionTerm hpos hinf φ).sum_add_tsum_nat_add (M + 1)]
    ring
  have hnum_ge : ((M : ℝ) + 1) * (∑' k : ℕ, partitionTerm lam φ (k + (M + 1))) ≤
      ∑' k : ℕ, (k : ℝ) * partitionTerm lam φ k := by
    have hsum1 := summable_mul_partitionTerm hpos hinf φ
    rw [← hsum1.sum_add_tsum_nat_add (M + 1)]
    have hhead_nn : 0 ≤ ∑ k ∈ Finset.range (M + 1), (k : ℝ) * partitionTerm lam φ k :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Nat.cast_nonneg k) (partitionTerm_nonneg hpos hφ_pos.le k)
    have htail_le : ((M : ℝ) + 1) * (∑' k : ℕ, partitionTerm lam φ (k + (M + 1))) ≤
        ∑' k : ℕ, ((k + (M + 1) : ℕ) : ℝ) * partitionTerm lam φ (k + (M + 1)) := by
      rw [← tsum_mul_left]
      have hst1 : Summable (fun k : ℕ ↦ ((M : ℝ) + 1) * partitionTerm lam φ (k + (M + 1))) :=
        ((summable_nat_add_iff (M + 1)).mpr (summable_partitionTerm hpos hinf φ)).mul_left _
      have hst2 : Summable (fun k : ℕ ↦
          ((k + (M + 1) : ℕ) : ℝ) * partitionTerm lam φ (k + (M + 1))) :=
        (summable_nat_add_iff (M + 1)).mpr hsum1
      refine hst1.tsum_le_tsum (fun k ↦ ?_) hst2
      have hk_ge : (M : ℝ) + 1 ≤ ((k + (M + 1) : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hk_ge (partitionTerm_nonneg hpos hφ_pos.le _)
    linarith
  have hmean_ge : (M : ℝ) ≤ meanDensity lam φ := by
    rw [meanDensity_apply, le_div_iff₀ hZ_pos]
    have h2 : (∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) ≤
        partitionFunction lam φ / ((M : ℝ) + 1) := by
      rw [div_le_iff₀ hZ_pos, one_div, inv_mul_eq_div] at hhead_le
      exact hhead_le
    have h3 : ((M : ℝ) + 1) * (partitionFunction lam φ -
        ∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) ≥ (M : ℝ) * partitionFunction lam φ := by
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hmul : ((M : ℝ) + 1) * (∑ k ∈ Finset.range (M + 1), partitionTerm lam φ k) ≤
          partitionFunction lam φ := by
        have := mul_le_mul_of_nonneg_left h2 hM1.le
        rwa [mul_div_cancel₀ _ hM1.ne'] at this
      linarith
    rw [htail_eq] at hnum_ge
    linarith
  exact le_trans hB hmean_ge

theorem surjOn_meanDensity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    Set.SurjOn (meanDensity lam) (Set.Ici 0) (Set.Ici 0) := by
  have h := intermediate_value_Ici (continuousOn_meanDensity hpos hinf)
    (tendsto_meanDensity_atTop hpos hinf)
  rwa [meanDensity_zero] at h

theorem existsUnique_meanDensity_eq {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃! φ : ℝ, 0 ≤ φ ∧ meanDensity lam φ = ρ := by
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := surjOn_meanDensity hpos hinf (Set.mem_Ici.mpr hρ)
  refine ⟨φ, ⟨Set.mem_Ici.mp hφ_mem, hφ_eq⟩, fun ψ ⟨hψ_nn, hψ_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_meanDensity hpos hinf).injOn (Set.mem_Ici.mpr hψ_nn) hφ_mem
    (hψ_eq.trans hφ_eq.symm)

/-- The inverse fugacity $\varphi(\rho)$ defined as the unique solution in $[0, \infty)$ to
$R(\varphi) = \rho$ for $\rho \ge 0$, and $0$ for $\rho < 0$. -/
@[expose] noncomputable def fugacity (lam : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  if 0 ≤ ρ then Function.invFunOn (meanDensity lam) (Set.Ici 0) ρ else 0

theorem fugacity_def :
    fugacity = fun lam ρ ↦
      if 0 ≤ ρ then Function.invFunOn (meanDensity lam) (Set.Ici 0) ρ else 0 :=
  rfl

theorem fugacity_of_neg (lam : ℕ → ℝ) {ρ : ℝ} (hρ : ρ < 0) : fugacity lam ρ = 0 := by
  rw [fugacity, ite_eq_right_iff.mpr fun h ↦ absurd h hρ.not_ge]

theorem fugacity_nonneg {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) (ρ : ℝ) :
    0 ≤ fugacity lam ρ := by
  by_cases hρ : 0 ≤ ρ
  · rw [fugacity, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]
    exact Set.mem_Ici.mp (Function.invFunOn_mem (surjOn_meanDensity hpos hinf hρ))
  · rw [fugacity, ite_eq_right_iff.mpr fun h ↦ absurd h hρ]

theorem meanDensity_fugacity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : meanDensity lam (fugacity lam ρ) = ρ := by
  rw [fugacity, ite_eq_left_iff.mpr fun h ↦ absurd hρ h]
  exact Function.invFunOn_eq (surjOn_meanDensity hpos hinf hρ)

theorem fugacity_meanDensity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {φ : ℝ} (hφ : 0 ≤ φ) : fugacity lam (meanDensity lam φ) = φ := by
  have hρ : 0 ≤ meanDensity lam φ := meanDensity_nonneg hpos hinf hφ
  exact (strictMonoOn_meanDensity hpos hinf).injOn
    (Set.mem_Ici.mpr (fugacity_nonneg hpos hinf _)) (Set.mem_Ici.mpr hφ)
    (meanDensity_fugacity hpos hinf hρ)

@[simp] theorem fugacity_zero {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    fugacity lam 0 = 0 := by
  simpa [meanDensity_zero] using fugacity_meanDensity hpos hinf le_rfl

theorem fugacity_pos_of_pos {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) : 0 < fugacity lam ρ := by
  have hnn := fugacity_nonneg hpos hinf ρ
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have h1 := meanDensity_fugacity hpos hinf hρ.le
  rw [← h0, meanDensity_zero] at h1
  linarith

theorem strictMonoOn_fugacity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    StrictMonoOn (fugacity lam) (Set.Ici 0) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  by_contra hge
  push Not at hge
  have h1 : meanDensity lam (fugacity lam ρ₂) ≤ meanDensity lam (fugacity lam ρ₁) :=
    (strictMonoOn_meanDensity hpos hinf).monotoneOn
      (Set.mem_Ici.mpr (fugacity_nonneg hpos hinf ρ₂))
      (Set.mem_Ici.mpr (fugacity_nonneg hpos hinf ρ₁)) hge
  rw [meanDensity_fugacity hpos hinf hρ₁, meanDensity_fugacity hpos hinf hρ₂] at h1
  linarith

theorem continuousOn_fugacity {lam : ℕ → ℝ}
    (hpos : ∀ k : ℕ, 0 < k → 0 < lam k) (hinf : Tendsto lam atTop atTop) :
    ContinuousOn (fugacity lam) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro ρ hρ ε hε
  have hρ_nn : 0 ≤ ρ := Set.mem_Ici.mp hρ
  set φ := fugacity lam ρ
  have hφ_nn : 0 ≤ φ := fugacity_nonneg hpos hinf ρ
  have hRφ : meanDensity lam φ = ρ := meanDensity_fugacity hpos hinf hρ_nn
  let φ_hi := φ + ε / 2
  have hφ_hi_eq : φ_hi = φ + ε / 2 := rfl
  have hφ_hi_nn : 0 ≤ φ_hi := by dsimp [φ_hi]; linarith
  have hφ_lt_hi : φ < φ_hi := by linarith
  have hR_lt_hi : ρ < meanDensity lam φ_hi := by
    rw [← hRφ]
    exact strictMonoOn_meanDensity hpos hinf hφ_nn hφ_hi_nn hφ_lt_hi
  by_cases hφ0 : φ = 0
  · refine ⟨meanDensity lam φ_hi - ρ, sub_pos.mpr hR_lt_hi, fun ρ' hρ' hdist ↦ ?_⟩
    have hρ'_nn : 0 ≤ ρ' := Set.mem_Ici.mp hρ'
    have hρ'_lt : ρ' < meanDensity lam φ_hi := by
      have := (abs_lt.mp (Real.dist_eq ρ' ρ ▸ hdist)).2
      linarith
    have hφ'_lt : fugacity lam ρ' < φ_hi := by
      rw [← fugacity_meanDensity hpos hinf hφ_hi_nn]
      exact strictMonoOn_fugacity hpos hinf hρ'_nn
        (meanDensity_nonneg hpos hinf hφ_hi_nn) hρ'_lt
    rw [Real.dist_eq, hφ0, sub_zero, abs_of_nonneg (fugacity_nonneg hpos hinf ρ')]
    linarith
  · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_nn (Ne.symm hφ0)
    let φ_lo := max 0 (φ - ε / 2)
    have hφ_lo_nn : 0 ≤ φ_lo := le_max_left _ _
    have hφ_lo_lt : φ_lo < φ := max_lt hφ_pos (by linarith)
    have hR_lo_lt : meanDensity lam φ_lo < ρ := by
      rw [← hRφ]
      exact strictMonoOn_meanDensity hpos hinf hφ_lo_nn hφ_nn hφ_lo_lt
    let δ := min (meanDensity lam φ_hi - ρ) (ρ - meanDensity lam φ_lo)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hR_lt_hi) (sub_pos.mpr hR_lo_lt)
    refine ⟨δ, hδ_pos, fun ρ' hρ' hdist ↦ ?_⟩
    have hρ'_nn : 0 ≤ ρ' := Set.mem_Ici.mp hρ'
    have hbounds := abs_lt.mp (Real.dist_eq ρ' ρ ▸ hdist)
    have hmin_left : δ ≤ meanDensity lam φ_hi - ρ := min_le_left _ _
    have hmin_right : δ ≤ ρ - meanDensity lam φ_lo := min_le_right _ _
    have hρ'_lt : ρ' < meanDensity lam φ_hi := by linarith
    have hρ'_gt : meanDensity lam φ_lo < ρ' := by linarith
    have hφ'_lt : fugacity lam ρ' < φ_hi := by
      rw [← fugacity_meanDensity hpos hinf hφ_hi_nn]
      exact strictMonoOn_fugacity hpos hinf hρ'_nn
        (meanDensity_nonneg hpos hinf hφ_hi_nn) hρ'_lt
    have hφ'_gt : φ_lo < fugacity lam ρ' := by
      rw [← fugacity_meanDensity hpos hinf hφ_lo_nn]
      exact strictMonoOn_fugacity hpos hinf
        (meanDensity_nonneg hpos hinf hφ_lo_nn) hρ'_nn hρ'_gt
    have hlo_ge : φ - ε / 2 ≤ φ_lo := le_max_right (0 : ℝ) (φ - ε / 2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end

end ProbabilityTheory.ZeroRange
