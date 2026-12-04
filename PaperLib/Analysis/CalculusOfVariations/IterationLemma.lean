module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Giaquinta–Giusti Algebraic Iteration Lemma

This module formalizes the Giaquinta–Giusti algebraic iteration lemma for absorbing a contractive
right-hand side across concentric intervals $[\varrho, R]$ in the presence of inverse power-law
singularities $(s - t)^{-\lambda}$ and $(s - t)^{-\mu}$.

## Main declarations

* `MeasureTheory.giaquintaGiustiConst`: explicit positive constant
  $C_0(\theta, \lambda) = (1 - \tau)^{-\lambda} (1 - \theta \tau^{-\lambda})^{-1}$ with
  $\tau = ((1 + \theta)/2)^{1/\lambda} \in (0, 1)$.
* `MeasureTheory.giaquintaGiustiConst_def`: definitional formula for
  `MeasureTheory.giaquintaGiustiConst`.
* `MeasureTheory.giaquintaGiustiConst_pos` and `MeasureTheory.one_lt_giaquintaGiustiConst`:
  positivity and lower bound $1 < C_0(\theta, \lambda)$ for $0 \le \theta < 1$ and $\lambda > 0$.
* `MeasureTheory.le_of_le_mul_add_rpow_inv`: the two-exponent Giaquinta–Giusti iteration inequality
  bounding $Z(\varrho)$ in terms of $(R - \varrho)^{-\lambda}$, $(R - \varrho)^{-\mu}$, and $C$.
* `MeasureTheory.le_of_le_mul_add_rpow_inv_of_mem_Ico`: interior estimate at every
  $r \in [\varrho, R)$ in terms of $R - r$.
* `MeasureTheory.le_of_le_mul_add_rpow_inv_single`: single-exponent specialization ($B = 0$).
-/

public section

open Filter Set Topology

namespace MeasureTheory

section GiaquintaGiusti

private noncomputable def giaquintaGiustiStep (θ lam : ℝ) : ℝ :=
  ((1 + θ) / 2) ^ (1 / lam)

private lemma giaquintaGiustiStep_pos {θ lam : ℝ} (hθ₀ : 0 ≤ θ) :
    0 < giaquintaGiustiStep θ lam :=
  Real.rpow_pos_of_pos (by linarith) _

private lemma giaquintaGiustiStep_lt_one {θ lam : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hlam : 0 < lam) :
    giaquintaGiustiStep θ lam < 1 :=
  Real.rpow_lt_one (by linarith) (by linarith) (one_div_pos.mpr hlam)

private lemma giaquintaGiustiStep_rpow {θ lam : ℝ} (hθ₀ : 0 ≤ θ) (hlam : 0 < lam) :
    giaquintaGiustiStep θ lam ^ lam = (1 + θ) / 2 := by
  dsimp only [giaquintaGiustiStep]
  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hlam.ne', Real.rpow_one]

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hmul : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - r) * ∑ j ∈ Finset.range n, r ^ j ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hr₀ n]
  simpa only [mul_one] using (le_inv_mul_iff₀ h1r).mpr hle

/-- Explicit positive constant
$C_0(\theta, \lambda) = (1 - \tau)^{-\lambda} (1 - \theta \tau^{-\lambda})^{-1}$ with
$\tau = ((1 + \theta)/2)^{1/\lambda}$ appearing in the Giaquinta–Giusti iteration lemma. -/
noncomputable def giaquintaGiustiConst (θ lam : ℝ) : ℝ :=
  let τ : ℝ := ((1 + θ) / 2) ^ (1 / lam)
  ((1 - τ) ^ lam)⁻¹ * (1 - θ * (τ ^ lam)⁻¹)⁻¹

/-- Definitional formula for `MeasureTheory.giaquintaGiustiConst`. -/
theorem giaquintaGiustiConst_def (θ lam : ℝ) :
    giaquintaGiustiConst θ lam =
      ((1 - ((1 + θ) / 2) ^ (1 / lam)) ^ lam)⁻¹ *
        (1 - θ * ((((1 + θ) / 2) ^ (1 / lam)) ^ lam)⁻¹)⁻¹ := by
  rw [giaquintaGiustiConst]

/-- For `0 ≤ θ < 1` and `0 < lam`, the Giaquinta–Giusti constant satisfies
`1 < giaquintaGiustiConst θ lam`. -/
theorem one_lt_giaquintaGiustiConst {θ lam : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hlam : 0 < lam) :
    1 < giaquintaGiustiConst θ lam := by
  have hτ_pos : 0 < giaquintaGiustiStep θ lam := giaquintaGiustiStep_pos hθ₀
  have hτ_lt1 : giaquintaGiustiStep θ lam < 1 := giaquintaGiustiStep_lt_one hθ₀ hθ₁ hlam
  have h1mτ_pos : 0 < 1 - giaquintaGiustiStep θ lam := sub_pos.mpr hτ_lt1
  have h1mτ_lt1 : 1 - giaquintaGiustiStep θ lam < 1 := by linarith
  have h1mτ_rpow_pos : 0 < (1 - giaquintaGiustiStep θ lam) ^ lam :=
    Real.rpow_pos_of_pos h1mτ_pos lam
  have h1mτ_rpow_lt1 : (1 - giaquintaGiustiStep θ lam) ^ lam < 1 :=
    Real.rpow_lt_one h1mτ_pos.le h1mτ_lt1 hlam
  have hfirst : 1 < ((1 - giaquintaGiustiStep θ lam) ^ lam)⁻¹ :=
    one_lt_inv₀ h1mτ_rpow_pos |>.mpr h1mτ_rpow_lt1
  have hτ_pow : giaquintaGiustiStep θ lam ^ lam = (1 + θ) / 2 :=
    giaquintaGiustiStep_rpow hθ₀ hlam
  have hr₀ : 0 ≤ θ * (giaquintaGiustiStep θ lam ^ lam)⁻¹ :=
    mul_nonneg hθ₀ (inv_nonneg.mpr (Real.rpow_nonneg hτ_pos.le lam))
  have hr₁ : θ * (giaquintaGiustiStep θ lam ^ lam)⁻¹ < 1 := by
    rw [hτ_pow]
    have hpos : (0 : ℝ) < (1 + θ) / 2 := by linarith
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hsecond : 1 ≤ (1 - θ * (giaquintaGiustiStep θ lam ^ lam)⁻¹)⁻¹ :=
    one_le_inv₀ (sub_pos.mpr hr₁) |>.mpr (by linarith)
  change 1 < ((1 - giaquintaGiustiStep θ lam) ^ lam)⁻¹ *
    (1 - θ * (giaquintaGiustiStep θ lam ^ lam)⁻¹)⁻¹
  nlinarith

/-- Positivity of `MeasureTheory.giaquintaGiustiConst` for `0 ≤ θ < 1` and `0 < lam`. -/
theorem giaquintaGiustiConst_pos {θ lam : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hlam : 0 < lam) :
    0 < giaquintaGiustiConst θ lam :=
  zero_lt_one.trans (one_lt_giaquintaGiustiConst hθ₀ hθ₁ hlam)

/-- **Giaquinta–Giusti algebraic iteration lemma**: if `Z : ℝ → ℝ` is bounded above on `[ϱ, R]`
with `ϱ < R`, and satisfies
$$Z(t) \le \theta Z(s) + \frac{A}{(s - t)^\lambda} + \frac{B}{(s - t)^\mu} + C$$
for all `ϱ ≤ t < s ≤ R`, where `0 ≤ θ < 1`, `μ ≤ lam`, `0 < lam`, and `0 ≤ A, B, C`, then
$$Z(\varrho) \le C_0(\theta, \lambda)
  \left(\frac{A}{(R - \varrho)^\lambda} + \frac{B}{(R - \varrho)^\mu} + C\right).$$ -/
theorem le_of_le_mul_add_rpow_inv {ϱ R θ lam μ A B C : ℝ} {Z : ℝ → ℝ}
    (hϱR : ϱ < R) (hZ_bdd : ∃ M, ∀ t ∈ Icc ϱ R, Z t ≤ M)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hμlam : μ ≤ lam) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hZ : ∀ t s, ϱ ≤ t → t < s → s ≤ R →
      Z t ≤ θ * Z s + A / (s - t) ^ lam + B / (s - t) ^ μ + C) :
    Z ϱ ≤ giaquintaGiustiConst θ lam * (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C) := by
  obtain ⟨M, hM⟩ := hZ_bdd
  have hΔ_pos : 0 < R - ϱ := sub_pos.mpr hϱR
  let τ : ℝ := giaquintaGiustiStep θ lam
  have hτ_pos : 0 < τ := giaquintaGiustiStep_pos hθ₀
  have hτ_lt1 : τ < 1 := giaquintaGiustiStep_lt_one hθ₀ hθ₁ hlam
  have h1mτ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt1
  have h1mτ_le1 : 1 - τ ≤ 1 := by linarith
  have hτ_pow : τ ^ lam = (1 + θ) / 2 := giaquintaGiustiStep_rpow hθ₀ hlam
  have hτ_lam_pos : 0 < τ ^ lam := Real.rpow_pos_of_pos hτ_pos lam
  have hτ_lam_le1 : τ ^ lam ≤ 1 := Real.rpow_le_one hτ_pos.le hτ_lt1.le hlam.le
  have h1mτ_lam_pos : 0 < (1 - τ) ^ lam := Real.rpow_pos_of_pos h1mτ_pos lam
  have h1mτ_lam_le1 : (1 - τ) ^ lam ≤ 1 := Real.rpow_le_one h1mτ_pos.le h1mτ_le1 hlam.le
  let q : ℝ := (τ ^ lam)⁻¹
  have hq_ge1 : 1 ≤ q := one_le_inv₀ hτ_lam_pos |>.mpr hτ_lam_le1
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge1
  let r : ℝ := θ * q
  have hr₀ : 0 ≤ r := mul_nonneg hθ₀ hq_pos.le
  have hr₁ : r < 1 := by
    dsimp only [r, q]
    rw [hτ_pow]
    have hpos : (0 : ℝ) < (1 + θ) / 2 := by linarith
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  let t : ℕ → ℝ := fun k ↦ R - (R - ϱ) * τ ^ k
  have ht0 : t 0 = ϱ := by dsimp only [t]; simp
  have ht_mem : ∀ k, t k ∈ Icc ϱ R := fun k ↦ by
    dsimp only [t]
    have hpow_nn : 0 ≤ τ ^ k := pow_nonneg hτ_pos.le k
    have hpow_le : τ ^ k ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt1.le
    constructor <;> nlinarith
  have ht_lt : ∀ k, t k < t (k + 1) := fun k ↦ by
    dsimp only [t]
    have hpow_lt : τ ^ (k + 1) < τ ^ k := by
      rw [pow_succ]; nlinarith [pow_pos hτ_pos k]
    nlinarith
  have ht_diff : ∀ k, t (k + 1) - t k = (R - ϱ) * (1 - τ) * τ ^ k := fun k ↦ by
    dsimp only [t]; rw [pow_succ]; ring
  let K : ℝ := ((1 - τ) ^ lam)⁻¹ * (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C)
  have hK_nn : 0 ≤ K := by
    refine mul_nonneg (inv_nonneg.mpr h1mτ_lam_pos.le) ?_
    exact add_nonneg (add_nonneg (div_nonneg hA (Real.rpow_nonneg hΔ_pos.le lam))
      (div_nonneg hB (Real.rpow_nonneg hΔ_pos.le μ))) hC
  have hstep_inhom : ∀ j : ℕ,
      A / (t (j + 1) - t j) ^ lam + B / (t (j + 1) - t j) ^ μ + C ≤ K * q ^ j := fun j ↦ by
    have hτj_pos : 0 < τ ^ j := pow_pos hτ_pos j
    have h1mτ_inv_ge1 : 1 ≤ ((1 - τ) ^ lam)⁻¹ := one_le_inv₀ h1mτ_lam_pos |>.mpr h1mτ_lam_le1
    have hq_pow_ge1 : 1 ≤ q ^ j := one_le_pow₀ hq_ge1
    have htermA : A / (t (j + 1) - t j) ^ lam =
        ((1 - τ) ^ lam)⁻¹ * (A / (R - ϱ) ^ lam) * q ^ j := by
      rw [ht_diff j, Real.mul_rpow (mul_nonneg hΔ_pos.le h1mτ_pos.le) hτj_pos.le,
        Real.mul_rpow hΔ_pos.le h1mτ_pos.le]
      have hτj_lam : (τ ^ j) ^ lam = (τ ^ lam) ^ j := by
        rw [← Real.rpow_natCast τ j, ← Real.rpow_mul hτ_pos.le, mul_comm (j : ℝ) lam,
          Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
      rw [hτj_lam]
      dsimp only [q]
      rw [inv_pow]
      field_simp [h1mτ_lam_pos.ne', (Real.rpow_pos_of_pos hΔ_pos lam).ne',
        (pow_pos hτ_lam_pos j).ne']
    have htermB : B / (t (j + 1) - t j) ^ μ ≤
        ((1 - τ) ^ lam)⁻¹ * (B / (R - ϱ) ^ μ) * q ^ j := by
      have h1mτ_mu : (1 - τ) ^ lam ≤ (1 - τ) ^ μ :=
        Real.rpow_le_rpow_of_exponent_ge h1mτ_pos h1mτ_le1 hμlam
      have h1mτ_mu_pos : 0 < (1 - τ) ^ μ := Real.rpow_pos_of_pos h1mτ_pos μ
      have h1mτ_inv_le : ((1 - τ) ^ μ)⁻¹ ≤ ((1 - τ) ^ lam)⁻¹ :=
        inv_anti₀ h1mτ_lam_pos h1mτ_mu
      have hτ_mu : τ ^ lam ≤ τ ^ μ :=
        Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_lt1.le hμlam
      have hτ_mu_pos : 0 < τ ^ μ := Real.rpow_pos_of_pos hτ_pos μ
      have hq_mu_le : (τ ^ μ)⁻¹ ≤ q := inv_anti₀ hτ_lam_pos hτ_mu
      have hq_mu_pow_le : ((τ ^ μ)⁻¹) ^ j ≤ q ^ j :=
        pow_le_pow_left₀ (inv_nonneg.mpr hτ_mu_pos.le) hq_mu_le j
      have heqB : B / (t (j + 1) - t j) ^ μ =
          ((1 - τ) ^ μ)⁻¹ * (B / (R - ϱ) ^ μ) * ((τ ^ μ)⁻¹) ^ j := by
        rw [ht_diff j, Real.mul_rpow (mul_nonneg hΔ_pos.le h1mτ_pos.le) hτj_pos.le,
          Real.mul_rpow hΔ_pos.le h1mτ_pos.le]
        have hτj_mu : (τ ^ j) ^ μ = (τ ^ μ) ^ j := by
          rw [← Real.rpow_natCast τ j, ← Real.rpow_mul hτ_pos.le, mul_comm (j : ℝ) μ,
            Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
        rw [hτj_mu, inv_pow]
        field_simp [h1mτ_mu_pos.ne', (Real.rpow_pos_of_pos hΔ_pos μ).ne',
          (pow_pos hτ_mu_pos j).ne']
      rw [heqB]
      have hBΔ_nn : 0 ≤ B / (R - ϱ) ^ μ := div_nonneg hB (Real.rpow_nonneg hΔ_pos.le μ)
      calc ((1 - τ) ^ μ)⁻¹ * (B / (R - ϱ) ^ μ) * ((τ ^ μ)⁻¹) ^ j
          ≤ ((1 - τ) ^ lam)⁻¹ * (B / (R - ϱ) ^ μ) * ((τ ^ μ)⁻¹) ^ j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1mτ_inv_le hBΔ_nn)
              (pow_nonneg (inv_nonneg.mpr hτ_mu_pos.le) j)
        _ ≤ ((1 - τ) ^ lam)⁻¹ * (B / (R - ϱ) ^ μ) * q ^ j :=
            mul_le_mul_of_nonneg_left hq_mu_pow_le
              (mul_nonneg (inv_nonneg.mpr h1mτ_lam_pos.le) hBΔ_nn)
    have htermC : C ≤ ((1 - τ) ^ lam)⁻¹ * C * q ^ j := by
      have h1_le : 1 ≤ ((1 - τ) ^ lam)⁻¹ * q ^ j :=
        one_le_mul_of_one_le_of_one_le h1mτ_inv_ge1 hq_pow_ge1
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * (((1 - τ) ^ lam)⁻¹ * q ^ j) := mul_le_mul_of_nonneg_left h1_le hC
        _ = ((1 - τ) ^ lam)⁻¹ * C * q ^ j := by ring
    have hK_expand : K * q ^ j =
        ((1 - τ) ^ lam)⁻¹ * (A / (R - ϱ) ^ lam) * q ^ j +
          ((1 - τ) ^ lam)⁻¹ * (B / (R - ϱ) ^ μ) * q ^ j +
          ((1 - τ) ^ lam)⁻¹ * C * q ^ j := by
      dsimp only [K]; ring
    linarith [htermA, htermB, htermC, hK_expand]
  have hiter : ∀ k : ℕ, Z ϱ ≤ θ ^ k * Z (t k) + K * ∑ j ∈ Finset.range k, r ^ j := by
    intro k
    induction k with
    | zero => simp [ht0]
    | succ m ih =>
      have hstep := hZ (t m) (t (m + 1)) (ht_mem m).1 (ht_lt m) (ht_mem (m + 1)).2
      have hinhom := hstep_inhom m
      have hmul := mul_le_mul_of_nonneg_left (by linarith : Z (t m) ≤ θ * Z (t (m + 1)) + K * q ^ m)
        (pow_nonneg hθ₀ m)
      have hpow_θ : θ ^ m * (θ * Z (t (m + 1))) = θ ^ (m + 1) * Z (t (m + 1)) := by
        rw [pow_succ]; ring
      have hpow_r : θ ^ m * (K * q ^ m) = K * r ^ m := by
        dsimp only [r]; rw [mul_pow]; ring
      rw [Finset.sum_range_succ]
      linarith [ih, hmul, hpow_θ, hpow_r]
  have hbound : ∀ k : ℕ,
      Z ϱ ≤ θ ^ k * M + giaquintaGiustiConst θ lam *
        (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C) := fun k ↦ by
    have h1 := hiter k
    have h2 : θ ^ k * Z (t k) ≤ θ ^ k * M :=
      mul_le_mul_of_nonneg_left (hM (t k) (ht_mem k)) (pow_nonneg hθ₀ k)
    have h3 : K * ∑ j ∈ Finset.range k, r ^ j ≤
        giaquintaGiustiConst θ lam * (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C) := by
      calc K * ∑ j ∈ Finset.range k, r ^ j
          ≤ K * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr₀ hr₁ k) hK_nn
        _ = giaquintaGiustiConst θ lam * (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C) := by
            dsimp only [K, r, q, τ, giaquintaGiustiStep]
            rw [giaquintaGiustiConst_def]
            ring
    linarith
  have htend : Tendsto
      (fun k : ℕ ↦ θ ^ k * M + giaquintaGiustiConst θ lam *
        (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C))
      atTop
      (𝓝 (0 * M + giaquintaGiustiConst θ lam *
        (A / (R - ϱ) ^ lam + B / (R - ϱ) ^ μ + C))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const M).add_const _
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto' htend hbound

/-- Interior corollary of `MeasureTheory.le_of_le_mul_add_rpow_inv`: the same estimate holds at
every `r ∈ Set.Ico ϱ R` with `R - r` in place of `R - ϱ`. -/
theorem le_of_le_mul_add_rpow_inv_of_mem_Ico {ϱ R θ lam μ A B C r : ℝ} {Z : ℝ → ℝ}
    (hr : r ∈ Ico ϱ R) (hZ_bdd : ∃ M, ∀ t ∈ Icc ϱ R, Z t ≤ M)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hμlam : μ ≤ lam) (hlam : 0 < lam)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hZ : ∀ t s, ϱ ≤ t → t < s → s ≤ R →
      Z t ≤ θ * Z s + A / (s - t) ^ lam + B / (s - t) ^ μ + C) :
    Z r ≤ giaquintaGiustiConst θ lam * (A / (R - r) ^ lam + B / (R - r) ^ μ + C) := by
  obtain ⟨M, hM⟩ := hZ_bdd
  exact le_of_le_mul_add_rpow_inv hr.2
    ⟨M, fun t ht ↦ hM t ⟨hr.1.trans ht.1, ht.2⟩⟩
    hθ₀ hθ₁ hμlam hlam hA hB hC
    fun t s hrt hts hsR ↦ hZ t s (hr.1.trans hrt) hts hsR

/-- Single-exponent specialization of `MeasureTheory.le_of_le_mul_add_rpow_inv` with `B = 0`. -/
theorem le_of_le_mul_add_rpow_inv_single {ϱ R θ lam A C : ℝ} {Z : ℝ → ℝ}
    (hϱR : ϱ < R) (hZ_bdd : ∃ M, ∀ t ∈ Icc ϱ R, Z t ≤ M)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hlam : 0 < lam) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hZ : ∀ t s, ϱ ≤ t → t < s → s ≤ R → Z t ≤ θ * Z s + A / (s - t) ^ lam + C) :
    Z ϱ ≤ giaquintaGiustiConst θ lam * (A / (R - ϱ) ^ lam + C) := by
  have h := le_of_le_mul_add_rpow_inv (μ := lam) (B := 0) hϱR hZ_bdd
    hθ₀ hθ₁ le_rfl hlam hA le_rfl hC fun t s hϱt hts hsR ↦ by
      simpa only [zero_div, add_zero] using hZ t s hϱt hts hsR
  simpa only [zero_div, add_zero] using h

end GiaquintaGiusti

end MeasureTheory
