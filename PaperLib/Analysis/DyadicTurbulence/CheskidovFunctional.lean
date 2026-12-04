module

public import PaperLib.Analysis.DyadicTurbulence.InvariantBarrier

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.ProjIcc

/-!
# Truncated Functional Estimates and Riccati Blowup for Dyadic Cascades

This module defines the extended-real weighted initial Sobolev norm functional
$\mathcal{E}_{\lambda, s}(a)$ and space-time Besov–Sobolev integral
$\mathcal{I}_{\lambda, \sigma, T}(u)$, proves the truncated linear shell-functional inequality
with quadratic absorption of viscosity and forward transfer, establishes infinite-shell passage
estimates under $\mathcal{I}_{\lambda, \sigma, T}(u) < \top$, and proves the nonlinear Riccati
integral blowup lemma on $[0, 1]$.

## Main declarations

* `DyadicModel.weightedInitialEnergy`: extended-real weighted initial Sobolev norm functional
  $\mathcal{E}_{\lambda, s}(a) = \sum_{n=0}^\infty \lambda^{2 s (n + 1)} a_{n+1}^2 \in [0, \infty]$.
* `DyadicModel.spaceTimeBesovIntegral`: extended-real space-time Besov–Sobolev functional
  $\mathcal{I}_{\lambda, \sigma, T}(u) = \int_{(0, T]} (\sum_{n=0}^\infty \lambda^{2\sigma(n + 1)}
  u_{n+1}(t)^2)^{3/2}\,dt \in [0, \infty]$.
* `DyadicModel.cheskidov_truncated_functional_ineq`: truncated linear shell-functional inequality
  with quadratic absorption of viscosity and forward transfer.
* `DyadicModel.tendsto_boundary_terms_zero`: vanishing of high-wavenumber truncation boundary terms
  under finite space-time Besov–Sobolev norm.
* `DyadicModel.riccati_integral_contradiction`: integral Riccati finite-time blowup lemma on
  $[0, 1]$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DyadicModel

/-! ### Extended-real weighted initial energy and space-time Besov–Sobolev functional -/

/-- Extended-real weighted initial norm functional
$\mathcal{E}_{\lambda, s}(a) = \sum_{n=0}^\infty \lambda^{2 s (n + 1)} a_{n+1}^2 \in [0, \infty]$.
-/
noncomputable def weightedInitialEnergy (lam s : ℝ) (a : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2)

/-- Unfolding formula for `weightedInitialEnergy`. -/
theorem weightedInitialEnergy_def {lam s : ℝ} {a : ℕ → ℝ} :
    weightedInitialEnergy lam s a =
      ∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) :=
  rfl

/-- Extended-real space-time $L^3(0, T; H^\sigma)$ functional
$\mathcal{I}_{\lambda, \sigma, T}(u) = \int_{(0, T]} (\sum_{n=0}^\infty \lambda^{2\sigma(n + 1)}
u_{n+1}(t)^2)^{3/2}\,dt \in [0, \infty]$. -/
noncomputable def spaceTimeBesovIntegral (lam σ T : ℝ) (u : ℕ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 T,
    (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) ^
      (3 / 2 : ℝ)

/-- Unfolding formula for `spaceTimeBesovIntegral`. -/
theorem spaceTimeBesovIntegral_def {lam σ T : ℝ} {u : ℕ → ℝ → ℝ} :
    spaceTimeBesovIntegral lam σ T u =
      ∫⁻ t in Set.Ioc 0 T,
        (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) ^
          (3 / 2 : ℝ) :=
  rfl

/-- Weighted initial energy of the identically zero sequence is zero. -/
@[simp]
theorem weightedInitialEnergy_zero (lam s : ℝ) :
    weightedInitialEnergy lam s (fun _ ↦ 0) = 0 := by
  simp [weightedInitialEnergy]

/-- When the real-valued weighted initial series is summable and $\lambda \ge 0$,
`weightedInitialEnergy` agrees with `ENNReal.ofReal` of its `tsum`. -/
theorem weightedInitialEnergy_eq_ofReal_tsum {lam s : ℝ} {a : ℕ → ℝ} (hlam : 0 ≤ lam)
    (hsum : Summable (fun n : ℕ ↦ lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2)) :
    weightedInitialEnergy lam s a =
      ENNReal.ofReal (∑' n : ℕ, lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) := by
  rw [weightedInitialEnergy, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (Real.rpow_nonneg hlam _) (sq_nonneg _)) hsum]

/-- Space-time Besov–Sobolev integral of the identically zero trajectory is zero. -/
@[simp]
theorem spaceTimeBesovIntegral_zero_solution (lam σ T : ℝ) :
    spaceTimeBesovIntegral lam σ T (fun _ _ ↦ 0) = 0 := by
  simp [spaceTimeBesovIntegral]

/-- Monotonicity of `spaceTimeBesovIntegral` with respect to the Sobolev weight exponent $\sigma$
for $\lambda \ge 1$. -/
theorem spaceTimeBesovIntegral_mono_exponent {lam σ₁ σ₂ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 ≤ lam) (hσ : σ₁ ≤ σ₂) :
    spaceTimeBesovIntegral lam σ₁ T u ≤ spaceTimeBesovIntegral lam σ₂ T u := by
  refine lintegral_mono fun t ↦ ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ?_) (by norm_num)
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine Real.rpow_le_rpow_of_exponent_le hlam ?_
  have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Truncated linear shell-functional inequality and quadratic absorption -/

private lemma pointwise_cheskidov_truncated_sum {lam beta α : ℝ} {v : ℕ → ℝ}
    (hlam : 1 < lam) (hα_lo : -beta / 3 < α) (k₀ N : ℕ) (hkN : k₀ ≤ N) :
    let c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
    (c₁ / 2) * (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) ^ 2) -
      (1 / (2 * c₁)) * (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) -
      lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * v (N + 1) -
      (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) * v (N + 1) ^ 2 -
      lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * (v (N + 1) * v (N + 2)) ≤
      ∑ m ∈ Finset.Ico k₀ (N + 1),
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * dyadicRhs lam beta (fun _ _ ↦ 0) (fun k _ ↦ v k) m 0 := by
  intro c₁
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hc₁_pos : 0 < c₁ :=
    sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  rw [Finset.sum_Ico_succ_top hkN]
  have hrhs_term : ∀ m : ℕ,
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * dyadicRhs lam beta (fun _ _ ↦ 0) (fun k _ ↦ v k) m 0 =
        lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * v m ^ 2 -
        lam ^ ((α + 2) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) -
        lam ^ (α * ((m + 1 : ℕ) : ℝ) + beta * ((m + 2 : ℕ) : ℝ)) * (v (m + 1) * v (m + 2)) := by
    intro m
    rw [dyadicRhs_def]
    have h1 : lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (beta * ((m + 1 : ℕ) : ℝ)) =
        lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0]; congr 1; ring
    have h2 : lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (2 * ((m + 1 : ℕ) : ℝ)) =
        lam ^ ((α + 2) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0]; congr 1; ring
    have h3 : lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (beta * ((m + 2 : ℕ) : ℝ)) =
        lam ^ (α * ((m + 1 : ℕ) : ℝ) + beta * ((m + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0]
    calc lam ^ (α * ((m + 1 : ℕ) : ℝ)) *
            (0 - lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * v (m + 1) +
              lam ^ (beta * ((m + 1 : ℕ) : ℝ)) * v m ^ 2 -
              lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * v (m + 1) * v (m + 2))
        = (lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (beta * ((m + 1 : ℕ) : ℝ))) * v m ^ 2 -
            (lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (2 * ((m + 1 : ℕ) : ℝ))) * v (m + 1) -
            (lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (beta * ((m + 2 : ℕ) : ℝ))) *
              (v (m + 1) * v (m + 2)) := by ring
      _ = _ := by rw [h1, h2, h3]
  simp_rw [hrhs_term]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
  clear hkN
  induction d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, mul_zero, sub_zero]
    have hpos1 : 0 ≤ lam ^ ((α + beta) * ((k₀ + 1 : ℕ) : ℝ)) * v k₀ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (sq_nonneg _)
    have hpos2 :
        0 ≤ (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((k₀ + 1 : ℕ) : ℝ)) *
          v (k₀ + 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hlam0) _)) (sq_nonneg _)
    linarith
  | succ d ih =>
    have hk_le : k₀ ≤ k₀ + d := Nat.le_add_right k₀ d
    have hassoc : k₀ + (d + 1) = k₀ + d + 1 := (Nat.add_assoc k₀ d 1).symm
    rw [hassoc, Finset.sum_Ico_succ_top hk_le, Finset.sum_Ico_succ_top hk_le,
      Finset.sum_Ico_succ_top hk_le]
    set m : ℕ := k₀ + d
    have hyoung :
        lam ^ (α * ((m + 1 : ℕ) : ℝ) + beta * ((m + 2 : ℕ) : ℝ)) * (v (m + 1) * v (m + 2)) ≤
          (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) ^ 2 +
          (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) * v (m + 2) ^ 2 := by
      set x : ℝ := lam ^ (((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) / 2) * v (m + 1)
      set y : ℝ := lam ^ (((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) / 2) * v (m + 2)
      have hxy_sq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
      have hxy : x * y =
          lam ^ (α * ((m + 1 : ℕ) : ℝ) + beta * ((m + 2 : ℕ) : ℝ)) * (v (m + 1) * v (m + 2)) := by
        dsimp only [x, y]
        have hexp :
            lam ^ (((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) / 2) *
              lam ^ (((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) / 2) =
              lam ^ (α * ((m + 1 : ℕ) : ℝ) + beta * ((m + 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hlam0]; congr 1; push_cast; ring
        calc (lam ^ (((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) / 2) * v (m + 1)) *
                (lam ^ (((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) / 2) * v (m + 2))
            = (lam ^ (((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) / 2) *
                lam ^ (((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) / 2)) *
                (v (m + 1) * v (m + 2)) := by ring
          _ = _ := by rw [hexp]
      have hx2 : x ^ 2 =
          lam ^ ((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) ^ 2 := by
        dsimp only [x]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; congr 1; push_cast; ring
      have hy2 : y ^ 2 =
          lam ^ ((beta - α) / 2 + (α + beta) * ((m + 2 : ℕ) : ℝ)) * v (m + 2) ^ 2 := by
        dsimp only [y]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; congr 1; push_cast; ring
      nlinarith
    have hnet_coef :
        lam ^ ((α + beta) * ((m + 2 : ℕ) : ℝ)) -
          lam ^ ((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) =
          c₁ * lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) := by
      dsimp only [c₁]
      have h_a : lam ^ ((α + beta) * ((m + 2 : ℕ) : ℝ)) =
          lam ^ (α + beta) * lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0]; congr 1; push_cast; ring
      have h_b : lam ^ ((beta - α) / 2 + (α + beta) * ((m + 1 : ℕ) : ℝ)) =
          lam ^ ((beta - α) / 2) * lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0]
      rw [h_a, h_b]; ring
    have hcomp_sq :
        (c₁ / 2) * (lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) ^ 2) -
          (1 / (2 * c₁)) * lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ)) ≤
          c₁ * lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) ^ 2 -
            lam ^ ((α + 2) * ((m + 1 : ℕ) : ℝ)) * v (m + 1) := by
      set A : ℝ := lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ))
      set B : ℝ := lam ^ ((α + 2) * ((m + 1 : ℕ) : ℝ))
      have hA_pos : 0 < A := Real.rpow_pos_of_pos hlam0 _
      have hBA : B ^ 2 / A = lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ)) := by
        dsimp only [A, B]
        rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0),
          ← Real.rpow_sub hlam0]
        congr 1; push_cast; ring
      rw [← hBA]
      have hsq0 : 0 ≤ (c₁ * A * v (m + 1) - B) ^ 2 := sq_nonneg _
      have hcA_pos : 0 < 2 * c₁ * A := by positivity
      have hdiv := div_nonneg hsq0 (le_of_lt hcA_pos)
      have hident :
          c₁ * A * v (m + 1) ^ 2 - B * v (m + 1) -
            ((c₁ / 2) * (A * v (m + 1) ^ 2) - (1 / (2 * c₁)) * (B ^ 2 / A)) =
            (c₁ * A * v (m + 1) - B) ^ 2 / (2 * c₁ * A) := by
        field_simp [ne_of_gt hc₁_pos, ne_of_gt hA_pos]
        ring
      linarith
    have hm1_eq : k₀ + d + 1 = m + 1 := rfl
    have hm2_eq : m + 1 + 1 = m + 2 := rfl
    have hm3_eq : m + 1 + 2 = m + 3 := rfl
    rw [hm1_eq] at ih
    rw [hm2_eq, hm3_eq]
    nlinarith [ih, hyoung, hnet_coef, hcomp_sq]

/-- **Truncated linear functional inequality and quadratic absorption**: for $\lambda > 1$ and
$\alpha > -\frac{\beta}{3}$, setting $c_1 := \lambda^{\alpha + \beta} - \lambda^{(\beta - \alpha)/2}
> 0$, any unforced dyadic solution $u$ on $[0, T]$ satisfies the truncated quadratic-absorption
integral inequality over any $[s_1, s_2] \subseteq [0, T]$. -/
theorem cheskidov_truncated_functional_ineq {lam beta α T : ℝ} {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα_lo : -beta / 3 < α)
    (hu : IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u)
    (k₀ N : ℕ) (hkN : k₀ ≤ N) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    let c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
    (c₁ / 2) *
        (∑ m ∈ Finset.Ico k₀ N,
          lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (m + 1) τ ^ 2) -
      ((s₂ - s₁) / (2 * c₁)) *
        (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) -
      lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * (∫ τ in s₁..s₂, u (N + 1) τ) -
      (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ ^ 2) -
      lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ) ≤
      ∑ m ∈ Finset.Ico k₀ (N + 1),
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * (u (m + 1) s₂ - u (m + 1) s₁) := by
  intro c₁
  have hcont : ∀ k : ℕ, ContinuousOn (u k) (Icc s₁ s₂) := fun k ↦
    (hu.continuousOn k).mono (Icc_subset_Icc hs₁ hs₂)
  have hrhs_cont : ∀ m : ℕ, ContinuousOn (dyadicRhs lam beta (fun _ _ ↦ 0) u m) (Icc s₁ s₂) :=
    fun m ↦ (hu.continuousOn_dyadicRhs_zero m).mono (Icc_subset_Icc hs₁ hs₂)
  have hsub_eq : ∀ m : ℕ, u (m + 1) s₂ - u (m + 1) s₁ =
      ∫ τ in s₁..s₂, dyadicRhs lam beta (fun _ _ ↦ 0) u m τ := by
    intro m
    have heq1 := hu.2.2.2 m s₁ ⟨hs₁, le_trans hs₁₂ hs₂⟩
    have heq2 := hu.2.2.2 m s₂ ⟨le_trans hs₁ hs₁₂, hs₂⟩
    have hint01 : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u m) volume 0 s₁ :=
      ((hu.continuousOn_dyadicRhs_zero m).mono
        (Icc_subset_Icc_right (le_trans hs₁₂ hs₂))).intervalIntegrable_of_Icc hs₁
    have hint12 : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u m) volume s₁ s₂ :=
      (hrhs_cont m).intervalIntegrable_of_Icc hs₁₂
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
    linarith
  have hrhs_sum_int :
      ∑ m ∈ Finset.Ico k₀ (N + 1),
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * (u (m + 1) s₂ - u (m + 1) s₁) =
      ∫ τ in s₁..s₂,
        ∑ m ∈ Finset.Ico k₀ (N + 1),
          lam ^ (α * ((m + 1 : ℕ) : ℝ)) * dyadicRhs lam beta (fun _ _ ↦ 0) u m τ := by
    simp_rw [hsub_eq, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    intro m _
    exact ((hrhs_cont m).intervalIntegrable_of_Icc hs₁₂).const_mul _
  rw [hrhs_sum_int]
  set lhsFun : ℝ → ℝ := fun τ ↦
    (c₁ / 2) * (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2) -
    (1 / (2 * c₁)) * (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) -
    lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ -
    (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ^ 2 -
    lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * (u (N + 1) τ * u (N + 2) τ)
  have hlhs_cont : ContinuousOn lhsFun (Icc s₁ s₂) := by
    dsimp only [lhsFun]
    have hsum_cont : ContinuousOn
        (fun τ ↦ ∑ m ∈ Finset.Ico k₀ N,
          lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2) (Icc s₁ s₂) :=
      continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul ((hcont (m + 1)).pow 2)
    exact ((((continuousOn_const.mul hsum_cont).sub continuousOn_const).sub
      (continuousOn_const.mul (hcont (N + 1)))).sub
      (continuousOn_const.mul ((hcont (N + 1)).pow 2))).sub
      (continuousOn_const.mul ((hcont (N + 1)).mul (hcont (N + 2))))
  have hrhs_tot_cont : ContinuousOn
      (fun τ ↦ ∑ m ∈ Finset.Ico k₀ (N + 1),
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * dyadicRhs lam beta (fun _ _ ↦ 0) u m τ) (Icc s₁ s₂) :=
    continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul (hrhs_cont m)
  have hint_le :
      (∫ τ in s₁..s₂, lhsFun τ) ≤
        ∫ τ in s₁..s₂,
          ∑ m ∈ Finset.Ico k₀ (N + 1),
            lam ^ (α * ((m + 1 : ℕ) : ℝ)) * dyadicRhs lam beta (fun _ _ ↦ 0) u m τ := by
    refine intervalIntegral.integral_mono_on hs₁₂
      (hlhs_cont.intervalIntegrable_of_Icc hs₁₂)
      (hrhs_tot_cont.intervalIntegrable_of_Icc hs₁₂) fun τ _ ↦ ?_
    have hpt := pointwise_cheskidov_truncated_sum (v := fun k ↦ u k τ) hlam hα_lo k₀ N hkN
    simpa only [lhsFun, dyadicRhs_def] using hpt
  have hlhs_eval :
      (∫ τ in s₁..s₂, lhsFun τ) =
        (c₁ / 2) *
          (∑ m ∈ Finset.Ico k₀ N,
            lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (m + 1) τ ^ 2) -
        ((s₂ - s₁) / (2 * c₁)) *
          (∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) -
        lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * (∫ τ in s₁..s₂, u (N + 1) τ) -
        (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
          (∫ τ in s₁..s₂, u (N + 1) τ ^ 2) -
        lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
          (∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ) := by
    have hi_sum : IntervalIntegrable
        (fun τ ↦ ∑ m ∈ Finset.Ico k₀ N,
          lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ ^ 2) volume s₁ s₂ :=
      (continuousOn_finsetSum _ fun m _ ↦
        continuousOn_const.mul ((hcont (m + 1)).pow 2)).intervalIntegrable_of_Icc hs₁₂
    have hi_c1 := hi_sum.const_mul (c₁ / 2)
    have hi_const : IntervalIntegrable
        (fun _ : ℝ ↦ (1 / (2 * c₁)) *
          ∑ m ∈ Finset.Ico k₀ N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) volume s₁ s₂ :=
      intervalIntegrable_const
    have hi_b1 : IntervalIntegrable
        (fun τ ↦ lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ) volume s₁ s₂ :=
      ((hcont (N + 1)).intervalIntegrable_of_Icc hs₁₂).const_mul _
    have hi_b2 : IntervalIntegrable
        (fun τ ↦ (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
          u (N + 1) τ ^ 2) volume s₁ s₂ :=
      (((hcont (N + 1)).pow 2).intervalIntegrable_of_Icc hs₁₂).const_mul _
    have hi_b3 : IntervalIntegrable
        (fun τ ↦ lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
          (u (N + 1) τ * u (N + 2) τ)) volume s₁ s₂ :=
      (((hcont (N + 1)).mul (hcont (N + 2))).intervalIntegrable_of_Icc hs₁₂).const_mul _
    dsimp only [lhsFun]
    rw [intervalIntegral.integral_sub (((hi_c1.sub hi_const).sub hi_b1).sub hi_b2) hi_b3,
      intervalIntegral.integral_sub ((hi_c1.sub hi_const).sub hi_b1) hi_b2,
      intervalIntegral.integral_sub (hi_c1.sub hi_const) hi_b1,
      intervalIntegral.integral_sub hi_c1 hi_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      ring
    · intro m _
      exact (((hcont (m + 1)).pow 2).intervalIntegrable_of_Icc hs₁₂).const_mul _
  linarith

/-! ### Helper estimates for passing to the infinite-shell limit -/

private lemma ennreal_le_one_add_rpow_three_halves (y : ℝ≥0∞) :
    y ≤ 1 + y ^ (3 / 2 : ℝ) := by
  rcases le_total y 1 with hy | hy
  · exact le_trans hy le_self_add
  · have hpow : y ≤ y ^ (3 / 2 : ℝ) := by
      simpa using ENNReal.rpow_le_rpow_of_exponent_le hy (by norm_num : (1 : ℝ) ≤ 3 / 2)
    exact le_trans hpow le_add_self

private lemma summable_of_tsum_ofReal_lt_top {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n)
    (h : (∑' n : ℕ, ENNReal.ofReal (w n)) < ⊤) : Summable w := by
  have hne : (∑' n : ℕ, ((w n).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
    simpa only [ENNReal.ofReal] using h.ne
  have hnn : Summable (fun n : ℕ ↦ (w n).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  have heq : (fun n : ℕ ↦ ((w n).toNNReal : ℝ)) = w := by
    ext n; exact Real.coe_toNNReal (w n) (hw n)
  exact heq ▸ NNReal.summable_coe.2 hnn

/-- Finiteness of the space-time $L^3(0, T; H^\sigma)$ integral implies summability of the
$L^2(0, T; H^\sigma)$ shell series on finite intervals $[0, T]$. -/
theorem summable_l2_sobolev_of_spaceTimeBesov_lt_top {lam σ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    (hfin : spaceTimeBesovIntegral lam σ T u < ⊤) :
    Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2) := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  set g : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)
  have hg_meas : ∀ n : ℕ, AEMeasurable (g n) μ := by
    intro n
    have hc : ContinuousOn (fun t ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)
        (Icc 0 T) := continuousOn_const.mul ((hcont n).pow 2)
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hsum_lint_lt : (∫⁻ t, (∑' n : ℕ, g n t) ∂μ) < ⊤ := by
    calc (∫⁻ t, (∑' n : ℕ, g n t) ∂μ)
        ≤ ∫⁻ t, (1 + (∑' n : ℕ, g n t) ^ (3 / 2 : ℝ)) ∂μ :=
          lintegral_mono fun t ↦ ennreal_le_one_add_rpow_three_halves _
      _ = (∫⁻ _, (1 : ℝ≥0∞) ∂μ) + spaceTimeBesovIntegral lam σ T u := by
          rw [lintegral_add_left measurable_const]; rfl
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, hfin⟩
          simp [μ, Real.volume_Ioc]
  rw [lintegral_tsum hg_meas] at hsum_lint_lt
  set w : ℕ → ℝ := fun n ↦
    lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
  have hlint_eq : ∀ n : ℕ, ∫⁻ t, g n t ∂μ = ENNReal.ofReal (w n) := by
    intro n
    have hc : ContinuousOn (fun t ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)
        (Icc 0 T) := continuousOn_const.mul ((hcont n).pow 2)
    have hint_Ioc : IntegrableOn (fun t ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)
        (Ioc 0 T) volume :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) (sq_nonneg _))]
    rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul]
  simp_rw [hlint_eq] at hsum_lint_lt
  exact summable_of_tsum_ofReal_lt_top hw_nonneg hsum_lint_lt

/-- Finiteness of `spaceTimeBesovIntegral` on $(0, T]$ ($T > 0$) yields at least one time
$t_1 \in (0, T]$ at which the instantaneous $H^\sigma$ shell series is summable. -/
theorem exists_time_summable_sobolev_of_spaceTimeBesov_lt_top {lam σ T : ℝ}
    {u : ℕ → ℝ → ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hfin : spaceTimeBesovIntegral lam σ T u < ⊤) :
    ∃ t₁ ∈ Ioc 0 T,
      Summable (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t₁ ^ 2) := by
  by_contra! h_all
  have htop : ∀ t ∈ Ioc 0 T,
      (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) ^
        (3 / 2 : ℝ) = ⊤ := by
    intro t ht
    have hnot := h_all t ht
    have hsum_top :
        (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) = ⊤ := by
      by_contra hne
      exact hnot (summable_of_tsum_ofReal_lt_top
        (fun n ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam) _) (sq_nonneg _))
        (lt_top_iff_ne_top.2 hne))
    rw [hsum_top, ENNReal.top_rpow_of_pos (by norm_num)]
  have hlint_eq : spaceTimeBesovIntegral lam σ T u =
      ∫⁻ _ in Ioc 0 T, (⊤ : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ioc htop
  rw [hlint_eq, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hT)).ne'] at hfin
  exact lt_irrefl ⊤ hfin

/-- Summability of the geometric shell series $\sum_{n=0}^\infty \lambda^{r(n+1)}$ for $\lambda > 1$
and $r < 0$. -/
theorem summable_geom_neg {lam r : ℝ} (hlam : 1 < lam) (hr : r < 0) :
    Summable (fun n : ℕ ↦ lam ^ (r * ((n + 1 : ℕ) : ℝ))) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hq0 : 0 ≤ lam ^ r := Real.rpow_nonneg (le_of_lt hlam0) r
  have hq1 : lam ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam hr
  have hg : Summable (fun n : ℕ ↦ (lam ^ r) ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (add_left_injective 1)
  refine hg.congr fun n ↦ ?_
  rw [← Real.rpow_natCast (lam ^ r), ← Real.rpow_mul (le_of_lt hlam0)]

/-- Closed form $\sum_{m=0}^\infty \lambda^{r(m+1)} = \frac{\lambda^r}{1 - \lambda^r}$ for
$\lambda > 1$ and $r < 0$. -/
theorem tsum_geom_neg_eq {lam r : ℝ} (hlam : 1 < lam) (hr : r < 0) :
    (∑' m : ℕ, lam ^ (r * ((m + 1 : ℕ) : ℝ))) = lam ^ r / (1 - lam ^ r) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hq0 : 0 ≤ lam ^ r := Real.rpow_nonneg (le_of_lt hlam0) r
  have hq1 : lam ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam hr
  have hterm : (fun m : ℕ ↦ lam ^ (r * ((m + 1 : ℕ) : ℝ))) =
      fun m : ℕ ↦ lam ^ r * (lam ^ r) ^ m := by
    ext m
    rw [← pow_succ', ← Real.rpow_natCast (lam ^ r), ← Real.rpow_mul (le_of_lt hlam0)]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Closed form $\sum_{j=0}^\infty \lambda^{r(k_0 + j + 1)} =
\frac{\lambda^{r(k_0 + 1)}}{1 - \lambda^r}$ for $\lambda > 1$ and $r < 0$. -/
theorem tsum_geom_shift_eq {lam r : ℝ} (hlam : 1 < lam) (hr : r < 0) (k₀ : ℕ) :
    (∑' j : ℕ, lam ^ (r * ((k₀ + j + 1 : ℕ) : ℝ))) =
      lam ^ (r * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ r) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hq0 : 0 ≤ lam ^ r := Real.rpow_nonneg (le_of_lt hlam0) r
  have hq1 : lam ^ r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hlam hr
  have hterm : (fun j : ℕ ↦ lam ^ (r * ((k₀ + j + 1 : ℕ) : ℝ))) =
      fun j : ℕ ↦ lam ^ (r * ((k₀ + 1 : ℕ) : ℝ)) * (lam ^ r) ^ j := by
    ext j
    rw [← Real.rpow_natCast (lam ^ r), ← Real.rpow_mul (le_of_lt hlam0), ← Real.rpow_add hlam0]
    congr 1; push_cast; ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Convergence of truncated tail sums $\sum_{m = k_0}^{N - 1} g(m)$ to $\sum_{j=0}^\infty g(k_0+j)$
for a summable sequence $g$. -/
theorem tendsto_sum_Ico_tsum {g : ℕ → ℝ} (hg : Summable g) (k₀ : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.Ico k₀ N, g m) atTop
      (𝓝 (∑' j : ℕ, g (k₀ + j))) := by
  have hshift : Summable (fun j : ℕ ↦ g (k₀ + j)) :=
    hg.comp_injective (add_right_injective k₀)
  have ht := hshift.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat k₀)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with N hN
  dsimp only [Function.comp_apply]
  rw [← Nat.Ico_zero_eq_range]
  have hadd := Finset.sum_Ico_add g 0 (N - k₀) k₀
  rw [zero_add, Nat.sub_add_cancel hN] at hadd
  exact hadd

private lemma subinterval_integral_sq_le {T : ℝ} {u : ℕ → ℝ → ℝ}
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) (n : ℕ) :
    ∫ τ in s₁..s₂, u (n + 1) τ ^ 2 ≤ ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2 := by
  have hc : ContinuousOn (fun τ ↦ u (n + 1) τ ^ 2) (Icc 0 T) := (hcont n).pow 2
  have h01 : IntervalIntegrable (fun τ ↦ u (n + 1) τ ^ 2) volume 0 s₁ :=
    (hc.mono (Icc_subset_Icc_right (le_trans hs₁₂ hs₂))).intervalIntegrable_of_Icc hs₁
  have h12 : IntervalIntegrable (fun τ ↦ u (n + 1) τ ^ 2) volume s₁ s₂ :=
    (hc.mono (Icc_subset_Icc hs₁ hs₂)).intervalIntegrable_of_Icc hs₁₂
  have h2T : IntervalIntegrable (fun τ ↦ u (n + 1) τ ^ 2) volume s₂ T :=
    (hc.mono (Icc_subset_Icc_left (le_trans hs₁ hs₁₂))).intervalIntegrable_of_Icc hs₂
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h01 h12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h2T
  have h_l : 0 ≤ ∫ τ in (0 : ℝ)..s₁, u (n + 1) τ ^ 2 :=
    intervalIntegral.integral_nonneg hs₁ fun _ _ ↦ sq_nonneg _
  have h_r : 0 ≤ ∫ τ in s₂..T, u (n + 1) τ ^ 2 :=
    intervalIntegral.integral_nonneg hs₂ fun _ _ ↦ sq_nonneg _
  linarith

private lemma tendsto_boundary_linear_zero {lam α σ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα2 : α + 2 < σ)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc 0 T, 0 ≤ u k t)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    Tendsto (fun N : ℕ ↦
      lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (N + 1) τ) atTop (𝓝 0) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  set I_sq : ℕ → ℝ := fun n ↦ ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2 ∂volume
  have hnonneg : ∀ N : ℕ,
      0 ≤ lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (N + 1) τ := fun N ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hs₁₂ fun τ hτ ↦
        hunonneg (N + 1) τ ⟨le_trans hs₁ hτ.1, le_trans hτ.2 hs₂⟩)
  have hmaj : ∀ N : ℕ,
      lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * (∫ τ in s₁..s₂, u (N + 1) τ) ≤
        (1 / 2) * (s₂ - s₁) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
        (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N) := by
    intro N
    have hpt : ∀ τ ∈ Icc s₁ s₂,
        lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ≤
          (1 / 2) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
          (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ^ 2) := by
      intro τ _
      set x : ℝ := lam ^ ((α + 2 - σ) * ((N + 1 : ℕ) : ℝ))
      set y : ℝ := lam ^ (σ * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ
      have hsq := sq_nonneg (x - y)
      have hxy : x * y = lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ := by
        dsimp only [x, y]
        rw [← mul_assoc, ← Real.rpow_add hlam0]; congr 1; congr 1; ring
      have hx2 : x ^ 2 = lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [x]
        rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; push_cast; ring
      have hy2 : y ^ 2 = lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ^ 2 := by
        dsimp only [y]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; congr 1; push_cast; ring
      nlinarith
    have hcL : ContinuousOn
        (fun τ ↦ lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ) (Icc s₁ s₂) :=
      continuousOn_const.mul ((hcont N).mono (Icc_subset_Icc hs₁ hs₂))
    have hc2 : IntervalIntegrable (fun τ ↦ u (N + 1) τ ^ 2) volume s₁ s₂ :=
      (((hcont N).mono (Icc_subset_Icc hs₁ hs₂)).pow 2).intervalIntegrable_of_Icc hs₁₂
    have hcR_int : IntervalIntegrable
        (fun τ ↦ (1 / 2) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
          (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ^ 2)) volume s₁ s₂ :=
      intervalIntegrable_const.add
        ((hc2.const_mul (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)))).const_mul (1 / 2))
    have hint := intervalIntegral.integral_mono_on hs₁₂
      (hcL.intervalIntegrable_of_Icc hs₁₂) hcR_int hpt
    have hLHS : (∫ τ in s₁..s₂, lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ) =
        lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (N + 1) τ :=
      intervalIntegral.integral_const_mul _ _
    have hRHS : (∫ τ in s₁..s₂,
          ((1 / 2) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
            (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * u (N + 1) τ ^ 2))) =
        (1 / 2) * (s₂ - s₁) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
          (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (N + 1) τ ^ 2) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
          ((hc2.const_mul (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)))).const_mul (1 / 2)),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hle_I : (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) *
          ∫ τ in s₁..s₂, u (N + 1) τ ^ 2) ≤
        (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (subinterval_integral_sq_le hcont hs₁ hs₁₂ hs₂ N)
          (Real.rpow_nonneg (le_of_lt hlam0) _))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [hint, hLHS, hRHS, hle_I]
  have hzeroR : Tendsto (fun N : ℕ ↦
      (1 / 2) * (s₂ - s₁) * lam ^ (2 * (α + 2 - σ) * ((N + 1 : ℕ) : ℝ)) +
      (1 / 2) * (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N)) atTop (𝓝 0) := by
    have hexp_neg : 2 * (α + 2 - σ) < 0 := by linarith
    have hg_zero :=
      ((summable_geom_neg hlam hexp_neg).tendsto_atTop_zero.const_mul ((1 / 2) * (s₂ - s₁))).add
        (hsum_int.tendsto_atTop_zero.const_mul (1 / 2))
    simpa [mul_assoc] using hg_zero
  exact squeeze_zero hnonneg hmaj hzeroR

private lemma tendsto_boundary_sq_zero {lam beta α σ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hαb : α + beta < 2 * σ)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    Tendsto (fun N : ℕ ↦
      (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
        ∫ τ in s₁..s₂, u (N + 1) τ ^ 2) atTop (𝓝 0) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  set I_sq : ℕ → ℝ := fun n ↦ ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2 ∂volume
  have hnonneg : ∀ N : ℕ,
      0 ≤ (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
        ∫ τ in s₁..s₂, u (N + 1) τ ^ 2 := fun N ↦
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hlam0) _))
      (intervalIntegral.integral_nonneg hs₁₂ fun _ _ ↦ sq_nonneg _)
  have hmaj : ∀ N : ℕ,
      (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ ^ 2) ≤
      ((1 / 2) * lam ^ ((beta - α) / 2)) *
        (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N) := by
    intro N
    have hexp : lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) ≤
        lam ^ ((beta - α) / 2) * lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
            (∫ τ in s₁..s₂, u (N + 1) τ ^ 2)
        ≤ (1 / 2) * (lam ^ ((beta - α) / 2) * lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ))) * I_sq N := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num))
            (subinterval_integral_sq_le hcont hs₁ hs₁₂ hs₂ N)
            (intervalIntegral.integral_nonneg hs₁₂ fun _ _ ↦ sq_nonneg _) ?_
          positivity
      _ = _ := by ring
  have hzeroR : Tendsto (fun N : ℕ ↦
      ((1 / 2) * lam ^ ((beta - α) / 2)) *
        (lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N)) atTop (𝓝 0) := by
    simpa using hsum_int.tendsto_atTop_zero.const_mul ((1 / 2) * lam ^ ((beta - α) / 2))
  exact squeeze_zero hnonneg hmaj hzeroR

private lemma tendsto_boundary_prod_zero {lam beta α σ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hαb : α + beta < 2 * σ)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc 0 T, 0 ≤ u k t)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    Tendsto (fun N : ℕ ↦
      lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
        ∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ) atTop (𝓝 0) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hT : 0 ≤ T := le_trans hs₁ (le_trans hs₁₂ hs₂)
  set I_sq : ℕ → ℝ := fun n ↦ ∫ τ in (0 : ℝ)..T, u (n + 1) τ ^ 2 ∂volume
  have hIsq_nonneg : ∀ n : ℕ, 0 ≤ I_sq n := fun n ↦
    intervalIntegral.integral_nonneg (μ := volume) hT fun _ _ ↦ sq_nonneg _
  have hnonneg : ∀ N : ℕ,
      0 ≤ lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
        ∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ := fun N ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (intervalIntegral.integral_nonneg hs₁₂ fun τ hτ ↦
        mul_nonneg (hunonneg (N + 1) τ ⟨le_trans hs₁ hτ.1, le_trans hτ.2 hs₂⟩)
          (hunonneg (N + 2) τ ⟨le_trans hs₁ hτ.1, le_trans hτ.2 hs₂⟩))
  have hmaj : ∀ N : ℕ,
      lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ) ≤
      ((1 / 2) * lam ^ (beta - σ)) *
        ((lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N) +
          (lam ^ (2 * σ * ((N + 2 : ℕ) : ℝ)) * I_sq (N + 1))) := by
    intro N
    have hpt : ∀ τ ∈ Icc s₁ s₂,
        u (N + 1) τ * u (N + 2) τ ≤
          (1 / 2) * lam ^ (-σ) * u (N + 1) τ ^ 2 +
          (1 / 2) * lam ^ σ * u (N + 2) τ ^ 2 := by
      intro τ _
      set x : ℝ := lam ^ (-σ / 2) * u (N + 1) τ
      set y : ℝ := lam ^ (σ / 2) * u (N + 2) τ
      have hsq := sq_nonneg (x - y)
      have hxy : x * y = u (N + 1) τ * u (N + 2) τ := by
        dsimp only [x, y]
        have h1 : lam ^ (-σ / 2) * lam ^ (σ / 2) = 1 := by
          rw [← Real.rpow_add hlam0]
          have hz : -σ / 2 + σ / 2 = 0 := by ring
          rw [hz, Real.rpow_zero]
        calc (lam ^ (-σ / 2) * u (N + 1) τ) * (lam ^ (σ / 2) * u (N + 2) τ)
            = (lam ^ (-σ / 2) * lam ^ (σ / 2)) * (u (N + 1) τ * u (N + 2) τ) := by ring
          _ = _ := by rw [h1, one_mul]
      have hx2 : x ^ 2 = lam ^ (-σ) * u (N + 1) τ ^ 2 := by
        dsimp only [x]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; congr 1; push_cast; ring
      have hy2 : y ^ 2 = lam ^ σ * u (N + 2) τ ^ 2 := by
        dsimp only [y]
        rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
        congr 1; congr 1; push_cast; ring
      nlinarith
    have hc1 := (hcont N).mono (Icc_subset_Icc hs₁ hs₂)
    have hc2 := (hcont (N + 1)).mono (Icc_subset_Icc hs₁ hs₂)
    have hi_prod : IntervalIntegrable (fun τ ↦ u (N + 1) τ * u (N + 2) τ) volume s₁ s₂ :=
      (hc1.mul hc2).intervalIntegrable_of_Icc hs₁₂
    have hi1 : IntervalIntegrable
        (fun τ ↦ ((1 / 2) * lam ^ (-σ)) * u (N + 1) τ ^ 2) volume s₁ s₂ :=
      (continuousOn_const.mul (hc1.pow 2)).intervalIntegrable_of_Icc hs₁₂
    have hi2 : IntervalIntegrable
        (fun τ ↦ ((1 / 2) * lam ^ σ) * u (N + 2) τ ^ 2) volume s₁ s₂ :=
      (continuousOn_const.mul (hc2.pow 2)).intervalIntegrable_of_Icc hs₁₂
    have hint := intervalIntegral.integral_mono_on hs₁₂ hi_prod (hi1.add hi2) hpt
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    have hint_I : ∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ ≤
        (1 / 2) * lam ^ (-σ) * I_sq N + (1 / 2) * lam ^ σ * I_sq (N + 1) := by
      have hle1 := mul_le_mul_of_nonneg_left (subinterval_integral_sq_le hcont hs₁ hs₁₂ hs₂ N)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg (le_of_lt hlam0) (-σ)))
      have hle2 := mul_le_mul_of_nonneg_left
        (subinterval_integral_sq_le hcont hs₁ hs₁₂ hs₂ (N + 1))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg (le_of_lt hlam0) σ))
      linarith
    have hexp1 : lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * lam ^ (-σ) ≤
        lam ^ (beta - σ) * lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith
    have hexp2 : lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * lam ^ σ ≤
        lam ^ (beta - σ) * lam ^ (2 * σ * ((N + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have hN1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith
    calc lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
            (∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ)
        ≤ lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
            ((1 / 2) * lam ^ (-σ) * I_sq N + (1 / 2) * lam ^ σ * I_sq (N + 1)) :=
          mul_le_mul_of_nonneg_left hint_I (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = (1 / 2) * (lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * lam ^ (-σ)) *
            I_sq N +
          (1 / 2) * (lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) * lam ^ σ) *
            I_sq (N + 1) := by ring
      _ ≤ (1 / 2) * (lam ^ (beta - σ) * lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ))) * I_sq N +
          (1 / 2) * (lam ^ (beta - σ) * lam ^ (2 * σ * ((N + 2 : ℕ) : ℝ))) * I_sq (N + 1) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp1 (by norm_num)) (hIsq_nonneg N))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp2 (by norm_num)) (hIsq_nonneg (N + 1)))
      _ = _ := by ring
  have hzeroR : Tendsto (fun N : ℕ ↦
      ((1 / 2) * lam ^ (beta - σ)) *
        ((lam ^ (2 * σ * ((N + 1 : ℕ) : ℝ)) * I_sq N) +
          (lam ^ (2 * σ * ((N + 2 : ℕ) : ℝ)) * I_sq (N + 1)))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun N : ℕ ↦ lam ^ (2 * σ * ((N + 2 : ℕ) : ℝ)) * I_sq (N + 1))
        atTop (𝓝 0) :=
      hsum_int.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    simpa using (hsum_int.tendsto_atTop_zero.add hshift).const_mul ((1 / 2) * lam ^ (beta - σ))
  exact squeeze_zero hnonneg hmaj hzeroR

/-- Vanishing of the three high-wavenumber truncation boundary terms as $N \to \infty$ when
$\alpha + 2 < \sigma$, $\alpha + \beta < 2\sigma$, and the $L^2(0, T; H^\sigma)$ shell series is
summable. -/
theorem tendsto_boundary_terms_zero {lam beta α σ T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα2 : α + 2 < σ) (hαb : α + beta < 2 * σ)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc 0 T, 0 ≤ u k t)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 T))
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..T, u (n + 1) t ^ 2))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ T) :
    Tendsto (fun N : ℕ ↦
      lam ^ ((α + 2) * ((N + 1 : ℕ) : ℝ)) * (∫ τ in s₁..s₂, u (N + 1) τ) +
      (1 / 2) * lam ^ ((beta - α) / 2 + (α + beta) * ((N + 1 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ ^ 2) +
      lam ^ (α * ((N + 1 : ℕ) : ℝ) + beta * ((N + 2 : ℕ) : ℝ)) *
        (∫ τ in s₁..s₂, u (N + 1) τ * u (N + 2) τ)) atTop (𝓝 0) := by
  have ht1 := tendsto_boundary_linear_zero hlam hα2 hunonneg hcont hsum_int hs₁ hs₁₂ hs₂
  have ht2 := tendsto_boundary_sq_zero hlam hαb hcont hsum_int hs₁ hs₁₂ hs₂
  have ht3 := tendsto_boundary_prod_zero hlam hαb hunonneg hcont hsum_int hs₁ hs₁₂ hs₂
  simpa using (ht1.add ht2).add ht3

/-- Cauchy–Schwarz summability of $\sum_{n=0}^\infty \lambda^{\alpha(n+1)} w_n$ whenever
$\lambda > 1$, $\alpha < \sigma$, $w_n \ge 0$, and $\sum_{n=0}^\infty \lambda^{2\sigma(n+1)} w_n^2$
is summable. -/
theorem summable_linear_of_summable_sobolev {lam α σ : ℝ} {w : ℕ → ℝ}
    (hlam : 1 < lam) (hα : α < σ) (hw_nonneg : ∀ n : ℕ, 0 ≤ w n)
    (hsum : Summable (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * w n ^ 2)) :
    Summable (fun n : ℕ ↦ lam ^ (α * ((n + 1 : ℕ) : ℝ)) * w n) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hgeom : Summable (fun n : ℕ ↦ lam ^ (2 * (α - σ) * ((n + 1 : ℕ) : ℝ))) :=
    summable_geom_neg hlam (by linarith)
  have hmaj := (hgeom.mul_left (1 / 2)).add (hsum.mul_left (1 / 2))
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hw_nonneg n)) (fun n ↦ ?_) hmaj
  set x : ℝ := lam ^ ((α - σ) * ((n + 1 : ℕ) : ℝ))
  set y : ℝ := lam ^ (σ * ((n + 1 : ℕ) : ℝ)) * w n
  have hsq := sq_nonneg (x - y)
  have hxy : x * y = lam ^ (α * ((n + 1 : ℕ) : ℝ)) * w n := by
    dsimp only [x, y]
    rw [← mul_assoc, ← Real.rpow_add hlam0]; congr 1; congr 1; ring
  have hx2 : x ^ 2 = lam ^ (2 * (α - σ) * ((n + 1 : ℕ) : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
    congr 1; push_cast; ring
  have hy2 : y ^ 2 = lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * w n ^ 2 := by
    dsimp only [y]
    rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
    congr 1; congr 1; push_cast; ring
  nlinarith

/-! ### Riccati integral blowup lemma -/

private lemma riccati_gt_half_init {J : ℝ → ℝ} {μ K : ℝ}
    (hcont : ContinuousOn J (Icc 0 1)) (hμ : 0 < μ) (hK : 0 < K)
    (hriccati : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      (∫ τ in s₁..s₂, (μ * J τ ^ 2 - K)) ≤ J s₂ - J s₁)
    (h_absorb : 2 * K ≤ μ * (J 0 / 2) ^ 2)
    (hr_pos : 0 < J 0 / 2) :
    ∀ τ ∈ Icc (0 : ℝ) 1, J 0 / 2 < J τ := by
  set r : ℝ := J 0 / 2
  by_contra! hbad
  rcases hbad with ⟨t_bad, ht_bad_mem, ht_bad_le⟩
  set E : Set ℝ := Icc (0 : ℝ) 1 ∩ J ⁻¹' Iic r
  have hE_nonempty : E.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_le⟩
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  have hE_closed : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t_star : ℝ := sInf E
  have ht_star_mem : t_star ∈ E := hE_closed.csInf_mem hE_nonempty hE_bdd
  have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 := ht_star_mem.1
  have hJ_tstar_le : J t_star ≤ r := ht_star_mem.2
  have ht_star_pos : 0 < t_star := by
    refine lt_of_le_of_ne ht_star_Icc.1 fun h0 ↦ ?_
    rw [← h0] at hJ_tstar_le
    dsimp only [r] at hJ_tstar_le hr_pos
    linarith
  have hJ_ge_r_before : ∀ τ ∈ Ico (0 : ℝ) t_star, r ≤ J τ := by
    intro τ hτ
    by_contra hlt
    have hτ_mem : τ ∈ E := ⟨⟨hτ.1, le_trans (le_of_lt hτ.2) ht_star_Icc.2⟩, le_of_not_ge hlt⟩
    exact not_lt_of_ge (csInf_le hE_bdd hτ_mem) hτ.2
  have hJ_tstar_ge : r ≤ J t_star := by
    have hseq_mem : ∀ n : ℕ, t_star - t_star / ((n + 2 : ℕ) : ℝ) ∈ Ico (0 : ℝ) t_star := by
      intro n
      have hn2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      have hdiv_pos : 0 < t_star / ((n + 2 : ℕ) : ℝ) := div_pos ht_star_pos (by linarith)
      have hdiv_le : t_star / ((n + 2 : ℕ) : ℝ) ≤ t_star :=
        div_le_self (le_of_lt ht_star_pos) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hseq_tend : Tendsto (fun n : ℕ ↦ t_star - t_star / ((n + 2 : ℕ) : ℝ))
        atTop (𝓝[Icc 0 1] t_star) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ ⟨(hseq_mem n).1,
          le_trans (le_of_lt (hseq_mem n).2) ht_star_Icc.2⟩)
      have hdiv0 : Tendsto (fun n : ℕ ↦ t_star / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa using tendsto_const_nhds.sub hdiv0
    exact ge_of_tendsto ((hcont.continuousWithinAt ht_star_Icc).tendsto.comp hseq_tend)
      (Eventually.of_forall fun n ↦ hJ_ge_r_before _ (hseq_mem n))
  have hJ_ge_r_Icc : ∀ τ ∈ Icc (0 : ℝ) t_star, r ≤ J τ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with rfl | hlt
    · exact hJ_tstar_ge
    · exact hJ_ge_r_before τ ⟨hτ.1, hlt⟩
  have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t_star, (μ * J τ ^ 2 - K) := by
    refine intervalIntegral.integral_nonneg (le_of_lt ht_star_pos) fun τ hτ ↦ ?_
    have hJ_sq : r ^ 2 ≤ J τ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hr_pos) (hJ_ge_r_Icc τ hτ) 2
    nlinarith
  have hric0 := hriccati 0 t_star le_rfl (le_of_lt ht_star_pos) ht_star_Icc.2
  dsimp only [r] at hJ_tstar_le hr_pos
  linarith

/-- **Nonlinear Riccati integral blowup on $[0, 1]$**: no continuous function $J$ on $[0, 1]$ can
satisfy $J(s_2) - J(s_1) \ge \int_{s_1}^{s_2} (\mu J(\tau)^2 - K)\,d\tau$ across $[0, 1]$ when
$2 K \le \mu (J(0) / 2)^2$ and $\mu (J(0) / 2) / 2 \ge 1$. -/
theorem riccati_integral_contradiction {J : ℝ → ℝ} {μ K : ℝ}
    (hcont : ContinuousOn J (Icc 0 1)) (hμ : 0 < μ) (hK : 0 < K)
    (hriccati : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      (∫ τ in s₁..s₂, (μ * J τ ^ 2 - K)) ≤ J s₂ - J s₁)
    (h_absorb : 2 * K ≤ μ * (J 0 / 2) ^ 2)
    (h_blowup : 1 ≤ μ * (J 0 / 2) / 2) : False := by
  set r : ℝ := J 0 / 2
  have hr_pos : 0 < r := by
    have hr2_pos : 0 < r ^ 2 := by nlinarith
    have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr2_pos
    rcases lt_or_gt_of_ne hr_ne with hneg | hpos
    · exfalso; nlinarith
    · exact hpos
  have hJ_gt_r : ∀ τ ∈ Icc (0 : ℝ) 1, r < J τ :=
    riccati_gt_half_init hcont hμ hK hriccati h_absorb hr_pos
  set J_ext : ℝ → ℝ := fun t ↦ J (projIcc (0 : ℝ) 1 zero_le_one t)
  have hJ_ext_cont : Continuous J_ext :=
    hcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hJ_ext_eq : ∀ t ∈ Icc (0 : ℝ) 1, J_ext t = J t := fun t ht ↦ by
    simp [J_ext, projIcc_of_mem zero_le_one ht]
  set H : ℝ → ℝ := fun t ↦ r + (μ / 2) * ∫ τ in (0 : ℝ)..t, J_ext τ ^ 2
  have hH_ge_r : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ H t := fun t ht ↦ by
    dsimp only [H]
    have hint0 : 0 ≤ ∫ τ in (0 : ℝ)..t, J_ext τ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    nlinarith
  have hH_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < H t := fun t ht ↦ lt_of_lt_of_le hr_pos (hH_ge_r t ht)
  have hH_le_J : ∀ t ∈ Icc (0 : ℝ) 1, H t ≤ J t := by
    intro t ht
    have hcongr : (∫ τ in (0 : ℝ)..t, J_ext τ ^ 2) = ∫ τ in (0 : ℝ)..t, J τ ^ 2 :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ
        rw [hJ_ext_eq τ ⟨hτ.1, le_trans hτ.2 ht.2⟩]
    have hpt : ∀ τ ∈ Icc (0 : ℝ) t, (μ / 2) * J τ ^ 2 ≤ μ * J τ ^ 2 - K := by
      intro τ hτ
      have hJt := hJ_gt_r τ ⟨hτ.1, le_trans hτ.2 ht.2⟩
      have hJsq : r ^ 2 < J τ ^ 2 := pow_lt_pow_left₀ hJt (le_of_lt hr_pos) (by omega)
      nlinarith
    have hct := hcont.mono (Icc_subset_Icc_right ht.2)
    have hiL : IntervalIntegrable (fun τ ↦ (μ / 2) * J τ ^ 2) volume 0 t :=
      ((continuousOn_const.mul (hct.pow 2)).intervalIntegrable_of_Icc ht.1)
    have hiR : IntervalIntegrable (fun τ ↦ μ * J τ ^ 2 - K) volume 0 t :=
      (((continuousOn_const.mul (hct.pow 2)).sub continuousOn_const).intervalIntegrable_of_Icc ht.1)
    have hint_le := intervalIntegral.integral_mono_on ht.1 hiL hiR hpt
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hric := hriccati 0 t le_rfl ht.1 ht.2
    dsimp only [H, r] at hr_pos ⊢
    rw [hcongr]
    linarith
  have hH_deriv : ∀ t : ℝ, HasDerivAt H ((μ / 2) * J_ext t ^ 2) t := by
    intro t
    have hg : Continuous (fun τ ↦ J_ext τ ^ 2) := hJ_ext_cont.pow 2
    have hftc : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, J_ext τ ^ 2) (J_ext t ^ 2) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    exact (hftc.const_mul (μ / 2)).const_add r
  have hH_cont : Continuous H :=
    continuous_iff_continuousAt.2 fun t ↦ (hH_deriv t).continuousAt
  set G : ℝ → ℝ := fun t ↦ -(H t)⁻¹
  have hG_cont : ContinuousOn G (Icc 0 1) :=
    (hH_cont.continuousOn.inv₀ fun t ht ↦ (hH_pos t ht).ne').neg
  have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (((μ / 2) * J_ext t ^ 2) / H t ^ 2) t := by
    intro t ht
    have hd := (hH_deriv t).inv (hH_pos t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).ne'
    have hneg := hd.neg
    rw [neg_div, neg_neg] at hneg
    exact hneg
  have hg'_cont : ContinuousOn (fun t ↦ ((μ / 2) * J_ext t ^ 2) / H t ^ 2) (Icc 0 1) :=
    ((continuous_const.mul (hJ_ext_cont.pow 2)).continuousOn).div
      ((hH_cont.pow 2).continuousOn) fun t ht ↦ pow_ne_zero 2 (hH_pos t ht).ne'
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv
    (hg'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
  have hint_ge : μ / 2 ≤ ∫ t in (0 : ℝ)..1, (((μ / 2) * J_ext t ^ 2) / H t ^ 2) := by
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, μ / 2 ≤ ((μ / 2) * J_ext t ^ 2) / H t ^ 2 := by
      intro t ht
      rw [hJ_ext_eq t ht, le_div_iff₀ (sq_pos_of_pos (hH_pos t ht))]
      have hsq : H t ^ 2 ≤ J t ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (hH_pos t ht)) (hH_le_J t ht) 2
      nlinarith
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume))
      (hg'_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt
    simpa using hm
  have hH0 : H 0 = r := by simp [H]
  have hG_diff : G 1 - G 0 = r⁻¹ - (H 1)⁻¹ := by
    dsimp only [G]
    rw [hH0]; ring
  rw [hftc2, hG_diff] at hint_ge
  have hH1_inv_pos : 0 < (H 1)⁻¹ := inv_pos.2 (hH_pos 1 ⟨zero_le_one, le_rfl⟩)
  have hlt_rinv : μ / 2 < 1 / r := by rw [one_div]; linarith
  have hmul_lt : (μ / 2) * r < 1 := (lt_div_iff₀ hr_pos).1 hlt_rinv
  dsimp only [r] at hmul_lt h_blowup
  linarith

end DyadicModel

end
