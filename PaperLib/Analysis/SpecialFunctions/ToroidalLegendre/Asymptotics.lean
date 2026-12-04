/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic
public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.ModalMajorants
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.PeriodicIBP
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Integer Toroidal Legendre Functions: Asymptotic Estimates and Half-Line Integrals

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
uniform three-regime asymptotic estimates for the half-integer toroidal Legendre functions
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$, their companion combinations
$\mathfrak{R}_n(1 + \delta^2)$, and the modal majorants $\mathfrak{P}_n$ and $\mathfrak{H}_n$:
arbitrary-order rapid modal decay $O(|n|^{-A}\delta^{-3})$ for $\delta \ge 1$, global
inverse-square decay $O((|n|\delta)^{-2})$ for $\delta > 0$, and logarithmic growth
$O(\log(1 / (|n|\delta)))$ for $0 < |n|\delta \le 1/2$. Combining these regimes establishes
half-line $L^1((0, \infty))$ integrability and $O(1 / |n|)$ integral bounds for $\mathfrak{P}_n$
and $\mathfrak{H}_n$ (uniformly in $C_1 \ge 1$), an all-$n \in \mathbb{Z}$ bound $O(1 / (1 + |n|))$
for the signed combination $\mathfrak{Q}_{n - 1/2} + \mathfrak{R}_n$, and sharpness witnesses for
logarithmic blow-up and zero-mode non-integrability.

## Main declarations

* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_zero_one_add_sq_le_one_add_pi`: uniform and
  zero-mode comparison bounds.
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_of_one_le`,
  `PaperLib.Analysis.SpecialFunctions.abs_legendreRAux_le_of_one_le`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_le_of_one_le`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_le_of_one_le`: arbitrary-order rapid modal
  decay $O(|n|^{-A} \delta^{-3})$ for $\delta \ge 1$.
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_inv_cube_mul_cube`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_inv_sq_mul_cube`,
  `PaperLib.Analysis.SpecialFunctions.abs_legendreRAux_le_inv_sq_mul_cube`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_le_inv_sq_mul_cube`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_le_inv_sq_mul_cube`: large-separation
  estimates ($\delta \ge 1$).
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_inv_sq_mul_sq`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_inv_cube_mul_sq_add_cube`,
  `PaperLib.Analysis.SpecialFunctions.abs_legendreRAux_le_inv_sq_mul_sq`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_le_inv_sq_mul_sq`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_le_inv_sq_mul_sq`: global inverse-square
  estimates ($\delta > 0$).
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_le_log_inv`,
  `PaperLib.Analysis.SpecialFunctions.abs_legendreRAux_le_log_inv`,
  `PaperLib.Analysis.SpecialFunctions.legendrePMajorant_le_log_inv`,
  `PaperLib.Analysis.SpecialFunctions.legendreHMajorant_le_log_inv`: logarithmic bounds on
  $|n|\delta \le 1/2$.
* `PaperLib.Analysis.SpecialFunctions.integrableOn_Ioi_zero_legendrePMajorant`,
  `PaperLib.Analysis.SpecialFunctions.setIntegral_Ioi_zero_legendrePMajorant_le_legendreHMajorant`,
  `PaperLib.Analysis.SpecialFunctions.setIntegral_Ioi_zero_legendrePMajorant_le_inv`,
  `PaperLib.Analysis.SpecialFunctions.integrableOn_Ioi_zero_legendreHMajorant`,
  `PaperLib.Analysis.SpecialFunctions.setIntegral_Ioi_zero_legendreHMajorant_le_inv`,
  `PaperLib.Analysis.SpecialFunctions.integrableOn_Ioi_zero_legendreQHalf_add_legendreRAux`,
  `PaperLib.Analysis.SpecialFunctions.setIntegral_Ioi_zero_abs_legendreQHalf_add_legendreRAux_le`:
  half-line $L^1((0, \infty))$ integrability and modal integral bounds.
* `PaperLib.Analysis.SpecialFunctions.log_one_add_inv_div_le_legendreQHalf_zero`,
  `PaperLib.Analysis.SpecialFunctions.tendsto_legendreQHalf_zero_one_add_sq_atTop`,
  `PaperLib.Analysis.SpecialFunctions.not_integrableOn_Ioi_zero_legendreQHalf_zero`,
  `PaperLib.Analysis.SpecialFunctions.not_integrableOn_Ioi_zero_legendrePMajorant_zero`:
  sharpness witnesses.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999,
  doi:10.1017/cbo9781107325937.
* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, doi:10.1007/978-3-662-11761-3.
* N. M. Temme, *Special Functions*, Wiley, 1996, doi:10.1002/9781118032572.
* M. E. Taylor, *Partial Differential Equations II*, Springer, 2010, doi:10.1007/978-1-4419-7052-7.
* J. Segura and A. Gil, *Evaluation of toroidal harmonics*, Comput. Phys. Commun. **124** (2000),
  no. 1, 104–122, doi:10.1016/s0010-4655(99)00428-2.
* M. Andrews, *Alternative separation of Laplace's equation in toroidal coordinates and its
  application to electrostatics*, J. Electrostat. **64** (2006), no. 10, 664–672,
  doi:10.1016/j.elstat.2005.11.005.
* C. C. Green and J. S. Marshall, *Green's function for the Laplace–Beltrami operator on a toroidal
  surface*, Proc. R. Soc. A **469** (2013), no. 2149, 20120479, doi:10.1098/rspa.2012.0479.
-/

public section

open MeasureTheory Set Filter intervalIntegral Topology

namespace PaperLib.Analysis.SpecialFunctions

/-! ### Elementary uniform and zero-mode comparison bounds -/

private lemma sq_add_one_sub_cos_pos' {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 < δ ^ 2 + (1 - Real.cos y) := by nlinarith [Real.cos_le_one y]

private lemma sin_sq_le_two_mul_sq_add_one_sub_cos (δ y : ℝ) :
    Real.sin y ^ 2 ≤ 2 * (δ ^ 2 + (1 - Real.cos y)) := by
  rw [Real.sin_sq]; nlinarith [Real.cos_le_one y, sq_nonneg δ]

private lemma abs_sin_le_sqrt_two_mul_rpow_half (δ y : ℝ) :
    |Real.sin y| ≤ Real.sqrt 2 * (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sin_sq_le_two_mul_sq_add_one_sub_cos δ y)

private lemma intervalIntegrable_div_rpow' {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (q a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ g y / (δ ^ 2 + (1 - Real.cos y)) ^ q) volume a b :=
  (hg.div (Continuous.rpow_const (by fun_prop) fun y ↦
    Or.inl (sq_add_one_sub_cos_pos' hδ y).ne') fun y ↦
    (Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) q).ne').intervalIntegrable a b

private lemma mul_sq_eq_sqrt_mul_sq {κ : ℝ} (hκ : 0 ≤ κ) (δ : ℝ) :
    κ * δ ^ 2 = (Real.sqrt κ * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hκ]

/-- Elementary uniform upper bound $\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le
\frac{\pi}{\sqrt{2}\,\delta}$ valid for all $n \in \mathbb{Z}$ and $\delta > 0$. -/
theorem legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    legendreQHalf n (1 + δ ^ 2) ≤ Real.pi / (Real.sqrt 2 * δ) := by
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ Real.cos ((n : ℝ) * y) / Real.sqrt (δ ^ 2 + (1 - Real.cos y)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop)
      fun y ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hδ y)).ne').intervalIntegrable _ _
  have hmono : (∫ y in (-Real.pi)..Real.pi,
      Real.cos ((n : ℝ) * y) / Real.sqrt (δ ^ 2 + (1 - Real.cos y))) ≤
      ∫ _ in (-Real.pi)..Real.pi, (1 / δ : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
      intervalIntegrable_const fun y _ ↦ ?_
    have hsqrt : δ ≤ Real.sqrt (δ ^ 2 + (1 - Real.cos y)) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.cos_le_one y])
    exact (div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)).trans
      (one_div_le_one_div_of_le hδ hsqrt)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hmono
  refine le_of_mul_le_mul_left ?_ h2s2
  rw [two_mul_sqrt_two_mul_legendreQHalf_one_add_sq n hδ.ne']
  have : Real.sqrt 2 ≠ 0 := by positivity
  exact hmono.trans_eq (by field_simp)

/-- Zero-mode comparison bound: $\mathfrak{Q}_{-1/2}(1 + \delta^2) \le
\mathfrak{Q}_{1/2}(1 + \delta^2) + \pi$ for all $\delta > 0$. -/
theorem legendreQHalf_zero_one_add_sq_le_one_add_pi {δ : ℝ} (hδ : 0 < δ) :
    legendreQHalf 0 (1 + δ ^ 2) ≤ legendreQHalf 1 (1 + δ ^ 2) + Real.pi := by
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have h0 := two_mul_sqrt_two_mul_legendreQHalf_one_add_sq 0 hδ.ne'
  have h1 := two_mul_sqrt_two_mul_legendreQHalf_one_add_sq 1 hδ.ne'
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_one, one_mul] at h0 h1
  have hc0 : IntervalIntegrable (fun θ ↦ 1 / Real.sqrt (δ ^ 2 + (1 - Real.cos θ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div continuous_const (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hδ θ)).ne').intervalIntegrable _ _
  have hc1 : IntervalIntegrable (fun θ ↦ Real.cos θ / Real.sqrt (δ ^ 2 + (1 - Real.cos θ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hδ θ)).ne').intervalIntegrable _ _
  have hdiff : 2 * Real.sqrt 2 * legendreQHalf 0 (1 + δ ^ 2) -
      2 * Real.sqrt 2 * legendreQHalf 1 (1 + δ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi, (1 - Real.cos θ) / Real.sqrt (δ ^ 2 + (1 - Real.cos θ)) := by
    rw [h0, h1, ← intervalIntegral.integral_sub hc0 hc1]; congr 1 with θ; ring
  have hmono : (∫ θ in (-Real.pi)..Real.pi,
      (1 - Real.cos θ) / Real.sqrt (δ ^ 2 + (1 - Real.cos θ))) ≤
      ∫ _ in (-Real.pi)..Real.pi, Real.sqrt 2 := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by simpa [sub_div] using hc0.sub hc1) intervalIntegrable_const fun θ _ ↦ ?_
    have hD := sq_add_one_sub_cos_pos' hδ θ
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hD), ← Real.sqrt_mul zero_le_two]
    exact Real.le_sqrt_of_sq_le
      (by nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ, sq_nonneg δ])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hmono
  exact le_of_mul_le_mul_left (by linarith : 2 * Real.sqrt 2 * legendreQHalf 0 (1 + δ ^ 2) ≤
    2 * Real.sqrt 2 * (legendreQHalf 1 (1 + δ ^ 2) + Real.pi)) h2s2

private lemma abs_legendreRAux_one_add_sq_le_add_abs_sub {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) :
    |legendreRAux (n : ℤ) (1 + δ ^ 2)| ≤
      (n : ℝ) * δ ^ 2 * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        (n : ℝ) *
          |legendreQHalf (n : ℤ) (1 + δ ^ 2) - legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2)| := by
  have hQ := legendreQHalf_one_add_sq_nonneg (n : ℤ) hδ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrac_nonneg : 0 ≤ (2 * (n : ℝ) - 1) / (2 + δ ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have hfrac_le : (2 * (n : ℝ) - 1) / (2 + δ ^ 2) ≤ n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h_id := legendreRAux_natCast n (1 + δ ^ 2)
  rw [show 1 + δ ^ 2 + 1 = 2 + δ ^ 2 by ring,
    show (1 + δ ^ 2) * legendreQHalf (n : ℤ) (1 + δ ^ 2) - legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2) =
      δ ^ 2 * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        (legendreQHalf (n : ℤ) (1 + δ ^ 2) - legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2)) by ring]
    at h_id
  rw [h_id, abs_mul, abs_of_nonneg hfrac_nonneg]
  have htri : |δ ^ 2 * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
      (legendreQHalf (n : ℤ) (1 + δ ^ 2) - legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2))| ≤
      δ ^ 2 * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        |legendreQHalf (n : ℤ) (1 + δ ^ 2) - legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2)| := by
    refine (abs_add_le _ _).trans_eq ?_; rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul hfrac_le htri (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma abs_legendreRAux_one_add_sq_le_large {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    |legendreRAux (n : ℤ) (1 + δ ^ 2)| ≤
      2 * (n : ℝ) * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        2 * (n : ℝ) / (2 + δ ^ 2) * legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2) := by
  have hQ := legendreQHalf_one_add_sq_nonneg (n : ℤ) hδ
  have hQ1 := legendreQHalf_one_add_sq_nonneg ((n : ℤ) - 1) hδ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrac0 : 0 ≤ (2 * (n : ℝ) - 1) / (2 + δ ^ 2) := div_nonneg (by linarith) (by positivity)
  have h_id := legendreRAux_natCast n (1 + δ ^ 2)
  rw [show 1 + δ ^ 2 + 1 = 2 + δ ^ 2 by ring] at h_id
  rw [h_id, abs_mul, abs_of_nonneg hfrac0]
  have htri : |(1 + δ ^ 2) * legendreQHalf (n : ℤ) (1 + δ ^ 2) -
      legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2)| ≤
      (1 + δ ^ 2) * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2) := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hQ1]
  have h1 : (2 * (n : ℝ) - 1) / (2 + δ ^ 2) * (1 + δ ^ 2) ≤ 2 * (n : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h2 : (2 * (n : ℝ) - 1) / (2 + δ ^ 2) ≤ 2 * (n : ℝ) / (2 + δ ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left htri hfrac0
  have hsplit : (2 * (n : ℝ) - 1) / (2 + δ ^ 2) *
        ((1 + δ ^ 2) * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
          legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2)) =
      ((2 * (n : ℝ) - 1) / (2 + δ ^ 2) * (1 + δ ^ 2)) * legendreQHalf (n : ℤ) (1 + δ ^ 2) +
        ((2 * (n : ℝ) - 1) / (2 + δ ^ 2)) * legendreQHalf ((n : ℤ) - 1) (1 + δ ^ 2) := by ring
  rw [hsplit] at hmul
  exact hmul.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hQ)
    (mul_le_mul_of_nonneg_right h2 hQ1))

/-! ### Large separation ($\delta \ge 1$) and arbitrary-order rapid modal decay -/

/-- Arbitrary-order rapid modal decay for $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ at large
separation $\delta \ge 1$: for every $A \in \mathbb{R}$, there exists $C > 0$ such that
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le \frac{C}{|n|^A \delta^3}$ for all $n \neq 0$ and
$\delta \ge 1$. -/
theorem legendreQHalf_le_of_one_le (A : ℝ) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreQHalf n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ A * δ ^ 3) := by
  let k := Nat.ceil A
  obtain ⟨C, hC, hbd⟩ := exists_legendreQHalf_one_add_sq_le_pow_mul_cube k
  refine ⟨C, hC, fun n hn δ hδ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hrpow : |(n : ℝ)| ^ A ≤ |(n : ℝ)| ^ (k + 1) := by
    rw [← Real.rpow_natCast |(n : ℝ)| (k + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [Nat.le_ceil A])
  have hδ0 : 0 < δ := by positivity
  exact (hbd n hn δ hδ).trans (by gcongr)

/-- Arbitrary-order rapid modal decay for $|\mathfrak{R}_n(1 + \delta^2)|$ at large separation
$\delta \ge 1$: for every $A \in \mathbb{R}$, there exists $C > 0$ such that
$|\mathfrak{R}_n(1 + \delta^2)| \le \frac{C}{|n|^A \delta^3}$ for all $n \neq 0$ and
$\delta \ge 1$. -/
theorem abs_legendreRAux_le_of_one_le (A : ℝ) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      |legendreRAux n (1 + δ ^ 2)| ≤ C / (|(n : ℝ)| ^ A * δ ^ 3) := by
  let A' := max A 0
  have hA'0 : 0 ≤ A' := le_max_right A 0
  have hAA' : A ≤ A' := le_max_left A 0
  obtain ⟨C₁, hC₁, hbd₁⟩ := legendreQHalf_le_of_one_le (A' + 1)
  refine ⟨2 * C₁ + 2 * Real.pi / Real.sqrt 2 + (2 : ℝ) ^ (A' + 2) * C₁, by positivity,
    fun n hn δ hδ ↦ ?_⟩
  have hδ0 : 0 < δ := by positivity
  have hm1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  have hm_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [← legendreRAux_natAbs n (1 + δ ^ 2), hm_eq]
  generalize n.natAbs = m at hm1 ⊢
  have hstep := abs_legendreRAux_one_add_sq_le_large hm1 hδ0
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hQ_m : 2 * (m : ℝ) * legendreQHalf (m : ℤ) (1 + δ ^ 2) ≤
      2 * C₁ / ((m : ℝ) ^ A' * δ ^ 3) := by
    have hq := hbd₁ (m : ℤ) (Int.natCast_ne_zero.mpr (by omega)) δ hδ
    rw [Int.cast_natCast, abs_of_pos hm_pos] at hq
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
    rw [Real.rpow_add hm_pos, Real.rpow_one]
    have : (m : ℝ) ^ A' ≠ 0 := (Real.rpow_pos_of_pos hm_pos A').ne'
    have : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  have h_second : 2 * (m : ℝ) / (2 + δ ^ 2) * legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) ≤
      (2 * Real.pi / Real.sqrt 2 + (2 : ℝ) ^ (A' + 2) * C₁) / ((m : ℝ) ^ A' * δ ^ 3) := by
    by_cases hm_one : m = 1
    · subst hm_one
      simp only [Nat.cast_one, sub_self, mul_one, Real.one_rpow, one_mul]
      have hq0 := legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta 0 hδ0
      have hden : 2 / (2 + δ ^ 2) ≤ 2 / δ ^ 2 :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith)
      have hprod : 2 / (2 + δ ^ 2) * legendreQHalf 0 (1 + δ ^ 2) ≤
          (2 * Real.pi / Real.sqrt 2) / δ ^ 3 := by
        refine (mul_le_mul hden hq0 (legendreQHalf_one_add_sq_nonneg 0 hδ0)
          (by positivity)).trans_eq ?_
        have : Real.sqrt 2 ≠ 0 := by positivity
        field_simp
      exact hprod.trans (div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (A' + 2) * C₁ by positivity]) (by positivity))
    · have hm2 : 2 ≤ m := by omega
      have hq_sub := hbd₁ ((m : ℤ) - 1) (by omega) δ hδ
      have hcast : |(((m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) - 1 := by
        push_cast; rw [abs_of_nonneg (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2])]
      rw [hcast] at hq_sub
      have hhalf : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
      have hq_half : legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) ≤
          C₁ / (((m : ℝ) / 2) ^ (A' + 1) * δ ^ 3) :=
        hq_sub.trans (div_le_div_of_nonneg_left hC₁.le (by positivity)
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hhalf (by linarith))
            (by positivity)))
      have hfrac : 2 * (m : ℝ) / (2 + δ ^ 2) ≤ 2 * (m : ℝ) :=
        div_le_self (by positivity) (by nlinarith)
      have hprod : 2 * (m : ℝ) / (2 + δ ^ 2) * legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) ≤
          (2 : ℝ) ^ (A' + 2) * C₁ / ((m : ℝ) ^ A' * δ ^ 3) := by
        refine (mul_le_mul hfrac hq_half (legendreQHalf_one_add_sq_nonneg _ hδ0)
          (by positivity)).trans_eq ?_
        have h2pow : (2 : ℝ) ^ (A' + 2) = 2 * (2 : ℝ) ^ (A' + 1) := by
          rw [show A' + 2 = (A' + 1) + 1 by ring, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
        rw [Real.div_rpow hm_pos.le zero_le_two, Real.rpow_add hm_pos, Real.rpow_one, h2pow]
        have : (m : ℝ) ^ A' ≠ 0 := (Real.rpow_pos_of_pos hm_pos A').ne'
        have : (2 : ℝ) ^ (A' + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        have : (m : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      exact hprod.trans (div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ 2 * Real.pi / Real.sqrt 2 by positivity]) (by positivity))
  have hsum : |legendreRAux (m : ℤ) (1 + δ ^ 2)| ≤
      (2 * C₁ + 2 * Real.pi / Real.sqrt 2 + (2 : ℝ) ^ (A' + 2) * C₁) / ((m : ℝ) ^ A' * δ ^ 3) :=
    hstep.trans ((add_le_add hQ_m h_second).trans_eq (by ring))
  have hrpow : (m : ℝ) ^ A ≤ (m : ℝ) ^ A' := Real.rpow_le_rpow_of_exponent_le hm_ge1 hAA'
  exact hsum.trans (by gcongr)

/-- Arbitrary-order rapid modal decay for $\mathfrak{P}_n(1 + \delta^2)$ at large separation
$\delta \ge 1$. -/
theorem legendrePMajorant_le_of_one_le (A : ℝ) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendrePMajorant n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ A * δ ^ 3) := by
  obtain ⟨C₁, hC₁, hQ⟩ := legendreQHalf_le_of_one_le A
  obtain ⟨C₂, hC₂, hR⟩ := abs_legendreRAux_le_of_one_le A
  refine ⟨C₁ + C₂, by positivity, fun n hn δ hδ ↦ ?_⟩
  rw [legendrePMajorant_def]
  exact (add_le_add (hQ n hn δ hδ) (hR n hn δ hδ)).trans_eq (by ring)

/-- Arbitrary-order rapid modal decay for $\mathfrak{H}_n(C_1, 1 + \delta^2)$ at large separation
$\delta \ge 1$, with a constant uniform in $C_1 \ge 1$. -/
theorem legendreHMajorant_le_of_one_le (A : ℝ) :
    ∃ C > 0, ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreHMajorant n C₁ (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ A * δ ^ 3) := by
  obtain ⟨C, hC, hP⟩ := legendrePMajorant_le_of_one_le A
  refine ⟨C, hC, fun C₁ hC₁ n hn δ hδ ↦ legendreHMajorant_le_of_forall n hC₁ fun κ hκ ↦ ?_⟩
  rw [add_sub_cancel_left, mul_sq_eq_sqrt_mul_sq (zero_le_one.trans hκ.1)]
  have hsq : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ.1
  have hδ' : 1 ≤ Real.sqrt κ * δ := one_le_mul_of_one_le_of_one_le hsq hδ
  have hge : δ ≤ Real.sqrt κ * δ := le_mul_of_one_le_left (by positivity) hsq
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  exact (hP n hn (Real.sqrt κ * δ) hδ').trans (by gcongr)

/-- Large-separation cubic-modal decay: $\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le
C / (|n|^3 \delta^3)$ for $n \neq 0$ and $\delta \ge 1$. -/
theorem legendreQHalf_le_inv_cube_mul_cube :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreQHalf n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ 3 * δ ^ 3) :=
  let ⟨C, hC, hbd⟩ := legendreQHalf_le_of_one_le 3
  ⟨C, hC, fun n hn δ hδ ↦ (hbd n hn δ hδ).trans_eq
    (by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])⟩

/-- Large-separation estimate: $\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le C / (|n|^2 \delta^3)$
for $n \neq 0$ and $\delta \ge 1$. -/
theorem legendreQHalf_le_inv_sq_mul_cube :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreQHalf n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ 2 * δ ^ 3) :=
  let ⟨C, hC, hbd⟩ := legendreQHalf_le_of_one_le 2
  ⟨C, hC, fun n hn δ hδ ↦ (hbd n hn δ hδ).trans_eq (by rw [Real.rpow_two])⟩

/-- Large-separation estimate: $|\mathfrak{R}_n(1 + \delta^2)| \le C / (|n|^2 \delta^3)$ for
$n \neq 0$ and $\delta \ge 1$. -/
theorem abs_legendreRAux_le_inv_sq_mul_cube :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      |legendreRAux n (1 + δ ^ 2)| ≤ C / (|(n : ℝ)| ^ 2 * δ ^ 3) :=
  let ⟨C, hC, hbd⟩ := abs_legendreRAux_le_of_one_le 2
  ⟨C, hC, fun n hn δ hδ ↦ (hbd n hn δ hδ).trans_eq (by rw [Real.rpow_two])⟩

/-- Large-separation estimate: $\mathfrak{P}_n(1 + \delta^2) \le C / (|n|^2 \delta^3)$ for
$n \neq 0$ and $\delta \ge 1$. -/
theorem legendrePMajorant_le_inv_sq_mul_cube :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendrePMajorant n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ 2 * δ ^ 3) :=
  let ⟨C, hC, hbd⟩ := legendrePMajorant_le_of_one_le 2
  ⟨C, hC, fun n hn δ hδ ↦ (hbd n hn δ hδ).trans_eq (by rw [Real.rpow_two])⟩

/-- Large-separation estimate for $\mathfrak{H}_n(C_1, 1 + \delta^2)$, uniform in $C_1 \ge 1$:
$\mathfrak{H}_n(C_1, 1 + \delta^2) \le C / (|n|^2 \delta^3)$ for $n \neq 0$ and $\delta \ge 1$. -/
theorem legendreHMajorant_le_inv_sq_mul_cube :
    ∃ C > 0, ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreHMajorant n C₁ (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ 2 * δ ^ 3) :=
  let ⟨C, hC, hbd⟩ := legendreHMajorant_le_of_one_le 2
  ⟨C, hC, fun C₁ hC₁ n hn δ hδ ↦ (hbd C₁ hC₁ n hn δ hδ).trans_eq (by rw [Real.rpow_two])⟩

/-! ### Global inverse-square estimates ($\delta > 0$) -/

/-- Global inverse-square bound for $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$:
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le C / (|n|\delta)^2$ for all $n \neq 0$ and
$\delta > 0$. -/
theorem legendreQHalf_le_inv_sq_mul_sq :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      legendreQHalf n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| * δ) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_integral_sin_trig_div_rpow_le_div_sq 1 1 0 0 0 (by omega)
  refine ⟨C / (4 * Real.sqrt 2), by positivity, fun n hn δ hδ ↦ ?_⟩
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have habs : 2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      (1 / (2 * |(n : ℝ)|)) * |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * (Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ))| := by
    have := congr_arg abs (two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp hn hδ)
    rw [abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg n hδ)),
      abs_mul, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    rw [this]; congr 3 with y; ring
  have hspec := hbd n hn δ hδ
  simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_add] at hspec
  refine le_of_mul_le_mul_left (by
    rw [habs]
    refine (mul_le_mul_of_nonneg_left hspec (by positivity)).trans_eq ?_
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring) h2s2

private lemma abs_sin_div_rpow_five_halves_le {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    |Real.sin y| / (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ) ≤
      (Real.sqrt 2 / δ) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
  have hD := sq_add_one_sub_cos_pos' hδ y
  have hD_ge : δ ≤ (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith [Real.cos_le_one y])
  have hpow : (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ) =
      (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) * (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) *
        (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hD, ← Real.rpow_add hD]; norm_num
  rw [hpow, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  calc |Real.sin y| * (δ * (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ))
      ≤ (Real.sqrt 2 * (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ)) *
          ((δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) *
            (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) :=
        mul_le_mul (abs_sin_le_sqrt_two_mul_rpow_half δ y)
          (mul_le_mul_of_nonneg_right hD_ge (by positivity)) (by positivity) (by positivity)
    _ = Real.sqrt 2 * ((δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) *
          (δ ^ 2 + (1 - Real.cos y)) ^ (1 / 2 : ℝ) *
          (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by ring

private lemma abs_sin_cube_div_rpow_seven_halves_le {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    |Real.sin y| ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ) ≤
      (2 * Real.sqrt 2 / δ) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
  have hD := sq_add_one_sub_cos_pos' hδ y
  have hpow : (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ) =
      (δ ^ 2 + (1 - Real.cos y)) * (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one]
  have hsin2 : |Real.sin y| ^ 2 ≤ 2 * (δ ^ 2 + (1 - Real.cos y)) := by
    rw [sq_abs]; exact sin_sq_le_two_mul_sq_add_one_sub_cos δ y
  have h_eq : |Real.sin y| ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ) =
      (|Real.sin y| ^ 2 / (δ ^ 2 + (1 - Real.cos y))) *
        (|Real.sin y| / (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)) := by
    rw [hpow]; have : (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h_eq]
  exact (mul_le_mul ((div_le_iff₀ hD).mpr (by linarith))
    (abs_sin_div_rpow_five_halves_le hδ y) (by positivity) zero_le_two).trans_eq (by ring)

/-- Third-order integration-by-parts bound for $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ valid for all
$n \neq 0$ and $\delta > 0$:
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le C / (|n|^3 \delta^2) + C / (|n|^3 \delta^3)$. -/
theorem legendreQHalf_le_inv_cube_mul_sq_add_cube :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      legendreQHalf n (1 + δ ^ 2) ≤
        C / (|(n : ℝ)| ^ 3 * δ ^ 2) + C / (|(n : ℝ)| ^ 3 * δ ^ 3) := by
  let K := 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ)
  have hK : 0 < K := by positivity
  refine ⟨(6 * Real.sqrt 2 + 1) * K / (2 * Real.sqrt 2), by positivity, fun n hn δ hδ ↦ ?_⟩
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hbase := integral_one_div_sq_add_one_sub_cos_rpow_three_halves_le hδ
  have hI1 : |∫ y in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)| ≤
      K / δ ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (intervalIntegrable_div_rpow' (by fun_prop) hδ (3 / 2) _ _).abs
      (intervalIntegrable_div_rpow' continuous_const hδ (3 / 2) _ _) fun y _ ↦ ?_).trans hbase
    have hD := Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) (3 / 2 : ℝ)
    rw [abs_div, abs_of_pos hD, abs_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) hD.le
  have hI2 : |∫ y in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * y) * Real.cos y * Real.sin y /
        (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)| ≤ (Real.sqrt 2 * K) / δ ^ 3 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    have hle : (∫ y in (-Real.pi)..Real.pi,
        |Real.sin ((n : ℝ) * y) * Real.cos y * Real.sin y /
          (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)|) ≤
        ∫ y in (-Real.pi)..Real.pi,
          (Real.sqrt 2 / δ) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (intervalIntegrable_div_rpow' (by fun_prop) hδ (5 / 2) _ _).abs
        ((intervalIntegrable_div_rpow' continuous_const hδ (3 / 2) _ _).const_mul _) fun y _ ↦ ?_
      have hD := Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) (5 / 2 : ℝ)
      rw [abs_div, abs_of_pos hD, abs_mul, abs_mul]
      have hsc : |Real.sin ((n : ℝ) * y)| * |Real.cos y| ≤ 1 :=
        (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hsc (abs_nonneg _)).trans_eq (one_mul _)) hD.le).trans
        (abs_sin_div_rpow_five_halves_le hδ y)
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring))
  have hI3 : |∫ y in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * y) * Real.sin y * Real.cos y /
        (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)| ≤ (Real.sqrt 2 * K) / δ ^ 3 := by
    convert hI2 using 3; congr 1 with y; ring
  have hI4 : |∫ y in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * y) * Real.sin y ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ)| ≤
      (2 * Real.sqrt 2 * K) / δ ^ 3 := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    have hle : (∫ y in (-Real.pi)..Real.pi,
        |Real.sin ((n : ℝ) * y) * Real.sin y ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ)|) ≤
        ∫ y in (-Real.pi)..Real.pi,
          (2 * Real.sqrt 2 / δ) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (intervalIntegrable_div_rpow' (by fun_prop) hδ (7 / 2) _ _).abs
        ((intervalIntegrable_div_rpow' continuous_const hδ (3 / 2) _ _).const_mul _) fun y _ ↦ ?_
      have hD := Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) (7 / 2 : ℝ)
      rw [abs_div, abs_of_pos hD, abs_mul, abs_pow]
      exact (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans_eq (one_mul _))
        hD.le).trans (abs_sin_cube_div_rpow_seven_halves_le hδ y)
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq (by ring))
  have h3 := congr_arg abs (two_mul_sqrt_two_mul_legendreQHalf_eq_third_ibp hn hδ)
  rw [abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg n hδ))] at h3
  have habs_n3 : |(n : ℝ) ^ 3| = |(n : ℝ)| ^ 3 := abs_pow _ 3
  have hbound : 2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) ≤
      ((1 / 2 : ℝ) * K) / (|(n : ℝ)| ^ 3 * δ ^ 2) +
        ((6 : ℝ) * Real.sqrt 2 * K) / (|(n : ℝ)| ^ 3 * δ ^ 3) := by
    rw [h3]
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    simp only [abs_mul, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 8), habs_n3]
    refine (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hI1 (by positivity))
      (mul_le_mul_of_nonneg_left hI2 (by positivity)))
      (mul_le_mul_of_nonneg_left hI3 (by positivity)))
      (mul_le_mul_of_nonneg_left hI4 (by positivity))).trans_eq (by ring)
  refine le_of_mul_le_mul_left (hbound.trans ?_) h2s2
  have : Real.sqrt 2 ≠ 0 := by positivity
  rw [show 2 * Real.sqrt 2 *
        (((6 * Real.sqrt 2 + 1) * K / (2 * Real.sqrt 2)) / (|(n : ℝ)| ^ 3 * δ ^ 2) +
        ((6 * Real.sqrt 2 + 1) * K / (2 * Real.sqrt 2)) / (|(n : ℝ)| ^ 3 * δ ^ 3)) =
      ((6 * Real.sqrt 2 + 1) * K) / (|(n : ℝ)| ^ 3 * δ ^ 2) +
      ((6 * Real.sqrt 2 + 1) * K) / (|(n : ℝ)| ^ 3 * δ ^ 3) by field_simp]
  exact add_le_add
    (div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (by positivity))
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

/-- Global inverse-square bound for $|\mathfrak{R}_n(1 + \delta^2)|$:
$|\mathfrak{R}_n(1 + \delta^2)| \le C / (|n|\delta)^2$ for all $n \neq 0$ and $\delta > 0$. -/
theorem abs_legendreRAux_le_inv_sq_mul_sq :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      |legendreRAux n (1 + δ ^ 2)| ≤ C / (|(n : ℝ)| * δ) ^ 2 := by
  obtain ⟨C_lg, hC_lg, h_lg⟩ := abs_legendreRAux_le_inv_sq_mul_cube
  obtain ⟨C_q2, hC_q2, h_q2⟩ := legendreQHalf_le_inv_sq_mul_sq
  obtain ⟨C_q3, hC_q3, h_q3⟩ := legendreQHalf_le_inv_cube_mul_sq_add_cube
  obtain ⟨C_cos, hC_cos, h_cos⟩ :=
    exists_abs_integral_cos_trig_div_rpow_le_div_sq 2 2 0 0 0 (by omega)
  obtain ⟨C_sin, hC_sin, h_sin⟩ :=
    exists_abs_integral_sin_trig_div_rpow_le_div_sq 2 1 0 1 0 (by omega)
  let C_sm := 6 * C_q3 + 4 * C_q2 + 2 * Real.pi / Real.sqrt 2 +
    (C_cos + C_sin) / (4 * Real.sqrt 2)
  refine ⟨max C_lg C_sm, by positivity, fun n hn δ hδ ↦ ?_⟩
  by_cases hδ1 : 1 ≤ δ
  · have hδ23 : δ ^ 2 ≤ δ ^ 3 := by nlinarith [sq_nonneg δ]
    have hle : (|(n : ℝ)| * δ) ^ 2 ≤ |(n : ℝ)| ^ 2 * δ ^ 3 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hδ23 (sq_nonneg _)
    exact ((h_lg n hn δ hδ1).trans (div_le_div_of_nonneg_left hC_lg.le (by positivity) hle)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hδ_lt : δ < 1 := not_le.mp hδ1
    have hm1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
    have hm_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← legendreRAux_natAbs n (1 + δ ^ 2), hm_eq]
    generalize n.natAbs = m at hm1 ⊢
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hstep := abs_legendreRAux_one_add_sq_le_add_abs_sub hm1 hδ
    have hterm1 : (m : ℝ) * δ ^ 2 * legendreQHalf (m : ℤ) (1 + δ ^ 2) ≤
        (6 * C_q3) / ((m : ℝ) * δ) ^ 2 := by
      have hq := h_q3 (m : ℤ) (Int.natCast_ne_zero.mpr (by omega)) δ hδ
      rw [Int.cast_natCast, abs_of_pos hm_pos] at hq
      have hprod := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ (m : ℝ) * δ ^ 2)
      rw [mul_add] at hprod
      have hδsq : δ ^ 2 ≤ 4 := by nlinarith
      have h1 : (m : ℝ) * δ ^ 2 * (C_q3 / ((m : ℝ) ^ 3 * δ ^ 2)) ≤
          (4 * C_q3) / ((m : ℝ) * δ) ^ 2 := by
        rw [show (m : ℝ) * δ ^ 2 * (C_q3 / ((m : ℝ) ^ 3 * δ ^ 2)) =
          (C_q3 * δ ^ 2) / ((m : ℝ) * δ) ^ 2 by field_simp]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have h2 : (m : ℝ) * δ ^ 2 * (C_q3 / ((m : ℝ) ^ 3 * δ ^ 3)) ≤
          (2 * C_q3) / ((m : ℝ) * δ) ^ 2 := by
        rw [show (m : ℝ) * δ ^ 2 * (C_q3 / ((m : ℝ) ^ 3 * δ ^ 3)) =
          (C_q3 * δ) / ((m : ℝ) * δ) ^ 2 by field_simp]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      exact (hprod.trans (add_le_add h1 h2)).trans_eq (by ring)
    have hQ_prev : legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) ≤
        (4 * C_q2 + 2 * Real.pi / Real.sqrt 2) / ((m : ℝ) * δ) ^ 2 := by
      by_cases hm_one : m = 1
      · subst hm_one
        simp only [Nat.cast_one, sub_self, one_mul]
        have hq0 := legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta 0 hδ
        have hle : Real.pi / (Real.sqrt 2 * δ) ≤ (2 * Real.pi / Real.sqrt 2) / δ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : Real.sqrt 2 ≠ 0 := by positivity
          rw [show (2 * Real.pi / Real.sqrt 2) * (Real.sqrt 2 * δ) = 2 * Real.pi * δ by field_simp]
          have : δ ^ 2 ≤ 2 * δ := by nlinarith
          nlinarith [Real.pi_pos]
        exact hq0.trans (hle.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
      · have hm2 : 2 ≤ m := by omega
        have hq := h_q2 ((m : ℤ) - 1) (by omega) δ hδ
        have hcast : |(((m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) - 1 := by
          push_cast; rw [abs_of_nonneg (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2])]
        rw [hcast] at hq
        have hhalf : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
          linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
        have hsq : ((m : ℝ) * δ) ^ 2 / 4 ≤ (((m : ℝ) - 1) * δ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hhalf hδ.le) 2
          linarith [show ((m : ℝ) / 2 * δ) ^ 2 = ((m : ℝ) * δ) ^ 2 / 4 by ring]
        have hle : C_q2 / (((m : ℝ) - 1) * δ) ^ 2 ≤ (4 * C_q2) / ((m : ℝ) * δ) ^ 2 :=
          (div_le_div_of_nonneg_left hC_q2.le (by positivity) hsq).trans_eq (by field_simp)
        exact hq.trans (hle.trans (div_le_div_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ 2 * Real.pi / Real.sqrt 2 by positivity]) (by positivity)))
    have hdiff_id := congr_arg abs (two_mul_sqrt_two_mul_sub_legendreQHalf_eq (m : ℤ) hδ)
    have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
    rw [Int.cast_natCast, abs_mul, abs_mul, abs_of_pos h2s2, abs_of_pos hm_pos] at hdiff_id
    have hIcos := h_cos (m : ℤ) (Int.natCast_ne_zero.mpr (by omega)) δ hδ
    have hIsin := h_sin (m : ℤ) (Int.natCast_ne_zero.mpr (by omega)) δ hδ
    simp only [Int.cast_natCast, abs_of_pos hm_pos, pow_zero, pow_one, mul_one,
      Nat.cast_zero, zero_add] at hIcos hIsin
    have hIcos' : |∫ θ in (-Real.pi)..Real.pi,
        Real.cos ((m : ℝ) * θ) * Real.sin θ ^ 2 / (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)| ≤
        C_cos / ((m : ℝ) * δ) ^ 2 := by
      convert hIcos using 2
      · congr 1 with θ; ring
      · ring
    have hIsin' : |∫ θ in (-Real.pi)..Real.pi,
        Real.sin ((m : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
          (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)| ≤ C_sin / ((m : ℝ) * δ) ^ 2 := by
      convert hIsin using 2
      · congr 1 with θ; ring
      · ring
    have hterm2_mul : 2 * Real.sqrt 2 *
        ((m : ℝ) * |legendreQHalf (m : ℤ) (1 + δ ^ 2) - legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2)|) ≤
        2 * Real.sqrt 2 * ((4 * C_q2 + 2 * Real.pi / Real.sqrt 2 +
          (C_cos + C_sin) / (4 * Real.sqrt 2)) / ((m : ℝ) * δ) ^ 2) := by
      rw [← mul_assoc, hdiff_id]
      have htri : |-(2 * Real.sqrt 2 * legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2)) +
          (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
            Real.cos ((m : ℝ) * θ) * Real.sin θ ^ 2 / (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) +
          (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
            Real.sin ((m : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
              (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ))| ≤
          2 * Real.sqrt 2 * legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) +
            (1 / 2 : ℝ) * (C_cos / ((m : ℝ) * δ) ^ 2) +
            (1 / 2 : ℝ) * (C_sin / ((m : ℝ) * δ) ^ 2) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
        · rw [abs_neg, abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg _ hδ)),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          gcongr
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
      have hq_mul := mul_le_mul_of_nonneg_left hQ_prev h2s2.le
      have h_eq : 2 * Real.sqrt 2 * ((4 * C_q2 + 2 * Real.pi / Real.sqrt 2) / ((m : ℝ) * δ) ^ 2) +
          (1 / 2 : ℝ) * (C_cos / ((m : ℝ) * δ) ^ 2) +
          (1 / 2 : ℝ) * (C_sin / ((m : ℝ) * δ) ^ 2) =
          2 * Real.sqrt 2 * ((4 * C_q2 + 2 * Real.pi / Real.sqrt 2 +
            (C_cos + C_sin) / (4 * Real.sqrt 2)) / ((m : ℝ) * δ) ^ 2) := by
        have : Real.sqrt 2 ≠ 0 := by positivity
        field_simp; ring
      linarith
    have hterm2 := le_of_mul_le_mul_left hterm2_mul h2s2
    have hsum : |legendreRAux (m : ℤ) (1 + δ ^ 2)| ≤ C_sm / ((m : ℝ) * δ) ^ 2 := by
      refine hstep.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      dsimp [C_sm]; ring
    exact hsum.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Global inverse-square bound for $\mathfrak{P}_n(1 + \delta^2)$:
$\mathfrak{P}_n(1 + \delta^2) \le C / (|n|\delta)^2$ for all $n \neq 0$ and $\delta > 0$. -/
theorem legendrePMajorant_le_inv_sq_mul_sq :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      legendrePMajorant n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| * δ) ^ 2 := by
  obtain ⟨C₁, hC₁, hQ⟩ := legendreQHalf_le_inv_sq_mul_sq
  obtain ⟨C₂, hC₂, hR⟩ := abs_legendreRAux_le_inv_sq_mul_sq
  refine ⟨C₁ + C₂, by positivity, fun n hn δ hδ ↦ ?_⟩
  rw [legendrePMajorant_def]
  exact (add_le_add (hQ n hn δ hδ) (hR n hn δ hδ)).trans_eq (by ring)

/-- Global inverse-square bound for $\mathfrak{H}_n(C_1, 1 + \delta^2)$, uniform in $C_1 \ge 1$:
$\mathfrak{H}_n(C_1, 1 + \delta^2) \le C / (|n|\delta)^2$ for all $n \neq 0$ and $\delta > 0$. -/
theorem legendreHMajorant_le_inv_sq_mul_sq :
    ∃ C > 0, ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      legendreHMajorant n C₁ (1 + δ ^ 2) ≤ C / (|(n : ℝ)| * δ) ^ 2 := by
  obtain ⟨C, hC, hP⟩ := legendrePMajorant_le_inv_sq_mul_sq
  refine ⟨C, hC, fun C₁ hC₁ n hn δ hδ ↦ legendreHMajorant_le_of_forall n hC₁ fun κ hκ ↦ ?_⟩
  rw [add_sub_cancel_left, mul_sq_eq_sqrt_mul_sq (zero_le_one.trans hκ.1)]
  have hsq : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ.1
  have hδ' : 0 < Real.sqrt κ * δ := mul_pos (zero_lt_one.trans_le hsq) hδ
  have hge : δ ≤ Real.sqrt κ * δ := le_mul_of_one_le_left hδ.le hsq
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  exact (hP n hn (Real.sqrt κ * δ) hδ').trans (by gcongr)

/-! ### Logarithmic small-separation estimates ($0 < |n|\delta \le 1/2$) -/

private lemma integral_abs_sin_mul_sin_div_rpow_le {n : ℤ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hnd : |(n : ℝ)| * δ ≤ 1 / 2) :
    (∫ y in (-Real.pi)..Real.pi,
      |Real.sin ((n : ℝ) * y) * Real.sin y| / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) ≤
      2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 / Real.log 2 + 1) *
        |(n : ℝ)| * Real.log (1 / (|(n : ℝ)| * δ)) := by
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  let f : ℝ → ℝ := fun y ↦
    |Real.sin ((n : ℝ) * y) * Real.sin y| / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)
  have hf_cont : Continuous f := Continuous.div (by fun_prop)
    (Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (sq_add_one_sub_cos_pos' hδ y).ne')
    fun y ↦ (Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) _).ne'
  have hf_even : ∀ y, f (-y) = f y := fun y ↦ by simp [f, mul_neg, Real.sin_neg, Real.cos_neg]
  have hsym : (∫ y in (-Real.pi)..Real.pi, f y) = 2 * ∫ y in (0 : ℝ)..Real.pi, f y := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)).symm
    have hneg : (∫ y in (-Real.pi)..(0 : ℝ), f y) = ∫ y in (0 : ℝ)..Real.pi, f y := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := f)
      simp only [neg_zero, hf_even] at h; exact h.symm
    linarith
  have hinv_le_pi : 1 / |(n : ℝ)| ≤ Real.pi :=
    (div_le_one hn_pos).mpr hn1 |>.trans (by linarith [Real.two_le_pi])
  have hδ_le_inv : δ ≤ 1 / |(n : ℝ)| := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hsplit1 : (∫ y in (0 : ℝ)..Real.pi, f y) =
      (∫ y in (0 : ℝ)..δ, f y) + (∫ y in δ..(1 / |(n : ℝ)|), f y) +
        (∫ y in (1 / |(n : ℝ)|)..Real.pi, f y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 δ)
      (hf_cont.intervalIntegrable (μ := volume) δ (1 / |(n : ℝ)|))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 (1 / |(n : ℝ)|))
      (hf_cont.intervalIntegrable (μ := volume) (1 / |(n : ℝ)|) Real.pi)
    linarith
  let K0 : ℝ := (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ)
  have hK0 : 0 < K0 := by positivity
  have hdom : ∀ y ∈ Icc (0 : ℝ) Real.pi,
      1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) ≤ K0 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
    intro y hy
    have hcos := Real.cos_le_one_sub_mul_cos_sq
      (abs_le.mpr ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
    have hfrac : 2 / Real.pi ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [Real.two_le_pi])
    have hlow : 2 / Real.pi ^ 2 * (δ ^ 2 + y ^ 2) ≤ δ ^ 2 + (1 - Real.cos y) := by
      nlinarith [sq_nonneg δ]
    have hpos1 : 0 < δ ^ 2 + y ^ 2 := by positivity
    have hpos2 : 0 < 2 / Real.pi ^ 2 * (δ ^ 2 + y ^ 2) := by positivity
    refine (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos2 _)
      (Real.rpow_le_rpow hpos2.le hlow (by norm_num : (0 : ℝ) ≤ 3 / 2))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hpos1.le, ← one_div_mul_one_div,
      Real.div_rpow (by positivity) (by positivity), one_div_div,
      ← Real.div_rpow (by positivity) (by positivity)]
    dsimp [K0]; ring
  have hf_sqrt : ∀ y ∈ Icc (0 : ℝ) Real.pi,
      f y ≤ K0 * |(n : ℝ)| / Real.sqrt (δ ^ 2 + y ^ 2) := fun y hy ↦ by
    have hnum : |Real.sin ((n : ℝ) * y) * Real.sin y| ≤ |(n : ℝ)| * y ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _)
        (abs_nonneg _)).trans_eq (by rw [abs_mul, abs_of_nonneg hy.1]; ring)
    have hpos : 0 < δ ^ 2 + y ^ 2 := by positivity
    have hsq : y ^ 2 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) ≤ 1 / Real.sqrt (δ ^ 2 + y ^ 2) := by
      rw [show (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) = (δ ^ 2 + y ^ 2) * Real.sqrt (δ ^ 2 + y ^ 2) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
          ← Real.sqrt_eq_rpow], div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.sqrt_pos.mpr hpos, sq_nonneg δ]
    have hD0 : 0 ≤ 1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) :=
      div_nonneg zero_le_one (Real.rpow_nonneg (sq_add_one_sub_cos_pos' hδ y).le _)
    calc f y = |Real.sin ((n : ℝ) * y) * Real.sin y| *
            (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by dsimp [f]; ring
      _ ≤ (|(n : ℝ)| * y ^ 2) * (K0 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) :=
          mul_le_mul hnum (hdom y hy) hD0 (by positivity)
      _ = K0 * |(n : ℝ)| * (y ^ 2 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) := by ring
      _ ≤ K0 * |(n : ℝ)| * (1 / Real.sqrt (δ ^ 2 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K0 * |(n : ℝ)| / Real.sqrt (δ ^ 2 + y ^ 2) := by ring
  have hI1 : (∫ y in (0 : ℝ)..δ, f y) ≤ K0 * |(n : ℝ)| := by
    have hle : (∫ y in (0 : ℝ)..δ, f y) ≤ ∫ _ in (0 : ℝ)..δ, (K0 * |(n : ℝ)| / δ) :=
      intervalIntegral.integral_mono_on hδ.le (hf_cont.intervalIntegrable 0 δ)
        intervalIntegrable_const fun y hy ↦
        (hf_sqrt y ⟨hy.1, hy.2.trans (hδ_le_inv.trans hinv_le_pi)⟩).trans <|
          div_le_div_of_nonneg_left (by positivity) hδ
            (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y]))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    exact hle.trans_eq (by field_simp)
  have hI2 : (∫ y in δ..(1 / |(n : ℝ)|), f y) ≤
      K0 * |(n : ℝ)| * Real.log (1 / (|(n : ℝ)| * δ)) := by
    have hint_inv : IntervalIntegrable (fun y : ℝ ↦ (K0 * |(n : ℝ)|) * y⁻¹)
        volume δ (1 / |(n : ℝ)|) :=
      (ContinuousOn.intervalIntegrable_of_Icc hδ_le_inv
        (continuousOn_inv₀.mono fun y hy ↦ (hδ.trans_le hy.1).ne')).const_mul _
    have hle : (∫ y in δ..(1 / |(n : ℝ)|), f y) ≤
        ∫ y in δ..(1 / |(n : ℝ)|), (K0 * |(n : ℝ)|) * y⁻¹ :=
      intervalIntegral.integral_mono_on hδ_le_inv (hf_cont.intervalIntegrable _ _) hint_inv
        fun y hy ↦ by
        have hy0 : 0 < y := hδ.trans_le hy.1
        rw [← div_eq_mul_inv]
        exact (hf_sqrt y ⟨hy0.le, hy.2.trans hinv_le_pi⟩).trans <|
          div_le_div_of_nonneg_left (by positivity) hy0
            (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ]))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ (by positivity)] at hle
    exact hle.trans_eq (by rw [div_div, mul_comm])
  have hI3 : (∫ y in (1 / |(n : ℝ)|)..Real.pi, f y) ≤ K0 * |(n : ℝ)| := by
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (1 / y ^ 2 : ℝ))
        volume (1 / |(n : ℝ)|) Real.pi :=
      ContinuousOn.intervalIntegrable_of_Icc hinv_le_pi <|
        continuousOn_const.div (continuousOn_pow 2)
          fun y hy ↦ pow_ne_zero 2 ((div_pos zero_lt_one hn_pos).trans_le hy.1).ne'
    have hle : (∫ y in (1 / |(n : ℝ)|)..Real.pi, f y) ≤
        ∫ y in (1 / |(n : ℝ)|)..Real.pi, K0 * (1 / y ^ 2) := by
      refine intervalIntegral.integral_mono_on hinv_le_pi
        (hf_cont.intervalIntegrable _ _) (hint1.const_mul K0) fun y hy ↦ ?_
      have hy0 : 0 < y := (div_pos zero_lt_one hn_pos).trans_le hy.1
      have hnum : |Real.sin ((n : ℝ) * y) * Real.sin y| ≤ y := by
        rw [abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs
          (abs_nonneg _) zero_le_one).trans_eq (by rw [one_mul, abs_of_pos hy0])
      have hsq : y / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) ≤ 1 / y ^ 2 := by
        have hy3 : y ^ 3 ≤ (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
          have : y ^ 3 = (y ^ 2) ^ (3 / 2 : ℝ) := by
            rw [show (y ^ 2 : ℝ) = y ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hy0.le]; norm_num
          rw [this]
          exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg δ]) (by norm_num)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg y]
      have hD_nonneg : 0 ≤ 1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) :=
        div_nonneg zero_le_one (Real.rpow_nonneg (sq_add_one_sub_cos_pos' hδ y).le _)
      calc f y = |Real.sin ((n : ℝ) * y) * Real.sin y| *
              (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by dsimp [f]; ring
        _ ≤ y * (K0 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) :=
            mul_le_mul hnum (hdom y ⟨hy0.le, hy.2⟩) hD_nonneg hy0.le
        _ = K0 * (y / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) := by ring
        _ ≤ K0 * (1 / y ^ 2) := mul_le_mul_of_nonneg_left hsq hK0.le
    rw [intervalIntegral.integral_const_mul] at hle
    have hftc : (∫ y in (1 / |(n : ℝ)|)..Real.pi, (1 / y ^ 2 : ℝ)) = |(n : ℝ)| - 1 / Real.pi := by
      have hderiv : ∀ y ∈ uIcc (1 / |(n : ℝ)|) Real.pi,
          HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (1 / y ^ 2) y := fun y hy ↦ by
        rw [uIcc_of_le hinv_le_pi] at hy
        convert (hasDerivAt_inv ((div_pos zero_lt_one hn_pos).trans_le hy.1).ne').neg using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1]; field_simp; ring
    rw [hftc] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left
      (by linarith [show (0 : ℝ) < 1 / Real.pi by positivity]) hK0.le)
  have hlog2 : Real.log 2 ≤ Real.log (1 / (|(n : ℝ)| * δ)) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hone_le : 2 ≤ (2 / Real.log 2) * Real.log (1 / (|(n : ℝ)| * δ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
  have htot : (∫ y in (0 : ℝ)..Real.pi, f y) ≤
      K0 * (2 / Real.log 2 + 1) * |(n : ℝ)| * Real.log (1 / (|(n : ℝ)| * δ)) := by
    calc (∫ y in (0 : ℝ)..Real.pi, f y)
        ≤ K0 * |(n : ℝ)| * (2 + Real.log (1 / (|(n : ℝ)| * δ))) := by linarith
      _ ≤ K0 * |(n : ℝ)| * ((2 / Real.log 2) * Real.log (1 / (|(n : ℝ)| * δ)) +
            Real.log (1 / (|(n : ℝ)| * δ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K0 * (2 / Real.log 2 + 1) * |(n : ℝ)| * Real.log (1 / (|(n : ℝ)| * δ)) := by ring
  rw [hsym]
  exact (mul_le_mul_of_nonneg_left htot zero_le_two).trans_eq (by dsimp [K0]; ring)

/-- Logarithmic small-separation bound for $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$:
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le C \log(1 / (|n|\delta))$ for all $n \neq 0$,
$\delta > 0$, and $|n|\delta \le 1/2$. -/
theorem legendreQHalf_le_log_inv :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ → |(n : ℝ)| * δ ≤ 1 / 2 →
      legendreQHalf n (1 + δ ^ 2) ≤ C * Real.log (1 / (|(n : ℝ)| * δ)) := by
  let K := 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨K / (4 * Real.sqrt 2), by positivity, fun n hn δ hδ hnd ↦ ?_⟩
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have habs : 2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      (1 / (2 * |(n : ℝ)|)) * |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)| := by
    have := congr_arg abs (two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp hn hδ)
    rw [abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg n hδ)),
      abs_mul, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    exact this
  have hI : |∫ y in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)| ≤
      K * |(n : ℝ)| * Real.log (1 / (|(n : ℝ)| * δ)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    have heq : (fun y : ℝ ↦
        |Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)|) =
        fun y : ℝ ↦ |Real.sin ((n : ℝ) * y) * Real.sin y| /
          (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) := by
      ext y; rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) _)]
    rw [heq]
    exact integral_abs_sin_mul_sin_div_rpow_le hn hδ hnd
  refine le_of_mul_le_mul_left (by
    rw [habs]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq ?_
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring) h2s2

/-- Logarithmic small-separation bound for $|\mathfrak{R}_n(1 + \delta^2)|$:
$|\mathfrak{R}_n(1 + \delta^2)| \le C \log(1 / (|n|\delta))$ for all $n \neq 0$, $\delta > 0$,
and $|n|\delta \le 1/2$. -/
theorem abs_legendreRAux_le_log_inv :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ → |(n : ℝ)| * δ ≤ 1 / 2 →
      |legendreRAux n (1 + δ ^ 2)| ≤ C * Real.log (1 / (|(n : ℝ)| * δ)) := by
  obtain ⟨C_q, hC_q, h_q⟩ := legendreQHalf_le_log_inv
  let K := 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 / Real.log 2 + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 < K := by positivity
  let C_tot := 3 * C_q + Real.pi / Real.log 2 +
    (5 * K + 2 * Real.pi * Real.sqrt 2 / Real.log 2) / (4 * Real.sqrt 2)
  refine ⟨C_tot, by positivity, fun n hn δ hδ hnd ↦ ?_⟩
  have hm1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
  have hm_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [← legendreRAux_natAbs n (1 + δ ^ 2), hm_eq]
  rw [hm_eq] at hnd
  generalize n.natAbs = m at hm1 hnd ⊢
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / ((m : ℝ) * δ)) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlog_pos : 0 < Real.log (1 / ((m : ℝ) * δ)) := hlog2.trans_le hlog_ge
  have hstep := abs_legendreRAux_one_add_sq_le_add_abs_sub hm1 hδ
  have hqm := h_q (m : ℤ) hm_ne δ hδ (by simpa [abs_of_pos hm_pos] using hnd)
  simp only [Int.cast_natCast, abs_of_pos hm_pos] at hqm
  have hterm1 : (m : ℝ) * δ ^ 2 * legendreQHalf (m : ℤ) (1 + δ ^ 2) ≤
      C_q * Real.log (1 / ((m : ℝ) * δ)) :=
    (mul_le_of_le_one_left (legendreQHalf_one_add_sq_nonneg _ hδ) (by nlinarith)).trans hqm
  have hQ_prev : legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2) ≤
      (2 * C_q + Real.pi / Real.log 2) * Real.log (1 / ((m : ℝ) * δ)) := by
    by_cases hm_one : m = 1
    · subst hm_one
      simp only [Nat.cast_one, sub_self, one_mul] at hqm hlog_pos hlog_ge ⊢
      have h0 := legendreQHalf_zero_one_add_sq_le_one_add_pi hδ
      have hpi : Real.pi ≤ (Real.pi / Real.log 2) * Real.log (1 / δ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlog_ge Real.pi_pos.le
      nlinarith
    · have hm2 : 2 ≤ m := by omega
      have hsub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
      have hcast : |(((m : ℤ) - 1 : ℤ) : ℝ)| = (m : ℝ) - 1 := by
        push_cast; exact abs_of_pos hsub_pos
      have hq := h_q ((m : ℤ) - 1) (by omega) δ hδ (by rw [hcast]; nlinarith)
      rw [hcast] at hq
      have hlog_sub : Real.log (1 / (((m : ℝ) - 1) * δ)) ≤ 2 * Real.log (1 / ((m : ℝ) * δ)) := by
        have hrat : 1 / (((m : ℝ) - 1) * δ) = ((m : ℝ) / ((m : ℝ) - 1)) * (1 / ((m : ℝ) * δ)) := by
          field_simp
        have hratio_le : (m : ℝ) / ((m : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ hsub_pos]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
        rw [hrat, Real.log_mul (by positivity) (by positivity)]
        linarith [Real.log_le_log (by positivity) hratio_le]
      nlinarith [show (0 : ℝ) ≤ Real.pi / Real.log 2 by positivity]
  have hI_base := integral_abs_sin_mul_sin_div_rpow_le hm_ne hδ
    (by simpa [abs_of_pos hm_pos] using hnd)
  simp only [Int.cast_natCast, abs_of_pos hm_pos] at hI_base
  have hIcos : |∫ θ in (-Real.pi)..Real.pi,
      Real.cos ((m : ℝ) * θ) * Real.sin θ ^ 2 / (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)| ≤
      5 * K * Real.log (1 / ((m : ℝ) * δ)) := by
    have hcos_eq := integral_cos_mul_sin_sq_div_rpow hm_ne hδ (3 / 2)
    simp only [Int.cast_natCast, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hcos_eq
    rw [hcos_eq]
    have hA : |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((m : ℝ) * y) * Real.sin y * Real.cos y /
          (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)| ≤
        K * (m : ℝ) * Real.log (1 / ((m : ℝ) * δ)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
      refine (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (intervalIntegrable_div_rpow' (by fun_prop) hδ (3 / 2) _ _).abs
        (intervalIntegrable_div_rpow' (by fun_prop) hδ (3 / 2) _ _) fun y _ ↦ ?_).trans hI_base
      have hD := Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos' hδ y) (3 / 2 : ℝ)
      rw [abs_div, abs_of_pos hD, abs_mul]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one y) (abs_nonneg _)).trans_eq (mul_one _))
        hD.le
    have hB : |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((m : ℝ) * y) * Real.sin y ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)| ≤
        2 * (K * (m : ℝ) * Real.log (1 / ((m : ℝ) * δ))) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
      have hle : (∫ y in (-Real.pi)..Real.pi,
          |Real.sin ((m : ℝ) * y) * Real.sin y ^ 3 / (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)|) ≤
          ∫ y in (-Real.pi)..Real.pi,
            2 * (|Real.sin ((m : ℝ) * y) * Real.sin y| /
              (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (intervalIntegrable_div_rpow' (by fun_prop) hδ (5 / 2) _ _).abs
          ((intervalIntegrable_div_rpow' (by fun_prop) hδ (3 / 2) _ _).const_mul 2) fun y _ ↦ ?_
        have hD := sq_add_one_sub_cos_pos' hδ y
        have hpow : (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ) =
            (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) * (δ ^ 2 + (1 - Real.cos y)) := by
          rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hD, Real.rpow_one]
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hD _), hpow,
          show Real.sin ((m : ℝ) * y) * Real.sin y ^ 3 =
            (Real.sin ((m : ℝ) * y) * Real.sin y) * Real.sin y ^ 2 by ring,
          abs_mul, abs_of_nonneg (sq_nonneg (Real.sin y)), mul_div_mul_comm]
        have hsin2 : Real.sin y ^ 2 / (δ ^ 2 + (1 - Real.cos y)) ≤ 2 :=
          (div_le_iff₀ hD).mpr (sin_sq_le_two_mul_sq_add_one_sub_cos δ y)
        exact (mul_le_mul_of_nonneg_left hsin2 (by positivity)).trans_eq (by ring)
      rw [intervalIntegral.integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hI_base zero_le_two)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_div, abs_of_pos zero_lt_two, abs_of_pos hm_pos,
      abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos hm_pos]
    have h1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (3 / 2) / (m : ℝ))
    have heq1 : 2 / (m : ℝ) * (K * (m : ℝ) * Real.log (1 / ((m : ℝ) * δ))) =
        2 * K * Real.log (1 / ((m : ℝ) * δ)) := by field_simp
    have heq2 : (3 / 2 : ℝ) / (m : ℝ) * (2 * (K * (m : ℝ) * Real.log (1 / ((m : ℝ) * δ)))) =
        3 * K * Real.log (1 / ((m : ℝ) * δ)) := by field_simp
    linarith
  have hIsin : |∫ θ in (-Real.pi)..Real.pi,
      Real.sin ((m : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
        (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)| ≤
      (2 * Real.pi * Real.sqrt 2 / Real.log 2) * Real.log (1 / ((m : ℝ) * δ)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans ?_
    have hle : (∫ θ in (-Real.pi)..Real.pi,
        |Real.sin ((m : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
          (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)|) ≤
        ∫ _ in (-Real.pi)..Real.pi, Real.sqrt 2 := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (intervalIntegrable_div_rpow' (by fun_prop) hδ (3 / 2) _ _).abs
        intervalIntegrable_const fun θ _ ↦ ?_
      have hD := sq_add_one_sub_cos_pos' hδ θ
      have hpow : (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ) =
          (δ ^ 2 + (1 - Real.cos θ)) * (δ ^ 2 + (1 - Real.cos θ)) ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hD, Real.rpow_one]
      have h1c : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hD _), abs_mul, abs_mul,
        abs_of_nonneg h1c, div_le_iff₀ (Real.rpow_pos_of_pos hD _), hpow]
      have h1 : |Real.sin ((m : ℝ) * θ)| * (1 - Real.cos θ) ≤ δ ^ 2 + (1 - Real.cos θ) := by
        linarith [mul_le_of_le_one_left h1c (Real.abs_sin_le_one ((m : ℝ) * θ)), sq_nonneg δ]
      exact (mul_le_mul h1 (abs_sin_le_sqrt_two_mul_rpow_half δ θ) (abs_nonneg _) hD.le).trans_eq
        (by ring)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at hle
    refine hle.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have hdiff_id := congr_arg abs (two_mul_sqrt_two_mul_sub_legendreQHalf_eq (m : ℤ) hδ)
  rw [Int.cast_natCast, abs_mul, abs_mul, abs_of_pos h2s2, abs_of_pos hm_pos] at hdiff_id
  have hterm2_mul : 2 * Real.sqrt 2 *
      ((m : ℝ) * |legendreQHalf (m : ℤ) (1 + δ ^ 2) - legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2)|) ≤
      2 * Real.sqrt 2 * ((2 * C_q + Real.pi / Real.log 2 +
        (5 * K + 2 * Real.pi * Real.sqrt 2 / Real.log 2) / (4 * Real.sqrt 2)) *
          Real.log (1 / ((m : ℝ) * δ))) := by
    rw [← mul_assoc, hdiff_id]
    have htri : |-(2 * Real.sqrt 2 * legendreQHalf ((m : ℤ) - 1) (1 + δ ^ 2)) +
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.cos ((m : ℝ) * θ) * Real.sin θ ^ 2 / (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) +
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.sin ((m : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
            (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ))| ≤
        2 * Real.sqrt 2 * ((2 * C_q + Real.pi / Real.log 2) * Real.log (1 / ((m : ℝ) * δ))) +
          (1 / 2 : ℝ) * (5 * K * Real.log (1 / ((m : ℝ) * δ))) +
          (1 / 2 : ℝ) * ((2 * Real.pi * Real.sqrt 2 / Real.log 2) *
            Real.log (1 / ((m : ℝ) * δ))) := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
      · rw [abs_neg, abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg _ hδ)),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        gcongr
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
    refine htri.trans_eq ?_
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; ring
  have hterm2 := le_of_mul_le_mul_left hterm2_mul h2s2
  refine hstep.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  dsimp [C_tot]; ring

/-- Logarithmic small-separation bound for $\mathfrak{P}_n(1 + \delta^2)$:
$\mathfrak{P}_n(1 + \delta^2) \le C \log(1 / (|n|\delta))$ for all $n \neq 0$, $\delta > 0$,
and $|n|\delta \le 1/2$. -/
theorem legendrePMajorant_le_log_inv :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ → |(n : ℝ)| * δ ≤ 1 / 2 →
      legendrePMajorant n (1 + δ ^ 2) ≤ C * Real.log (1 / (|(n : ℝ)| * δ)) := by
  obtain ⟨C₁, hC₁, hQ⟩ := legendreQHalf_le_log_inv
  obtain ⟨C₂, hC₂, hR⟩ := abs_legendreRAux_le_log_inv
  refine ⟨C₁ + C₂, by positivity, fun n hn δ hδ hnd ↦ ?_⟩
  rw [legendrePMajorant_def]
  exact (add_le_add (hQ n hn δ hδ hnd) (hR n hn δ hδ hnd)).trans_eq (by ring)

/-- Logarithmic small-separation bound for $\mathfrak{H}_n(C_1, 1 + \delta^2)$, uniform in
$C_1 \ge 1$: $\mathfrak{H}_n(C_1, 1 + \delta^2) \le C \log(1 / (|n|\delta))$ for all $n \neq 0$,
$\delta > 0$, and $|n|\delta \le 1/2$. -/
theorem legendreHMajorant_le_log_inv :
    ∃ C > 0, ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ → |(n : ℝ)| * δ ≤ 1 / 2 →
      legendreHMajorant n C₁ (1 + δ ^ 2) ≤ C * Real.log (1 / (|(n : ℝ)| * δ)) := by
  obtain ⟨C_log, hC_log, h_log⟩ := legendrePMajorant_le_log_inv
  obtain ⟨C_sq, hC_sq, h_sq⟩ := legendrePMajorant_le_inv_sq_mul_sq
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max C_log (4 * C_sq / Real.log 2), by positivity, fun C₁ hC₁ n hn δ hδ hnd ↦ ?_⟩
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / (|(n : ℝ)| * δ)) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hlog_pos : 0 < Real.log (1 / (|(n : ℝ)| * δ)) := hlog2.trans_le hlog_ge
  refine legendreHMajorant_le_of_forall n hC₁ fun κ hκ ↦ ?_
  rw [add_sub_cancel_left, mul_sq_eq_sqrt_mul_sq (zero_le_one.trans hκ.1)]
  have hsq : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ.1
  have hδ' : 0 < Real.sqrt κ * δ := mul_pos (zero_lt_one.trans_le hsq) hδ
  have hge : δ ≤ Real.sqrt κ * δ := le_mul_of_one_le_left hδ.le hsq
  by_cases hcase : |(n : ℝ)| * (Real.sqrt κ * δ) ≤ 1 / 2
  · have hlog_mono : Real.log (1 / (|(n : ℝ)| * (Real.sqrt κ * δ))) ≤
        Real.log (1 / (|(n : ℝ)| * δ)) :=
      Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hge hn_pos.le))
    exact (h_log n hn (Real.sqrt κ * δ) hδ' hcase).trans
      ((mul_le_mul_of_nonneg_left hlog_mono hC_log.le).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le))
  · have hcase' : 1 / 2 < |(n : ℝ)| * (Real.sqrt κ * δ) := not_le.mp hcase
    have hsq_ge : (1 / 4 : ℝ) ≤ (|(n : ℝ)| * (Real.sqrt κ * δ)) ^ 2 := by nlinarith
    have h2 : C_sq / (|(n : ℝ)| * (Real.sqrt κ * δ)) ^ 2 ≤ 4 * C_sq := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 4 * C_sq ≤ (4 * C_sq / Real.log 2) * Real.log (1 / (|(n : ℝ)| * δ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    exact ((h_sq n hn (Real.sqrt κ * δ) hδ').trans (h2.trans h3)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_pos.le)

/-! ### Half-line $L^1((0, \infty))$ integrability and $O(1 / |n|)$ integral bounds -/

private lemma integrableOn_Ioc_log_one_div_mul {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ Real.log (1 / (m * s))) (Ioc 0 a) volume := by
  have hint : IntegrableOn (fun s : ℝ ↦ -Real.log m - Real.log s) (Ioc 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      (intervalIntegrable_const.sub intervalIntegrable_log')
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
  rw [one_div, Real.log_inv, Real.log_mul hm.ne' hs.1.ne']; ring

private lemma setIntegral_Ioc_log_one_div_mul {m : ℝ} (hm : 0 < m) :
    (∫ s in Ioc (0 : ℝ) (1 / (2 * m)), Real.log (1 / (m * s))) = (1 + Real.log 2) / (2 * m) := by
  let a := 1 / (2 * m)
  have ha : 0 < a := by positivity
  have hcongr : (∫ s in Ioc (0 : ℝ) a, Real.log (1 / (m * s))) =
      ∫ s in Ioc (0 : ℝ) a, (-Real.log m - Real.log s) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [one_div, Real.log_inv, Real.log_mul hm.ne' hs.1.ne']; ring
  rw [hcongr, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log]
  simp only [zero_mul, sub_zero, add_zero]
  have hlog_a : Real.log a = -Real.log 2 - Real.log m := by
    dsimp [a]; rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hm.ne']; ring
  rw [hlog_a]; dsimp [a]; ring

private lemma integrableOn_Ioi_inv_sq_mul {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ 1 / (m * s) ^ 2) (Ioi a) volume := by
  have hint : IntegrableOn (fun s : ℝ ↦ (1 / m ^ 2) * s ^ (-2 : ℝ)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha).const_mul (1 / m ^ 2)
  refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  dsimp only
  have hs0 : 0 < s := ha.trans hs
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
  field_simp

private lemma setIntegral_Ioi_inv_sq_mul {m : ℝ} (hm : 0 < m) :
    (∫ s in Ioi (1 / (2 * m)), (1 / (m * s) ^ 2 : ℝ)) = 2 / m := by
  let a := 1 / (2 * m)
  have ha : 0 < a := by positivity
  have hcongr : (∫ s in Ioi a, (1 / (m * s) ^ 2 : ℝ)) =
      ∫ s in Ioi a, (1 / m ^ 2) * s ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hs0 : 0 < s := ha.trans hs
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
      field_simp
  rw [hcongr, MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha,
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  dsimp [a]; field_simp

/-- Half-line integrability of $s \mapsto \mathfrak{H}_n(C_1, 1 + s^2)$ on $(0, \infty)$ for all
$C_1 \ge 1$ and $n \neq 0$. -/
theorem integrableOn_Ioi_zero_legendreHMajorant {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {n : ℤ} (hn : n ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioi 0) volume := by
  obtain ⟨C_log, hC_log, h_log⟩ := legendreHMajorant_le_log_inv
  obtain ⟨C_sq, hC_sq, h_sq⟩ := legendreHMajorant_le_inv_sq_mul_sq
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  let a := 1 / (2 * |(n : ℝ)|)
  have ha : 0 < a := by positivity
  have hcont : ContinuousOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioi 0) :=
    (continuousOn_legendreHMajorant n hC₁).comp (by fun_prop) fun s hs ↦ by
      rw [mem_Ioi]; nlinarith [mem_Ioi.mp hs]
  have h1 : IntegrableOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioc 0 a) volume := by
    refine ((integrableOn_Ioc_log_one_div_mul hn_pos ha).const_mul C_log).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnd : |(n : ℝ)| * s ≤ 1 / 2 := by
      have : s ≤ 1 / (2 * |(n : ℝ)|) := hs.2
      rw [le_div_iff₀ (by positivity)] at this; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (legendreHMajorant_nonneg n hC₁ (by nlinarith [hs.1]))]
    exact h_log C₁ hC₁ n hn s hs.1 hnd
  have h2 : IntegrableOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioi a) volume := by
    refine ((integrableOn_Ioi_inv_sq_mul hn_pos ha).const_mul C_sq).mono'
      ((hcont.mono (Ioi_subset_Ioi ha.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := ha.trans hs
    rw [Real.norm_eq_abs, abs_of_nonneg (legendreHMajorant_nonneg n hC₁ (by nlinarith))]
    simpa only [mul_one_div] using h_sq C₁ hC₁ n hn s hs0
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  exact h1.union h2

/-- Uniform half-line $L^1((0, \infty))$ bound for $\mathfrak{H}_n(C_1, 1 + s^2)$: there exists
$C > 0$ independent of $C_1 \ge 1$ and $n \neq 0$ such that
$\int_0^\infty \mathfrak{H}_n(C_1, 1 + s^2)\,ds \le C / |n|$. -/
theorem setIntegral_Ioi_zero_legendreHMajorant_le_inv :
    ∃ C > 0, ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ n : ℤ, n ≠ 0 →
      (∫ s in Ioi (0 : ℝ), legendreHMajorant n C₁ (1 + s ^ 2)) ≤ C / |(n : ℝ)| := by
  obtain ⟨C_log, hC_log, h_log⟩ := legendreHMajorant_le_log_inv
  obtain ⟨C_sq, hC_sq, h_sq⟩ := legendreHMajorant_le_inv_sq_mul_sq
  refine ⟨C_log * (1 + Real.log 2) / 2 + 2 * C_sq, by positivity, fun C₁ hC₁ n hn ↦ ?_⟩
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  let a := 1 / (2 * |(n : ℝ)|)
  have ha : 0 < a := by positivity
  have hint := integrableOn_Ioi_zero_legendreHMajorant hC₁ hn
  have h1_int : IntegrableOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioc 0 a) volume :=
    hint.mono_set Ioc_subset_Ioi_self
  have h2_int : IntegrableOn (fun s : ℝ ↦ legendreHMajorant n C₁ (1 + s ^ 2)) (Ioi a) volume :=
    hint.mono_set (Ioi_subset_Ioi ha.le)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1_int h2_int]
  have h1 : (∫ s in Ioc (0 : ℝ) a, legendreHMajorant n C₁ (1 + s ^ 2)) ≤
      C_log * ((1 + Real.log 2) / (2 * |(n : ℝ)|)) := by
    rw [← setIntegral_Ioc_log_one_div_mul hn_pos, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on h1_int
      ((integrableOn_Ioc_log_one_div_mul hn_pos ha).const_mul C_log) measurableSet_Ioc fun s hs ↦ ?_
    have hnd : |(n : ℝ)| * s ≤ 1 / 2 := by
      have : s ≤ 1 / (2 * |(n : ℝ)|) := hs.2
      rw [le_div_iff₀ (by positivity)] at this; linarith
    exact h_log C₁ hC₁ n hn s hs.1 hnd
  have h2 : (∫ s in Ioi a, legendreHMajorant n C₁ (1 + s ^ 2)) ≤ C_sq * (2 / |(n : ℝ)|) := by
    rw [← setIntegral_Ioi_inv_sq_mul hn_pos, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on h2_int
      ((integrableOn_Ioi_inv_sq_mul hn_pos ha).const_mul C_sq) measurableSet_Ioi fun s hs ↦ ?_
    simpa only [mul_one_div] using h_sq C₁ hC₁ n hn s (ha.trans hs)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Half-line integrability of $s \mapsto \mathfrak{P}_n(1 + s^2)$ on $(0, \infty)$ for all
$n \neq 0$. -/
theorem integrableOn_Ioi_zero_legendrePMajorant {n : ℤ} (hn : n ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ legendrePMajorant n (1 + s ^ 2)) (Ioi 0) volume := by
  simpa only [legendreHMajorant_self] using integrableOn_Ioi_zero_legendreHMajorant le_rfl hn

/-- Monotonicity comparison between the half-line integrals of $\mathfrak{P}_n$ and
$\mathfrak{H}_n(C_1, \cdot)$ for all $C_1 \ge 1$ and $n \neq 0$. -/
theorem setIntegral_Ioi_zero_legendrePMajorant_le_legendreHMajorant
    {C₁ : ℝ} (hC₁ : 1 ≤ C₁) {n : ℤ} (hn : n ≠ 0) :
    (∫ s in Ioi (0 : ℝ), legendrePMajorant n (1 + s ^ 2)) ≤
      ∫ s in Ioi (0 : ℝ), legendreHMajorant n C₁ (1 + s ^ 2) := by
  refine setIntegral_mono_on (integrableOn_Ioi_zero_legendrePMajorant hn)
    (integrableOn_Ioi_zero_legendreHMajorant hC₁ hn) measurableSet_Ioi fun s hs ↦ ?_
  have hle := legendrePMajorant_le_legendreHMajorant n (left_mem_Icc.mpr hC₁)
    (χ := 1 + s ^ 2) (by nlinarith [mem_Ioi.mp hs])
  simpa only [one_mul, add_sub_cancel_left] using hle

/-- Half-line $L^1((0, \infty))$ bound for $\mathfrak{P}_n(1 + s^2)$: there exists $C > 0$ such
that $\int_0^\infty \mathfrak{P}_n(1 + s^2)\,ds \le C / |n|$ for all $n \neq 0$. -/
theorem setIntegral_Ioi_zero_legendrePMajorant_le_inv :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 →
      (∫ s in Ioi (0 : ℝ), legendrePMajorant n (1 + s ^ 2)) ≤ C / |(n : ℝ)| :=
  let ⟨C, hC, hbd⟩ := setIntegral_Ioi_zero_legendreHMajorant_le_inv
  ⟨C, hC, fun n hn ↦ by simpa only [legendreHMajorant_self] using hbd 1 le_rfl n hn⟩

/-- Half-line integrability of the signed kernel combination
$s \mapsto \mathfrak{Q}_{n - 1/2}(1 + s^2) + \mathfrak{R}_n(1 + s^2)$ on $(0, \infty)$ for
**all** $n \in \mathbb{Z}$, including $n = 0$ via cancellation. -/
theorem integrableOn_Ioi_zero_legendreQHalf_add_legendreRAux (n : ℤ) :
    IntegrableOn (fun s : ℝ ↦ legendreQHalf n (1 + s ^ 2) + legendreRAux n (1 + s ^ 2))
      (Ioi 0) volume := by
  have hcont : ContinuousOn
      (fun s : ℝ ↦ legendreQHalf n (1 + s ^ 2) + legendreRAux n (1 + s ^ 2)) (Ioi 0) :=
    ((continuousOn_legendreQHalf n).add (continuousOn_legendreRAux n)).comp (by fun_prop)
      fun s hs ↦ by rw [mem_Ioi]; nlinarith [mem_Ioi.mp hs]
  by_cases hn : n = 0
  · subst hn
    obtain ⟨C_log, hC_log, h_log⟩ := legendreQHalf_le_log_inv
    have h1 : IntegrableOn
        (fun s : ℝ ↦ legendreQHalf 0 (1 + s ^ 2) + legendreRAux 0 (1 + s ^ 2))
        (Ioc 0 (1 / 2)) volume := by
      refine (((integrableOn_Ioc_log_one_div_mul zero_lt_one (by norm_num)).const_mul C_log).add
        (integrableOn_const (C := Real.pi / 2) (hs := measure_Ioc_lt_top.ne))).mono'
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [legendreQHalf_zero_add_legendreRAux_zero (χ := 1 + s ^ 2) (by nlinarith [hs.1]),
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg
          (legendreQHalf_one_add_sq_nonneg 0 hs.1) (legendreQHalf_one_add_sq_nonneg 1 hs.1))
          (by positivity))]
      have hcomp := legendreQHalf_zero_one_add_sq_le_one_add_pi hs.1
      have hq1 := h_log 1 one_ne_zero s hs.1 (by simpa using hs.2)
      simp only [Int.cast_one, abs_one, one_mul] at hq1 ⊢
      calc (legendreQHalf 0 (1 + s ^ 2) + legendreQHalf 1 (1 + s ^ 2)) / (1 + s ^ 2 + 1)
          ≤ (2 * legendreQHalf 1 (1 + s ^ 2) + Real.pi) / 2 :=
            (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
              (div_le_div_of_nonneg_left (by linarith [legendreQHalf_one_add_sq_nonneg 1 hs.1,
                Real.pi_pos]) zero_lt_two (by nlinarith))
        _ ≤ C_log * Real.log (1 / s) + Real.pi / 2 := by linarith
    have h2 : IntegrableOn
        (fun s : ℝ ↦ legendreQHalf 0 (1 + s ^ 2) + legendreRAux 0 (1 + s ^ 2))
        (Ioi (1 / 2)) volume := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) (by norm_num)).const_mul
        (Real.sqrt 2 * Real.pi)).mono'
        ((hcont.mono (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans (by norm_num) hs
      rw [legendreQHalf_zero_add_legendreRAux_zero (χ := 1 + s ^ 2) (by nlinarith [hs0]),
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg (add_nonneg
          (legendreQHalf_one_add_sq_nonneg 0 hs0) (legendreQHalf_one_add_sq_nonneg 1 hs0))
          (by positivity))]
      have hq0 := legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta 0 hs0
      have hq1 := legendreQHalf_one_add_sq_le_pi_div_sqrt_two_mul_delta 1 hs0
      calc (legendreQHalf 0 (1 + s ^ 2) + legendreQHalf 1 (1 + s ^ 2)) / (1 + s ^ 2 + 1)
          ≤ (Real.pi / (Real.sqrt 2 * s) + Real.pi / (Real.sqrt 2 * s)) / s ^ 2 :=
            (div_le_div_of_nonneg_right (add_le_add hq0 hq1) (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
        _ = (Real.sqrt 2 * Real.pi) * s ^ (-3 : ℝ) := by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
            have : Real.sqrt 2 ≠ 0 := by positivity
            field_simp; rw [Real.sq_sqrt zero_le_two]; ring
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact h1.union h2
  · refine (integrableOn_Ioi_zero_legendrePMajorant hn).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, legendrePMajorant_def]
    exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (legendreQHalf_one_add_sq_nonneg n hs)])

/-- All-mode half-line $L^1((0, \infty))$ bound for the signed kernel combination
$\mathfrak{Q}_{n - 1/2}(1 + s^2) + \mathfrak{R}_n(1 + s^2)$: there exists $C > 0$ such that
$\int_0^\infty |\mathfrak{Q}_{n - 1/2}(1 + s^2) + \mathfrak{R}_n(1 + s^2)|\,ds \le C / (1 + |n|)$
for **all** $n \in \mathbb{Z}$ (including $n = 0$). -/
theorem setIntegral_Ioi_zero_abs_legendreQHalf_add_legendreRAux_le :
    ∃ C > 0, ∀ n : ℤ,
      (∫ s in Ioi (0 : ℝ), |legendreQHalf n (1 + s ^ 2) + legendreRAux n (1 + s ^ 2)|) ≤
        C / (1 + |(n : ℝ)|) := by
  obtain ⟨C_P, hC_P, hP⟩ := setIntegral_Ioi_zero_legendrePMajorant_le_inv
  let C₀ := ∫ s in Ioi (0 : ℝ), |legendreQHalf 0 (1 + s ^ 2) + legendreRAux 0 (1 + s ^ 2)|
  refine ⟨max (2 * C_P) (C₀ + 1), by positivity, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn; simp only [Int.cast_zero, abs_zero, add_zero, div_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h1 : (∫ s in Ioi (0 : ℝ), |legendreQHalf n (1 + s ^ 2) + legendreRAux n (1 + s ^ 2)|) ≤
        ∫ s in Ioi (0 : ℝ), legendrePMajorant n (1 + s ^ 2) :=
      setIntegral_mono_on (integrableOn_Ioi_zero_legendreQHalf_add_legendreRAux n).abs
        (integrableOn_Ioi_zero_legendrePMajorant hn) measurableSet_Ioi fun s hs ↦ by
        rw [legendrePMajorant_def]
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_of_nonneg (legendreQHalf_one_add_sq_nonneg n hs)])
    have h2 : C_P / |(n : ℝ)| ≤ (2 * C_P) / (1 + |(n : ℝ)|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact (h1.trans ((hP n hn).trans h2)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-! ### Nontriviality and sharpness witnesses -/

/-- Logarithmic lower bound for the zero mode:
$\frac{\log(1 + 1/\delta)}{2\sqrt{2}} \le \mathfrak{Q}_{-1/2}(1 + \delta^2)$ for all $\delta > 0$.
In particular, the $\delta > 0$ ($\chi > 1$) hypothesis is sharp and $\mathfrak{Q}_{-1/2}$ blows
up logarithmically as $\delta \to 0^+$. -/
theorem log_one_add_inv_div_le_legendreQHalf_zero {δ : ℝ} (hδ : 0 < δ) :
    Real.log (1 + 1 / δ) / (2 * Real.sqrt 2) ≤ legendreQHalf 0 (1 + δ ^ 2) := by
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  let f : ℝ → ℝ := fun θ ↦ 1 / Real.sqrt (δ ^ 2 + (1 - Real.cos θ))
  have hf_cont : Continuous f :=
    Continuous.div continuous_const (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hδ θ)).ne'
  have hint_l : IntervalIntegrable (fun θ : ℝ ↦ (1 / (δ + θ) : ℝ)) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
      continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun θ hθ ↦ by linarith [hθ.1]
  have h01 : (∫ θ in (0 : ℝ)..1, (1 / (δ + θ) : ℝ)) ≤ ∫ θ in (0 : ℝ)..1, f θ := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_l (hf_cont.intervalIntegrable 0 1)
      fun θ hθ ↦ ?_
    have hcos : 1 - Real.cos θ ≤ θ ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := θ), sq_nonneg θ]
    have hsqrt : Real.sqrt (δ ^ 2 + (1 - Real.cos θ)) ≤ δ + θ :=
      Real.sqrt_le_iff.mpr ⟨by linarith [hθ.1], by nlinarith [hθ.1]⟩
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hδ θ)) hsqrt
  have hsub : (∫ θ in (0 : ℝ)..1, f θ) ≤ ∫ θ in (-Real.pi)..Real.pi, f θ := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 1)
      (hf_cont.intervalIntegrable (μ := volume) 1 Real.pi)
    have ha : 0 ≤ ∫ θ in (-Real.pi)..(0 : ℝ), f θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ by positivity
    have hb : 0 ≤ ∫ θ in (1 : ℝ)..Real.pi, f θ :=
      intervalIntegral.integral_nonneg (by linarith [Real.two_le_pi]) fun _ _ ↦ by positivity
    linarith
  have heval : (∫ θ in (0 : ℝ)..1, (1 / (δ + θ) : ℝ)) = Real.log (1 + 1 / δ) := by
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log (δ + t)) (1 / (δ + θ)) θ := fun θ hθ ↦ by
      rw [uIcc_of_le zero_le_one] at hθ
      convert ((hasDerivAt_id' θ).const_add δ).log (by linarith [hθ.1]) using 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_l, add_zero,
      ← Real.log_div (by linarith) hδ.ne']
    congr 1; field_simp
  have hQ0 := two_mul_sqrt_two_mul_legendreQHalf_one_add_sq 0 hδ.ne'
  simp only [Int.cast_zero, zero_mul, Real.cos_zero] at hQ0
  rw [div_le_iff₀' h2s2, hQ0]
  exact heval.symm.trans_le (h01.trans hsub)

/-- Sharpness of the $\chi > 1$ ($\delta > 0$) hypothesis: $\mathfrak{Q}_{-1/2}(1 + \delta^2) \to
+\infty$ as $\delta \to 0^+$. -/
theorem tendsto_legendreQHalf_zero_one_add_sq_atTop :
    Tendsto (fun δ : ℝ ↦ legendreQHalf 0 (1 + δ ^ 2)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦
    log_one_add_inv_div_le_legendreQHalf_zero hδ)
    ((Real.tendsto_log_atTop.comp ?_).atTop_div_const (r := 2 * Real.sqrt 2) (by positivity))
  simpa only [one_div] using
    Filter.tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_inv_nhdsGT_zero

/-- Sharpness of the $n \neq 0$ hypothesis for half-line integrability:
$s \mapsto \mathfrak{Q}_{-1/2}(1 + s^2)$ is **not** integrable on $(0, \infty)$ because it decays
only as $\Theta(1 / s)$ as $s \to \infty$. -/
theorem not_integrableOn_Ioi_zero_legendreQHalf_zero :
    ¬ IntegrableOn (fun s : ℝ ↦ legendreQHalf 0 (1 + s ^ 2)) (Ioi 0) volume := by
  intro hint
  have hint1 : IntegrableOn (fun s : ℝ ↦ legendreQHalf 0 (1 + s ^ 2)) (Ioi 1) volume :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hlow : ∀ s ∈ Ioi (1 : ℝ),
      (Real.pi / Real.sqrt 6) * s ^ (-1 : ℝ) ≤ legendreQHalf 0 (1 + s ^ 2) := fun s hs ↦ by
    have hs1 : 1 < s := mem_Ioi.mp hs
    have hs0 : 0 < s := zero_lt_one.trans hs1
    have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
    have hQ0 := two_mul_sqrt_two_mul_legendreQHalf_one_add_sq 0 hs0.ne'
    simp only [Int.cast_zero, zero_mul, Real.cos_zero] at hQ0
    have hmono : (∫ _ in (-Real.pi)..Real.pi, (1 / (Real.sqrt 3 * s) : ℝ)) ≤
        ∫ θ in (-Real.pi)..Real.pi, 1 / Real.sqrt (s ^ 2 + (1 - Real.cos θ)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        intervalIntegrable_const
        ((Continuous.div continuous_const (by fun_prop)
          fun θ ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hs0 θ)).ne').intervalIntegrable _ _)
        fun θ _ ↦ one_div_le_one_div_of_le (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos' hs0 θ))
          (Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [Real.neg_one_le_cos θ]⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul, ← hQ0] at hmono
    refine le_of_mul_le_mul_left ((le_of_eq ?_).trans hmono) h2s2
    rw [Real.rpow_neg_one, show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul zero_le_two]
    have : Real.sqrt 2 ≠ 0 := by positivity
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ (Real.pi / Real.sqrt 6) * s ^ (-1 : ℝ))
      (Ioi 1) volume := by
    refine hint1.mono' (((ContinuousOn.rpow_const continuousOn_id
      fun s hs ↦ Or.inl (zero_lt_one.trans (mem_Ioi.mp hs)).ne').const_mul _).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hlow s hs
  have hrpow_int' : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Ioi 1) volume :=
    (hrpow_int.const_mul (Real.pi / Real.sqrt 6)⁻¹).congr (ae_of_all _ fun s ↦ by
      dsimp only; rw [inv_mul_cancel_left₀ (by positivity)])
  linarith [(integrableOn_Ioi_rpow_iff (s := -1) (t := 1) zero_lt_one).mp hrpow_int']

/-- Sharpness of the $n \neq 0$ hypothesis for $\mathfrak{P}_n$:
$s \mapsto \mathfrak{P}_0(1 + s^2)$ is **not** integrable on $(0, \infty)$. -/
theorem not_integrableOn_Ioi_zero_legendrePMajorant_zero :
    ¬ IntegrableOn (fun s : ℝ ↦ legendrePMajorant 0 (1 + s ^ 2)) (Ioi 0) volume := by
  intro hint
  apply not_integrableOn_Ioi_zero_legendreQHalf_zero
  refine hint.mono' (((continuousOn_legendreQHalf 0).comp (by fun_prop) fun s hs ↦ by
    rw [mem_Ioi]; nlinarith [mem_Ioi.mp hs]).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (legendreQHalf_one_add_sq_nonneg 0 hs), legendrePMajorant_def]
  linarith [abs_nonneg (legendreRAux 0 (1 + s ^ 2))]

end PaperLib.Analysis.SpecialFunctions
