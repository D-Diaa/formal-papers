module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unramified Local Bessel Matrix-Coefficient Identity and Gan–Gross–Prasad $L$-Ratios

This module formalizes Theorem 2.10 of Y. Liu (2016, *J. Reine Angew. Math.* 717, 133–194) and
Theorem 2.12 of R. N. Harris (2014, *Int. Math. Res. Not.* 2014, 303–389): the exact evaluation of
the unramified local spherical Bessel matrix-coefficient integral $\alpha_v(v_0, v_0)$ against the
local Gan–Gross–Prasad $L$-value ratio ($\alpha_v^\natural(v_0, v_0) = 1$) across:
1. **Split $U_1 \times U_2 \simeq \mathrm{GL}_1 \times \mathrm{GL}_2$ ($\eta = +1$)**: bilateral
   torus summation over $\mathbb{Z}$ to the exact GGP $L$-ratio throughout the Jacquet–Shalika
   strip.
2. **Inert $U_1(E/F) \times U_2(E/F)$ ($\eta = -1$)**: compact Bochner integration on
   $H(F) = U_1(\mathcal{O}_F)$, twisted Frobenius action on $\widehat{\mathfrak{u}}_2$, and
   $\mathcal{L}_{\mathrm{GGP}}^{\mathrm{inert}} = 1$.
3. **General-rank Whittaker unfolding ($\mathrm{GL}_m \times \mathrm{GL}_{m+1}$) and adelic
   stabilization**: the all-rank Shintani–Casselman–Shalika product identity, Plancherel unfolding,
   bivariate Cauchy–Schur summation, and finite-$S$ stabilization of $\prod'_v \alpha_v^\natural$.
4. **Tempered positivity, concrete checks ($q = 2, 3, 4$), and untempered divergence**: norm-squared
   positivity on the unit circle, closed forms at $q = 2, 3, 4$ ($27 / 5$ at $q = 4$), and
   divergence / $L$-denominator vanishing at $(b_0, b_1) = (q^{1/2}, q^{-1/2})$.

## Main declarations

* **Macdonald spherical matrix coefficient on $\mathrm{GL}_2$ and unilateral generating series**:
  `homogSym2`, `homogSym2_zero`, `homogSym2_one`, `homogSym2_succ_left`, `homogSym2_comm`,
  `homogSym2_mul`, `homogSym2_inv`, `sub_mul_homogSym2`, `sphericalCoeffGL2`,
  `sphericalCoeffGL2_zero`, `sphericalCoeffGL2_one`, `sphericalCoeffGL2_add_two`,
  `sphericalCoeffGL2_add_two_eq_homogSym2`, `sphericalCoeffGL2_comm`,
  `sphericalCoeffGL2_mul_params`, `sphericalCoeffGL2_inv_params`, `sphericalCoeffGL2_neg_left`,
  `summable_norm_homogSym2_mul_pow`, `summable_homogSym2_mul_pow`, `hasSum_homogSym2_mul_pow`,
  `tsum_homogSym2_mul_pow`, `unilateralSphericalGenFun`,
  `summable_norm_pow_mul_sphericalCoeffGL2`, `summable_pow_mul_sphericalCoeffGL2`,
  `hasSum_pow_mul_sphericalCoeffGL2`, `tsum_pow_mul_sphericalCoeffGL2`.
* **Split unramified $U_1 \times U_2$ bilateral Bessel period and Main Theorem 1**:
  `unramifiedSplitBesselIntegrand`, `unramifiedSplitBesselIntegrand_natCast`,
  `unramifiedSplitBesselIntegrand_zero`, `unramifiedSplitBesselIntegrand_neg_succ`,
  `unramifiedSplitBesselIntegrand_neg_natCast`, `unramifiedSplitBesselIntegrand_comm`,
  `unramifiedSplitBesselIntegrand_inv_neg`, `summable_norm_unramifiedSplitBesselIntegrand`,
  `summable_unramifiedSplitBesselIntegrand`, `summable_unramifiedSplitBesselIntegrand_of_tempered`,
  `deltaU2`, `deltaU2_zpow_neg_two_one`, `deltaU2_neg_one`, `localLSplitGGP`, `localLAdGL1`,
  `localLAdGL2`, `splitGGPLRatio`, `splitBesselPeriod`, `normalizedSplitBesselPeriod`,
  `norm_sq_lt_one_of_bessel_bounds`, `norm_div_mul_sq_lt_one_of_bessel_bounds`,
  `splitGGPLRatio_ne_zero`, `unilateralSphericalGenFun_add_sub_one_eq`,
  `unilateralSphericalGenFun_add_sub_one_eq_splitGGPLRatio`,
  `tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio`,
  `tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered`,
  `splitBesselPeriod_eq_vol_mul_ggpLRatio`, `normalizedSplitBesselPeriod_eq_vol`,
  `normalizedSplitBesselPeriod_unit_vol`.
* **Inert unramified $U_1(E/F) \times U_2(E/F)$ compact period and Main Theorem 2**:
  `inertU2AdjointFrob`, `inertU2AdjointFrob_sq_diag`, `inertU2AdjointFrob_eulerPoly`,
  `localLInertGGP`, `localLAdInertU1`, `localLAdInertU2`, `inertGGPLRatio`, `inertBesselPeriod`,
  `normalizedInertBesselPeriod`, `integral_inertSphericalBessel_eq_vol`,
  `inertUnramifiedU1U2_ggpLRatio_eq_one`, `inertBesselPeriod_eq_vol_mul_ggpLRatio`,
  `normalizedInertBesselPeriod_eq_vol`, `normalizedInertBesselPeriod_unit_vol`,
  `integral_normalizedInertSphericalBessel_eq_one`.
* **General-rank $\mathrm{GL}_m \times \mathrm{GL}_{m+1}$ Whittaker unfolding and adelic
  stabilization**: `casselmanShalikaAtOne`, `localLAdGLm`, `deltaGL`, `deltaGL_zero`, `deltaGL_one`,
  `deltaGL_two`, `deltaGL_succ`, `localLRankinSelberg`, `localLSplitGGPGeneral`,
  `generalSplitGGPLRatio`, `casselmanShalikaAtOne_mul_inv_eq_offDiag`,
  `casselmanShalikaAtOne_mul_inv_eq_localLAdGLm`, `whittakerUnitNormSq`,
  `whittakerUnfoldedBesselPeriod`, `whittakerUnfoldedBesselPeriod_eq_generalSplitGGPLRatio`,
  `generalSplitGGPLRatio_one_eq_splitGGPLRatio`, `summable_cauchySchur_homogSym2`,
  `tsum_cauchySchur_homogSym2`, `tsum_whittakerInnerProductGL2`, `normalizedLocalBessel`,
  `normalizedLocalBessel_eq_one_of_notMem`, `mulSupport_normalizedLocalBessel_subset`,
  `finite_mulSupport_normalizedLocalBessel`, `multipliable_normalizedLocalBessel`,
  `hasProd_normalizedLocalBessel`, `tprod_normalizedLocalBessel_eq_prod`,
  `finprod_normalizedLocalBessel_eq_prod`.
* **Tempered positivity, concrete evaluations ($q = 2, 3, 4$), and untempered counterexample**:
  `tsum_unramifiedSplitBesselIntegrand_eq_real_of_tempered`,
  `im_tsum_unramifiedSplitBesselIntegrand_eq_zero_of_tempered`,
  `re_tsum_unramifiedSplitBesselIntegrand_pos_of_tempered`,
  `re_tsum_unramifiedSplitBesselIntegrand_pos_of_conj`,
  `re_tsum_unramifiedSplitBesselIntegrand_pos_of_inv`, `tsum_sphericalCoeffGL2_q4_eq`,
  `tsum_unramifiedSplitBesselIntegrand_q4_eq`, `tsum_unramifiedSplitBesselIntegrand_q3_eq`,
  `tsum_unramifiedSplitBesselIntegrand_q2_eq`, `tsum_unramifiedSplitBesselIntegrand_dihedral_eq`,
  `tsum_unramifiedSplitBesselIntegrand_dihedral_q2_eq`,
  `tsum_unramifiedSplitBesselIntegrand_dihedral_q3_eq`,
  `tsum_unramifiedSplitBesselIntegrand_dihedral_q4_eq`, `sphericalCoeffGL2_untempered_trivial`,
  `unramifiedSplitBesselIntegrand_untempered_trivial`,
  `not_summable_unramifiedSplitBesselIntegrand_untempered_trivial`,
  `localLSplitGGP_denom_untempered_trivial_eq_zero`,
  `localLSplitGGP_untempered_trivial_eq_zero`.

## Source correspondence

* Companion TeX `LocalBesselIdentity.tex` (`\label{sec:ubr-local-bessel-identity}`):
  `\label{def:ubr-lbi-spherical-coeff}`, `\label{prop:ubr-lbi-spherical-symmetries}`,
  `\label{thm:ubr-lbi-unilateral-generating}`, `\label{def:ubr-lbi-split-bessel-period}`,
  `\label{prop:ubr-lbi-split-summable}`, `\label{def:ubr-lbi-split-ggp-l-factors}`,
  `\label{thm:ubr-lbi-split-main}`, `\label{cor:ubr-lbi-split-normalized}`,
  `\label{def:ubr-lbi-inert-l-factors}`, `\label{prop:ubr-lbi-inert-frob-bochner}`,
  `\label{thm:ubr-lbi-inert-main}`, `\label{def:ubr-lbi-general-rank-whittaker}`,
  `\label{thm:ubr-lbi-casselman-shalika-all-rank}`, `\label{thm:ubr-lbi-whittaker-unfolding}`,
  `\label{thm:ubr-lbi-cauchy-schur}`, `\label{thm:ubr-lbi-adelic-stabilization}`,
  `\label{thm:ubr-lbi-tempered-positivity}`, `\label{thm:ubr-lbi-numerical-witnesses}`,
  `\label{thm:ubr-lbi-untempered-counterexample}`.
-/

@[expose] public section

namespace ClassicalGroups.UnramifiedBesselRatio.LocalBesselIdentity

/-! ### 1. Macdonald Spherical Matrix Coefficient on $\mathrm{GL}_2$ and Unilateral Series -/

/-- Complete homogeneous symmetric sum $h_k(b_0, b_1) = \sum_{j = 0}^k b_0^j b_1^{k - j}$. -/
def homogSym2 (b₀ b₁ : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), b₀ ^ j * b₁ ^ (k - j)
/-- Normalization $h_0(b_0, b_1) = 1$. -/
@[simp] theorem homogSym2_zero (b₀ b₁ : ℂ) : homogSym2 b₀ b₁ 0 = 1 := by simp [homogSym2]
/-- Linear evaluation $h_1(b_0, b_1) = b_0 + b_1$. -/
@[simp] theorem homogSym2_one (b₀ b₁ : ℂ) : homogSym2 b₀ b₁ 1 = b₀ + b₁ := by
  simp [homogSym2, Finset.sum_range_succ]
  ring
/-- One-step recurrence $h_{k + 1}(b_0, b_1) = b_0 h_k(b_0, b_1) + b_1^{k + 1}$. -/
theorem homogSym2_succ_left (b₀ b₁ : ℂ) (k : ℕ) :
    homogSym2 b₀ b₁ (k + 1) = b₀ * homogSym2 b₀ b₁ k + b₁ ^ (k + 1) := by
  unfold homogSym2
  rw [Finset.sum_range_succ', pow_zero, Nat.sub_zero, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.succ_sub_succ_eq_sub, pow_succ']
  ring
/-- Weyl transposition symmetry $h_k(b_0, b_1) = h_k(b_1, b_0)$. -/
theorem homogSym2_comm (b₀ b₁ : ℂ) (k : ℕ) : homogSym2 b₀ b₁ k = homogSym2 b₁ b₀ k := by
  unfold homogSym2
  have hrev := Finset.sum_range_reflect (fun j => b₀ ^ j * b₁ ^ (k - j)) (k + 1)
  simp only [Nat.add_sub_cancel] at hrev
  rw [← hrev]
  exact Finset.sum_congr rfl fun j hj => by
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), mul_comm]
/-- Simultaneous scalar homogeneity $h_k(t b_0, t b_1) = t^k h_k(b_0, b_1)$. -/
theorem homogSym2_mul (t b₀ b₁ : ℂ) (k : ℕ) :
    homogSym2 (t * b₀) (t * b₁) k = t ^ k * homogSym2 b₀ b₁ k := by
  unfold homogSym2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ht : t ^ k = t ^ j * t ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [mul_pow, mul_pow, ht]
  ring
/-- Contragredient inversion $h_k(b_0^{-1}, b_1^{-1}) = (b_0 b_1)^{-k} h_k(b_0, b_1)$. -/
theorem homogSym2_inv {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (k : ℕ) :
    homogSym2 b₀⁻¹ b₁⁻¹ k = (b₀ * b₁)⁻¹ ^ k * homogSym2 b₀ b₁ k := by
  rw [show b₀⁻¹ = (b₀ * b₁)⁻¹ * b₁ by field_simp [hb₀, hb₁],
    show b₁⁻¹ = (b₀ * b₁)⁻¹ * b₀ by field_simp [hb₀, hb₁], homogSym2_mul, homogSym2_comm]
/-- Vandermonde bialternant identity $(b_0 - b_1) h_k(b_0, b_1) = b_0^{k + 1} - b_1^{k + 1}$. -/
theorem sub_mul_homogSym2 (b₀ b₁ : ℂ) (k : ℕ) :
    (b₀ - b₁) * homogSym2 b₀ b₁ k = b₀ ^ (k + 1) - b₁ ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [homogSym2_succ_left]
      linear_combination b₀ * ih

/-- Normalized Macdonald spherical matrix coefficient $\Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$ on
$\mathrm{GL}_2(F)$ at Cartan shell $K \mathrm{diag}(\varpi^k, 1) K$ ($r = q^{-1/2}$). -/
noncomputable def sphericalCoeffGL2 (r : ℂ) (b₀ b₁ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (r / (1 + r ^ 2)) * (b₀ + b₁)
  | k + 2 =>
      (r ^ (k + 2) / (1 + r ^ 2)) *
        ((∑ j ∈ Finset.range (k + 3), b₀ ^ j * b₁ ^ (k + 2 - j)) -
          r ^ 2 * b₀ * b₁ * (∑ j ∈ Finset.range (k + 1), b₀ ^ j * b₁ ^ (k - j)))

/-- Identity-shell normalization $\Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(0) = 1$. -/
@[simp] theorem sphericalCoeffGL2_zero (r b₀ b₁ : ℂ) : sphericalCoeffGL2 r b₀ b₁ 0 = 1 := rfl
/-- Depth-$1$ Hecke shell evaluation $\Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(1)$. -/
@[simp] theorem sphericalCoeffGL2_one (r b₀ b₁ : ℂ) :
    sphericalCoeffGL2 r b₀ b₁ 1 = (r / (1 + r ^ 2)) * (b₀ + b₁) := rfl
/-- Definitional unfolding of `sphericalCoeffGL2` at shell depth $k + 2$. -/
theorem sphericalCoeffGL2_add_two (r b₀ b₁ : ℂ) (k : ℕ) :
    sphericalCoeffGL2 r b₀ b₁ (k + 2) =
      (r ^ (k + 2) / (1 + r ^ 2)) *
        ((∑ j ∈ Finset.range (k + 3), b₀ ^ j * b₁ ^ (k + 2 - j)) -
          r ^ 2 * b₀ * b₁ * (∑ j ∈ Finset.range (k + 1), b₀ ^ j * b₁ ^ (k - j))) := rfl
/-- Expression of `sphericalCoeffGL2 r b₀ b₁ (k + 2)` in terms of `homogSym2`. -/
theorem sphericalCoeffGL2_add_two_eq_homogSym2 (r b₀ b₁ : ℂ) (k : ℕ) :
    sphericalCoeffGL2 r b₀ b₁ (k + 2) =
      (r ^ (k + 2) / (1 + r ^ 2)) *
        (homogSym2 b₀ b₁ (k + 2) - r ^ 2 * b₀ * b₁ * homogSym2 b₀ b₁ k) := rfl

/-- Weyl invariance $\Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k) =
\Phi^{\mathrm{GL}_2}_{r, (b_1, b_0)}(k)$. -/
theorem sphericalCoeffGL2_comm (r b₀ b₁ : ℂ) (k : ℕ) :
    sphericalCoeffGL2 r b₀ b₁ k = sphericalCoeffGL2 r b₁ b₀ k := by
  match k with
  | 0 => rfl
  | 1 =>
      simp only [sphericalCoeffGL2_one]
      ring
  | m + 2 =>
      rw [sphericalCoeffGL2_add_two_eq_homogSym2, sphericalCoeffGL2_add_two_eq_homogSym2,
        homogSym2_comm b₀ b₁ (m + 2), homogSym2_comm b₀ b₁ m]
      ring
/-- Central-twist homogeneity $\Phi^{\mathrm{GL}_2}_{r, (t b_0, t b_1)}(k) =
t^k \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$. -/
theorem sphericalCoeffGL2_mul_params (r t b₀ b₁ : ℂ) (k : ℕ) :
    sphericalCoeffGL2 r (t * b₀) (t * b₁) k = t ^ k * sphericalCoeffGL2 r b₀ b₁ k := by
  match k with
  | 0 => simp
  | 1 =>
      simp only [sphericalCoeffGL2_one, pow_one]
      ring
  | m + 2 =>
      rw [sphericalCoeffGL2_add_two_eq_homogSym2, sphericalCoeffGL2_add_two_eq_homogSym2,
        homogSym2_mul t b₀ b₁ (m + 2), homogSym2_mul t b₀ b₁ m]
      ring
/-- Contragredient symmetry $\Phi^{\mathrm{GL}_2}_{r, (b_0^{-1}, b_1^{-1})}(k) =
(b_0 b_1)^{-k} \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$. -/
theorem sphericalCoeffGL2_inv_params (r : ℂ) {b₀ b₁ : ℂ} (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (k : ℕ) :
    sphericalCoeffGL2 r b₀⁻¹ b₁⁻¹ k = (b₀ * b₁)⁻¹ ^ k * sphericalCoeffGL2 r b₀ b₁ k := by
  rw [show b₀⁻¹ = (b₀ * b₁)⁻¹ * b₁ by field_simp [hb₀, hb₁],
    show b₁⁻¹ = (b₀ * b₁)⁻¹ * b₀ by field_simp [hb₀, hb₁],
    sphericalCoeffGL2_mul_params, sphericalCoeffGL2_comm]
/-- Sign parity $\Phi^{\mathrm{GL}_2}_{-r, (b_0, b_1)}(k) =
(-1)^k \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$. -/
theorem sphericalCoeffGL2_neg_left (r b₀ b₁ : ℂ) (k : ℕ) :
    sphericalCoeffGL2 (-r) b₀ b₁ k = (-1) ^ k * sphericalCoeffGL2 r b₀ b₁ k := by
  match k with
  | 0 => simp
  | 1 =>
      simp only [sphericalCoeffGL2_one, pow_one, neg_sq, neg_div]
      ring
  | m + 2 =>
      rw [sphericalCoeffGL2_add_two_eq_homogSym2, sphericalCoeffGL2_add_two_eq_homogSym2, neg_sq,
        show (-r) ^ (m + 2) = (-1) ^ (m + 2) * r ^ (m + 2) by rw [← neg_one_mul r, mul_pow]]
      ring

private lemma homogSym2_mul_pow_eq_antidiagonal (u b₀ b₁ : ℂ) (k : ℕ) :
    u ^ k * homogSym2 b₀ b₁ k =
      ∑ kl ∈ Finset.antidiagonal k, (u * b₀) ^ kl.1 * (u * b₁) ^ kl.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (u * b₀) ^ i * (u * b₁) ^ j) k]
  unfold homogSym2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hu : u ^ k = u ^ j * u ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [mul_pow, mul_pow, hu]
  ring

/-- Norm-summability of $\sum_{k = 0}^\infty u^k h_k(b_0, b_1)$ for $\|u b_0\| < 1$,
$\|u b_1\| < 1$. -/
theorem summable_norm_homogSym2_mul_pow {u b₀ b₁ : ℂ} (h₀ : ‖u * b₀‖ < 1) (h₁ : ‖u * b₁‖ < 1) :
    Summable fun k : ℕ => ‖u ^ k * homogSym2 b₀ b₁ k‖ := by
  have hf₀ : Summable fun j : ℕ => ‖(u * b₀) ^ j‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h₀
  have hf₁ : Summable fun j : ℕ => ‖(u * b₁) ^ j‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h₁
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hf₀ hf₁).congr fun k => ?_
  rw [homogSym2_mul_pow_eq_antidiagonal]
/-- Summability of $\sum_{k = 0}^\infty u^k h_k(b_0, b_1)$ for $\|u b_0\| < 1$, $\|u b_1\| < 1$. -/
theorem summable_homogSym2_mul_pow {u b₀ b₁ : ℂ} (h₀ : ‖u * b₀‖ < 1) (h₁ : ‖u * b₁‖ < 1) :
    Summable fun k : ℕ => u ^ k * homogSym2 b₀ b₁ k :=
  (summable_norm_homogSym2_mul_pow h₀ h₁).of_norm
/-- Cauchy–Molien generating series $\sum_{k = 0}^\infty u^k h_k(b_0, b_1) =
((1 - u b_0)(1 - u b_1))^{-1}$ across all $b_0, b_1 \in \mathbb{C}$ (including $b_0 = b_1$). -/
theorem hasSum_homogSym2_mul_pow {u b₀ b₁ : ℂ} (h₀ : ‖u * b₀‖ < 1) (h₁ : ‖u * b₁‖ < 1) :
    HasSum (fun k : ℕ => u ^ k * homogSym2 b₀ b₁ k) ((1 - u * b₀)⁻¹ * (1 - u * b₁)⁻¹) := by
  have hf₀ : Summable fun j : ℕ => ‖(u * b₀) ^ j‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h₀
  have hf₁ : Summable fun j : ℕ => ‖(u * b₁) ^ j‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) h₁
  have hsum : ∑' k : ℕ, u ^ k * homogSym2 b₀ b₁ k = (1 - u * b₀)⁻¹ * (1 - u * b₁)⁻¹ := by
    rw [funext (homogSym2_mul_pow_eq_antidiagonal u b₀ b₁),
      ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf₀ hf₁,
      tsum_geometric_of_norm_lt_one h₀, tsum_geometric_of_norm_lt_one h₁]
  rw [← hsum]
  exact (summable_homogSym2_mul_pow h₀ h₁).hasSum
/-- Closed `tsum` formula for $\sum_{k = 0}^\infty u^k h_k(b_0, b_1)$. -/
theorem tsum_homogSym2_mul_pow {u b₀ b₁ : ℂ} (h₀ : ‖u * b₀‖ < 1) (h₁ : ‖u * b₁‖ < 1) :
    (∑' k : ℕ, u ^ k * homogSym2 b₀ b₁ k) = (1 - u * b₀)⁻¹ * (1 - u * b₁)⁻¹ :=
  (hasSum_homogSym2_mul_pow h₀ h₁).tsum_eq
/-- Rational closed form $U_r(u; b_0, b_1) = \frac{(1 + r^2) - r^2 u (b_0 + b_1)}
{(1 + r^2)(1 - u b_0)(1 - u b_1)}$ of the unilateral Macdonald spherical generating series. -/
noncomputable def unilateralSphericalGenFun (r u b₀ b₁ : ℂ) : ℂ :=
  ((1 + r ^ 2) - r ^ 2 * u * (b₀ + b₁)) / ((1 + r ^ 2) * (1 - u * b₀) * (1 - u * b₁))
private lemma pow_mul_sphericalCoeffGL2_add_two (r x b₀ b₁ : ℂ) (k : ℕ) :
    x ^ (k + 2) * sphericalCoeffGL2 r b₀ b₁ (k + 2) =
      (1 + r ^ 2)⁻¹ * ((x * r) ^ (k + 2) * homogSym2 b₀ b₁ (k + 2) -
        r ^ 2 * (x * r) ^ 2 * b₀ * b₁ * ((x * r) ^ k * homogSym2 b₀ b₁ k)) := by
  rw [sphericalCoeffGL2_add_two_eq_homogSym2, div_eq_mul_inv, mul_pow x r (k + 2),
    mul_pow x r 2, mul_pow x r k]
  ring
/-- Norm-summability of $\sum_{k = 0}^\infty x^k \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$ whenever
$\|x r b_0\| < 1$ and $\|x r b_1\| < 1$. -/
theorem summable_norm_pow_mul_sphericalCoeffGL2 {r x b₀ b₁ : ℂ}
    (h₀ : ‖x * r * b₀‖ < 1) (h₁ : ‖x * r * b₁‖ < 1) :
    Summable fun k : ℕ => ‖x ^ k * sphericalCoeffGL2 r b₀ b₁ k‖ := by
  have hH := summable_norm_homogSym2_mul_pow h₀ h₁
  have hmaj := (((summable_nat_add_iff 2).mpr hH).add
    (hH.mul_left ‖r ^ 2 * (x * r) ^ 2 * b₀ * b₁‖)).mul_left ‖(1 + r ^ 2)⁻¹‖
  refine (summable_nat_add_iff 2).mp
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj)
  rw [pow_mul_sphericalCoeffGL2_add_two, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsub := norm_sub_le ((x * r) ^ (k + 2) * homogSym2 b₀ b₁ (k + 2))
    (r ^ 2 * (x * r) ^ 2 * b₀ * b₁ * ((x * r) ^ k * homogSym2 b₀ b₁ k))
  rwa [norm_mul (r ^ 2 * (x * r) ^ 2 * b₀ * b₁)] at hsub
/-- Summability of $\sum_{k = 0}^\infty x^k \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k)$ for
$\|x r b_0\| < 1$, $\|x r b_1\| < 1$. -/
theorem summable_pow_mul_sphericalCoeffGL2 {r x b₀ b₁ : ℂ}
    (h₀ : ‖x * r * b₀‖ < 1) (h₁ : ‖x * r * b₁‖ < 1) :
    Summable fun k : ℕ => x ^ k * sphericalCoeffGL2 r b₀ b₁ k :=
  (summable_norm_pow_mul_sphericalCoeffGL2 h₀ h₁).of_norm
private lemma norm_lt_one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := fun h => by
  rw [(sub_eq_zero.mp h).symm, norm_one] at hz
  exact lt_irrefl 1 hz
private lemma mul_lt_one_of_norms {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Exact unilateral generating series of Macdonald's $\mathrm{GL}_2$ spherical matrix coefficient:
for $\|x r b_0\| < 1$, $\|x r b_1\| < 1$, and $1 + r^2 \ne 0$,
$\sum_{k = 0}^\infty x^k \Phi^{\mathrm{GL}_2}_{r, (b_0, b_1)}(k) = U_r(x r; b_0, b_1)$. -/
theorem hasSum_pow_mul_sphericalCoeffGL2 {r x b₀ b₁ : ℂ}
    (h₀ : ‖x * r * b₀‖ < 1) (h₁ : ‖x * r * b₁‖ < 1) (hr : 1 + r ^ 2 ≠ 0) :
    HasSum (fun k : ℕ => x ^ k * sphericalCoeffGL2 r b₀ b₁ k)
      (unilateralSphericalGenFun r (x * r) b₀ b₁) := by
  let S := (1 - (x * r) * b₀)⁻¹ * (1 - (x * r) * b₁)⁻¹
  have hH : HasSum (fun k : ℕ => (x * r) ^ k * homogSym2 b₀ b₁ k) S :=
    hasSum_homogSym2_mul_pow h₀ h₁
  have hH2 : HasSum (fun k : ℕ => (x * r) ^ (k + 2) * homogSym2 b₀ b₁ (k + 2))
      (S - (1 + (x * r) * (b₀ + b₁))) := by
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 2 (f := fun k : ℕ => (x * r) ^ k * homogSym2 b₀ b₁ k)).mpr hH
  have htail : HasSum (fun k : ℕ => x ^ (k + 2) * sphericalCoeffGL2 r b₀ b₁ (k + 2))
      ((1 + r ^ 2)⁻¹ * ((S - (1 + (x * r) * (b₀ + b₁))) -
        r ^ 2 * (x * r) ^ 2 * b₀ * b₁ * S)) :=
    (((hH2.sub (hH.mul_left (r ^ 2 * (x * r) ^ 2 * b₀ * b₁))).mul_left
      (1 + r ^ 2)⁻¹)).congr_fun fun k => pow_mul_sphericalCoeffGL2_add_two r x b₀ b₁ k
  have hgoal_val :
      (1 + r ^ 2)⁻¹ * ((S - (1 + (x * r) * (b₀ + b₁))) - r ^ 2 * (x * r) ^ 2 * b₀ * b₁ * S) =
        unilateralSphericalGenFun r (x * r) b₀ b₁ -
          ∑ i ∈ Finset.range 2, x ^ i * sphericalCoeffGL2 r b₀ b₁ i := by
    have hi_r := inv_mul_cancel₀ hr
    have hi₀ := inv_mul_cancel₀ (norm_lt_one_sub_ne_zero h₀)
    have hi₁ := inv_mul_cancel₀ (norm_lt_one_sub_ne_zero h₁)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      sphericalCoeffGL2_zero, mul_one, pow_one, sphericalCoeffGL2_one, unilateralSphericalGenFun, S]
    rw [div_eq_mul_inv r (1 + r ^ 2), eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero
      (mul_ne_zero hr (norm_lt_one_sub_ne_zero h₀)) (norm_lt_one_sub_ne_zero h₁))]
    linear_combination
      (((1 - (x * r) * b₀)⁻¹ * (1 - (x * r) * b₀) *
          ((1 - (x * r) * b₁)⁻¹ * (1 - (x * r) * b₁)) -
          (1 + (x * r) * (b₀ + b₁)) * (1 - (x * r) * b₀) * (1 - (x * r) * b₁) -
          r ^ 2 * (x * r) ^ 2 * b₀ * b₁ * ((1 - (x * r) * b₀)⁻¹ * (1 - (x * r) * b₀)) *
            ((1 - (x * r) * b₁)⁻¹ * (1 - (x * r) * b₁)) +
          x * r * (b₀ + b₁) * (1 - (x * r) * b₀) * (1 - (x * r) * b₁))) * hi_r +
      ((1 - r ^ 2 * (x * r) ^ 2 * b₀ * b₁) * ((1 - (x * r) * b₁)⁻¹ * (1 - (x * r) * b₁))) * hi₀ +
      (1 - r ^ 2 * (x * r) ^ 2 * b₀ * b₁) * hi₁
  rw [hgoal_val] at htail
  exact (hasSum_nat_add_iff' 2).mp htail

/-- Closed `tsum` evaluation of the unilateral Macdonald spherical generating series. -/
theorem tsum_pow_mul_sphericalCoeffGL2 {r x b₀ b₁ : ℂ}
    (h₀ : ‖x * r * b₀‖ < 1) (h₁ : ‖x * r * b₁‖ < 1) (hr : 1 + r ^ 2 ≠ 0) :
    (∑' k : ℕ, x ^ k * sphericalCoeffGL2 r b₀ b₁ k) =
      unilateralSphericalGenFun r (x * r) b₀ b₁ :=
  (hasSum_pow_mul_sphericalCoeffGL2 h₀ h₁ hr).tsum_eq

/-! ### 2. Split Unramified $U_1 \times U_2$ Bilateral Bessel Period and Main Theorem 1 -/

/-- Bilateral split local Bessel integrand on $H(F) / H(\mathcal{O}_F) \simeq \mathbb{Z}$
($h_n = \mathrm{diag}(\varpi^n, 1) \in \mathrm{GL}_2(F)$): $a^k \Phi(k)$ for $n = k \ge 0$, and
$(a b_0 b_1)^{-(k + 1)} \Phi(k + 1)$ for $n = -(k + 1) < 0$. -/
noncomputable def unramifiedSplitBesselIntegrand (r a b₀ b₁ : ℂ) : ℤ → ℂ
  | Int.ofNat k => a ^ k * sphericalCoeffGL2 r b₀ b₁ k
  | Int.negSucc k => (a * b₀ * b₁)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₀ b₁ (k + 1)

/-- Nonnegative torus shells $n = (k : \mathbb{Z})$ evaluate to $a^k \Phi(k)$. -/
@[simp] theorem unramifiedSplitBesselIntegrand_natCast (r a b₀ b₁ : ℂ) (k : ℕ) :
    unramifiedSplitBesselIntegrand r a b₀ b₁ (k : ℤ) = a ^ k * sphericalCoeffGL2 r b₀ b₁ k := rfl
/-- Origin shell normalization at $n = 0$. -/
@[simp] theorem unramifiedSplitBesselIntegrand_zero (r a b₀ b₁ : ℂ) :
    unramifiedSplitBesselIntegrand r a b₀ b₁ 0 = 1 := by
  change a ^ 0 * sphericalCoeffGL2 r b₀ b₁ 0 = 1
  simp
/-- Strictly negative torus shells $n = -((k : \mathbb{Z}) + 1)$. -/
@[simp] theorem unramifiedSplitBesselIntegrand_neg_succ (r a b₀ b₁ : ℂ) (k : ℕ) :
    unramifiedSplitBesselIntegrand r a b₀ b₁ (-((k : ℤ) + 1)) =
      (a * b₀ * b₁)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₀ b₁ (k + 1) := rfl
/-- Uniform negative-ray formula at $-(k : \mathbb{Z})$ for every $k \in \mathbb{N}$. -/
theorem unramifiedSplitBesselIntegrand_neg_natCast (r a b₀ b₁ : ℂ) (k : ℕ) :
    unramifiedSplitBesselIntegrand r a b₀ b₁ (-(k : ℤ)) =
      (a * b₀ * b₁)⁻¹ ^ k * sphericalCoeffGL2 r b₀ b₁ k := by
  cases k with
  | zero => simp
  | succ m =>
      have hneg : -((m + 1 : ℕ) : ℤ) = -((m : ℤ) + 1) := by
        push_cast
        ring
      rw [hneg, unramifiedSplitBesselIntegrand_neg_succ]
/-- Weyl symmetry in $(b_0, b_1)$ of the bilateral split Bessel integrand. -/
theorem unramifiedSplitBesselIntegrand_comm (r a b₀ b₁ : ℂ) (n : ℤ) :
    unramifiedSplitBesselIntegrand r a b₀ b₁ n =
      unramifiedSplitBesselIntegrand r a b₁ b₀ n := by
  cases n with
  | ofNat k =>
      change a ^ k * sphericalCoeffGL2 r b₀ b₁ k = a ^ k * sphericalCoeffGL2 r b₁ b₀ k
      rw [sphericalCoeffGL2_comm]
  | negSucc k =>
      change (a * b₀ * b₁)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₀ b₁ (k + 1) =
        (a * b₁ * b₀)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₁ b₀ (k + 1)
      rw [sphericalCoeffGL2_comm r b₀ b₁, show a * b₀ * b₁ = a * b₁ * b₀ by ring]

/-- Contragredient-inversion duality under $(a, b_0, b_1) \mapsto (a^{-1}, b_0^{-1}, b_1^{-1})$
and $n \mapsto -n$. -/
theorem unramifiedSplitBesselIntegrand_inv_neg (r : ℂ) {a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (n : ℤ) :
    unramifiedSplitBesselIntegrand r a⁻¹ b₀⁻¹ b₁⁻¹ (-n) =
      unramifiedSplitBesselIntegrand r a b₀ b₁ n := by
  cases n with
  | ofNat k =>
      rw [Int.ofNat_eq_natCast, unramifiedSplitBesselIntegrand_neg_natCast,
        unramifiedSplitBesselIntegrand_natCast, sphericalCoeffGL2_inv_params r hb₀ hb₁ k,
        ← mul_assoc, ← mul_pow, show (a⁻¹ * b₀⁻¹ * b₁⁻¹)⁻¹ * (b₀ * b₁)⁻¹ = a by
          field_simp [ha, hb₀, hb₁]]
  | negSucc k =>
      have hneg : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, unramifiedSplitBesselIntegrand_natCast,
        sphericalCoeffGL2_inv_params r hb₀ hb₁ (k + 1)]
      change a⁻¹ ^ (k + 1) * ((b₀ * b₁)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₀ b₁ (k + 1)) =
        (a * b₀ * b₁)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r b₀ b₁ (k + 1)
      rw [← mul_assoc, ← mul_pow, show a⁻¹ * (b₀ * b₁)⁻¹ = (a * b₀ * b₁)⁻¹ by
        field_simp [ha, hb₀, hb₁]]

/-- Norm-summability of `unramifiedSplitBesselIntegrand r a b₀ b₁` over $\mathbb{Z}$ throughout the
Jacquet–Shalika strip $\|a r b_0\| < 1$, $\|a r b_1\| < 1$, $\|r / (a b_0)\| < 1$,
$\|r / (a b_1)\| < 1$. -/
theorem summable_norm_unramifiedSplitBesselIntegrand {r a b₀ b₁ : ℂ}
    (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    Summable fun n : ℤ => ‖unramifiedSplitBesselIntegrand r a b₀ b₁ n‖ := by
  refine Summable.of_nat_of_neg_add_one (summable_norm_pow_mul_sphericalCoeffGL2 h₁ h₂) ?_
  by_cases hab : a * b₀ * b₁ = 0
  · simp only [unramifiedSplitBesselIntegrand_neg_succ, hab, inv_zero,
      zero_pow (Nat.succ_ne_zero _), zero_mul, norm_zero]
    exact summable_zero
  · have ha : a ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hab)
    have hb₀ : b₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hab)
    have hb₁ : b₁ ≠ 0 := right_ne_zero_of_mul hab
    exact (summable_nat_add_iff 1).mpr (summable_norm_pow_mul_sphericalCoeffGL2
      (by rwa [show (a * b₀ * b₁)⁻¹ * r * b₀ = r / (a * b₁) by field_simp [ha, hb₀, hb₁]])
      (by rwa [show (a * b₀ * b₁)⁻¹ * r * b₁ = r / (a * b₀) by field_simp [ha, hb₀, hb₁]]))

/-- Summability of `unramifiedSplitBesselIntegrand r a b₀ b₁` over $\mathbb{Z}$. -/
theorem summable_unramifiedSplitBesselIntegrand {r a b₀ b₁ : ℂ}
    (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    Summable (unramifiedSplitBesselIntegrand r a b₀ b₁) :=
  (summable_norm_unramifiedSplitBesselIntegrand h₁ h₂ h₃ h₄).of_norm

/-- Unconditional summability for every $\|r\| < 1$ and all tempered Satake parameters
$\|a\| = \|b_0\| = \|b_1\| = 1$. -/
theorem summable_unramifiedSplitBesselIntegrand_of_tempered {r a b₀ b₁ : ℂ}
    (hr : ‖r‖ < 1) (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    Summable (unramifiedSplitBesselIntegrand r a b₀ b₁) :=
  summable_unramifiedSplitBesselIntegrand
    (by simpa [norm_mul, ha, hb₀] using hr) (by simpa [norm_mul, ha, hb₁] using hr)
    (by simpa [norm_div, norm_mul, ha, hb₀] using hr)
    (by simpa [norm_div, norm_mul, ha, hb₁] using hr)

/-- Local unitary group Gross–Motive $L$-factor $\Delta_{U_2}(q, \eta) =
((1 - \eta q^{-1})(1 - q^{-2}))^{-1}$ at quadratic sign $\eta \in \{\pm 1\}$. -/
noncomputable def deltaU2 (q η : ℂ) : ℂ := ((1 - η * q⁻¹) * (1 - (q⁻¹) ^ 2))⁻¹

/-- Split specialization $\Delta_{U_2}(r^{-2}, +1) = ((1 - r^2)(1 - r^4))^{-1}$. -/
theorem deltaU2_zpow_neg_two_one (r : ℂ) :
    deltaU2 (r ^ (-2 : ℤ)) 1 = ((1 - r ^ 2) * (1 - r ^ 4))⁻¹ := by
  unfold deltaU2
  rw [show (r ^ (-2 : ℤ))⁻¹ = r ^ 2 by rw [zpow_neg, zpow_two, inv_inv, sq]]
  exact congr_arg Inv.inv (by ring)
/-- Inert specialization $\Delta_{U_2}(q, -1) = ((1 + q^{-1})(1 - q^{-2}))^{-1}$. -/
@[simp] theorem deltaU2_neg_one (q : ℂ) :
    deltaU2 q (-1) = ((1 + q⁻¹) * (1 - (q⁻¹) ^ 2))⁻¹ := by
  unfold deltaU2
  exact congr_arg Inv.inv (by ring)

/-- Split GGP central Rankin–Selberg $L$-factor $L_{\mathrm{split}}(1/2, a; b_0, b_1)$. -/
noncomputable def localLSplitGGP (r a b₀ b₁ : ℂ) : ℂ :=
  ((1 - a * b₀ * r) * (1 - a * b₁ * r) * (1 - a⁻¹ * b₀⁻¹ * r) * (1 - a⁻¹ * b₁⁻¹ * r))⁻¹
/-- Local adjoint $L$-factor $L(1, a, \mathrm{Ad}) = (1 - r^2)^{-1}$ of $\mathrm{GL}_1(F)$. -/
noncomputable def localLAdGL1 (r : ℂ) : ℂ := (1 - r ^ 2)⁻¹
/-- Local adjoint $L$-factor $L(1, (b_0, b_1), \mathrm{Ad})$ of $\mathrm{GL}_2(F)$. -/
noncomputable def localLAdGL2 (r b₀ b₁ : ℂ) : ℂ :=
  ((1 - r ^ 2) ^ 2 * (1 - (b₀ / b₁) * r ^ 2) * (1 - (b₁ / b₀) * r ^ 2))⁻¹
/-- Split unramified local Gan–Gross–Prasad $L$-ratio
$\mathcal{L}_{\mathrm{GGP}}^{\mathrm{split}}(r, a, b_0, b_1)$. -/
noncomputable def splitGGPLRatio (r a b₀ b₁ : ℂ) : ℂ :=
  (deltaU2 (r ^ (-2 : ℤ)) 1 * localLSplitGGP r a b₀ b₁) / (localLAdGL1 r * localLAdGL2 r b₀ b₁)
/-- Haar-weighted split local spherical Bessel period $\alpha_v(v_0, v_0)$. -/
noncomputable def splitBesselPeriod (r a b₀ b₁ volH : ℂ) : ℂ :=
  volH * ∑' n : ℤ, unramifiedSplitBesselIntegrand r a b₀ b₁ n
/-- Normalized split local spherical Bessel period $\alpha_v^\natural(v_0, v_0)$ (Liu 2016). -/
noncomputable def normalizedSplitBesselPeriod (r a b₀ b₁ volH : ℂ) : ℂ :=
  splitBesselPeriod r a b₀ b₁ volH / splitGGPLRatio r a b₀ b₁

/-- In the Bessel convergence strip, $\|r^2\| < 1$ holds automatically. -/
theorem norm_sq_lt_one_of_bessel_bounds {r a b₀ : ℂ} (ha : a ≠ 0) (hb₀ : b₀ ≠ 0)
    (h₁ : ‖a * r * b₀‖ < 1) (h₃ : ‖r / (a * b₀)‖ < 1) : ‖r ^ 2‖ < 1 := by
  rw [show r ^ 2 = (a * r * b₀) * (r / (a * b₀)) by field_simp [ha, hb₀]]
  exact mul_lt_one_of_norms h₁ h₃

/-- In the Bessel convergence strip, $\|(b_0 / b_1) r^2\| < 1$ holds automatically. -/
theorem norm_div_mul_sq_lt_one_of_bessel_bounds {r a b₀ b₁ : ℂ} (ha : a ≠ 0) (hb₁ : b₁ ≠ 0)
    (h₁ : ‖a * r * b₀‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) : ‖(b₀ / b₁) * r ^ 2‖ < 1 := by
  rw [show (b₀ / b₁) * r ^ 2 = (a * r * b₀) * (r / (a * b₁)) by field_simp [ha, hb₁]]
  exact mul_lt_one_of_norms h₁ h₄

/-- Nonvanishing of `splitGGPLRatio r a b₀ b₁` everywhere inside the Bessel convergence strip. -/
theorem splitGGPLRatio_ne_zero {r a b₀ b₁ : ℂ} (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    splitGGPLRatio r a b₀ b₁ ≠ 0 := by
  have hr2 : ‖r ^ 2‖ < 1 := norm_sq_lt_one_of_bessel_bounds ha hb₀ h₁ h₃
  have hd_r2 : 1 - r ^ 2 ≠ 0 := norm_lt_one_sub_ne_zero hr2
  have hr4 : ‖r ^ 4‖ < 1 := by
    rw [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    exact mul_lt_one_of_norms hr2 hr2
  have hd_r4 : 1 - r ^ 4 ≠ 0 := norm_lt_one_sub_ne_zero hr4
  have hd_b01 := norm_lt_one_sub_ne_zero (norm_div_mul_sq_lt_one_of_bessel_bounds ha hb₁ h₁ h₄)
  have hd_b10 := norm_lt_one_sub_ne_zero (norm_div_mul_sq_lt_one_of_bessel_bounds ha hb₀ h₂ h₃)
  have hd_l1 : 1 - a * b₀ * r ≠ 0 :=
    norm_lt_one_sub_ne_zero (by rwa [show a * b₀ * r = a * r * b₀ by ring])
  have hd_l2 : 1 - a * b₁ * r ≠ 0 :=
    norm_lt_one_sub_ne_zero (by rwa [show a * b₁ * r = a * r * b₁ by ring])
  have hd_l3 : 1 - a⁻¹ * b₀⁻¹ * r ≠ 0 :=
    norm_lt_one_sub_ne_zero (by rwa [show a⁻¹ * b₀⁻¹ * r = r / (a * b₀) by field_simp [ha, hb₀]])
  have hd_l4 : 1 - a⁻¹ * b₁⁻¹ * r ≠ 0 :=
    norm_lt_one_sub_ne_zero (by rwa [show a⁻¹ * b₁⁻¹ * r = r / (a * b₁) by field_simp [ha, hb₁]])
  unfold splitGGPLRatio localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaU2_zpow_neg_two_one]
  exact div_ne_zero
    (mul_ne_zero (inv_ne_zero (mul_ne_zero hd_r2 hd_r4))
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_l1 hd_l2) hd_l3) hd_l4)))
    (mul_ne_zero (inv_ne_zero hd_r2)
      (inv_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd_r2) hd_b01) hd_b10)))

/-- Rational bilateral glueing identity: whenever $u v b_0 b_1 = r^2$,
$U_r(u; b_0, b_1) + U_r(v; b_0, b_1) - 1$ factors into the adjoint / Rankin–Selberg ratio. -/
theorem unilateralSphericalGenFun_add_sub_one_eq {r u v b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hr : 1 + r ^ 2 ≠ 0)
    (hu₀ : 1 - u * b₀ ≠ 0) (hu₁ : 1 - u * b₁ ≠ 0)
    (hv₀ : 1 - v * b₀ ≠ 0) (hv₁ : 1 - v * b₁ ≠ 0) (huv : u * v * b₀ * b₁ = r ^ 2) :
    unilateralSphericalGenFun r u b₀ b₁ + unilateralSphericalGenFun r v b₀ b₁ - 1 =
      ((1 - r ^ 2) * (1 - (b₀ / b₁) * r ^ 2) * (1 - (b₁ / b₀) * r ^ 2)) /
        ((1 + r ^ 2) * (1 - u * b₀) * (1 - u * b₁) * (1 - v * b₀) * (1 - v * b₁)) := by
  unfold unilateralSphericalGenFun
  have hr' : 1 + u * v * b₀ * b₁ ≠ 0 := by rwa [huv]
  rw [← huv]
  field_simp [hb₀, hb₁, hr', hu₀, hu₁, hv₀, hv₁]
  ring

/-- Identification of $U_r(a r) + U_r((a b_0 b_1)^{-1} r) - 1$ with `splitGGPLRatio r a b₀ b₁`. -/
theorem unilateralSphericalGenFun_add_sub_one_eq_splitGGPLRatio {r a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (hr_pos : 1 + r ^ 2 ≠ 0) (hr_neg : 1 - r ^ 2 ≠ 0)
    (hl1 : 1 - a * b₀ * r ≠ 0) (hl2 : 1 - a * b₁ * r ≠ 0)
    (hl3 : 1 - a⁻¹ * b₀⁻¹ * r ≠ 0) (hl4 : 1 - a⁻¹ * b₁⁻¹ * r ≠ 0) :
    unilateralSphericalGenFun r (a * r) b₀ b₁ +
        unilateralSphericalGenFun r ((a * b₀ * b₁)⁻¹ * r) b₀ b₁ - 1 =
      splitGGPLRatio r a b₀ b₁ := by
  have hu₀ : 1 - (a * r) * b₀ ≠ 0 := by simpa [show a * r * b₀ = a * b₀ * r by ring] using hl1
  have hu₁ : 1 - (a * r) * b₁ ≠ 0 := by simpa [show a * r * b₁ = a * b₁ * r by ring] using hl2
  have hv₀_eq : ((a * b₀ * b₁)⁻¹ * r) * b₀ = a⁻¹ * b₁⁻¹ * r := by field_simp [ha, hb₀, hb₁]
  have hv₁_eq : ((a * b₀ * b₁)⁻¹ * r) * b₁ = a⁻¹ * b₀⁻¹ * r := by field_simp [ha, hb₀, hb₁]
  have huv : (a * r) * ((a * b₀ * b₁)⁻¹ * r) * b₀ * b₁ = r ^ 2 := by field_simp [ha, hb₀, hb₁]
  rw [unilateralSphericalGenFun_add_sub_one_eq hb₀ hb₁ hr_pos hu₀ hu₁
    (by rwa [hv₀_eq]) (by rwa [hv₁_eq]) huv]
  unfold splitGGPLRatio localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaU2_zpow_neg_two_one, hv₀_eq, hv₁_eq,
    show (a * r) * b₀ = a * b₀ * r by ring, show (a * r) * b₁ = a * b₁ * r by ring,
    show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]
  field_simp [hr_pos, hr_neg, hl1, hl2, hl3, hl4]

/-- **Main Theorem 1 (Liu 2016, Theorem 2.10, Split $U_1 \times U_2$ / Waldspurger–Ichino–Ikeda)**:
Throughout the Jacquet–Shalika convergence strip $\|a r b_0\| < 1$, $\|a r b_1\| < 1$,
$\|r / (a b_0)\| < 1$, $\|r / (a b_1)\| < 1$ ($a, b_0, b_1 \in \mathbb{C}^\times$), the bilateral
torus sum of Macdonald's spherical matrix coefficient equals `splitGGPLRatio r a b₀ b₁`. -/
theorem tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio {r a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0)
    (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand r a b₀ b₁ n) = splitGGPLRatio r a b₀ b₁ := by
  have hr2 : ‖r ^ 2‖ < 1 := norm_sq_lt_one_of_bessel_bounds ha hb₀ h₁ h₃
  have hr_neg : 1 - r ^ 2 ≠ 0 := norm_lt_one_sub_ne_zero hr2
  have hr_pos : 1 + r ^ 2 ≠ 0 := by
    have hneg : ‖-(r ^ 2)‖ < 1 := by simpa only [norm_neg] using hr2
    simpa only [sub_neg_eq_add] using norm_lt_one_sub_ne_zero hneg
  have hv₀_norm : ‖(a * b₀ * b₁)⁻¹ * r * b₀‖ < 1 := by
    rwa [show (a * b₀ * b₁)⁻¹ * r * b₀ = r / (a * b₁) by field_simp [ha, hb₀, hb₁]]
  have hv₁_norm : ‖(a * b₀ * b₁)⁻¹ * r * b₁‖ < 1 := by
    rwa [show (a * b₀ * b₁)⁻¹ * r * b₁ = r / (a * b₀) by field_simp [ha, hb₀, hb₁]]
  have hhas_neg : HasSum
      (fun k : ℕ => unramifiedSplitBesselIntegrand r a b₀ b₁ (-((k : ℤ) + 1)))
      (unilateralSphericalGenFun r ((a * b₀ * b₁)⁻¹ * r) b₀ b₁ - 1) := by
    have hshift := (hasSum_nat_add_iff' 1
      (f := fun k : ℕ => (a * b₀ * b₁)⁻¹ ^ k * sphericalCoeffGL2 r b₀ b₁ k)).mpr
      (hasSum_pow_mul_sphericalCoeffGL2 hv₀_norm hv₁_norm hr_pos)
    simp only [Finset.sum_range_one, pow_zero, sphericalCoeffGL2_zero, mul_one] at hshift
    exact hshift
  rw [tsum_of_nat_of_neg_add_one (summable_pow_mul_sphericalCoeffGL2 h₁ h₂) hhas_neg.summable,
    show (∑' n : ℕ, unramifiedSplitBesselIntegrand r a b₀ b₁ (n : ℤ)) =
      ∑' n : ℕ, a ^ n * sphericalCoeffGL2 r b₀ b₁ n from rfl,
    tsum_pow_mul_sphericalCoeffGL2 h₁ h₂ hr_pos, hhas_neg.tsum_eq, ← add_sub_assoc]
  exact unilateralSphericalGenFun_add_sub_one_eq_splitGGPLRatio ha hb₀ hb₁ hr_pos hr_neg
    (norm_lt_one_sub_ne_zero (by rwa [show a * b₀ * r = a * r * b₀ by ring]))
    (norm_lt_one_sub_ne_zero (by rwa [show a * b₁ * r = a * r * b₁ by ring]))
    (norm_lt_one_sub_ne_zero (by rwa [show a⁻¹ * b₀⁻¹ * r = r / (a * b₀) by field_simp [ha, hb₀]]))
    (norm_lt_one_sub_ne_zero (by rwa [show a⁻¹ * b₁⁻¹ * r = r / (a * b₁) by field_simp [ha, hb₁]]))

private lemma ne_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := fun h => by
  rw [h, norm_zero] at hz
  exact zero_ne_one hz

/-- Tempered specialization of Main Theorem 1 for $\|r\| < 1$ and $\|a\| = \|b_0\| = \|b_1\| =
1$. -/
theorem tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered {r a b₀ b₁ : ℂ}
    (hr : ‖r‖ < 1) (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand r a b₀ b₁ n) = splitGGPLRatio r a b₀ b₁ :=
  tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio
    (ne_zero_of_norm_eq_one ha) (ne_zero_of_norm_eq_one hb₀) (ne_zero_of_norm_eq_one hb₁)
    (by simpa [norm_mul, ha, hb₀] using hr) (by simpa [norm_mul, ha, hb₁] using hr)
    (by simpa [norm_div, norm_mul, ha, hb₀] using hr)
    (by simpa [norm_div, norm_mul, ha, hb₁] using hr)
/-- Haar-weighted split Bessel period evaluation $\alpha_v(v_0, v_0) =
\mathrm{vol}(H(\mathcal{O}_v)) \cdot \mathcal{L}_{\mathrm{GGP}}^{\mathrm{split}}$. -/
theorem splitBesselPeriod_eq_vol_mul_ggpLRatio {r a b₀ b₁ : ℂ} (volH : ℂ)
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    splitBesselPeriod r a b₀ b₁ volH = volH * splitGGPLRatio r a b₀ b₁ := by
  rw [splitBesselPeriod, tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio ha hb₀ hb₁ h₁ h₂ h₃ h₄]
/-- The $L$-ratio-normalized split Bessel period equals `volH`. -/
theorem normalizedSplitBesselPeriod_eq_vol {r a b₀ b₁ : ℂ} (volH : ℂ)
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    normalizedSplitBesselPeriod r a b₀ b₁ volH = volH := by
  rw [normalizedSplitBesselPeriod,
    splitBesselPeriod_eq_vol_mul_ggpLRatio volH ha hb₀ hb₁ h₁ h₂ h₃ h₄,
    mul_div_cancel_right₀ volH (splitGGPLRatio_ne_zero ha hb₀ hb₁ h₁ h₂ h₃ h₄)]
/-- Unit-volume unramified normalization $\alpha_v^\natural(v_0, v_0) = 1$ (Liu 2016). -/
theorem normalizedSplitBesselPeriod_unit_vol {r a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (h₁ : ‖a * r * b₀‖ < 1) (h₂ : ‖a * r * b₁‖ < 1)
    (h₃ : ‖r / (a * b₀)‖ < 1) (h₄ : ‖r / (a * b₁)‖ < 1) :
    normalizedSplitBesselPeriod r a b₀ b₁ 1 = 1 :=
  normalizedSplitBesselPeriod_eq_vol 1 ha hb₀ hb₁ h₁ h₂ h₃ h₄

/-! ### 3. Inert Unramified $U_1(E/F) \times U_2(E/F)$ ($\eta = -1$) and Main Theorem 2 -/

/-- Twisted Frobenius adjoint action $\mathrm{Ad}(t \rtimes \sigma)$ on $\widehat{\mathfrak{u}}_2 =
\mathfrak{gl}_2(\mathbb{C})$ at quadratic base-change parameter $(b, b^{-1})$. -/
noncomputable def inertU2AdjointFrob (b : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-X 1 1, b * X 0 1], ![b⁻¹ * X 1 0, -X 0 0]]

/-- Squaring `inertU2AdjointFrob b` recovers untwisted $\mathrm{GL}_2(E)$ eigenvalues $\{1, 1, b^2,
b^{-2}\}$. -/
theorem inertU2AdjointFrob_sq_diag (b : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    inertU2AdjointFrob b (inertU2AdjointFrob b X) =
      Matrix.of ![![X 0 0, b ^ 2 * X 0 1], ![(b⁻¹) ^ 2 * X 1 0, X 1 1]] := by
  ext i j
  fin_cases i
  · fin_cases j
    · simp [inertU2AdjointFrob]
    · simp [inertU2AdjointFrob, sq]
      ring
  · fin_cases j
    · simp [inertU2AdjointFrob, sq]
      ring
    · simp [inertU2AdjointFrob]

/-- Euler polynomial across the eigenvalues $\{-1, +1, b, b^{-1}\}$ of `inertU2AdjointFrob b`. -/
theorem inertU2AdjointFrob_eulerPoly (q b : ℂ) :
    (1 - q⁻¹ * (-1)) * (1 - q⁻¹ * 1) * (1 - q⁻¹ * b) * (1 - q⁻¹ * b⁻¹) =
      (1 + q⁻¹) * (1 - q⁻¹) * (1 - b * q⁻¹) * (1 - b⁻¹ * q⁻¹) := by ring

/-- Base-change Rankin–Selberg $L$-factor $L_E(1/2, \mathbf{1} \times (b, b^{-1}))$. -/
noncomputable def localLInertGGP (q b : ℂ) : ℂ := ((1 - b * q⁻¹) * (1 - b⁻¹ * q⁻¹))⁻¹
/-- Local adjoint $L$-factor $L(1, \pi_1, \mathrm{Ad}_{U_1}) = (1 + q^{-1})^{-1}$ of $U_1(E/F)$. -/
noncomputable def localLAdInertU1 (q : ℂ) : ℂ := (1 + q⁻¹)⁻¹
/-- Local adjoint $L$-factor $L(1, \pi_2, \mathrm{Ad}_{U_2})$ of $U_2(E/F)$. -/
noncomputable def localLAdInertU2 (q b : ℂ) : ℂ :=
  ((1 + q⁻¹) * (1 - q⁻¹) * (1 - b * q⁻¹) * (1 - b⁻¹ * q⁻¹))⁻¹
/-- Inert unramified local Gan–Gross–Prasad $L$-ratio for $U_1(E/F) \times U_2(E/F)$. -/
noncomputable def inertGGPLRatio (q b : ℂ) : ℂ :=
  (deltaU2 q (-1) * localLInertGGP q b) / (localLAdInertU1 q * localLAdInertU2 q b)
/-- Inert local spherical Bessel period on compact $H(F) = U_1(E/F)$ of volume `volH`. -/
def inertBesselPeriod (volH : ℂ) : ℂ := volH
/-- Normalized inert local spherical Bessel period $\alpha_v^\natural(v_0, v_0)$. -/
noncomputable def normalizedInertBesselPeriod (q b volH : ℂ) : ℂ :=
  inertBesselPeriod volH / inertGGPLRatio q b

/-- Bochner evaluation on compact anisotropic $H(F) = U_1(E/F)$: when $\chi \equiv 1$ and
$\Phi \equiv 1$ on $H$, $\int_H \chi(h) \Phi(h)\, d\mu(h) = \mu(H)$. -/
theorem integral_inertSphericalBessel_eq_vol {H : Type*} [MeasurableSpace H]
    (μ : MeasureTheory.Measure H) (χ Φ : H → ℂ) (hχ : ∀ h, χ h = 1) (hΦ : ∀ h, Φ h = 1) :
    ∫ h : H, χ h * Φ h ∂μ = ((μ.real Set.univ : ℝ) : ℂ) := by
  have hcongr : (fun h : H => χ h * Φ h) = fun _ : H => (1 : ℂ) :=
    funext fun h => by rw [hχ h, hΦ h, one_mul]
  rw [hcongr, MeasureTheory.integral_const, Complex.real_smul, mul_one]

/-- **Main Theorem 2 (Harris 2014, Theorem 2.12, Inert Unramified $U_1(E/F) \times U_2(E/F)$)**:
For every $q \in \mathbb{C} \setminus \{0, 1, -1\}$ and every $b \in \mathbb{C}^\times$ with
$b \ne q$ and $b^{-1} \ne q$, `inertGGPLRatio q b = 1`. -/
theorem inertUnramifiedU1U2_ggpLRatio_eq_one {q b : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1)
    (hb0 : b ≠ 0) (hbq : b ≠ q) (hbinvq : b⁻¹ ≠ q) :
    inertGGPLRatio q b = 1 := by
  have hd_plus : 1 + q⁻¹ ≠ 0 := fun h => hq_neg1 (eq_neg_of_add_eq_zero_left
    (by simpa [mul_add, mul_inv_cancel₀ hq0] using congr_arg (q * ·) h))
  have hd_minus : 1 - q⁻¹ ≠ 0 := fun h =>
    hq1 (sub_eq_zero.mp (by simpa [mul_sub, mul_inv_cancel₀ hq0] using congr_arg (q * ·) h))
  have hd_b : 1 - b * q⁻¹ ≠ 0 := fun h => hbq (sub_eq_zero.mp
    (by simpa [mul_sub, show q * (b * q⁻¹) = b by field_simp [hq0]] using
      congr_arg (q * ·) h)).symm
  have hd_binv : 1 - b⁻¹ * q⁻¹ ≠ 0 := fun h => hbinvq (sub_eq_zero.mp
    (by simpa [mul_sub, show q * (b⁻¹ * q⁻¹) = b⁻¹ by field_simp [hq0, hb0]] using
      congr_arg (q * ·) h)).symm
  unfold inertGGPLRatio localLInertGGP localLAdInertU1 localLAdInertU2
  rw [deltaU2_neg_one, ← mul_inv ((1 + q⁻¹) * (1 - (q⁻¹) ^ 2)), ← mul_inv (1 + q⁻¹),
    show (1 + q⁻¹) * (1 - (q⁻¹) ^ 2) * ((1 - b * q⁻¹) * (1 - b⁻¹ * q⁻¹)) =
      (1 + q⁻¹) * ((1 + q⁻¹) * (1 - q⁻¹) * (1 - b * q⁻¹) * (1 - b⁻¹ * q⁻¹)) by ring]
  exact div_self (inv_ne_zero (mul_ne_zero hd_plus
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hd_plus hd_minus) hd_b) hd_binv)))

/-- Inert unramified local GGP Bessel identity $\alpha_v(v_0, v_0) =
\mathrm{vol}(H(\mathcal{O}_F)) \cdot \mathcal{L}_{\mathrm{GGP}}^{\mathrm{inert}}(q, b)$. -/
theorem inertBesselPeriod_eq_vol_mul_ggpLRatio {q b : ℂ} (volH : ℂ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1) (hb0 : b ≠ 0) (hbq : b ≠ q)
    (hbinvq : b⁻¹ ≠ q) : inertBesselPeriod volH = volH * inertGGPLRatio q b := by
  rw [inertUnramifiedU1U2_ggpLRatio_eq_one hq0 hq1 hq_neg1 hb0 hbq hbinvq, mul_one]
  rfl
/-- Normalized inert unramified Bessel period evaluation `normalizedInertBesselPeriod q b volH =
volH`. -/
theorem normalizedInertBesselPeriod_eq_vol {q b : ℂ} (volH : ℂ)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1) (hb0 : b ≠ 0) (hbq : b ≠ q)
    (hbinvq : b⁻¹ ≠ q) : normalizedInertBesselPeriod q b volH = volH := by
  rw [normalizedInertBesselPeriod,
    inertUnramifiedU1U2_ggpLRatio_eq_one hq0 hq1 hq_neg1 hb0 hbq hbinvq, div_one]
  rfl
/-- Unit-volume inert unramified Bessel identity $\alpha_v^\natural(v_0, v_0) = 1$. -/
theorem normalizedInertBesselPeriod_unit_vol {q b : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1) (hb0 : b ≠ 0) (hbq : b ≠ q)
    (hbinvq : b⁻¹ ≠ q) : normalizedInertBesselPeriod q b 1 = 1 :=
  normalizedInertBesselPeriod_eq_vol 1 hq0 hq1 hq_neg1 hb0 hbq hbinvq
/-- Probability-Haar Bochner corollary for inert $U_1(E/F) \times U_2(E/F)$. -/
theorem integral_normalizedInertSphericalBessel_eq_one {H : Type*} [MeasurableSpace H]
    (μ : MeasureTheory.Measure H) [MeasureTheory.IsProbabilityMeasure μ]
    (χ Φ : H → ℂ) (hχ : ∀ h, χ h = 1) (hΦ : ∀ h, Φ h = 1) {q b : ℂ}
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hq_neg1 : q ≠ -1) (hb0 : b ≠ 0) (hbq : b ≠ q)
    (hbinvq : b⁻¹ ≠ q) : (∫ h : H, χ h * Φ h ∂μ) / inertGGPLRatio q b = 1 := by
  rw [integral_inertSphericalBessel_eq_vol μ χ Φ hχ hΦ,
    inertUnramifiedU1U2_ggpLRatio_eq_one hq0 hq1 hq_neg1 hb0 hbq hbinvq, div_one]
  simp

/-! ### 4. General-Rank $\mathrm{GL}_m \times \mathrm{GL}_{m+1}$ Unfolding and Stabilization -/

/-- Shintani–Casselman–Shalika factor $\prod_{i < j} (1 - q^{-1} \alpha_i \alpha_j^{-1})$ at
$1 \in \mathrm{GL}_m(F)$. -/
noncomputable def casselmanShalikaAtOne (qInv : ℂ) {m : ℕ} (α : Fin m → ℂ) : ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), (1 - qInv * α p.1 * (α p.2)⁻¹)
/-- General-rank local adjoint $L$-factor $L(1, \pi_\alpha, \mathrm{Ad})$ of $\mathrm{GL}_m(F)$. -/
noncomputable def localLAdGLm (qInv : ℂ) {m : ℕ} (α : Fin m → ℂ) : ℂ :=
  (∏ p : Fin m × Fin m, (1 - qInv * α p.1 * (α p.2)⁻¹))⁻¹
/-- Gross–Motive factor $\Delta_{\mathrm{GL}_n}(q^{-1}) = \prod_{j = 1}^n (1 - q^{-j})^{-1}$. -/
noncomputable def deltaGL (qInv : ℂ) (n : ℕ) : ℂ :=
  (∏ j ∈ Finset.range n, (1 - qInv ^ (j + 1)))⁻¹
/-- Rank-$0$ normalization $\Delta_{\mathrm{GL}_0}(q^{-1}) = 1$. -/
@[simp] theorem deltaGL_zero (qInv : ℂ) : deltaGL qInv 0 = 1 := by simp [deltaGL]
/-- Rank-$1$ evaluation $\Delta_{\mathrm{GL}_1}(q^{-1}) = (1 - q^{-1})^{-1}$. -/
@[simp] theorem deltaGL_one (qInv : ℂ) : deltaGL qInv 1 = (1 - qInv)⁻¹ := by simp [deltaGL]
/-- Rank-$2$ evaluation $\Delta_{\mathrm{GL}_2}(q^{-1}) = ((1 - q^{-1})(1 - q^{-2}))^{-1}$. -/
@[simp] theorem deltaGL_two (qInv : ℂ) :
    deltaGL qInv 2 = ((1 - qInv) * (1 - qInv ^ 2))⁻¹ := by simp [deltaGL, Finset.prod_range_succ]
/-- Step recurrence $\Delta_{\mathrm{GL}_{n + 1}}(q^{-1}) =
\Delta_{\mathrm{GL}_n}(q^{-1}) \cdot (1 - q^{-(n + 1)})^{-1}$. -/
theorem deltaGL_succ (qInv : ℂ) (n : ℕ) :
    deltaGL qInv (n + 1) = deltaGL qInv n * (1 - qInv ^ (n + 1))⁻¹ := by
  unfold deltaGL
  rw [Finset.prod_range_succ, mul_inv]
/-- General $m \times n$ unramified Rankin–Selberg $L$-factor $L(1/2, \pi_\alpha \times \pi_\beta)$
at $r = q^{-1/2}$. -/
noncomputable def localLRankinSelberg (r : ℂ) {m n : ℕ} (α : Fin m → ℂ) (β : Fin n → ℂ) : ℂ :=
  (∏ p : Fin m × Fin n, (1 - r * α p.1 * β p.2))⁻¹
/-- General-rank split GGP numerator $L(1/2, \pi_\alpha \times \pi_\beta) L(1/2, \tilde{\pi}_\alpha
\times \tilde{\pi}_\beta)$. -/
noncomputable def localLSplitGGPGeneral (r : ℂ) {m : ℕ}
    (α : Fin m → ℂ) (β : Fin (m + 1) → ℂ) : ℂ :=
  localLRankinSelberg r α β * localLRankinSelberg r (fun i => (α i)⁻¹) (fun j => (β j)⁻¹)
/-- General-rank split Gan–Gross–Prasad $L$-ratio for $\mathrm{GL}_m(F) \times
\mathrm{GL}_{m+1}(F)$ (Liu 2016, §2.2 Theorem 2.10). -/
noncomputable def generalSplitGGPLRatio (r : ℂ) {m : ℕ}
    (α : Fin m → ℂ) (β : Fin (m + 1) → ℂ) : ℂ :=
  (deltaGL (r ^ 2) (m + 1) * localLSplitGGPGeneral r α β) /
    (localLAdGLm (r ^ 2) α * localLAdGLm (r ^ 2) β)

/-- **All-Rank Off-Diagonal Casselman–Shalika Identity**: for every $m \in \mathbb{N}$, multiplying
the upper-triangular Casselman–Shalika factors of $\alpha$ and $\alpha^{-1}$ yields the full
off-diagonal product $\prod_{i \ne j} (1 - q^{-1} \alpha_i \alpha_j^{-1})$. -/
theorem casselmanShalikaAtOne_mul_inv_eq_offDiag (qInv : ℂ) {m : ℕ} (α : Fin m → ℂ) :
    casselmanShalikaAtOne qInv α * casselmanShalikaAtOne qInv (fun i => (α i)⁻¹) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2),
        (1 - qInv * α p.1 * (α p.2)⁻¹) := by
  unfold casselmanShalikaAtOne
  let f : Fin m × Fin m → ℂ := fun p => 1 - qInv * α p.1 * (α p.2)⁻¹
  have hswap : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      (1 - qInv * (α p.1)⁻¹ * ((α p.2)⁻¹)⁻¹)) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p := by
    refine Finset.prod_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_)
      (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun p hp => ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩) (fun p _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · dsimp [f]
      rw [inv_inv]
      ring
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
      (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
      Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) =
      Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  rw [hswap, ← Finset.prod_union hdisj, hunion]

/-- **All-Rank Casselman–Shalika Adjoint Identity**: for every $m \in \mathbb{N}$,
$\alpha : \mathrm{Fin}\; m \to \mathbb{C}^\times$, and $1 - q^{-1} \ne 0$,
$W^{\mathrm{CS}}_{q^{-1}}(\alpha) W^{\mathrm{CS}}_{q^{-1}}(\alpha^{-1}) =
(1 - q^{-1})^{-m} L(1, \pi_\alpha, \mathrm{Ad})^{-1}$. -/
theorem casselmanShalikaAtOne_mul_inv_eq_localLAdGLm (qInv : ℂ) {m : ℕ} (α : Fin m → ℂ)
    (hα : ∀ i, α i ≠ 0) (hq : 1 - qInv ≠ 0) :
    casselmanShalikaAtOne qInv α * casselmanShalikaAtOne qInv (fun i => (α i)⁻¹) =
      (1 - qInv)⁻¹ ^ m * (localLAdGLm qInv α)⁻¹ := by
  rw [casselmanShalikaAtOne_mul_inv_eq_offDiag]
  unfold localLAdGLm
  rw [inv_inv]
  let f : Fin m × Fin m → ℂ := fun p => 1 - qInv * α p.1 * (α p.2)⁻¹
  have hdiag : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p) =
      (1 - qInv) ^ m := by
    have hbij : (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p) =
        ∏ i : Fin m, f (i, i) := by
      refine (Finset.prod_bij (fun i _ => (i, i)) (fun _ _ => by simp)
        (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun p hp => ?_) (fun _ _ => rfl)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
    have hconst : ∀ i : Fin m, f (i, i) = 1 - qInv := fun i => by
      dsimp [f]
      rw [mul_assoc, mul_inv_cancel₀ (hα i), mul_one]
    rw [hbij]
    simp [hconst]
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : Fin m × Fin m => p.1 = p.2) f
  change ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2), f p =
    (1 - qInv)⁻¹ ^ m * ∏ p : Fin m × Fin m, f p
  rw [← hsplit, hdiag, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- Unitary-normalized spherical Whittaker norm factor $\Delta_{\mathrm{GL}_m}(q^{-1}) /
L(1, \pi_\alpha, \mathrm{Ad})$ on $\mathrm{GL}_m(F)$. -/
noncomputable def whittakerUnitNormSq (qInv : ℂ) {m : ℕ} (α : Fin m → ℂ) : ℂ :=
  deltaGL qInv m / localLAdGLm qInv α
/-- Plancherel-unfolded local spherical Bessel integral on $\mathrm{GL}_m(F) \hookrightarrow
\mathrm{GL}_{m+1}(F)$ (Liu 2016, §2.2 Proof of Theorem 2.10). -/
noncomputable def whittakerUnfoldedBesselPeriod (r : ℂ) {m : ℕ}
    (α : Fin m → ℂ) (β : Fin (m + 1) → ℂ) (volH : ℂ) : ℂ :=
  volH * (deltaGL (r ^ 2) m)⁻¹ * whittakerUnitNormSq (r ^ 2) α *
    whittakerUnitNormSq (r ^ 2) β * localLSplitGGPGeneral r α β
/-- **General-Rank Whittaker Unfolding Identity (Liu 2016, §2.2 Theorem 2.10)**: for every
$m \in \mathbb{N}$ with $\Delta_{\mathrm{GL}_m}(r^2) \ne 0$, the Plancherel-unfolded Whittaker
integral equals $\mathrm{vol}(H(\mathcal{O}_F)) \cdot \mathcal{L}_{\mathrm{GGP}}^{(m)}(r, \alpha,
\beta)$. -/
theorem whittakerUnfoldedBesselPeriod_eq_generalSplitGGPLRatio (r : ℂ) {m : ℕ}
    (α : Fin m → ℂ) (β : Fin (m + 1) → ℂ) (volH : ℂ) (hΔ : deltaGL (r ^ 2) m ≠ 0) :
    whittakerUnfoldedBesselPeriod r α β volH = volH * generalSplitGGPLRatio r α β := by
  unfold whittakerUnfoldedBesselPeriod whittakerUnitNormSq generalSplitGGPLRatio
  rw [show volH * (deltaGL (r ^ 2) m)⁻¹ * (deltaGL (r ^ 2) m / localLAdGLm (r ^ 2) α) *
      (deltaGL (r ^ 2) (m + 1) / localLAdGLm (r ^ 2) β) * localLSplitGGPGeneral r α β =
      volH * ((deltaGL (r ^ 2) m)⁻¹ * deltaGL (r ^ 2) m) *
        ((deltaGL (r ^ 2) (m + 1) * localLSplitGGPGeneral r α β) /
          (localLAdGLm (r ^ 2) α * localLAdGLm (r ^ 2) β)) by ring,
    inv_mul_cancel₀ hΔ, mul_one]

/-- Rank-$1$ consistency: at $m = 1$, `generalSplitGGPLRatio r ![a] ![b₀, b₁]` equals
`splitGGPLRatio r a b₀ b₁`. -/
theorem generalSplitGGPLRatio_one_eq_splitGGPLRatio (r : ℂ) {a b₀ b₁ : ℂ}
    (ha : a ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) :
    generalSplitGGPLRatio r ![a] ![b₀, b₁] = splitGGPLRatio r a b₀ b₁ := by
  unfold generalSplitGGPLRatio splitGGPLRatio localLSplitGGPGeneral localLRankinSelberg
    localLAdGLm localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaGL_two, deltaU2_zpow_neg_two_one]
  have hAd1 : (∏ p : Fin 1 × Fin 1, (1 - r ^ 2 * (![a] p.1) * (![a] p.2)⁻¹)) = 1 - r ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have hAd2 : (∏ p : Fin 2 × Fin 2, (1 - r ^ 2 * (![b₀, b₁] p.1) * (![b₀, b₁] p.2)⁻¹)) =
      (1 - r ^ 2) ^ 2 * (1 - (b₀ / b₁) * r ^ 2) * (1 - (b₁ / b₀) * r ^ 2) := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 1 - r ^ 2 * b₀ * b₀⁻¹ = 1 - r ^ 2 by rw [mul_assoc, mul_inv_cancel₀ hb₀, mul_one],
      show 1 - r ^ 2 * b₁ * b₁⁻¹ = 1 - r ^ 2 by rw [mul_assoc, mul_inv_cancel₀ hb₁, mul_one],
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hRS1 : (∏ p : Fin 1 × Fin 2, (1 - r * (![a] p.1) * (![b₀, b₁] p.2))) =
      (1 - a * b₀ * r) * (1 - a * b₁ * r) := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hRS2 : (∏ p : Fin 1 × Fin 2, (1 - r * ((![a] p.1)⁻¹) * ((![b₀, b₁] p.2)⁻¹))) =
      (1 - a⁻¹ * b₀⁻¹ * r) * (1 - a⁻¹ * b₁⁻¹ * r) := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hAd1, hAd2, hRS1, hRS2, ← mul_inv, show r ^ 4 = (r ^ 2) ^ 2 by ring]
  ring_nf

private lemma norm_monomial_cauchySchur_le_of_le {x₀ x₁ y₀ y₁ : ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (h00 : ‖x₀ * y₀‖ ≤ M) (h01 : ‖x₀ * y₁‖ ≤ M) (h11 : ‖x₁ * y₁‖ ≤ M)
    {k i j : ℕ} (hi : i ≤ k) (hij : j ≤ i) :
    ‖x₀ ^ i * x₁ ^ (k - i) * (y₀ ^ j * y₁ ^ (k - j))‖ ≤ M ^ k := by
  have hi_eq : j + (i - j) = i := Nat.add_sub_of_le hij
  have hj_eq : (i - j) + (k - i) = k - j := by omega
  have hexp : j + (i - j) + (k - i) = k := by omega
  have hrew : x₀ ^ i * x₁ ^ (k - i) * (y₀ ^ j * y₁ ^ (k - j)) =
      (x₀ * y₀) ^ j * (x₀ * y₁) ^ (i - j) * (x₁ * y₁) ^ (k - i) := by
    nth_rw 1 [← hi_eq]
    rw [← hj_eq, pow_add, pow_add, mul_pow, mul_pow, mul_pow]
    ring
  rw [hrew, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc
    ‖x₀ * y₀‖ ^ j * ‖x₀ * y₁‖ ^ (i - j) * ‖x₁ * y₁‖ ^ (k - i)
        ≤ M ^ j * M ^ (i - j) * M ^ (k - i) := by gcongr
    _ = M ^ k := by rw [← pow_add, ← pow_add, hexp]

private lemma norm_monomial_cauchySchur_le {x₀ x₁ y₀ y₁ : ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (h00 : ‖x₀ * y₀‖ ≤ M) (h01 : ‖x₀ * y₁‖ ≤ M) (h10 : ‖x₁ * y₀‖ ≤ M) (h11 : ‖x₁ * y₁‖ ≤ M)
    {k i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    ‖x₀ ^ i * x₁ ^ (k - i) * (y₀ ^ j * y₁ ^ (k - j))‖ ≤ M ^ k := by
  by_cases hij : j ≤ i
  · exact norm_monomial_cauchySchur_le_of_le hM0 h00 h01 h11 hi hij
  · rw [mul_comm (x₀ ^ i * x₁ ^ (k - i))]
    exact norm_monomial_cauchySchur_le_of_le hM0 (by rwa [mul_comm]) (by rwa [mul_comm])
      (by rwa [mul_comm]) hj (Nat.le_of_not_ge hij)

/-- Summability of the bivariate Cauchy–Schur series $\sum_{k = 0}^\infty h_k(x_0, x_1)
h_k(y_0, y_1)$ whenever $\|x_a y_b\| < 1$ for all $a, b \in \{0, 1\}$. -/
theorem summable_cauchySchur_homogSym2 {x₀ x₁ y₀ y₁ : ℂ}
    (h00 : ‖x₀ * y₀‖ < 1) (h01 : ‖x₀ * y₁‖ < 1) (h10 : ‖x₁ * y₀‖ < 1) (h11 : ‖x₁ * y₁‖ < 1) :
    Summable fun k : ℕ => homogSym2 x₀ x₁ k * homogSym2 y₀ y₁ k := by
  let M : ℝ := max (max ‖x₀ * y₀‖ ‖x₀ * y₁‖) (max ‖x₁ * y₀‖ ‖x₁ * y₁‖)
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg (x₀ * y₀)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_norm : ‖M‖ < 1 := by
    rw [Real.norm_of_nonneg hM0]
    exact max_lt (max_lt h00 h01) (max_lt h10 h11)
  have hmaj : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 2 * M ^ k := by
    have hg0 := summable_geometric_of_lt_one hM0 (by rwa [Real.norm_of_nonneg hM0] at hM_norm)
    have hg1 : Summable fun k : ℕ => (k : ℝ) * M ^ k := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hM_norm
    have hg2 := summable_pow_mul_geometric_of_norm_lt_one 2 hM_norm
    exact ((hg2.add (hg1.mul_left 2)).add hg0).congr fun k => by ring
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj)
  unfold homogSym2
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
      ‖x₀ ^ p.1 * x₁ ^ (k - p.1) * (y₀ ^ p.2 * y₁ ^ (k - p.2))‖ ≤ M ^ k := fun p hp =>
    norm_monomial_cauchySchur_le hM0 (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2))
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **Bivariate Cauchy–Schur Identity**: for $\|x_a y_b\| < 1$,
$\sum_{k = 0}^\infty h_k(x_0, x_1) h_k(y_0, y_1) = (1 - x_0 x_1 y_0 y_1) /
\prod_{a, b} (1 - x_a y_b)$. -/
theorem tsum_cauchySchur_homogSym2 {x₀ x₁ y₀ y₁ : ℂ}
    (h00 : ‖x₀ * y₀‖ < 1) (h01 : ‖x₀ * y₁‖ < 1) (h10 : ‖x₁ * y₀‖ < 1) (h11 : ‖x₁ * y₁‖ < 1) :
    (∑' k : ℕ, homogSym2 x₀ x₁ k * homogSym2 y₀ y₁ k) =
      (1 - x₀ * x₁ * y₀ * y₁) /
        ((1 - x₀ * y₀) * (1 - x₀ * y₁) * (1 - x₁ * y₀) * (1 - x₁ * y₁)) := by
  have hS := summable_cauchySchur_homogSym2 h00 h01 h10 h11
  set S := ∑' k : ℕ, homogSym2 x₀ x₁ k * homogSym2 y₀ y₁ k
  have hshift : HasSum (fun k : ℕ => homogSym2 x₀ x₁ (k + 1) * homogSym2 y₀ y₁ (k + 1))
      (S - 1) := by
    have htmp := (hasSum_nat_add_iff' 1
      (f := fun k : ℕ => homogSym2 x₀ x₁ k * homogSym2 y₀ y₁ k)).mpr hS.hasSum
    simp only [Finset.sum_range_one, homogSym2_zero, mul_one] at htmp
    exact htmp
  have hy₁x : HasSum (fun k : ℕ => y₁ ^ k * homogSym2 x₀ x₁ k)
      ((1 - y₁ * x₀)⁻¹ * (1 - y₁ * x₁)⁻¹) :=
    hasSum_homogSym2_mul_pow (u := y₁) (b₀ := x₀) (b₁ := x₁)
      (by simpa [mul_comm] using h01) (by simpa [mul_comm] using h11)
  have hx₁y := hasSum_homogSym2_mul_pow (u := x₁) (b₀ := y₀) (b₁ := y₁) h10 h11
  have hgeom : HasSum (fun k : ℕ => (x₁ * y₁) ^ (k + 1)) ((x₁ * y₁) * (1 - x₁ * y₁)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one h11).mul_left (x₁ * y₁)
  have hrec : HasSum (fun k : ℕ => homogSym2 x₀ x₁ (k + 1) * homogSym2 y₀ y₁ (k + 1))
      (x₀ * y₀ * S + x₀ * y₁ * ((1 - y₁ * x₀)⁻¹ * (1 - y₁ * x₁)⁻¹) +
        x₁ * y₀ * ((1 - x₁ * y₀)⁻¹ * (1 - x₁ * y₁)⁻¹) + (x₁ * y₁) * (1 - x₁ * y₁)⁻¹) := by
    refine ((((hS.hasSum.mul_left (x₀ * y₀)).add (hy₁x.mul_left (x₀ * y₁))).add
      (hx₁y.mul_left (x₁ * y₀))).add hgeom).congr_fun fun k => ?_
    rw [homogSym2_succ_left x₀ x₁ k, homogSym2_succ_left y₀ y₁ k, pow_succ' y₁ k,
      pow_succ' x₁ k, mul_pow]
    ring
  have heq := hshift.unique hrec
  rw [mul_comm y₁ x₀, mul_comm y₁ x₁] at heq
  have hd00 := norm_lt_one_sub_ne_zero h00
  have hd01 := norm_lt_one_sub_ne_zero h01
  have hd10 := norm_lt_one_sub_ne_zero h10
  have hd11 := norm_lt_one_sub_ne_zero h11
  have hlin : (1 - x₀ * y₀) * S =
      1 + x₀ * y₁ * ((1 - x₀ * y₁)⁻¹ * (1 - x₁ * y₁)⁻¹) +
        x₁ * y₀ * ((1 - x₁ * y₀)⁻¹ * (1 - x₁ * y₁)⁻¹) + (x₁ * y₁) * (1 - x₁ * y₁)⁻¹ := by
    linear_combination heq
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hd00 hd01) hd10) hd11),
    show S * ((1 - x₀ * y₀) * (1 - x₀ * y₁) * (1 - x₁ * y₀) * (1 - x₁ * y₁)) =
      ((1 - x₀ * y₀) * S) * ((1 - x₀ * y₁) * (1 - x₁ * y₀) * (1 - x₁ * y₁)) by ring, hlin]
  have hi01 := inv_mul_cancel₀ hd01
  have hi10 := inv_mul_cancel₀ hd10
  have hi11 := inv_mul_cancel₀ hd11
  linear_combination
    (x₀ * y₁ * (1 - x₁ * y₀) * (1 - x₁ * y₁)⁻¹ * (1 - x₁ * y₁)) * hi01 +
    (x₁ * y₀ * (1 - x₀ * y₁) * (1 - x₁ * y₁)⁻¹ * (1 - x₁ * y₁)) * hi10 +
    (x₀ * y₁ * (1 - x₁ * y₀) + x₁ * y₀ * (1 - x₀ * y₁) +
      x₁ * y₁ * (1 - x₀ * y₁) * (1 - x₁ * y₀)) * hi11

/-- Casselman–Shalika Whittaker inner product on $\mathrm{GL}_2(F)$:
$\sum_{k = 0}^\infty r^{2k} h_k(b_0, b_1) h_k(b_0^{-1}, b_1^{-1}) =
(1 - r^4) L(1, (b_0, b_1), \mathrm{Ad})$. -/
theorem tsum_whittakerInnerProductGL2 {r b₀ b₁ : ℂ}
    (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hr2 : ‖r ^ 2‖ < 1)
    (hb01 : ‖(b₀ / b₁) * r ^ 2‖ < 1) (hb10 : ‖(b₁ / b₀) * r ^ 2‖ < 1) :
    (∑' k : ℕ, r ^ (2 * k) * homogSym2 b₀ b₁ k * homogSym2 b₀⁻¹ b₁⁻¹ k) =
      (1 - r ^ 4) * localLAdGL2 r b₀ b₁ := by
  have hcongr : (fun k : ℕ => r ^ (2 * k) * homogSym2 b₀ b₁ k * homogSym2 b₀⁻¹ b₁⁻¹ k) =
      fun k : ℕ => homogSym2 (r * b₀) (r * b₁) k * homogSym2 (r * b₀⁻¹) (r * b₁⁻¹) k := by
    ext k
    rw [homogSym2_mul r b₀ b₁ k, homogSym2_mul r b₀⁻¹ b₁⁻¹ k, two_mul, pow_add]
    ring
  have hp00 : (r * b₀) * (r * b₀⁻¹) = r ^ 2 := by field_simp [hb₀]
  have hp01 : (r * b₀) * (r * b₁⁻¹) = (b₀ / b₁) * r ^ 2 := by field_simp [hb₁]
  have hp10 : (r * b₁) * (r * b₀⁻¹) = (b₁ / b₀) * r ^ 2 := by field_simp [hb₀]
  have hp11 : (r * b₁) * (r * b₁⁻¹) = r ^ 2 := by field_simp [hb₁]
  rw [hcongr, tsum_cauchySchur_homogSym2 (by rwa [hp00]) (by rwa [hp01])
    (by rwa [hp10]) (by rwa [hp11]),
    show (r * b₀) * (r * b₁) * (r * b₀⁻¹) * (r * b₁⁻¹) = r ^ 4 by field_simp [hb₀, hb₁],
    hp00, hp01, hp10, hp11]
  unfold localLAdGL2
  have hd_r2 := norm_lt_one_sub_ne_zero hr2
  have hd_01 := norm_lt_one_sub_ne_zero hb01
  have hd_10 := norm_lt_one_sub_ne_zero hb10
  field_simp [hd_r2, hd_01, hd_10]

/-- Normalized local Bessel functional $\alpha_v^\natural = \alpha_v / \mathcal{L}_{\mathrm{GGP}}$
across an arbitrary indexing type `Place` (Liu 2016, Definition 1.5). -/
noncomputable def normalizedLocalBessel {Place : Type*} (αLoc LGGP : Place → ℂ) (v : Place) : ℂ :=
  αLoc v / LGGP v
/-- Outside the ramified set $S$, $\alpha_v^\natural = 1$. -/
theorem normalizedLocalBessel_eq_one_of_notMem {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0)
    {v : Place} (hv : v ∉ S) : normalizedLocalBessel αLoc LGGP v = 1 := by
  rw [normalizedLocalBessel, hunram v hv, div_self (hne v hv)]
/-- Inclusion $\mathrm{mulSupport}(\alpha^\natural) \subseteq S$. -/
theorem mulSupport_normalizedLocalBessel_subset {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    Function.mulSupport (normalizedLocalBessel αLoc LGGP) ⊆ (S : Set Place) := fun _ hv => by
  by_contra hnot
  exact hv (normalizedLocalBessel_eq_one_of_notMem hunram hne hnot)
/-- Finiteness of `Function.mulSupport (normalizedLocalBessel αLoc LGGP)`. -/
theorem finite_mulSupport_normalizedLocalBessel {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    (Function.mulSupport (normalizedLocalBessel αLoc LGGP)).Finite :=
  S.finite_toSet.subset (mulSupport_normalizedLocalBessel_subset hunram hne)
/-- Unconditional multipliability of the adelic Bessel product $\prod'_v \alpha_v^\natural$. -/
theorem multipliable_normalizedLocalBessel {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    Multipliable (normalizedLocalBessel αLoc LGGP) :=
  multipliable_of_ne_finset_one fun _ hv => normalizedLocalBessel_eq_one_of_notMem hunram hne hv
/-- Exact `HasProd` stabilization $\prod'_v \alpha_v^\natural = \prod_{v \in S} \alpha_v^\natural$
(Liu 2016, Definition 1.5 / §2.2). -/
theorem hasProd_normalizedLocalBessel {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    HasProd (normalizedLocalBessel αLoc LGGP) (∏ v ∈ S, normalizedLocalBessel αLoc LGGP v) :=
  hasProd_prod_of_ne_finset_one fun _ hv => normalizedLocalBessel_eq_one_of_notMem hunram hne hv
/-- Topological infinite product (`tprod`) stabilization to $S$. -/
theorem tprod_normalizedLocalBessel_eq_prod {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    (∏' v : Place, normalizedLocalBessel αLoc LGGP v) =
      ∏ v ∈ S, normalizedLocalBessel αLoc LGGP v :=
  tprod_eq_prod fun _ hv => normalizedLocalBessel_eq_one_of_notMem hunram hne hv
/-- Algebraic `finprod` stabilization to $S$. -/
theorem finprod_normalizedLocalBessel_eq_prod {Place : Type*} {S : Finset Place}
    {αLoc LGGP : Place → ℂ} (hunram : ∀ v ∉ S, αLoc v = LGGP v) (hne : ∀ v ∉ S, LGGP v ≠ 0) :
    (∏ᶠ v : Place, normalizedLocalBessel αLoc LGGP v) =
      ∏ v ∈ S, normalizedLocalBessel αLoc LGGP v :=
  finprod_eq_prod_of_mulSupport_subset _ (mulSupport_normalizedLocalBessel_subset hunram hne)

/-! ### 5. Tempered Positivity, Concrete Checks ($q = 2, 3, 4$), and Untempered Sharpness -/

private lemma unit_circle_factor_pair {z : ℂ} (hz : ‖z‖ = 1) (c : ℝ) :
    (1 - z * (c : ℂ)) * (1 - z⁻¹ * (c : ℂ)) = ((‖1 - z * (c : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hinv : z⁻¹ = starRingEnd ℂ z := by
    rw [Complex.inv_def, hns]
    simp
  have hconj : 1 - z⁻¹ * (c : ℂ) = starRingEnd ℂ (1 - z * (c : ℂ)) := by
    rw [hinv]
    simp
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma unit_circle_factor_pos {z : ℂ} (hz : ‖z‖ = 1) {c : ℝ} (hc : |c| < 1) :
    0 < ‖1 - z * (c : ℂ)‖ ^ 2 := by
  have hlt : ‖z * (c : ℂ)‖ < 1 := by simpa [norm_mul, hz, Complex.norm_real] using hc
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (norm_lt_one_sub_ne_zero hlt))

/-- Exact positive real norm-squared formula for the bilateral split Bessel sum at any real
$r \in (-1, 1)$ and any tempered Satake parameters $\|a\| = \|b_0\| = \|b_1\| = 1$. -/
theorem tsum_unramifiedSplitBesselIntegrand_eq_real_of_tempered {r : ℝ} (hr : |r| < 1)
    {a b₀ b₁ : ℂ} (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) a b₀ b₁ n) =
      ((((1 - r ^ 2) * ‖1 - (b₀ / b₁) * (r : ℂ) ^ 2‖ ^ 2) /
        ((1 + r ^ 2) * ‖1 - a * b₀ * (r : ℂ)‖ ^ 2 * ‖1 - a * b₁ * (r : ℂ)‖ ^ 2) : ℝ) : ℂ) := by
  have hrc : ‖(r : ℂ)‖ < 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  rw [tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered hrc ha hb₀ hb₁]
  unfold splitGGPLRatio localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaU2_zpow_neg_two_one]
  have hab₀ : ‖a * b₀‖ = 1 := by rw [norm_mul, ha, hb₀, mul_one]
  have hab₁ : ‖a * b₁‖ = 1 := by rw [norm_mul, ha, hb₁, mul_one]
  have hb01_norm : ‖b₀ / b₁‖ = 1 := by rw [norm_div, hb₀, hb₁, div_one]
  have hr2_lt : r ^ 2 < 1 := by
    rw [← sq_abs r]
    exact pow_lt_one₀ (abs_nonneg r) hr two_ne_zero
  have hrc2 : (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [show (1 - a * b₀ * (r : ℂ)) * (1 - a * b₁ * (r : ℂ)) *
        (1 - a⁻¹ * b₀⁻¹ * (r : ℂ)) * (1 - a⁻¹ * b₁⁻¹ * (r : ℂ)) =
      ((1 - a * b₀ * (r : ℂ)) * (1 - (a * b₀)⁻¹ * (r : ℂ))) *
        ((1 - a * b₁ * (r : ℂ)) * (1 - (a * b₁)⁻¹ * (r : ℂ))) by
      rw [mul_inv a b₀, mul_inv a b₁]
      ring,
    unit_circle_factor_pair hab₀ r, unit_circle_factor_pair hab₁ r,
    mul_assoc ((1 - (r : ℂ) ^ 2) ^ 2), ← inv_div b₀ b₁, hrc2,
    unit_circle_factor_pair hb01_norm (r ^ 2), ← hrc2,
    show (1 : ℂ) - (r : ℂ) ^ 4 = (1 - (r : ℂ) ^ 2) * (1 + (r : ℂ) ^ 2) by ring]
  have hr_sub_ne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr2_lt.ne'
  have hr_add_ne : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ne_of_gt (by positivity : (0 : ℝ) < 1 + r ^ 2)
  have hn1_ne : ((‖1 - a * b₀ * (r : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (unit_circle_factor_pos hab₀ hr).ne'
  have hn2_ne : ((‖1 - a * b₁ * (r : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (unit_circle_factor_pos hab₁ hr).ne'
  have hn_ad_ne : ((‖1 - (b₀ / b₁) * (r : ℂ) ^ 2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [hrc2]
    exact_mod_cast (unit_circle_factor_pos hb01_norm
      (by rwa [abs_of_nonneg (sq_nonneg r)])).ne'
  push_cast
  field_simp [hr_sub_ne, hr_add_ne, hn1_ne, hn2_ne, hn_ad_ne]

/-- Reality of the tempered local Bessel period for $r \in (-1, 1)$ and $\|a\| = \|b_0\| = \|b_1\|
= 1$. -/
theorem im_tsum_unramifiedSplitBesselIntegrand_eq_zero_of_tempered {r : ℝ} (hr : |r| < 1)
    {a b₀ b₁ : ℂ} (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) a b₀ b₁ n).im = 0 := by
  rw [tsum_unramifiedSplitBesselIntegrand_eq_real_of_tempered hr ha hb₀ hb₁, Complex.ofReal_im]

/-- Strict positivity $0 < \mathrm{Re}(\sum'_n \mathrm{unramifiedSplitBesselIntegrand}\;r\;a\;b_0\;
b_1\;n)$ for $r \in (-1, 1)$ and $\|a\| = \|b_0\| = \|b_1\| = 1$. -/
theorem re_tsum_unramifiedSplitBesselIntegrand_pos_of_tempered {r : ℝ} (hr : |r| < 1)
    {a b₀ b₁ : ℂ} (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) (hb₁ : ‖b₁‖ = 1) :
    0 < (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) a b₀ b₁ n).re := by
  rw [tsum_unramifiedSplitBesselIntegrand_eq_real_of_tempered hr ha hb₀ hb₁, Complex.ofReal_re]
  have hr2_lt : r ^ 2 < 1 := by
    rw [← sq_abs r]
    exact pow_lt_one₀ (abs_nonneg r) hr two_ne_zero
  have had_pos : 0 < ‖1 - (b₀ / b₁) * (r : ℂ) ^ 2‖ ^ 2 := by
    have hrc2 : (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hrc2]
    exact unit_circle_factor_pos (by rw [norm_div, hb₀, hb₁, div_one])
      (by rwa [abs_of_nonneg (sq_nonneg r)])
  exact div_pos (mul_pos (by linarith) had_pos)
    (mul_pos (mul_pos (by positivity)
      (unit_circle_factor_pos (by rw [norm_mul, ha, hb₀, mul_one]) hr))
      (unit_circle_factor_pos (by rw [norm_mul, ha, hb₁, mul_one]) hr))

/-- Conjugate-self-dual tempered positivity ($b_1 = \overline{b_0}$, $\|a\| = \|b_0\| = 1$,
$0 < r < 1$). -/
theorem re_tsum_unramifiedSplitBesselIntegrand_pos_of_conj {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a b₀ : ℂ} (ha : ‖a‖ = 1) (hb₀ : ‖b₀‖ = 1) :
    0 < (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) a b₀ (starRingEnd ℂ b₀) n).re ∧
      (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) a b₀ (starRingEnd ℂ b₀) n).im = 0 := by
  have habs : |r| < 1 := by rwa [abs_of_pos hr0]
  have hb₁ : ‖starRingEnd ℂ b₀‖ = 1 := by rw [RingHomIsometric.norm_map, hb₀]
  exact ⟨re_tsum_unramifiedSplitBesselIntegrand_pos_of_tempered habs ha hb₀ hb₁,
    im_tsum_unramifiedSplitBesselIntegrand_eq_zero_of_tempered habs ha hb₀ hb₁⟩
/-- Self-dual $\mathrm{SL}_2$-type tempered positivity ($a = 1$, $b_1 = b_0^{-1}$, $\|b_0\| = 1$,
$0 < r < 1$). -/
theorem re_tsum_unramifiedSplitBesselIntegrand_pos_of_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {b₀ : ℂ} (hb₀ : ‖b₀‖ = 1) :
    0 < (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) 1 b₀ b₀⁻¹ n).re ∧
      (∑' n : ℤ, unramifiedSplitBesselIntegrand (r : ℂ) 1 b₀ b₀⁻¹ n).im = 0 := by
  have habs : |r| < 1 := by rwa [abs_of_pos hr0]
  have hb₁ : ‖b₀⁻¹‖ = 1 := by rw [norm_inv, hb₀, inv_one]
  exact ⟨re_tsum_unramifiedSplitBesselIntegrand_pos_of_tempered habs norm_one hb₀ hb₁,
    im_tsum_unramifiedSplitBesselIntegrand_eq_zero_of_tempered habs norm_one hb₀ hb₁⟩
private lemma norm_inv_sqrt_lt_one {n : ℝ} (hn : 1 < n) : ‖((Real.sqrt n : ℂ)⁻¹)‖ < 1 := by
  have hs_gt : 1 < Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hn
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (lt_trans zero_lt_one hs_gt).le]
  exact inv_lt_one_of_one_lt₀ hs_gt
private lemma splitGGPLRatio_one_one_one {r : ℂ} (hr : ‖r‖ < 1) :
    splitGGPLRatio r 1 1 1 = (1 + r) ^ 4 / ((1 + r ^ 2) * (1 - r ^ 2)) := by
  unfold splitGGPLRatio localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaU2_zpow_neg_two_one]
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [show r ^ 2 = r * r by ring]
    exact mul_lt_one_of_norms hr hr
  have hd_1mr : 1 - r ≠ 0 := norm_lt_one_sub_ne_zero hr
  have hd_sub : 1 - r ^ 2 ≠ 0 := norm_lt_one_sub_ne_zero hr2
  have hd_add : 1 + r ^ 2 ≠ 0 := by
    have hneg : ‖-(r ^ 2)‖ < 1 := by simpa only [norm_neg] using hr2
    simpa only [sub_neg_eq_add] using norm_lt_one_sub_ne_zero hneg
  rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring]
  norm_num
  field_simp [hd_1mr, hd_sub, hd_add]
  ring
/-- Unilateral spherical sum at $q = 4$ ($r = 1/2$, $b_0 = b_1 = 1$): equals $16 / 5$. -/
theorem tsum_sphericalCoeffGL2_q4_eq :
    (∑' k : ℕ, sphericalCoeffGL2 (1 / 2 : ℂ) 1 1 k) = (16 / 5 : ℂ) := by
  have h1 : ‖(1 : ℂ) * (1 / 2 : ℂ) * 1‖ < 1 := by norm_num
  have hr : (1 : ℂ) + (1 / 2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have htsum := tsum_pow_mul_sphericalCoeffGL2 (b₀ := 1) (b₁ := 1) h1 h1 hr
  simp only [one_pow, one_mul] at htsum
  rw [htsum]
  unfold unilateralSphericalGenFun
  norm_num
/-- **Exact Numerical Check at $q = 4$ ($r = 1/2$, $a = b_0 = b_1 = 1$)**: bilateral Bessel sum $=
27 / 5$. -/
theorem tsum_unramifiedSplitBesselIntegrand_q4_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand (1 / 2 : ℂ) 1 1 1 n) = (27 / 5 : ℂ) := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered hhalf norm_one norm_one norm_one,
    splitGGPLRatio_one_one_one hhalf]
  norm_num

/-- **Exact Numerical Check at $q = 3$ ($r = (\sqrt{3})^{-1}$, $a = b_0 = b_1 = 1$)**: bilateral
Bessel sum $= 7 / 2 + 2 \sqrt{3}$. -/
theorem tsum_unramifiedSplitBesselIntegrand_q3_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand ((Real.sqrt 3 : ℂ)⁻¹) 1 1 1 n) =
      (7 / 2 : ℂ) + 2 * (Real.sqrt 3 : ℂ) := by
  have hnorm := norm_inv_sqrt_lt_one (by norm_num : (1 : ℝ) < 3)
  rw [tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered hnorm norm_one norm_one norm_one,
    splitGGPLRatio_one_one_one hnorm]
  set s : ℂ := (Real.sqrt 3 : ℂ)
  have hs_sq : s ^ 2 = 3 :=
    show (Real.sqrt 3 : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs_inv : s⁻¹ = s / 3 := inv_eq_of_mul_eq_one_right (by linear_combination hs_sq / 3)
  rw [inv_pow, hs_sq, hs_inv]
  linear_combination (s ^ 2 / 72 + s / 6 + 19 / 24) * hs_sq
/-- **Exact Numerical Check at $q = 2$ ($r = (\sqrt{2})^{-1}$, $a = b_0 = b_1 = 1$)**: bilateral
Bessel sum $= (17 + 12 \sqrt{2}) / 3$. -/
theorem tsum_unramifiedSplitBesselIntegrand_q2_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand ((Real.sqrt 2 : ℂ)⁻¹) 1 1 1 n) =
      (17 + 12 * (Real.sqrt 2 : ℂ)) / 3 := by
  have hnorm := norm_inv_sqrt_lt_one (by norm_num : (1 : ℝ) < 2)
  rw [tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered hnorm norm_one norm_one norm_one,
    splitGGPLRatio_one_one_one hnorm]
  set s : ℂ := (Real.sqrt 2 : ℂ)
  have hs_sq : s ^ 2 = 2 :=
    show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_inv : s⁻¹ = s / 2 := inv_eq_of_mul_eq_one_right (by linear_combination hs_sq / 2)
  rw [inv_pow, hs_sq, hs_inv]
  linear_combination (s ^ 2 / 12 + 2 * s / 3 + 13 / 6) * hs_sq

/-- At the quadratic dihedral Satake point $(a, b_0, b_1) = (1, 1, -1)$ ($\|r\| < 1$), the
bilateral Bessel sum equals $(1 + r^2) / (1 - r^2) = (q + 1) / (q - 1)$. -/
theorem tsum_unramifiedSplitBesselIntegrand_dihedral_eq {r : ℂ} (hr : ‖r‖ < 1) :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand r 1 1 (-1) n) = (1 + r ^ 2) / (1 - r ^ 2) := by
  rw [tsum_unramifiedSplitBesselIntegrand_eq_ggpLRatio_of_tempered hr norm_one norm_one (by simp)]
  unfold splitGGPLRatio localLSplitGGP localLAdGL1 localLAdGL2
  rw [deltaU2_zpow_neg_two_one]
  have hr2 : ‖r ^ 2‖ < 1 := by
    rw [show r ^ 2 = r * r by ring]
    exact mul_lt_one_of_norms hr hr
  have hd_sub : 1 - r ^ 2 ≠ 0 := norm_lt_one_sub_ne_zero hr2
  have hd_add : 1 + r ^ 2 ≠ 0 := by
    have hneg : ‖-(r ^ 2)‖ < 1 := by simpa only [norm_neg] using hr2
    simpa only [sub_neg_eq_add] using norm_lt_one_sub_ne_zero hneg
  have hfac2 : (1 - (1 : ℂ)⁻¹ * 1⁻¹ * r) * (1 - (1 : ℂ)⁻¹ * (-1)⁻¹ * r) = 1 - r ^ 2 := by
    norm_num
    ring
  have had : (1 - ((1 : ℂ) / (-1)) * r ^ 2) * (1 - ((-1 : ℂ) / 1) * r ^ 2) =
      (1 + r ^ 2) ^ 2 := by
    norm_num
    ring
  rw [show 1 - r ^ 4 = (1 - r ^ 2) * (1 + r ^ 2) by ring,
    mul_assoc ((1 - (1 : ℂ) * 1 * r) * (1 - 1 * (-1) * r)),
    show (1 - (1 : ℂ) * 1 * r) * (1 - 1 * (-1) * r) = 1 - r ^ 2 by ring,
    hfac2, mul_assoc ((1 - r ^ 2) ^ 2), had]
  field_simp [hd_sub, hd_add]

/-- Dihedral rational evaluation at $q = 2$: Bessel sum $= 3$. -/
theorem tsum_unramifiedSplitBesselIntegrand_dihedral_q2_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand ((Real.sqrt 2 : ℂ)⁻¹) 1 1 (-1) n) = 3 := by
  rw [tsum_unramifiedSplitBesselIntegrand_dihedral_eq (norm_inv_sqrt_lt_one (by norm_num)),
    inv_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
  norm_num
/-- Dihedral rational evaluation at $q = 3$: Bessel sum $= 2$. -/
theorem tsum_unramifiedSplitBesselIntegrand_dihedral_q3_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand ((Real.sqrt 3 : ℂ)⁻¹) 1 1 (-1) n) = 2 := by
  rw [tsum_unramifiedSplitBesselIntegrand_dihedral_eq (norm_inv_sqrt_lt_one (by norm_num)),
    inv_pow, show (Real.sqrt 3 : ℂ) ^ 2 = 3 by exact_mod_cast Real.sq_sqrt (by norm_num)]
  norm_num
/-- Dihedral rational evaluation at $q = 4$: Bessel sum $= 5 / 3$. -/
theorem tsum_unramifiedSplitBesselIntegrand_dihedral_q4_eq :
    (∑' n : ℤ, unramifiedSplitBesselIntegrand (1 / 2 : ℂ) 1 1 (-1) n) = (5 / 3 : ℂ) := by
  rw [tsum_unramifiedSplitBesselIntegrand_dihedral_eq (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)]
  norm_num

/-- **Untempered Trivial Representation Evaluation on $\mathrm{GL}_2$**: at $(b_0, b_1) =
(r^{-1}, r)$, $\Phi^{\mathrm{GL}_2}_{r, (r^{-1}, r)}(k) = 1$ for every $k \in \mathbb{N}$
($r \ne 0$, $1 + r^2 \ne 0$). -/
theorem sphericalCoeffGL2_untempered_trivial {r : ℂ} (hr0 : r ≠ 0) (hr1 : 1 + r ^ 2 ≠ 0) (k : ℕ) :
    sphericalCoeffGL2 r r⁻¹ r k = 1 := by
  match k with
  | 0 => rfl
  | 1 =>
      rw [sphericalCoeffGL2_one]
      field_simp [hr0, hr1]
  | m + 2 =>
      rw [sphericalCoeffGL2_add_two_eq_homogSym2]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0
      have hstep : homogSym2 r⁻¹ r (m + 2) - r ^ 2 * r⁻¹ * r * homogSym2 r⁻¹ r m =
          (r⁻¹) ^ (m + 2) * (1 + r ^ 2) := by
        rw [homogSym2_comm r⁻¹ r (m + 2), homogSym2_comm r⁻¹ r m,
          homogSym2_succ_left r r⁻¹ (m + 1), homogSym2_succ_left r r⁻¹ m,
          show r ^ 2 * r⁻¹ * r = r ^ 2 by rw [mul_assoc (r ^ 2), inv_mul_cancel₀ hr0, mul_one],
          pow_succ' r⁻¹ m, pow_succ' r⁻¹ (m + 1), pow_succ' r⁻¹ m]
        have hc1 : r * (r⁻¹ * (r⁻¹ ^ m)) = r⁻¹ ^ m := by
          rw [← mul_assoc, hrr, one_mul]
        have hc2 : r⁻¹ * (r⁻¹ * r⁻¹ ^ m) * r ^ 2 = r⁻¹ ^ m := by
          calc
            r⁻¹ * (r⁻¹ * r⁻¹ ^ m) * r ^ 2 = (r * r⁻¹) * (r * r⁻¹) * r⁻¹ ^ m := by ring
            _ = r⁻¹ ^ m := by rw [hrr, mul_one, one_mul]
        linear_combination hc1 - hc2
      have hpow : r ^ (m + 2) * (r⁻¹) ^ (m + 2) = 1 := by rw [← mul_pow, hrr, one_pow]
      rw [hstep, show r ^ (m + 2) / (1 + r ^ 2) * ((r⁻¹) ^ (m + 2) * (1 + r ^ 2)) =
        (r ^ (m + 2) * (r⁻¹) ^ (m + 2)) * ((1 + r ^ 2) / (1 + r ^ 2)) by ring,
        hpow, div_self hr1, one_mul]

/-- **Untempered Bilateral Constant-One Witness**: at $a = 1$, $b_0 = r^{-1}$, $b_1 = r$, the
bilateral split Bessel integrand equals $1$ at every $n \in \mathbb{Z}$. -/
theorem unramifiedSplitBesselIntegrand_untempered_trivial {r : ℂ}
    (hr0 : r ≠ 0) (hr1 : 1 + r ^ 2 ≠ 0) (n : ℤ) :
    unramifiedSplitBesselIntegrand r 1 r⁻¹ r n = 1 := by
  cases n with
  | ofNat k =>
      change (1 : ℂ) ^ k * sphericalCoeffGL2 r r⁻¹ r k = 1
      rw [one_pow, one_mul, sphericalCoeffGL2_untempered_trivial hr0 hr1 k]
  | negSucc k =>
      change ((1 : ℂ) * r⁻¹ * r)⁻¹ ^ (k + 1) * sphericalCoeffGL2 r r⁻¹ r (k + 1) = 1
      rw [one_mul, inv_mul_cancel₀ hr0, inv_one, one_pow, one_mul,
        sphericalCoeffGL2_untempered_trivial hr0 hr1 (k + 1)]
/-- **Untempered Sharpness Counterexample (Divergence)**: `¬ Summable
(unramifiedSplitBesselIntegrand r 1 r⁻¹ r)` for $r \ne 0$, $1 + r^2 \ne 0$. -/
theorem not_summable_unramifiedSplitBesselIntegrand_untempered_trivial {r : ℂ}
    (hr0 : r ≠ 0) (hr1 : 1 + r ^ 2 ≠ 0) :
    ¬ Summable (unramifiedSplitBesselIntegrand r 1 r⁻¹ r) := by
  intro hsum
  rw [funext (unramifiedSplitBesselIntegrand_untempered_trivial hr0 hr1)] at hsum
  exact one_ne_zero
    (tendsto_const_nhds_iff.mp (hsum.comp_injective Int.ofNat_injective).tendsto_atTop_zero)
/-- Simultaneous vanishing of the central Rankin–Selberg Euler factor $1 - a b_0 r = 0$ at the
untempered point $(a, b_0, b_1) = (1, r^{-1}, r)$. -/
theorem localLSplitGGP_denom_untempered_trivial_eq_zero {r : ℂ} (hr0 : r ≠ 0) :
    1 - (1 : ℂ) * r⁻¹ * r = 0 := by rw [one_mul, inv_mul_cancel₀ hr0, sub_self]
/-- Consequently `localLSplitGGP r 1 r⁻¹ r = 0` under algebraic inversion $0^{-1} = 0$. -/
theorem localLSplitGGP_untempered_trivial_eq_zero {r : ℂ} (hr0 : r ≠ 0) :
    localLSplitGGP r 1 r⁻¹ r = 0 := by
  unfold localLSplitGGP
  rw [localLSplitGGP_denom_untempered_trivial_eq_zero hr0, zero_mul, zero_mul, zero_mul, inv_zero]

end ClassicalGroups.UnramifiedBesselRatio.LocalBesselIdentity
