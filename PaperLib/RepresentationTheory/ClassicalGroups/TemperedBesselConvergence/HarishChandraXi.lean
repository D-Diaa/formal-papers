module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Harish-Chandra Spherical $\Xi$-Function and Cartan Decay Bounds

This module develops the Harish-Chandra spherical $\Xi_G$-function in both the Archimedean
compact-orbital Iwasawa formulation and the non-Archimedean Macdonald/Cartan shell formulation,
proving exact two-sided polynomial-exponential Cartan decay estimates, unitary defect identities,
dominant submultiplicativity and translation moderation bounds, and the sharp $L^2$-divergence
versus $L^{2 + \varepsilon}$-integrability dichotomy governing local Bessel and Gan-Gross-Prasad
matrix-coefficient integrals:

1. **Archimedean compact-torus $\Xi$-integral**: `archIwasawaBase`, `archXiKernel`, and
   `archRankOneXi`, proving half-angle convexity, continuity, normalization at $0$, Weyl evenness,
   Poisson-Weierstrass unit $L^2$-norm, the Hilbert-space unitary defect identity, strict `< 1`
   off $0$, and $\exp(-\lvert t\rvert / 2) \le \Xi_{\mathbb{R}}(t) \le (1 + \lvert t\rvert)
   \exp(-\lvert t\rvert / 2)$.
2. **Non-Archimedean Macdonald/Harish-Chandra $\Xi_q$-function**: `padicRankOneXi` for $q > 1$,
   proving normalization, Weyl symmetry, strict radial decrease via the $(q^{1/2} - 1)^2$
   factorization, two-sided Cartan bounds, and rational evaluations at $q = 2, 3$.
3. **Higher-rank Cartan envelopes and tensor $\Xi_q$-functions**: `HarishChandraXiEnvelope` and
   `multirankPadicXi`, proving rank-$1$ specialization, product and $\ell^1$-polynomial two-sided
   bounds, dominant submultiplicativity, translation moderation, and canonical envelopes
   `multirankPadicXiEnvelope` and `padicRankOneXiEnvelope`.
4. **Cartan shell volumes, doubling, and $L^2$ vs $L^{2 + \varepsilon}$ sharpness**:
   `padicCartanShellVol` and `padicCartanBallVol`, proving closed-form Bruhat-Tits ball volume and
   doubling, exact exponential cancellation in $V_q(n)\Xi_q(n)^2$, $L^2$-divergence,
   $L^{2 + \varepsilon}$-summability for $\varepsilon > 0$, and tempered GGP/Bessel shell
   summability under positive weight excess.

## Main declarations

* **Archimedean kernel and $\Xi$-integral**: `archIwasawaBase`, `archIwasawaBase_def`,
  `archIwasawaBase_eq_exp_combination`, `archIwasawaBase_zero_left`, `archIwasawaBase_zero_right`,
  `archIwasawaBase_pi_sub`, `exp_neg_abs_le_archIwasawaBase`, `archIwasawaBase_le_exp_abs`,
  `archIwasawaBase_pos`, `continuous_archIwasawaBase`, `archXiKernel`, `archXiKernel_def`,
  `archXiKernel_pos`, `archXiKernel_sq`, `archXiKernel_zero_left`, `archXiKernel_zero_right`,
  `archXiKernel_pi_sub`, `exp_neg_abs_div_two_le_archXiKernel`, `archXiKernel_le_exp_abs_div_two`,
  `continuous_archXiKernel`, `intervalIntegrable_archXiKernel`, `archRankOneXi`,
  `archRankOneXi_def`, `continuous_archRankOneXi`, `archRankOneXi_zero`, `archRankOneXi_neg`,
  `archRankOneXi_abs`, `exp_neg_abs_div_two_le_archRankOneXi`, `archRankOneXi_pos`,
  `integral_inv_archIwasawaBase`, `integral_archXiKernel_sq`,
  `one_sub_archRankOneXi_eq_integral_sq`, `archRankOneXi_le_one`,
  `archRankOneXi_lt_one_of_ne_zero`, `archRankOneXi_eq_one_iff`,
  `archRankOneXi_le_one_add_abs_mul_exp`, `archRankOneXi_two_sided_bounds`.
* **Non-Archimedean rank-$1$ $\Xi_q$-function**: `padicRankOneXi`, `padicRankOneXi_def`,
  `padicRankOneXi_eq_one_add`, `padicRankOneXi_zero`, `padicRankOneXi_neg`, `padicRankOneXi_abs`,
  `padicRankOneXi_pos`, `padicRankOneXi_nat_succ_lt`, `padicRankOneXi_antitone_nat`,
  `padicRankOneXi_le_of_abs_le`, `padicRankOneXi_le_one`, `padicRankOneXi_lt_one_of_ne_zero`,
  `padicRankOneXi_eq_one_iff`, `rpow_neg_abs_div_two_le_padicRankOneXi`,
  `padicRankOneXi_le_one_add_abs_mul_rpow`, `padicRankOneXi_two_sided_bounds`,
  `padicRankOneXi_two_zero`, `padicRankOneXi_two_two`, `padicRankOneXi_three_zero`,
  `padicRankOneXi_three_two`, `padicRankOneXi_three_four`.
* **Higher-rank Cartan envelope**: `HarishChandraXiEnvelope`,
  `HarishChandraXiEnvelope.two_sided_bounds`, `multirankPadicXi`, `multirankPadicXi_def`,
  `multirankPadicXi_eq_rpow_mul_prod`, `multirankPadicXi_zero`, `multirankPadicXi_neg`,
  `multirankPadicXi_pos`, `multirankPadicXi_rank_one_eq_padicRankOneXi`,
  `rpow_neg_sum_le_multirankPadicXi`, `multirankPadicXi_le_prod_one_add_mul_rpow`,
  `multirankPadicXi_le_pow_one_add_sum_mul_rpow`, `multirankPadicXi_two_sided_bounds`,
  `multirankPadicXi_add_le_mul_of_nonneg`, `multirankPadicXi_add_le_moderation`,
  `multirankPadicXiEnvelope`, `padicRankOneXiEnvelope`.
* **Cartan shells and $L^2$ sharpness**: `padicCartanShellVol`, `padicCartanShellVol_zero`,
  `padicCartanShellVol_succ`, `padicCartanShellVol_pos`, `padicCartanShellVol_le_const_mul_pow`,
  `padicCartanBallVol`, `padicCartanBallVol_zero`, `padicCartanBallVol_mul_sub_one`,
  `padicCartanBallVol_closed_form`, `padicCartanBallVol_pos`, `padicCartanBallVol_doubling`,
  `padicCartanShellVol_mul_xi_sq_succ`, `quadratic_lower_bound_padicCartanShellVol_mul_xi_sq`,
  `quadratic_upper_bound_padicCartanShellVol_mul_xi_sq`,
  `tendsto_sum_padicCartanShellVol_mul_xi_sq_atTop`,
  `not_summable_padicCartanShellVol_mul_xi_sq`, `summable_one_add_rpow_mul_geometric`,
  `summable_padicCartanShellVol_mul_xi_rpow_two_add`, `summable_ggp_bessel_shell_product`.

## Source correspondence

* Companion TeX outline `HarishChandraXi.tex` (`\label{sec:harish-chandra-xi}`):
  `\label{def:hc-xi-arch-integral}`, `\label{lem:hc-xi-arch-kernel-sandwich}`,
  `\label{thm:hc-xi-arch-unit-l2}`, `\label{thm:hc-xi-arch-decay}`,
  `\label{def:hc-xi-padic-rank-one}`, `\label{thm:hc-xi-padic-rank-one-bounds}`,
  `\label{prop:hc-xi-padic-evaluations}`, `\label{def:hc-xi-multirank-envelope}`,
  `\label{thm:hc-xi-multirank-bounds}`, `\label{def:hc-xi-cartan-shell-vol}`,
  `\label{thm:hc-xi-kunze-stein-sharpness}`.

## References

* Harish-Chandra, *Spherical functions on a semisimple Lie group, I*, Amer. J. Math. **80** (1958).
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Ramanujan Institute, 1971.
* W. Casselman, *The unramified principal series of $\mathfrak{p}$-adic groups. I*, Compos. Math.
  **40** (1980), 387-406.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, §4.5.
* R. N. Harris, *The refined Gross-Prasad conjecture for unitary groups*, IMRN **2014**, 303-389.
* Y. Liu, *Refined global Gan-Gross-Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  **717** (2016), 133-194, §2.1, Lemma 2.2.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology

namespace ClassicalGroups.TemperedBesselConvergence.HarishChandraXi

/-! ### 1. Archimedean Iwasawa Base and Compact-Orbital Kernel -/

/-- Rank-$1$ Archimedean Iwasawa radial base (`\label{def:hc-xi-arch-integral}`). -/
noncomputable def archIwasawaBase (t θ : ℝ) : ℝ := Real.cosh t + Real.sinh t * Real.cos θ

/-- Definitional unfolding of `archIwasawaBase`. -/
theorem archIwasawaBase_def (t θ : ℝ) :
    archIwasawaBase t θ = Real.cosh t + Real.sinh t * Real.cos θ := rfl

/-- Half-angle convex-combination identity (`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem archIwasawaBase_eq_exp_combination (t θ : ℝ) :
    archIwasawaBase t θ =
      Real.exp t * Real.cos (θ / 2) ^ 2 + Real.exp (-t) * Real.sin (θ / 2) ^ 2 := by
  rw [archIwasawaBase_def, Real.cosh_eq, Real.sinh_eq]
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have htwo : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [htwo]
    exact Real.cos_two_mul (θ / 2)
  have hsin : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos, hsin]
  ring

/-- At $t = 0$, the Iwasawa radial base is identically $1$. -/
@[simp] theorem archIwasawaBase_zero_left (θ : ℝ) : archIwasawaBase 0 θ = 1 := by
  simp [archIwasawaBase]

/-- At $\theta = 0$, the Iwasawa radial base evaluates to $e^t$. -/
@[simp] theorem archIwasawaBase_zero_right (t : ℝ) : archIwasawaBase t 0 = Real.exp t := by
  rw [archIwasawaBase_eq_exp_combination]
  simp

/-- Reflecting $\theta \mapsto \pi - \theta$ intertwines `archIwasawaBase` with $t \mapsto -t$. -/
theorem archIwasawaBase_pi_sub (t θ : ℝ) :
    archIwasawaBase t (Real.pi - θ) = archIwasawaBase (-t) θ := by
  rw [archIwasawaBase_def, archIwasawaBase_def, Real.cos_pi_sub, Real.cosh_neg, Real.sinh_neg]
  ring

/-- Uniform lower bound $\exp(-\lvert t\rvert) \le \cosh t + \sinh t \cos \theta$
(`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem exp_neg_abs_le_archIwasawaBase (t θ : ℝ) : Real.exp (-|t|) ≤ archIwasawaBase t θ := by
  rw [archIwasawaBase_eq_exp_combination]
  have hsc : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hle1 : Real.exp (-|t|) ≤ Real.exp t := Real.exp_le_exp.mpr (neg_abs_le t)
  have hle2 : Real.exp (-|t|) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [le_abs_self t])
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hle1 (sq_nonneg (Real.cos (θ / 2))))
    (mul_le_mul_of_nonneg_right hle2 (sq_nonneg (Real.sin (θ / 2))))
  rwa [← mul_add, hsc, mul_one] at hsum

/-- Uniform upper bound $\cosh t + \sinh t \cos \theta \le \exp(\lvert t\rvert)$
(`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem archIwasawaBase_le_exp_abs (t θ : ℝ) : archIwasawaBase t θ ≤ Real.exp |t| := by
  rw [archIwasawaBase_eq_exp_combination]
  have hsc : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hle1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have hle2 : Real.exp (-t) ≤ Real.exp |t| := Real.exp_le_exp.mpr (neg_le_abs t)
  have hsum := add_le_add (mul_le_mul_of_nonneg_right hle1 (sq_nonneg (Real.cos (θ / 2))))
    (mul_le_mul_of_nonneg_right hle2 (sq_nonneg (Real.sin (θ / 2))))
  rwa [← mul_add, hsc, mul_one] at hsum

/-- Strict positivity of `archIwasawaBase` (`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem archIwasawaBase_pos (t θ : ℝ) : 0 < archIwasawaBase t θ :=
  lt_of_lt_of_le (Real.exp_pos (-|t|)) (exp_neg_abs_le_archIwasawaBase t θ)

/-- Joint continuity of `(t, θ) ↦ archIwasawaBase t θ` on `ℝ × ℝ`. -/
theorem continuous_archIwasawaBase : Continuous (fun p : ℝ × ℝ => archIwasawaBase p.1 p.2) := by
  change Continuous (fun p : ℝ × ℝ => Real.cosh p.1 + Real.sinh p.1 * Real.cos p.2)
  exact (Real.continuous_cosh.comp continuous_fst).add
    ((Real.continuous_sinh.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd))

/-- Rank-$1$ Archimedean Iwasawa spherical kernel (`\label{def:hc-xi-arch-integral}`). -/
noncomputable def archXiKernel (t θ : ℝ) : ℝ :=
  (Real.cosh t + Real.sinh t * Real.cos θ) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `archXiKernel`. -/
theorem archXiKernel_def (t θ : ℝ) :
    archXiKernel t θ = (Real.cosh t + Real.sinh t * Real.cos θ) ^ (-(1 / 2 : ℝ)) := rfl

/-- Strict positivity of `archXiKernel t θ` on `ℝ × ℝ`. -/
theorem archXiKernel_pos (t θ : ℝ) : 0 < archXiKernel t θ :=
  Real.rpow_pos_of_pos (archIwasawaBase_pos t θ) (-(1 / 2 : ℝ))

/-- Squaring `archXiKernel t θ` recovers $(\cosh t + \sinh t \cos \theta)^{-1}$. -/
theorem archXiKernel_sq (t θ : ℝ) : archXiKernel t θ ^ 2 = (archIwasawaBase t θ)⁻¹ := by
  have hpos : 0 < archIwasawaBase t θ := archIwasawaBase_pos t θ
  change ((archIwasawaBase t θ) ^ (-(1 / 2 : ℝ))) ^ 2 = (archIwasawaBase t θ)⁻¹
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hpos)]
  have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]

/-- At $t = 0$, the spherical kernel is identically $1$. -/
@[simp] theorem archXiKernel_zero_left (θ : ℝ) : archXiKernel 0 θ = 1 := by
  change (archIwasawaBase 0 θ) ^ (-(1 / 2 : ℝ)) = 1
  rw [archIwasawaBase_zero_left, Real.one_rpow]

/-- At $\theta = 0$, the spherical kernel evaluates to $\exp(-t / 2)$. -/
@[simp] theorem archXiKernel_zero_right (t : ℝ) : archXiKernel t 0 = Real.exp (-t / 2) := by
  change (archIwasawaBase t 0) ^ (-(1 / 2 : ℝ)) = Real.exp (-t / 2)
  rw [archIwasawaBase_zero_right, ← Real.exp_mul]
  ring_nf

/-- Reflection identity `archXiKernel t (π - θ) = archXiKernel (-t) θ`. -/
theorem archXiKernel_pi_sub (t θ : ℝ) : archXiKernel t (Real.pi - θ) = archXiKernel (-t) θ :=
  congrArg (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (archIwasawaBase_pi_sub t θ)

/-- Pointwise lower bound $\exp(-\lvert t\rvert / 2) \le \mathrm{archXiKernel}(t, \theta)$. -/
theorem exp_neg_abs_div_two_le_archXiKernel (t θ : ℝ) :
    Real.exp (-|t| / 2) ≤ archXiKernel t θ := by
  have hpos : 0 < archIwasawaBase t θ := archIwasawaBase_pos t θ
  have hrpow : (Real.exp |t|) ^ (-(1 / 2 : ℝ)) ≤ (archIwasawaBase t θ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt (Real.exp_pos |t|)), Real.rpow_neg (le_of_lt hpos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_le_rpow (le_of_lt hpos) (archIwasawaBase_le_exp_abs t θ) (by norm_num))
  have hexp : (Real.exp |t|) ^ (-(1 / 2 : ℝ)) = Real.exp (-|t| / 2) := by
    rw [← Real.exp_mul]
    ring_nf
  rwa [← hexp]

/-- Pointwise upper bound $\mathrm{archXiKernel}(t, \theta) \le \exp(\lvert t\rvert / 2)$. -/
theorem archXiKernel_le_exp_abs_div_two (t θ : ℝ) : archXiKernel t θ ≤ Real.exp (|t| / 2) := by
  have hepos : 0 < Real.exp (-|t|) := Real.exp_pos (-|t|)
  have hrpow : (archIwasawaBase t θ) ^ (-(1 / 2 : ℝ)) ≤ (Real.exp (-|t|)) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (le_of_lt (archIwasawaBase_pos t θ)), Real.rpow_neg (le_of_lt hepos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hepos _)
      (Real.rpow_le_rpow (le_of_lt hepos) (exp_neg_abs_le_archIwasawaBase t θ) (by norm_num))
  have hexp : (Real.exp (-|t|)) ^ (-(1 / 2 : ℝ)) = Real.exp (|t| / 2) := by
    rw [← Real.exp_mul]
    ring_nf
  rwa [← hexp]

/-- Joint continuity of `(t, θ) ↦ archXiKernel t θ` (`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem continuous_archXiKernel : Continuous (fun p : ℝ × ℝ => archXiKernel p.1 p.2) :=
  Continuous.rpow continuous_archIwasawaBase continuous_const
    (fun p => Or.inl (ne_of_gt (archIwasawaBase_pos p.1 p.2)))

/-- Interval integrability of `archXiKernel t` on every compact interval `[a, b]`. -/
theorem intervalIntegrable_archXiKernel (t a b : ℝ) :
    IntervalIntegrable (archXiKernel t) volume a b :=
  (continuous_archXiKernel.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b

/-! ### 2. Archimedean Rank-1 Harish-Chandra $\Xi$-Function, Unitary Defect, and Decay -/

/-- Normalized rank-$1$ Archimedean Harish-Chandra spherical function
$\Xi_{\mathbb{R}}(t) = \frac{1}{\pi} \int_0^\pi (\cosh t + \sinh t \cos \theta)^{-1/2}\,d\theta$
(`\label{def:hc-xi-arch-integral}`). -/
noncomputable def archRankOneXi (t : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cosh t + Real.sinh t * Real.cos θ) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `archRankOneXi` in terms of `archXiKernel`. -/
theorem archRankOneXi_def (t : ℝ) :
    archRankOneXi t = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, archXiKernel t θ := rfl

/-- Continuity of `archRankOneXi : ℝ → ℝ` (`\label{lem:hc-xi-arch-kernel-sandwich}`). -/
theorem continuous_archRankOneXi : Continuous archRankOneXi :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    continuous_archXiKernel continuous_const)

/-- Normalization `archRankOneXi 0 = 1` (`\label{thm:hc-xi-arch-decay}`). -/
@[simp] theorem archRankOneXi_zero : archRankOneXi 0 = 1 := by
  rw [archRankOneXi_def]
  simp [ne_of_gt Real.pi_pos]

/-- Weyl evenness `archRankOneXi (-t) = archRankOneXi t` (`\label{thm:hc-xi-arch-decay}`). -/
@[simp] theorem archRankOneXi_neg (t : ℝ) : archRankOneXi (-t) = archRankOneXi t := by
  rw [archRankOneXi_def, archRankOneXi_def]
  congr 1
  have hsub : (∫ θ in (0 : ℝ)..Real.pi, archXiKernel (-t) θ) =
      ∫ θ in (0 : ℝ)..Real.pi, archXiKernel t (Real.pi - θ) :=
    intervalIntegral.integral_congr (fun θ _ => (archXiKernel_pi_sub t θ).symm)
  rw [hsub, intervalIntegral.integral_comp_sub_left (archXiKernel t) Real.pi]
  simp

/-- Invariance of `archRankOneXi` under taking absolute value. -/
@[simp] theorem archRankOneXi_abs (t : ℝ) : archRankOneXi |t| = archRankOneXi t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, archRankOneXi_neg]

/-- Exponential lower bound on `archRankOneXi` (`\label{thm:hc-xi-arch-decay}`). -/
theorem exp_neg_abs_div_two_le_archRankOneXi (t : ℝ) :
    Real.exp (-|t| / 2) ≤ archRankOneXi t := by
  rw [archRankOneXi_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmono : (∫ _θ in (0 : ℝ)..Real.pi, Real.exp (-|t| / 2)) ≤
      ∫ θ in (0 : ℝ)..Real.pi, archXiKernel t θ :=
    intervalIntegral.integral_mono_on (le_of_lt hpi) intervalIntegrable_const
      (intervalIntegrable_archXiKernel t 0 Real.pi)
      (fun θ _ => exp_neg_abs_div_two_le_archXiKernel t θ)
  have hconst : (1 / Real.pi) * (∫ _θ in (0 : ℝ)..Real.pi, Real.exp (-|t| / 2)) =
      Real.exp (-|t| / 2) := by simp [ne_of_gt hpi]
  rw [← hconst]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Strict positivity $0 < \Xi_{\mathbb{R}}(t)$ for all $t \in \mathbb{R}$. -/
theorem archRankOneXi_pos (t : ℝ) : 0 < archRankOneXi t :=
  lt_of_lt_of_le (Real.exp_pos (-|t| / 2)) (exp_neg_abs_div_two_le_archRankOneXi t)

/-- Derivative of the Weierstrass-Poisson primitive $2\arctan(e^{-t}\tan(\theta / 2))$ on
$[0, \pi / 2]$. -/
private lemma hasDerivAt_archPoisson (t θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    HasDerivAt (fun x : ℝ => 2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2)))
      (archIwasawaBase t θ)⁻¹ θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_ne : Real.cos (θ / 2) ≠ 0 := ne_of_gt hcos_pos
  have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) θ := by
    simpa using (hasDerivAt_id θ).div_const (2 : ℝ)
  have htan : HasDerivAt (fun x : ℝ => Real.tan (x / 2))
      ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using HasDerivAt.comp θ (Real.hasDerivAt_tan hcos_ne) hlin
  have hmul := htan.const_mul (Real.exp (-t))
  have hcomp : HasDerivAt (fun x : ℝ => Real.arctan (Real.exp (-t) * Real.tan (x / 2)))
      ((1 / (1 + (Real.exp (-t) * Real.tan (θ / 2)) ^ 2)) *
        (Real.exp (-t) * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)))) θ := by
    simpa [Function.comp_def] using
      HasDerivAt.comp θ (Real.hasDerivAt_arctan (Real.exp (-t) * Real.tan (θ / 2))) hmul
  convert hcomp.const_mul 2 using 1
  rw [archIwasawaBase_eq_exp_combination, Real.tan_eq_sin_div_cos, Real.exp_neg]
  have hexp_ne : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  have hbase_ne :
      Real.exp t * Real.cos (θ / 2) ^ 2 + (Real.exp t)⁻¹ * Real.sin (θ / 2) ^ 2 ≠ 0 := by
    have h1 : 0 < Real.exp t * Real.cos (θ / 2) ^ 2 :=
      mul_pos (Real.exp_pos t) (sq_pos_of_pos hcos_pos)
    have h2 : 0 ≤ (Real.exp t)⁻¹ * Real.sin (θ / 2) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (le_of_lt (Real.exp_pos t))) (sq_nonneg _)
    linarith
  field_simp [hcos_ne, hexp_ne, hbase_ne]

/-- Exact Poisson integral on $[0, \pi / 2]$. -/
private lemma integral_inv_archIwasawaBase_half (t : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), (archIwasawaBase t θ)⁻¹) =
      2 * Real.arctan (Real.exp (-t)) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcont : Continuous (fun θ : ℝ => (archIwasawaBase t θ)⁻¹) :=
    (continuous_archIwasawaBase.comp (continuous_const.prodMk continuous_id)).inv₀
      (fun θ => ne_of_gt (archIwasawaBase_pos t θ))
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x : ℝ => 2 * Real.arctan (Real.exp (-t) * Real.tan (x / 2)))
        (archIwasawaBase t θ)⁻¹ θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hpi2] at hθ
    exact hasDerivAt_archPoisson t θ hθ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 (Real.pi / 2))]
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  simp [hdiv]

/-- Exact Poisson-Iwasawa normalization $\int_0^\pi (\cosh t + \sinh t \cos \theta)^{-1}\,d\theta
= \pi$ (`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem integral_inv_archIwasawaBase (t : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, (archIwasawaBase t θ)⁻¹) = Real.pi := by
  have hcont : Continuous (fun θ : ℝ => (archIwasawaBase t θ)⁻¹) :=
    (continuous_archIwasawaBase.comp (continuous_const.prodMk continuous_id)).inv₀
      (fun θ => ne_of_gt (archIwasawaBase_pos t θ))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hupper : (∫ θ in (Real.pi / 2)..Real.pi, (archIwasawaBase t θ)⁻¹) =
      2 * Real.arctan (Real.exp t) := by
    have hrefl : (∫ θ in (Real.pi / 2)..Real.pi, (archIwasawaBase t θ)⁻¹) =
        ∫ θ in (Real.pi / 2)..Real.pi, (archIwasawaBase (-t) (Real.pi - θ))⁻¹ := by
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      show (archIwasawaBase t θ)⁻¹ = (archIwasawaBase (-t) (Real.pi - θ))⁻¹
      rw [archIwasawaBase_pi_sub (-t) θ, neg_neg]
    rw [hrefl, intervalIntegral.integral_comp_sub_left
      (fun u => (archIwasawaBase (-t) u)⁻¹) Real.pi]
    have hsub2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [sub_self Real.pi, hsub2, integral_inv_archIwasawaBase_half (-t), neg_neg]
  rw [integral_inv_archIwasawaBase_half, hupper, Real.exp_neg,
    Real.arctan_inv_of_pos (Real.exp_pos t)]
  ring

/-- Unit $L^2([0, \pi], d\theta / \pi)$-norm of $\theta \mapsto \mathrm{archXiKernel}(t, \theta)$
(`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem integral_archXiKernel_sq (t : ℝ) :
    (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, archXiKernel t θ ^ 2) = 1 := by
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, archXiKernel t θ ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, (archIwasawaBase t θ)⁻¹ :=
    intervalIntegral.integral_congr (fun θ _ => archXiKernel_sq t θ)
  rw [hcongr, integral_inv_archIwasawaBase, one_div_mul_cancel (ne_of_gt Real.pi_pos)]

/-- Exact Hilbert-space unitary defect identity
$1 - \Xi_{\mathbb{R}}(t) = \frac{1}{2\pi} \int_0^\pi
(\mathrm{archXiKernel}(t, \theta) - 1)^2\,d\theta$ (`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem one_sub_archRankOneXi_eq_integral_sq (t : ℝ) :
    1 - archRankOneXi t =
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, (archXiKernel t θ - 1) ^ 2 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hk : IntervalIntegrable (archXiKernel t) volume 0 Real.pi :=
    intervalIntegrable_archXiKernel t 0 Real.pi
  have hk_cont : Continuous (archXiKernel t) :=
    continuous_archXiKernel.comp (continuous_const.prodMk continuous_id)
  have hk2 : IntervalIntegrable (fun θ => archXiKernel t θ ^ 2) volume 0 Real.pi :=
    (hk_cont.pow 2).intervalIntegrable 0 Real.pi
  have hexpand : (fun θ : ℝ => (archXiKernel t θ - 1) ^ 2) =
      fun θ : ℝ => (archXiKernel t θ ^ 2 - 2 * archXiKernel t θ) + 1 := by
    ext θ
    ring
  rw [hexpand, intervalIntegral.integral_add (hk2.sub (hk.const_mul 2)) intervalIntegrable_const,
    intervalIntegral.integral_sub hk2 (hk.const_mul 2), intervalIntegral.integral_const_mul]
  have hsq : (∫ θ in (0 : ℝ)..Real.pi, archXiKernel t θ ^ 2) = Real.pi := by
    have h1 := integral_archXiKernel_sq t
    field_simp [hpi_ne] at h1
    linarith
  have hconst : (∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ)) = Real.pi := by simp
  rw [hsq, hconst, archRankOneXi_def]
  field_simp [hpi_ne]
  ring

/-- Uniform upper bound $\Xi_{\mathbb{R}}(t) \le 1$ (`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem archRankOneXi_le_one (t : ℝ) : archRankOneXi t ≤ 1 := by
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (archXiKernel t θ - 1) ^ 2 :=
    intervalIntegral.integral_nonneg (le_of_lt Real.pi_pos) (fun _ _ => sq_nonneg _)
  have hprod : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..Real.pi, (archXiKernel t θ - 1) ^ 2 :=
    mul_nonneg (by positivity) hnn
  linarith [one_sub_archRankOneXi_eq_integral_sq t]

/-- Strict inequality $\Xi_{\mathbb{R}}(t) < 1$ for $t \ne 0$ (`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem archRankOneXi_lt_one_of_ne_zero (t : ℝ) (ht : t ≠ 0) : archRankOneXi t < 1 := by
  let g : ℝ → ℝ := fun θ => (archXiKernel t θ - 1) ^ 2
  have hg_cont : Continuous g :=
    ((continuous_archXiKernel.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).pow 2
  have hg0_pos : 0 < g 0 := by
    have hexp_ne : Real.exp (-t / 2) ≠ 1 := by
      intro heq
      rw [← Real.exp_zero] at heq
      have harg := Real.exp_injective heq
      exact ht (by linarith)
    have hsub_ne : archXiKernel t 0 - 1 ≠ 0 := by
      rw [archXiKernel_zero_right]
      exact sub_ne_zero.mpr hexp_ne
    exact sq_pos_of_ne_zero hsub_ne
  rcases Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const hg_cont).mem_nhds (half_lt_self hg0_pos)) with
    ⟨r, hr_pos, hr_sub⟩
  let δ : ℝ := min (r / 2) Real.pi
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) Real.pi_pos
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      (∫ θ in (0 : ℝ)..δ, g θ) + (∫ θ in δ..Real.pi, g θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 δ) (hg_cont.intervalIntegrable δ Real.pi)).symm
  have htail : 0 ≤ ∫ θ in δ..Real.pi, g θ :=
    intervalIntegral.integral_nonneg (min_le_right _ _) (fun _ _ => sq_nonneg _)
  have hhead : δ * (g 0 / 2) ≤ ∫ θ in (0 : ℝ)..δ, g θ := by
    have hconst : (∫ _θ in (0 : ℝ)..δ, g 0 / 2) = δ * (g 0 / 2) := by
      simp
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (le_of_lt hδ_pos)
      intervalIntegrable_const (hg_cont.intervalIntegrable 0 δ) (fun θ hθ => ?_)
    refine le_of_lt (hr_sub ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
    linarith [hθ.2, min_le_left (r / 2) Real.pi]
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, g θ := by
    linarith [hsplit, htail, hhead, mul_pos hδ_pos (half_pos hg0_pos)]
  have hsub_pos : 0 < 1 - archRankOneXi t := by
    rw [one_sub_archRankOneXi_eq_integral_sq t]
    exact mul_pos (by positivity) hint_pos
  linarith

/-- Characterization $\Xi_{\mathbb{R}}(t) = 1 \iff t = 0$ (`\label{thm:hc-xi-arch-unit-l2}`). -/
theorem archRankOneXi_eq_one_iff (t : ℝ) : archRankOneXi t = 1 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun ht => ht ▸ archRankOneXi_zero⟩
  by_contra ht
  exact ne_of_lt (archRankOneXi_lt_one_of_ne_zero t ht) h

/-- Logarithmic integral $\int_{\pi e^{-t}}^\pi \theta^{-1}\,d\theta = t$ for $t \ge 0$. -/
private lemma integral_inv_pi_mul_exp_neg_to_pi (t : ℝ) (ht : 0 ≤ t) :
    (∫ θ in (Real.pi * Real.exp (-t))..Real.pi, θ⁻¹) = t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < Real.pi * Real.exp (-t) := mul_pos hpi (Real.exp_pos (-t))
  have ha_le : Real.pi * Real.exp (-t) ≤ Real.pi := by
    nlinarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have hderiv : ∀ θ ∈ Set.uIcc (Real.pi * Real.exp (-t)) Real.pi, HasDerivAt Real.log θ⁻¹ θ := by
    intro θ hθ
    rw [Set.uIcc_of_le ha_le] at hθ
    exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha_pos hθ.1))
  have hint : IntervalIntegrable (fun θ : ℝ => θ⁻¹) volume (Real.pi * Real.exp (-t)) Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha_le]
    exact continuousOn_inv₀.mono (fun θ hθ => ne_of_gt (lt_of_lt_of_le ha_pos hθ.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_mul (ne_of_gt hpi) (ne_of_gt (Real.exp_pos (-t))), Real.log_exp]
  ring

/-- Harish-Chandra's exact polynomial-exponential upper bound
$\Xi_{\mathbb{R}}(t) \le (1 + \lvert t\rvert) \exp(-\lvert t\rvert / 2)$
(`\label{thm:hc-xi-arch-decay}`). -/
theorem archRankOneXi_le_one_add_abs_mul_exp (t : ℝ) :
    archRankOneXi t ≤ (1 + |t|) * Real.exp (-|t| / 2) := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → archRankOneXi s ≤ (1 + s) * Real.exp (-s / 2) by
    rw [← archRankOneXi_abs t]
    exact hnonneg |t| (abs_nonneg t)
  intro s hs
  rw [← archRankOneXi_neg s, archRankOneXi_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  let c : ℝ := Real.pi * Real.exp (-s)
  have hc_pos : 0 < c := mul_pos hpi (Real.exp_pos (-s))
  have hc_le_pi : c ≤ Real.pi := by
    dsimp [c]
    nlinarith [Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)]
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi, archXiKernel (-s) θ) =
      (∫ θ in (0 : ℝ)..c, archXiKernel (-s) θ) + (∫ θ in c..Real.pi, archXiKernel (-s) θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_archXiKernel (-s) 0 c)
      (intervalIntegrable_archXiKernel (-s) c Real.pi)).symm
  have hpart1 : (∫ θ in (0 : ℝ)..c, archXiKernel (-s) θ) ≤ Real.pi * Real.exp (-s / 2) := by
    have hmono : (∫ θ in (0 : ℝ)..c, archXiKernel (-s) θ) ≤
        ∫ _θ in (0 : ℝ)..c, Real.exp (s / 2) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hc_pos)
        (intervalIntegrable_archXiKernel (-s) 0 c) intervalIntegrable_const (fun θ _ => ?_)
      have hbound := archXiKernel_le_exp_abs_div_two (-s) θ
      rwa [abs_neg, abs_of_nonneg hs] at hbound
    have hconst : (∫ _θ in (0 : ℝ)..c, Real.exp (s / 2)) = Real.pi * Real.exp (-s / 2) := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, c]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    exact le_trans hmono (le_of_eq hconst)
  have hpart2 : (∫ θ in c..Real.pi, archXiKernel (-s) θ) ≤ Real.pi * s * Real.exp (-s / 2) := by
    let g : ℝ → ℝ := fun θ => Real.pi * Real.exp (-s / 2) * θ⁻¹
    have hg_int : IntervalIntegrable g volume c Real.pi := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul (Real.pi * Real.exp (-s / 2))
      rw [Set.uIcc_of_le hc_le_pi]
      exact continuousOn_inv₀.mono (fun θ hθ => ne_of_gt (lt_of_lt_of_le hc_pos hθ.1))
    have hmono : (∫ θ in c..Real.pi, archXiKernel (-s) θ) ≤ ∫ θ in c..Real.pi, g θ := by
      refine intervalIntegral.integral_mono_on hc_le_pi
        (intervalIntegrable_archXiKernel (-s) c Real.pi) hg_int (fun θ hθ => ?_)
      have hθ_pos : 0 < θ := lt_of_lt_of_le hc_pos hθ.1
      have hjordan : θ / Real.pi ≤ Real.sin (θ / 2) := by
        have hm := Real.mul_le_sin (by positivity : 0 ≤ θ / 2) (by linarith [hθ.2])
        have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
        rwa [heq] at hm
      have hbase_ge : Real.exp s * (θ / Real.pi) ^ 2 ≤ archIwasawaBase (-s) θ := by
        rw [archIwasawaBase_eq_exp_combination, neg_neg]
        have hterm1 : 0 ≤ Real.exp (-s) * Real.cos (θ / 2) ^ 2 :=
          mul_nonneg (le_of_lt (Real.exp_pos (-s))) (sq_nonneg _)
        have hterm2 : Real.exp s * (θ / Real.pi) ^ 2 ≤ Real.exp s * Real.sin (θ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjordan 2)
            (le_of_lt (Real.exp_pos s))
        linarith
      have hlow_pos : 0 < Real.exp s * (θ / Real.pi) ^ 2 :=
        mul_pos (Real.exp_pos s) (sq_pos_of_pos (div_pos hθ_pos hpi))
      have hrpow_le :
          archXiKernel (-s) θ ≤ (Real.exp s * (θ / Real.pi) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        change (archIwasawaBase (-s) θ) ^ (-(1 / 2 : ℝ)) ≤ _
        rw [Real.rpow_neg (le_of_lt (archIwasawaBase_pos (-s) θ)),
          Real.rpow_neg (le_of_lt hlow_pos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlow_pos _)
          (Real.rpow_le_rpow (le_of_lt hlow_pos) hbase_ge (by norm_num))
      have hsimp : (Real.exp s * (θ / Real.pi) ^ 2) ^ (-(1 / 2 : ℝ)) = g θ := by
        rw [Real.mul_rpow (le_of_lt (Real.exp_pos s)) (sq_nonneg _)]
        have he1 : (Real.exp s) ^ (-(1 / 2 : ℝ)) = Real.exp (-s / 2) := by
          rw [← Real.exp_mul]
          ring_nf
        have he2 : ((θ / Real.pi) ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi * θ⁻¹ := by
          rw [← Real.rpow_natCast (θ / Real.pi) 2,
            ← Real.rpow_mul (le_of_lt (div_pos hθ_pos hpi))]
          have hexp : (2 : ℝ) * (-(1 / 2 : ℝ)) = -1 := by norm_num
          simp only [Nat.cast_ofNat, hexp, Real.rpow_neg_one, inv_div]
          ring
        rw [he1, he2]
        dsimp [g]
        ring
      rwa [hsimp] at hrpow_le
    have hg_eval : (∫ θ in c..Real.pi, g θ) = Real.pi * s * Real.exp (-s / 2) := by
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, integral_inv_pi_mul_exp_neg_to_pi s hs]
      ring
    exact le_trans hmono (le_of_eq hg_eval)
  rw [hsplit]
  have hsum : (∫ θ in (0 : ℝ)..c, archXiKernel (-s) θ) +
      (∫ θ in c..Real.pi, archXiKernel (-s) θ) ≤ Real.pi * ((1 + s) * Real.exp (-s / 2)) := by
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    (le_of_eq (by field_simp [ne_of_gt hpi]))

/-- Combined two-sided Harish-Chandra Cartan decay bounds for `archRankOneXi`
(`\label{thm:hc-xi-arch-decay}`). -/
theorem archRankOneXi_two_sided_bounds (t : ℝ) :
    Real.exp (-|t| / 2) ≤ archRankOneXi t ∧
      archRankOneXi t ≤ (1 + |t|) * Real.exp (-|t| / 2) :=
  ⟨exp_neg_abs_div_two_le_archRankOneXi t, archRankOneXi_le_one_add_abs_mul_exp t⟩

/-! ### 3. Non-Archimedean Rank-1 Macdonald / Harish-Chandra $\Xi_q$-Function -/

/-- Exact non-Archimedean rank-$1$ Harish-Chandra spherical function
$\Xi_q(n) = q^{-\lvert n\rvert / 2} \frac{\lvert n\rvert (q - 1) + (q + 1)}{q + 1}$
(`\label{def:hc-xi-padic-rank-one}`). -/
noncomputable def padicRankOneXi (q : ℝ) (n : ℤ) : ℝ :=
  q ^ (-(|n| : ℝ) / 2) * (((|n| : ℝ) * (q - 1) + (q + 1)) / (q + 1))

/-- Definitional unfolding of `padicRankOneXi`. -/
theorem padicRankOneXi_def (q : ℝ) (n : ℤ) :
    padicRankOneXi q n =
      q ^ (-(|n| : ℝ) / 2) * (((|n| : ℝ) * (q - 1) + (q + 1)) / (q + 1)) := rfl

/-- Additive slope decomposition
$\Xi_q(n) = q^{-\lvert n\rvert / 2} (1 + \frac{q - 1}{q + 1}\lvert n\rvert)$ for $q + 1 \ne 0$
(`\label{def:hc-xi-padic-rank-one}`). -/
theorem padicRankOneXi_eq_one_add (q : ℝ) (hq : q + 1 ≠ 0) (n : ℤ) :
    padicRankOneXi q n = q ^ (-(|n| : ℝ) / 2) * (1 + ((q - 1) / (q + 1)) * (|n| : ℝ)) := by
  rw [padicRankOneXi_def]
  congr 1
  field_simp [hq]
  ring

/-- Normalization `padicRankOneXi q 0 = 1` (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_zero (q : ℝ) (hq : 1 < q) : padicRankOneXi q 0 = 1 := by
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [padicRankOneXi_def]
  simp [hq1]

/-- Weyl-inversion symmetry (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
@[simp] theorem padicRankOneXi_neg (q : ℝ) (n : ℤ) :
    padicRankOneXi q (-n) = padicRankOneXi q n := by simp [padicRankOneXi]

/-- Absolute-value invariance `padicRankOneXi q |n| = padicRankOneXi q n`. -/
@[simp] theorem padicRankOneXi_abs (q : ℝ) (n : ℤ) :
    padicRankOneXi q |n| = padicRankOneXi q n := by simp [padicRankOneXi]

/-- Strict positivity $0 < \Xi_q(n)$ for $q > 1$ (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_pos (q : ℝ) (hq : 1 < q) (n : ℤ) : 0 < padicRankOneXi q n := by
  rw [padicRankOneXi_def]
  have hnum_pos : 0 < (|n| : ℝ) * (q - 1) + (q + 1) := by
    have hmul : 0 ≤ (|n| : ℝ) * (q - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (div_pos hnum_pos (by linarith))

/-- Strict radial decrease $\Xi_q(k + 1) < \Xi_q(k)$ along non-negative Cartan shells for $q > 1$
(`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_nat_succ_lt (q : ℝ) (hq : 1 < q) (k : ℕ) :
    padicRankOneXi q ((k + 1 : ℕ) : ℤ) < padicRankOneXi q (k : ℤ) := by
  have hq_pos : 0 < q := by linarith
  let u : ℝ := q ^ (1 / 2 : ℝ)
  have hu_gt_one : 1 < u := Real.one_lt_rpow hq (by norm_num)
  have hu_sq : u ^ 2 = q := by
    dsimp [u]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hq_pos)]
    norm_num
  have hdiff_pos : ((k : ℝ) + 1) * (q - 1) + (q + 1) < u * ((k : ℝ) * (q - 1) + (q + 1)) := by
    have hid : u * ((k : ℝ) * (q - 1) + (q + 1)) - (((k : ℝ) + 1) * (q - 1) + (q + 1)) =
        (u - 1) ^ 2 * ((k : ℝ) * (u + 1) + u) := by
      rw [← hu_sq]
      ring
    have hk0 : 0 ≤ (k : ℝ) * (u + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hrhs_pos : 0 < (u - 1) ^ 2 * ((k : ℝ) * (u + 1) + u) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  have hk_abs : (|((k : ℕ) : ℤ)| : ℝ) = (k : ℝ) := by simp
  have hk1_abs : (|((k + 1 : ℕ) : ℤ)| : ℝ) = (k : ℝ) + 1 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  have hrpow_step : q ^ (-((k : ℝ) + 1) / 2) * u = q ^ (-(k : ℝ) / 2) := by
    dsimp [u]
    rw [← Real.rpow_add hq_pos]
    congr 1
    ring
  rw [padicRankOneXi_def, padicRankOneXi_def, hk_abs, hk1_abs]
  have hdiv_lt : (((k : ℝ) + 1) * (q - 1) + (q + 1)) / (q + 1) <
      u * (((k : ℝ) * (q - 1) + (q + 1)) / (q + 1)) := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hdiff_pos (by linarith)
  have hmul := mul_lt_mul_of_pos_left hdiv_lt (Real.rpow_pos_of_pos hq_pos (-((k : ℝ) + 1) / 2))
  refine lt_of_lt_of_eq hmul ?_
  rw [← mul_assoc, hrpow_step]

/-- Antitonicity of `k ↦ padicRankOneXi q k` on `ℕ` for $q > 1$. -/
theorem padicRankOneXi_antitone_nat (q : ℝ) (hq : 1 < q) :
    Antitone (fun k : ℕ => padicRankOneXi q (k : ℤ)) :=
  (strictAnti_nat_of_succ_lt (padicRankOneXi_nat_succ_lt q hq)).antitone

/-- Monotonicity with respect to integer absolute value. -/
theorem padicRankOneXi_le_of_abs_le (q : ℝ) (hq : 1 < q) (m n : ℤ) (hmn : |m| ≤ |n|) :
    padicRankOneXi q n ≤ padicRankOneXi q m := by
  rw [← padicRankOneXi_abs q n, ← padicRankOneXi_abs q m]
  have hm : ((|m|.natAbs : ℕ) : ℤ) = |m| := Int.natAbs_of_nonneg (abs_nonneg m)
  have hn : ((|n|.natAbs : ℕ) : ℤ) = |n| := Int.natAbs_of_nonneg (abs_nonneg n)
  rw [← hm, ← hn]
  exact padicRankOneXi_antitone_nat q hq (by omega)

/-- Uniform upper bound $\Xi_q(n) \le 1$ for $q > 1$ (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_le_one (q : ℝ) (hq : 1 < q) (n : ℤ) : padicRankOneXi q n ≤ 1 := by
  rw [← padicRankOneXi_zero q hq]
  exact padicRankOneXi_le_of_abs_le q hq 0 n (by simp)

/-- Strict inequality $\Xi_q(n) < 1$ whenever $q > 1$ and $n \ne 0$. -/
theorem padicRankOneXi_lt_one_of_ne_zero (q : ℝ) (hq : 1 < q) (n : ℤ) (hn : n ≠ 0) :
    padicRankOneXi q n < 1 := by
  rw [← padicRankOneXi_abs q n, ← padicRankOneXi_zero q hq]
  have hpos : 0 < |n|.natAbs := Int.natAbs_pos.mpr (abs_ne_zero.mpr hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  have hcast : ((|n|.natAbs : ℕ) : ℤ) = |n| := Int.natAbs_of_nonneg (abs_nonneg n)
  rw [← hcast, hk]
  exact lt_of_le_of_lt (padicRankOneXi_antitone_nat q hq (by omega : 1 ≤ k + 1))
    (padicRankOneXi_nat_succ_lt q hq 0)

/-- Characterization $\Xi_q(n) = 1 \iff n = 0$ (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_eq_one_iff (q : ℝ) (hq : 1 < q) (n : ℤ) :
    padicRankOneXi q n = 1 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun hn => hn ▸ padicRankOneXi_zero q hq⟩
  by_contra hn
  exact ne_of_lt (padicRankOneXi_lt_one_of_ne_zero q hq n hn) h

/-- Lower bound on `padicRankOneXi` (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem rpow_neg_abs_div_two_le_padicRankOneXi (q : ℝ) (hq : 1 < q) (n : ℤ) :
    q ^ (-(|n| : ℝ) / 2) ≤ padicRankOneXi q n := by
  rw [padicRankOneXi_eq_one_add q (by linarith) n]
  have hpow_nonneg : 0 ≤ q ^ (-(|n| : ℝ) / 2) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
  have hprod_nonneg : 0 ≤ ((q - 1) / (q + 1)) * (|n| : ℝ) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)
  exact le_mul_of_one_le_right hpow_nonneg (by linarith)

/-- Harish-Chandra upper bound $\Xi_q(n) \le (1 + \lvert n\rvert) q^{-\lvert n\rvert / 2}$
(`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_le_one_add_abs_mul_rpow (q : ℝ) (hq : 1 < q) (n : ℤ) :
    padicRankOneXi q n ≤ (1 + (|n| : ℝ)) * q ^ (-(|n| : ℝ) / 2) := by
  rw [padicRankOneXi_eq_one_add q (by linarith) n, mul_comm]
  have hpow_nonneg : 0 ≤ q ^ (-(|n| : ℝ) / 2) :=
    le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
  have hslope_le_one : (q - 1) / (q + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hmul_le : ((q - 1) / (q + 1)) * (|n| : ℝ) ≤ 1 * (|n| : ℝ) :=
    mul_le_mul_of_nonneg_right hslope_le_one (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg

/-- Two-sided decay bounds for `padicRankOneXi` (`\label{thm:hc-xi-padic-rank-one-bounds}`). -/
theorem padicRankOneXi_two_sided_bounds (q : ℝ) (hq : 1 < q) (n : ℤ) :
    q ^ (-(|n| : ℝ) / 2) ≤ padicRankOneXi q n ∧
      padicRankOneXi q n ≤ (1 + (|n| : ℝ)) * q ^ (-(|n| : ℝ) / 2) :=
  ⟨rpow_neg_abs_div_two_le_padicRankOneXi q hq n,
    padicRankOneXi_le_one_add_abs_mul_rpow q hq n⟩

/-- Evaluation $\Xi_2(0) = 1$ at $q = 2$ (`\label{prop:hc-xi-padic-evaluations}`). -/
theorem padicRankOneXi_two_zero : padicRankOneXi 2 0 = 1 := padicRankOneXi_zero 2 (by norm_num)

/-- Exact rational evaluation $\Xi_2(2) = 5 / 6$ (`\label{prop:hc-xi-padic-evaluations}`). -/
theorem padicRankOneXi_two_two : padicRankOneXi 2 2 = 5 / 6 := by
  rw [padicRankOneXi_def]
  have habs : (|(2 : ℤ)| : ℝ) = 2 := by norm_num
  have hexp : -(2 : ℝ) / 2 = -1 := by norm_num
  rw [habs, hexp, Real.rpow_neg_one]
  norm_num

/-- Evaluation $\Xi_3(0) = 1$ at $q = 3$ (`\label{prop:hc-xi-padic-evaluations}`). -/
theorem padicRankOneXi_three_zero : padicRankOneXi 3 0 = 1 := padicRankOneXi_zero 3 (by norm_num)

/-- Exact rational evaluation $\Xi_3(2) = 2 / 3$ (`\label{prop:hc-xi-padic-evaluations}`). -/
theorem padicRankOneXi_three_two : padicRankOneXi 3 2 = 2 / 3 := by
  rw [padicRankOneXi_def]
  have habs : (|(2 : ℤ)| : ℝ) = 2 := by norm_num
  have hexp : -(2 : ℝ) / 2 = -1 := by norm_num
  rw [habs, hexp, Real.rpow_neg_one]
  norm_num

/-- Exact rational evaluation $\Xi_3(4) = 1 / 3$ (`\label{prop:hc-xi-padic-evaluations}`). -/
theorem padicRankOneXi_three_four : padicRankOneXi 3 4 = 1 / 3 := by
  rw [padicRankOneXi_def]
  have habs : (|(4 : ℤ)| : ℝ) = 4 := by norm_num
  have hexp : -(4 : ℝ) / 2 = (-2 : ℤ) := by norm_num
  rw [habs, hexp, Real.rpow_intCast]
  norm_num

/-! ### 4. Higher-Rank `HarishChandraXiEnvelope` and Rank-$r$ `multirankPadicXi` -/

/-- Abstract higher-rank Harish-Chandra spherical envelope on `Fin r → ℤ` with residue base $q$
and half-sum of positive roots $\rho : \mathrm{Fin}\,r \to \mathbb{R}$
(`\label{def:hc-xi-multirank-envelope}`). -/
structure HarishChandraXiEnvelope (r : ℕ) (q : ℝ) (ρ : Fin r → ℝ) where
  /-- Underlying spherical majorant on `Fin r → ℤ`. -/
  xi : (Fin r → ℤ) → ℝ
  /-- Polynomial growth degree $d \in \mathbb{N}$ in the upper Cartan bound. -/
  deg : ℕ
  /-- Multiplicative upper constant $C > 0$ in the Harish-Chandra upper bound. -/
  const : ℝ
  /-- Positivity of the upper constant $C$. -/
  const_pos : 0 < const
  /-- Normalization $\Xi(0) = 1$ at the trivial cocharacter. -/
  map_zero : xi 0 = 1
  /-- Symmetry $\Xi(-\mu) = \Xi(\mu)$ under Cartan inversion. -/
  map_neg : ∀ μ : Fin r → ℤ, xi (-μ) = xi μ
  /-- Strict positivity of $\Xi(\mu)$ across the cocharacter lattice. -/
  pos : ∀ μ : Fin r → ℤ, 0 < xi μ
  /-- Harish-Chandra lower bound $q^{-\sum_i \rho_i \lvert \mu_i\rvert} \le \Xi(\mu)$. -/
  lower_bound : ∀ μ : Fin r → ℤ, q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) ≤ xi μ
  /-- Harish-Chandra polynomial-exponential upper bound. -/
  upper_bound : ∀ μ : Fin r → ℤ,
    xi μ ≤ const * (1 + ∑ i, |(μ i : ℝ)|) ^ deg * q ^ (- ∑ i, ρ i * |(μ i : ℝ)|)

instance (r : ℕ) (q : ℝ) (ρ : Fin r → ℝ) :
    CoeFun (HarishChandraXiEnvelope r q ρ) (fun _ => (Fin r → ℤ) → ℝ) where
  coe E := E.xi

/-- Combined two-sided Harish-Chandra bounds for any `HarishChandraXiEnvelope`
(`\label{def:hc-xi-multirank-envelope}`). -/
theorem HarishChandraXiEnvelope.two_sided_bounds {r : ℕ} {q : ℝ} {ρ : Fin r → ℝ}
    (E : HarishChandraXiEnvelope r q ρ) (μ : Fin r → ℤ) :
    q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) ≤ E μ ∧
      E μ ≤ E.const * (1 + ∑ i, |(μ i : ℝ)|) ^ E.deg * q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) :=
  ⟨E.lower_bound μ, E.upper_bound μ⟩

/-- Finite-product rule $\prod_{i \in s} q^{f(i)} = q^{\sum_{i \in s} f(i)}$ for $q > 0$. -/
private lemma finset_prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι)
    (q : ℝ) (hq : 0 < q) (f : ι → ℝ) : (∏ i ∈ s, q ^ f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add hq]

/-- Nonnegative real finite product monotonicity $\prod_{i \in s} f(i) \le \prod_{i \in s} g(i)$. -/
private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hfs (le_trans hfa (hfg a (Finset.mem_insert_self a s)))

/-- Canonical rank-$r$ non-Archimedean Harish-Chandra spherical function
$\Xi_{q, \rho}(\mu) = \prod_{i = 1}^r q^{-\rho_i \lvert \mu_i\rvert}
(1 + \frac{q - 1}{q + 1}\lvert \mu_i\rvert)$ (`\label{def:hc-xi-multirank-envelope}`). -/
noncomputable def multirankPadicXi {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (μ : Fin r → ℤ) : ℝ :=
  ∏ i, q ^ (-ρ i * |(μ i : ℝ)|) * (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|)

/-- Definitional unfolding of `multirankPadicXi`. -/
theorem multirankPadicXi_def {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    multirankPadicXi q ρ μ =
      ∏ i, q ^ (-ρ i * |(μ i : ℝ)|) * (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|) := rfl

/-- Factorization of `multirankPadicXi` into exponential decay times polynomial product
(`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_eq_rpow_mul_prod {r : ℕ} (q : ℝ) (hq : 0 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    multirankPadicXi q ρ μ =
      q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) * ∏ i, (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|) := by
  rw [multirankPadicXi_def, Finset.prod_mul_distrib,
    finset_prod_rpow_eq_rpow_sum Finset.univ q hq]
  have hsum : (∑ i : Fin r, -ρ i * |(μ i : ℝ)|) = - ∑ i : Fin r, ρ i * |(μ i : ℝ)| := by
    simp [neg_mul, Finset.sum_neg_distrib]
  rw [hsum]

/-- Normalization `multirankPadicXi q ρ 0 = 1` (`\label{thm:hc-xi-multirank-bounds}`). -/
@[simp] theorem multirankPadicXi_zero {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) :
    multirankPadicXi q ρ 0 = 1 := by simp [multirankPadicXi]

/-- Cartan-inversion symmetry (`\label{thm:hc-xi-multirank-bounds}`). -/
@[simp] theorem multirankPadicXi_neg {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    multirankPadicXi q ρ (-μ) = multirankPadicXi q ρ μ := by simp [multirankPadicXi]

/-- Strict positivity of `multirankPadicXi` for $q > 1$ (`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_pos {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) : 0 < multirankPadicXi q ρ μ := by
  rw [multirankPadicXi_def]
  refine Finset.prod_pos (fun i _ => ?_)
  have hm : 0 ≤ ((q - 1) / (q + 1)) * |(μ i : ℝ)| :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (abs_nonneg _)
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)

/-- Rank-$1$ specialization at $r = 1, \rho = 1 / 2$ (`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_rank_one_eq_padicRankOneXi (q : ℝ) (hq : 1 < q) (n : ℤ) :
    multirankPadicXi (r := 1) q (fun _ => 1 / 2) (fun _ => n) = padicRankOneXi q n := by
  rw [multirankPadicXi_def, Fin.prod_univ_one, padicRankOneXi_eq_one_add q (by linarith) n]
  congr 2
  ring

/-- Exponential lower bound for `multirankPadicXi` (`\label{thm:hc-xi-multirank-bounds}`). -/
theorem rpow_neg_sum_le_multirankPadicXi {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) ≤ multirankPadicXi q ρ μ := by
  have hq_pos : 0 < q := by linarith
  rw [multirankPadicXi_eq_rpow_mul_prod q hq_pos ρ μ]
  have hone_le_prod : 1 ≤ ∏ i : Fin r, (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|) := by
    calc
      (1 : ℝ) = ∏ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin r, (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|) := by
        refine finset_prod_le_prod_real Finset.univ _ _ (fun _ _ => zero_le_one) (fun i _ => ?_)
        have hm : 0 ≤ ((q - 1) / (q + 1)) * |(μ i : ℝ)| :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) (abs_nonneg _)
        linarith
  exact le_mul_of_one_le_right (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) hone_le_prod

/-- Coordinate-product Harish-Chandra upper bound for `multirankPadicXi`
(`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_le_prod_one_add_mul_rpow {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    multirankPadicXi q ρ μ ≤ (∏ i, (1 + |(μ i : ℝ)|)) * q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) := by
  have hq_pos : 0 < q := by linarith
  rw [multirankPadicXi_eq_rpow_mul_prod q hq_pos ρ μ, mul_comm]
  have hslope_le : (q - 1) / (q + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hprod_le : (∏ i : Fin r, (1 + ((q - 1) / (q + 1)) * |(μ i : ℝ)|)) ≤
      ∏ i : Fin r, (1 + |(μ i : ℝ)|) := by
    refine finset_prod_le_prod_real Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
    · have hm : 0 ≤ ((q - 1) / (q + 1)) * |(μ i : ℝ)| :=
        mul_nonneg (div_nonneg (by linarith) (by linarith)) (abs_nonneg _)
      linarith
    · have hm : ((q - 1) / (q + 1)) * |(μ i : ℝ)| ≤ 1 * |(μ i : ℝ)| :=
        mul_le_mul_of_nonneg_right hslope_le (abs_nonneg _)
      linarith
  exact mul_le_mul_of_nonneg_right hprod_le (le_of_lt (Real.rpow_pos_of_pos hq_pos _))

/-- Total-$\ell^1$ polynomial-exponential Harish-Chandra upper bound for `multirankPadicXi`
(`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_le_pow_one_add_sum_mul_rpow {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    multirankPadicXi q ρ μ ≤ (1 + ∑ i, |(μ i : ℝ)|) ^ r * q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) := by
  refine le_trans (multirankPadicXi_le_prod_one_add_mul_rpow q hq ρ μ) ?_
  have hprod_le_pow :
      (∏ i : Fin r, (1 + |(μ i : ℝ)|)) ≤ (1 + ∑ j : Fin r, |(μ j : ℝ)|) ^ r := by
    calc
      (∏ i : Fin r, (1 + |(μ i : ℝ)|))
          ≤ ∏ _i : Fin r, (1 + ∑ j : Fin r, |(μ j : ℝ)|) := by
            refine finset_prod_le_prod_real Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
            · linarith [abs_nonneg (μ i : ℝ)]
            · have hsingle : |(μ i : ℝ)| ≤ ∑ j : Fin r, |(μ j : ℝ)| :=
                Finset.single_le_sum (fun j _ => abs_nonneg (μ j : ℝ)) (Finset.mem_univ i)
              linarith
      _ = (1 + ∑ j : Fin r, |(μ j : ℝ)|) ^ r := by simp
  exact mul_le_mul_of_nonneg_right hprod_le_pow (le_of_lt (Real.rpow_pos_of_pos (by linarith) _))

/-- Two-sided product bounds for `multirankPadicXi` (`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_two_sided_bounds {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ : Fin r → ℤ) :
    q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) ≤ multirankPadicXi q ρ μ ∧
      multirankPadicXi q ρ μ ≤ (∏ i, (1 + |(μ i : ℝ)|)) * q ^ (- ∑ i, ρ i * |(μ i : ℝ)|) :=
  ⟨rpow_neg_sum_le_multirankPadicXi q hq ρ μ,
    multirankPadicXi_le_prod_one_add_mul_rpow q hq ρ μ⟩

/-- Submultiplicativity $1 + s \lvert a + b\rvert \le (1 + s\lvert a\rvert)(1 + s\lvert b\rvert)$
for $s \ge 0$. -/
private lemma one_add_slope_abs_add_le_mul (s : ℝ) (hs : 0 ≤ s) (a b : ℤ) :
    1 + s * |((a + b : ℤ) : ℝ)| ≤ (1 + s * |(a : ℝ)|) * (1 + s * |(b : ℝ)|) := by
  have htri : s * |((a + b : ℤ) : ℝ)| ≤ s * (|(a : ℝ)| + |(b : ℝ)|) := by
    rw [Int.cast_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le (a : ℝ) (b : ℝ)) hs
  nlinarith [mul_nonneg (sq_nonneg s) (mul_nonneg (abs_nonneg (a : ℝ)) (abs_nonneg (b : ℝ)))]

/-- Submultiplicativity of `multirankPadicXi` on the dominant non-negative cone
(`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_add_le_mul_of_nonneg {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (μ ν : Fin r → ℤ) (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i) :
    multirankPadicXi q ρ (μ + ν) ≤ multirankPadicXi q ρ μ * multirankPadicXi q ρ ν := by
  rw [multirankPadicXi_def, multirankPadicXi_def, multirankPadicXi_def, ← Finset.prod_mul_distrib]
  have hq_pos : 0 < q := by linarith
  have hs_nn : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  refine finset_prod_le_prod_real Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
  · have hm : 0 ≤ ((q - 1) / (q + 1)) * |((μ + ν) i : ℝ)| := mul_nonneg hs_nn (abs_nonneg _)
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) (by linarith)
  · have hm_nn : (0 : ℝ) ≤ (μ i : ℝ) := by exact_mod_cast hμ i
    have hn_nn : (0 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
    have hrpow : q ^ (-ρ i * |((μ + ν) i : ℝ)|) =
        q ^ (-ρ i * |(μ i : ℝ)|) * q ^ (-ρ i * |(ν i : ℝ)|) := by
      simp only [Pi.add_apply, Int.cast_add]
      rw [abs_of_nonneg (add_nonneg hm_nn hn_nn), abs_of_nonneg hm_nn, abs_of_nonneg hn_nn,
        ← Real.rpow_add hq_pos]
      congr 1
      ring
    have hpoly := one_add_slope_abs_add_le_mul ((q - 1) / (q + 1)) hs_nn (μ i) (ν i)
    have hpow_pos : 0 ≤ q ^ (-ρ i * |(μ i : ℝ)|) * q ^ (-ρ i * |(ν i : ℝ)|) :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
        (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
    rw [hrpow]
    exact le_trans (mul_le_mul_of_nonneg_left hpoly hpow_pos) (le_of_eq (by ring))

/-- Harish-Chandra translation / moderation inequality on `Fin r → ℤ`: for $\rho_i \ge 0$ and
$q > 1$, $\Xi_{q, \rho}(\mu + \nu) \le \Xi_{q, \rho}(\mu) q^{2 \sum_i \rho_i \lvert \nu_i\rvert}
\Xi_{q, \rho}(\nu)$ (`\label{thm:hc-xi-multirank-bounds}`). -/
theorem multirankPadicXi_add_le_moderation {r : ℕ} (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (μ ν : Fin r → ℤ) :
    multirankPadicXi q ρ (μ + ν) ≤
      multirankPadicXi q ρ μ * (q ^ (2 * ∑ i, ρ i * |(ν i : ℝ)|) * multirankPadicXi q ρ ν) := by
  have hq_pos : 0 < q := by linarith
  have hs_nn : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
  have hrew : q ^ (2 * ∑ i, ρ i * |(ν i : ℝ)|) * multirankPadicXi q ρ ν =
      ∏ i, q ^ (ρ i * |(ν i : ℝ)|) * (1 + ((q - 1) / (q + 1)) * |(ν i : ℝ)|) := by
    rw [multirankPadicXi_eq_rpow_mul_prod q hq_pos ρ ν, ← mul_assoc, ← Real.rpow_add hq_pos,
      Finset.prod_mul_distrib, finset_prod_rpow_eq_rpow_sum Finset.univ q hq_pos]
    congr 2
    ring
  rw [hrew, multirankPadicXi_def, multirankPadicXi_def, ← Finset.prod_mul_distrib]
  refine finset_prod_le_prod_real Finset.univ _ _ (fun i _ => ?_) (fun i _ => ?_)
  · have hm : 0 ≤ ((q - 1) / (q + 1)) * |((μ + ν) i : ℝ)| := mul_nonneg hs_nn (abs_nonneg _)
    exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) (by linarith)
  · have habs_sub : |(μ i : ℝ)| - |(ν i : ℝ)| ≤ |((μ + ν) i : ℝ)| := by
      simp only [Pi.add_apply, Int.cast_add]
      have htri := abs_add_le ((μ i : ℝ) + (ν i : ℝ)) (-(ν i : ℝ))
      simp only [add_neg_cancel_right, abs_neg] at htri
      linarith
    have hexp_le :
        -ρ i * |((μ + ν) i : ℝ)| ≤ -ρ i * |(μ i : ℝ)| + ρ i * |(ν i : ℝ)| := by
      have hm := mul_le_mul_of_nonneg_left habs_sub (hρ i)
      linarith
    have hrpow_le : q ^ (-ρ i * |((μ + ν) i : ℝ)|) ≤
        q ^ (-ρ i * |(μ i : ℝ)|) * q ^ (ρ i * |(ν i : ℝ)|) := by
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hq) hexp_le
    have hpoly_le := one_add_slope_abs_add_le_mul ((q - 1) / (q + 1)) hs_nn (μ i) (ν i)
    have hp_pos : 0 ≤ 1 + ((q - 1) / (q + 1)) * |((μ + ν) i : ℝ)| := by
      have hm : 0 ≤ ((q - 1) / (q + 1)) * |((μ + ν) i : ℝ)| := mul_nonneg hs_nn (abs_nonneg _)
      linarith
    have hr_pos : 0 ≤ q ^ (-ρ i * |(μ i : ℝ)|) * q ^ (ρ i * |(ν i : ℝ)|) :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
        (le_of_lt (Real.rpow_pos_of_pos hq_pos _))
    have hmul := mul_le_mul hrpow_le hpoly_le hp_pos hr_pos
    exact le_trans hmul (le_of_eq (by ring))

/-- Canonical `HarishChandraXiEnvelope` packaged from `multirankPadicXi`
(`\label{thm:hc-xi-multirank-bounds}`). -/
noncomputable def multirankPadicXiEnvelope (r : ℕ) (q : ℝ) (hq : 1 < q)
    (ρ : Fin r → ℝ) : HarishChandraXiEnvelope r q ρ where
  xi := multirankPadicXi q ρ
  deg := r
  const := 1
  const_pos := zero_lt_one
  map_zero := multirankPadicXi_zero q ρ
  map_neg := multirankPadicXi_neg q ρ
  pos := multirankPadicXi_pos q hq ρ
  lower_bound := rpow_neg_sum_le_multirankPadicXi q hq ρ
  upper_bound μ := by
    rw [one_mul]
    exact multirankPadicXi_le_pow_one_add_sum_mul_rpow q hq ρ μ

/-- Canonical rank-$1$ `HarishChandraXiEnvelope` attached to `padicRankOneXi` with $\rho_0 = 1 / 2$
(`\label{thm:hc-xi-multirank-bounds}`). -/
noncomputable def padicRankOneXiEnvelope (q : ℝ) (hq : 1 < q) :
    HarishChandraXiEnvelope 1 q (fun _ => 1 / 2) where
  xi μ := padicRankOneXi q (μ 0)
  deg := 1
  const := 1
  const_pos := zero_lt_one
  map_zero := padicRankOneXi_zero q hq
  map_neg μ := padicRankOneXi_neg q (μ 0)
  pos μ := padicRankOneXi_pos q hq (μ 0)
  lower_bound μ := by
    have hlow := rpow_neg_abs_div_two_le_padicRankOneXi q hq (μ 0)
    simp only [Fin.sum_univ_one]
    have hexp : -(1 / 2 * |(μ 0 : ℝ)|) = -|(μ 0 : ℝ)| / 2 := by ring
    rwa [hexp]
  upper_bound μ := by
    have hhi := padicRankOneXi_le_one_add_abs_mul_rpow q hq (μ 0)
    simp only [Fin.sum_univ_one, pow_one, one_mul]
    have hexp : -(1 / 2 * |(μ 0 : ℝ)|) = -|(μ 0 : ℝ)| / 2 := by ring
    rwa [hexp]

/-! ### 5. Cartan Shell Volumes, Doubling, and Harish-Chandra--Kunze--Stein Sharpness -/

/-- Normalized Macdonald Cartan double-coset shell volume $V_q(n) = \mathrm{vol}(K a_n K)$ in
$\mathrm{PGL}_2(F)$ (`\label{def:hc-xi-cartan-shell-vol}`). -/
def padicCartanShellVol (q : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else q ^ (n - 1) * (q + 1)

/-- At $n = 0$, the Cartan shell volume is $V_q(0) = 1$. -/
@[simp] theorem padicCartanShellVol_zero (q : ℝ) : padicCartanShellVol q 0 = 1 := rfl

/-- On positive Cartan shells $n + 1$, $V_q(n + 1) = q^n (q + 1)$. -/
@[simp] theorem padicCartanShellVol_succ (q : ℝ) (n : ℕ) :
    padicCartanShellVol q (n + 1) = q ^ n * (q + 1) := by simp [padicCartanShellVol]

/-- Strict positivity $0 < V_q(n)$ for $q > 0$. -/
theorem padicCartanShellVol_pos (q : ℝ) (hq : 0 < q) (n : ℕ) : 0 < padicCartanShellVol q n := by
  cases n with
  | zero => simp
  | succ k => exact mul_pos (pow_pos hq k) (by linarith)

/-- Uniform geometric upper bound $V_q(n) \le \frac{q + 1}{q} q^n$ for $q > 0$. -/
theorem padicCartanShellVol_le_const_mul_pow (q : ℝ) (hq : 0 < q) (n : ℕ) :
    padicCartanShellVol q n ≤ ((q + 1) / q) * q ^ n := by
  cases n with
  | zero =>
    rw [padicCartanShellVol_zero, pow_zero, mul_one, le_div_iff₀ hq]
    linarith
  | succ k =>
    have heq : q ^ k * (q + 1) = ((q + 1) / q) * q ^ (k + 1) := by
      rw [pow_succ']
      field_simp [ne_of_gt hq]
    rw [padicCartanShellVol_succ, heq]

/-- Cumulative Bruhat-Tits ball volume (`\label{def:hc-xi-cartan-shell-vol}`). -/
def padicCartanBallVol (q : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), padicCartanShellVol q n

/-- At radius $N = 0$, the Cartan ball volume is $1$. -/
@[simp] theorem padicCartanBallVol_zero (q : ℝ) : padicCartanBallVol q 0 = 1 := by
  simp [padicCartanBallVol]

/-- Telescopic identity $(q - 1) \mathrm{Ball}_q(N) = q^{N + 1} + q^N - 2$
(`\label{def:hc-xi-cartan-shell-vol}`). -/
theorem padicCartanBallVol_mul_sub_one (q : ℝ) (N : ℕ) :
    (q - 1) * padicCartanBallVol q N = q ^ (N + 1) + q ^ N - 2 := by
  induction N with
  | zero =>
    simp [padicCartanBallVol]
    ring
  | succ k ih =>
    have hstep : padicCartanBallVol q (k + 1) =
        padicCartanBallVol q k + padicCartanShellVol q (k + 1) :=
      Finset.sum_range_succ _ (k + 1)
    rw [hstep, mul_add, ih, padicCartanShellVol_succ]
    ring

/-- Closed-form Bruhat-Tits ball volume (`\label{def:hc-xi-cartan-shell-vol}`). -/
theorem padicCartanBallVol_closed_form (q : ℝ) (hq : q ≠ 1) (N : ℕ) :
    padicCartanBallVol q N = (q ^ (N + 1) + q ^ N - 2) / (q - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hq), mul_comm]
  exact padicCartanBallVol_mul_sub_one q N

/-- Strict positivity of `padicCartanBallVol` for $q > 0$. -/
theorem padicCartanBallVol_pos (q : ℝ) (hq : 0 < q) (N : ℕ) : 0 < padicCartanBallVol q N := by
  rw [padicCartanBallVol, Finset.sum_range_succ']
  have htail : 0 ≤ ∑ k ∈ Finset.range N, padicCartanShellVol q (k + 1) :=
    Finset.sum_nonneg (fun k _ => le_of_lt (padicCartanShellVol_pos q hq (k + 1)))
  rw [padicCartanShellVol_zero]
  linarith

/-- Cartan ball doubling bound $\mathrm{Ball}_q(2N) \le (q^N + 1)\,\mathrm{Ball}_q(N)$ for $q > 1$
(`\label{def:hc-xi-cartan-shell-vol}`). -/
theorem padicCartanBallVol_doubling (q : ℝ) (hq : 1 < q) (N : ℕ) :
    padicCartanBallVol q (2 * N) ≤ (q ^ N + 1) * padicCartanBallVol q N := by
  have hsub_pos : 0 < q - 1 := by linarith
  have hlhs := padicCartanBallVol_mul_sub_one q (2 * N)
  have hrhs : (q - 1) * ((q ^ N + 1) * padicCartanBallVol q N) =
      (q ^ N + 1) * (q ^ (N + 1) + q ^ N - 2) := by
    rw [mul_left_comm, padicCartanBallVol_mul_sub_one]
  have hge1 : 1 ≤ q ^ N := one_le_pow₀ (le_of_lt hq)
  have h2N : q ^ (2 * N) = q ^ N * q ^ N := by rw [two_mul, pow_add]
  have h2N1 : q ^ (2 * N + 1) = q ^ N * q ^ N * q := by rw [two_mul, pow_add, pow_add, pow_one]
  have hN1 : q ^ (N + 1) = q ^ N * q := pow_succ q N
  have hmul_le : (q - 1) * padicCartanBallVol q (2 * N) ≤
      (q - 1) * ((q ^ N + 1) * padicCartanBallVol q N) := by
    rw [hlhs, hrhs, h2N, h2N1, hN1]
    nlinarith
  exact le_of_mul_le_mul_left hmul_le hsub_pos

/-- Exact cancellation of exponential Cartan factors in $V_q(n + 1)\,\Xi_q(n + 1)^2$ for $q > 0$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem padicCartanShellVol_mul_xi_sq_succ (q : ℝ) (hq : 0 < q) (n : ℕ) :
    padicCartanShellVol q (n + 1) * padicRankOneXi q ((n + 1 : ℕ) : ℤ) ^ 2 =
      (((n + 1 : ℝ) * (q - 1) + (q + 1)) ^ 2) / (q * (q + 1)) := by
  have habs : (|((n + 1 : ℕ) : ℤ)| : ℝ) = (n + 1 : ℝ) := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [padicCartanShellVol_succ, padicRankOneXi_def, habs, mul_pow]
  have hrpow_sq : (q ^ (-((n + 1 : ℝ)) / 2)) ^ 2 = (q ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hq)]
    have hexp : (-((n + 1 : ℝ)) / 2) * (2 : ℕ) = -(((n + 1 : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg (le_of_lt hq), Real.rpow_natCast]
  rw [hrpow_sq, pow_succ]
  have hq1_ne : q + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hq, hq1_ne]

/-- Quadratic lower bound $\frac{(q - 1)^2}{q(q + 1)}(1 + n)^2 \le V_q(n)\,\Xi_q(n)^2$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem quadratic_lower_bound_padicCartanShellVol_mul_xi_sq (q : ℝ) (hq : 1 < q) (n : ℕ) :
    ((q - 1) ^ 2 / (q * (q + 1))) * (1 + (n : ℝ)) ^ 2 ≤
      padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2 := by
  have hdenom_pos : 0 < q * (q + 1) := by nlinarith
  cases n with
  | zero =>
    simp only [padicCartanShellVol_zero, Nat.cast_zero, padicRankOneXi_zero q hq,
      add_zero, one_pow, mul_one]
    rw [div_le_one hdenom_pos]
    nlinarith
  | succ k =>
    rw [padicCartanShellVol_mul_xi_sq_succ q (by linarith) k, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hdenom_pos)
    have hbase_le : (q - 1) * (1 + ((k + 1 : ℕ) : ℝ)) ≤ ((k : ℝ) + 1) * (q - 1) + (q + 1) := by
      push_cast
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hbase_le 2
    rwa [mul_pow] at hsq

/-- Quadratic upper bound $V_q(n)\,\Xi_q(n)^2 \le \frac{q + 1}{q}(1 + n)^2$ for $q > 1$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem quadratic_upper_bound_padicCartanShellVol_mul_xi_sq (q : ℝ) (hq : 1 < q) (n : ℕ) :
    padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2 ≤
      ((q + 1) / q) * (1 + (n : ℝ)) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hvol := padicCartanShellVol_le_const_mul_pow q hq_pos n
  have hxi := padicRankOneXi_le_one_add_abs_mul_rpow q hq (n : ℤ)
  have habs : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
  rw [habs] at hxi
  have hxi_sq : padicRankOneXi q (n : ℤ) ^ 2 ≤ (1 + (n : ℝ)) ^ 2 * (q ^ n)⁻¹ := by
    have hsq := pow_le_pow_left₀ (le_of_lt (padicRankOneXi_pos q hq (n : ℤ))) hxi 2
    rw [mul_pow, ← Real.rpow_natCast (q ^ (-(n : ℝ) / 2)) 2,
      ← Real.rpow_mul (le_of_lt hq_pos)] at hsq
    have hexp : -(n : ℝ) / 2 * (2 : ℕ) = -(n : ℝ) := by norm_num
    rwa [hexp, Real.rpow_neg (le_of_lt hq_pos), Real.rpow_natCast] at hsq
  calc
    padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2
        ≤ (((q + 1) / q) * q ^ n) * ((1 + (n : ℝ)) ^ 2 * (q ^ n)⁻¹) :=
          mul_le_mul hvol hxi_sq (sq_nonneg _) (by positivity)
    _ = ((q + 1) / q) * (1 + (n : ℝ)) ^ 2 * (q ^ n * (q ^ n)⁻¹) := by ring
    _ = ((q + 1) / q) * (1 + (n : ℝ)) ^ 2 := by
          rw [mul_inv_cancel₀ (ne_of_gt (pow_pos hq_pos n)), mul_one]

/-- Divergence to $+\infty$ of $\sum_{n = 0}^{N - 1} V_q(n)\,\Xi_q(n)^2$ as $N \to \infty$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem tendsto_sum_padicCartanShellVol_mul_xi_sq_atTop (q : ℝ) (hq : 1 < q) :
    Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2)
      atTop atTop := by
  let c : ℝ := (q - 1) ^ 2 / (q * (q + 1))
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
  refine tendsto_atTop_mono (fun N => ?_) (tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos)
  have hconst_sum : c * (N : ℝ) = ∑ _n ∈ Finset.range N, c := by simp [mul_comm]
  rw [hconst_sum]
  refine Finset.sum_le_sum (fun n _ => ?_)
  have hquad := quadratic_lower_bound_padicCartanShellVol_mul_xi_sq q hq n
  have hone_le : 1 ≤ (1 + (n : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_trans (by simpa using mul_le_mul_of_nonneg_left hone_le (le_of_lt hc_pos)) hquad

/-- $L^2$-non-integrability of $\Xi_q$ against the Cartan Haar shell weights $V_q(n)$ for $q > 1$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem not_summable_padicCartanShellVol_mul_xi_sq (q : ℝ) (hq : 1 < q) :
    ¬ Summable (fun n : ℕ => padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2) := by
  have hnn : ∀ n : ℕ, 0 ≤ padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ 2 :=
    fun n => mul_nonneg (le_of_lt (padicCartanShellVol_pos q (by linarith) n)) (sq_nonneg _)
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]
  exact tendsto_sum_padicCartanShellVol_mul_xi_sq_atTop q hq

/-- Elementary Bernoulli inequality $1 + n \delta \le (1 + \delta)^n$ for $\delta \ge 0$. -/
private lemma bernoulli_nonneg_nat (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hkδ : 0 ≤ (k : ℝ) * δ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ)
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
    linarith

/-- Natural-exponent polynomial-geometric summability for $m \in \mathbb{N}$ and $0 \le r < 1$. -/
private lemma summable_one_add_pow_mul_geometric_nat (m : ℕ) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n : ℕ => (1 + (n : ℝ)) ^ m * r ^ n) := by
  induction m with
  | zero =>
    intro r hr0 hr1
    simpa using summable_geometric_of_lt_one hr0 hr1
  | succ k ih =>
    intro r hr0 hr1
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) (fun n hn => ?_)
      have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
      simp [hne]
    · let s : ℝ := (r + 1) / 2
      have hs_def : s = (r + 1) / 2 := rfl
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s < 1 := by linarith
      let δ : ℝ := (s - r) / r
      have hδ_pos : 0 < δ := div_pos (by linarith) hr_pos
      let c : ℝ := min 1 δ
      have hc_pos : 0 < c := lt_min zero_lt_one hδ_pos
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg hr0 n))
        (fun n => ?_) ((ih s hs0 hs1).mul_left c⁻¹)
      have hbern : c * (1 + (n : ℝ)) ≤ (s / r) ^ n := by
        have h1 : c * (1 + (n : ℝ)) ≤ 1 + (n : ℝ) * δ := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n, min_le_left 1 δ, min_le_right 1 δ]
        have h2 : 1 + δ = s / r := by
          dsimp [δ]
          field_simp [ne_of_gt hr_pos]
          ring
        rw [← h2]
        exact le_trans h1 (bernoulli_nonneg_nat δ (le_of_lt hδ_pos) n)
      have hstep : (1 + (n : ℝ)) * r ^ n ≤ c⁻¹ * s ^ n := by
        rw [div_pow] at hbern
        have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hr0 n)
        rw [div_mul_cancel₀ (s ^ n) (ne_of_gt (pow_pos hr_pos n)), mul_assoc] at hmul
        exact (le_inv_mul_iff₀ hc_pos).mpr hmul
      calc
        (1 + (n : ℝ)) ^ (k + 1) * r ^ n
            = (1 + (n : ℝ)) ^ k * ((1 + (n : ℝ)) * r ^ n) := by
              rw [pow_succ]
              ring
        _ ≤ (1 + (n : ℝ)) ^ k * (c⁻¹ * s ^ n) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg (by positivity) k)
        _ = c⁻¹ * ((1 + (n : ℝ)) ^ k * s ^ n) := by ring

/-- Polynomial-geometric summability $\sum_{n = 0}^\infty (1 + n)^p r^n < \infty$ for $p \in
\mathbb{R}$ and $0 \le r < 1$ (`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem summable_one_add_rpow_mul_geometric (p : ℝ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ p * r ^ n) := by
  let m : ℕ := Nat.ceil (max p 0)
  have hp_le_m : p ≤ (m : ℝ) := le_trans (le_max_left p 0) (Nat.le_ceil _)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (by positivity) p) (pow_nonneg hr0 n))
    (fun n => ?_) (summable_one_add_pow_mul_geometric_nat m r hr0 hr1)
  have h1 : 1 ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow_le : (1 + (n : ℝ)) ^ p ≤ (1 + (n : ℝ)) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 hp_le_m
  exact mul_le_mul_of_nonneg_right hrpow_le (pow_nonneg hr0 n)

/-- Harish-Chandra--Kunze--Stein $L^{2 + \varepsilon}$-integrability: for every $q > 1$ and
$\varepsilon > 0$, $\sum_{n = 0}^\infty V_q(n)\,\Xi_q(n)^{2 + \varepsilon} < \infty$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem summable_padicCartanShellVol_mul_xi_rpow_two_add (q : ℝ) (hq : 1 < q)
    (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => padicCartanShellVol q n * padicRankOneXi q (n : ℤ) ^ (2 + ε)) := by
  have hq_pos : 0 < q := by linarith
  let r : ℝ := q ^ (-ε / 2)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (le_of_lt (padicCartanShellVol_pos q hq_pos n))
      (Real.rpow_nonneg (le_of_lt (padicRankOneXi_pos q hq (n : ℤ))) _))
    (fun n => ?_)
    ((summable_one_add_rpow_mul_geometric (2 + ε) r (le_of_lt hr_pos) hr_lt_one).mul_left
      ((q + 1) / q))
  have hvol := padicCartanShellVol_le_const_mul_pow q hq_pos n
  have hxi := padicRankOneXi_le_one_add_abs_mul_rpow q hq (n : ℤ)
  have habs : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
  rw [habs] at hxi
  have hxi_nn : 0 ≤ padicRankOneXi q (n : ℤ) := le_of_lt (padicRankOneXi_pos q hq (n : ℤ))
  have hxi_pow : padicRankOneXi q (n : ℤ) ^ (2 + ε) ≤
      (1 + (n : ℝ)) ^ (2 + ε) * (q ^ (-(n : ℝ) * (1 + ε / 2))) := by
    have hrp := Real.rpow_le_rpow hxi_nn hxi (by linarith : 0 ≤ 2 + ε)
    rw [Real.mul_rpow (by positivity) (le_of_lt (Real.rpow_pos_of_pos hq_pos _)),
      ← Real.rpow_mul (le_of_lt hq_pos)] at hrp
    have hexp : -(n : ℝ) / 2 * (2 + ε) = -(n : ℝ) * (1 + ε / 2) := by ring
    rwa [hexp] at hrp
  have hpow_comb : q ^ n * q ^ (-(n : ℝ) * (1 + ε / 2)) = r ^ n := by
    rw [← Real.rpow_natCast q n, ← Real.rpow_add hq_pos]
    dsimp [r]
    rw [← Real.rpow_natCast (q ^ (-ε / 2)) n, ← Real.rpow_mul (le_of_lt hq_pos)]
    congr 1
    ring
  have hmul := mul_le_mul hvol hxi_pow (Real.rpow_nonneg hxi_nn _) (by positivity)
  refine le_trans hmul (le_of_eq ?_)
  rw [← hpow_comb]
  ring

/-- Local Gan-Gross-Prasad / Bessel matrix-coefficient shell convergence (Y. Liu 2016 §2.1,
Lemma 2.2): for $q > 1$ and any companion spherical envelope `E` with Cartan decay weight
$\rho_0 > 1 / 2$, $\sum_{n = 0}^\infty V_q(n)\,\Xi_q(n)\,E(n) < \infty$
(`\label{thm:hc-xi-kunze-stein-sharpness}`). -/
theorem summable_ggp_bessel_shell_product (q : ℝ) (hq : 1 < q)
    (ρ₀ : ℝ) (hρ₀ : 1 / 2 < ρ₀) (E : HarishChandraXiEnvelope 1 q (fun _ => ρ₀)) :
    Summable (fun n : ℕ =>
      padicCartanShellVol q n * padicRankOneXi q (n : ℤ) * E (fun _ => (n : ℤ))) := by
  have hq_pos : 0 < q := by linarith
  let r : ℝ := q ^ (1 / 2 - ρ₀)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let p : ℝ := (1 + E.deg : ℕ)
  let C : ℝ := ((q + 1) / q) * E.const
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (le_of_lt (padicCartanShellVol_pos q hq_pos n))
      (le_of_lt (padicRankOneXi_pos q hq (n : ℤ)))) (le_of_lt (E.pos _)))
    (fun n => ?_)
    ((summable_one_add_rpow_mul_geometric p r (le_of_lt hr_pos) hr_lt_one).mul_left C)
  have hvol := padicCartanShellVol_le_const_mul_pow q hq_pos n
  have hxi := padicRankOneXi_le_one_add_abs_mul_rpow q hq (n : ℤ)
  have hE := E.upper_bound (fun _ => (n : ℤ))
  simp only [Fin.sum_univ_one] at hE
  have habs_int : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
  rw [habs_int] at hxi hE
  have hv_xi_le := mul_le_mul hvol hxi (le_of_lt (padicRankOneXi_pos q hq (n : ℤ))) (by positivity)
  have hall_le := mul_le_mul hv_xi_le hE (le_of_lt (E.pos _))
    (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hq_pos _))))
  have hpow_eq : q ^ n * q ^ (-(n : ℝ) / 2) * q ^ (-(ρ₀ * (n : ℝ))) = r ^ n := by
    rw [← Real.rpow_natCast q n, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
    dsimp [r]
    rw [← Real.rpow_natCast (q ^ (1 / 2 - ρ₀)) n, ← Real.rpow_mul (le_of_lt hq_pos)]
    congr 1
    ring
  have hpoly_eq : (1 + (n : ℝ)) * (1 + (n : ℝ)) ^ E.deg = (1 + (n : ℝ)) ^ p := by
    dsimp [p]
    rw [Real.rpow_natCast, pow_add, pow_one]
  refine le_trans hall_le (le_of_eq ?_)
  rw [← hpoly_eq, ← hpow_eq]
  dsimp [C]
  ring

end ClassicalGroups.TemperedBesselConvergence.HarishChandraXi
