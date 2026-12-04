/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier
public import PaperLib.Analysis.HarmonicAnalysis.HardyLittlewoodMaximal
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Smooth Periodic Dyadic Localization, Lorentz Majorants, and Hedberg Interpolation

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
smooth periodic dyadic Littlewood–Paley localization, kernel decay, Lorentz-majorant maximal
estimates, and Hedberg-type fractional interpolation on the one-dimensional unit torus
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`):

1. **Smooth dyadic cutoff, $C^2$ rescaled symbols, and finite differences**: a radial
   `ContDiffBump` cutoff $\varphi$ (`dyadicBump`) with $\varphi = 1$ on $[-1, 1]$ and $\varphi = 0$
   outside $(-2, 2)$ yields dyadic annuli $\psi(u) = \varphi(u) - \varphi(2u)$ (`dyadicPsi`) whose
   rescaled symbols $F_\alpha(u) = (2\pi u)^\alpha \psi(u)$ (`dyadicSymbolFun`) are $C^2$ with
   compact support in $[1/2, 2]$, together with the general $C^2$ second finite-difference bound
   `abs_second_diff_le`.
2. **Dyadic kernel decay via twice summation by parts**: the periodic dyadic kernels
   `dyadicKernelReal` / `circleDyadicKernel` satisfy the Lorentz-type decay estimate
   $|K_{\alpha, \ell}(t)| \le C_\alpha 2^{\ell \alpha} \cdot 2^\ell / (1 + (2^\ell t)^2)$ on
   $|t| \le 1/2$ (`exists_dyadicKernelReal_bound`).
3. **Lorentz-majorant maximal inequality and periodic window lifting**: convolution against the
   dilated Lorentz kernel $R^{-1} / (1 + ((x - t) / R)^2)$ on $\mathbb{R}$ is controlled pointwise
   by $\pi$ times the centered Hardy–Littlewood maximal operator
   `PaperLib.Analysis.HarmonicAnalysis.centeredHLMaximal`
   (`lintegral_lorentz_mul_le_centeredHLMaximal`), and functions on `UnitAddCircle` lift to
   $\mathbb{R}$ via the two-period window `periodicLiftWindow` with $L^q$ and $L^\infty$-maximal
   control (`eLpNorm_periodicLiftWindow_le`, `centeredHLMaximal_periodicLiftWindow_le_eLpNorm_top`).
4. **Hedberg optimization, dyadic partial sums, and uniform $L^{qm/j}$ interpolation**:
   the discrete Hedberg optimization lemma `sum_min_dyadic_le`, smooth dyadic partial sums
   `dyadicPartialSum`, continuity (`continuous_dyadicPartialSum`), convergence in Haar measure
   (`tendstoInMeasure_dyadicPartialSum`), and the uniform $L^{qm/j}(\mathbb{T})$ Brezis–Mironescu
   estimate `exists_dyadicPartialSum_eLpNorm_bound` for all $0 < j < m$ and $1 < q \le \infty$.

## Main definitions

* `PaperLib.Analysis.Fourier.dyadicBump`: radial `ContDiffBump (0 : ℝ)` with inner radius `1` and
  outer radius `2`.
* `PaperLib.Analysis.Fourier.dyadicPsi`: smooth dyadic annulus cutoff $\psi(u) = \varphi(u) -
  \varphi(2u)$.
* `PaperLib.Analysis.Fourier.dyadicSymbolFun`: rescaled $C^2$ dyadic symbol $F_\alpha(u) =
  (2\pi u)^\alpha \psi(u)$ for $u > 0$ and $0$ for $u \le 0$.
* `PaperLib.Analysis.Fourier.dyadicKernelReal`, `PaperLib.Analysis.Fourier.circleDyadicKernel`:
  real and periodic dyadic convolution kernels of order $\alpha$ at scale $\ell$.
* `PaperLib.Analysis.Fourier.periodicLiftWindow`: two-period indicator lift of a function on
  `UnitAddCircle` to $(-1, 1] \subseteq \mathbb{R}$.
* `PaperLib.Analysis.Fourier.dyadicPartialSum`: smooth dyadic Littlewood–Paley partial sum
  $\sum_{\ell = 0}^N \Delta_\ell \Lambda_h^j \omega$ on `UnitAddCircle`.

## Main results

* `PaperLib.Analysis.Fourier.sum_dyadicPsi_range`: dyadic telescoping identity on $\mathbb{Z}
  \setminus \{0\}$.
* `PaperLib.Analysis.Fourier.contDiff_dyadicSymbolFun`: $C^2$ regularity of `dyadicSymbolFun α`.
* `PaperLib.Analysis.Fourier.abs_second_diff_le`: second finite-difference bound for $C^2$ real
  functions with uniformly bounded second derivative.
* `PaperLib.Analysis.Fourier.exists_dyadicKernelReal_bound`: Lorentz-type periodic dyadic kernel
  decay via twice summation by parts.
* `PaperLib.Analysis.Fourier.lintegral_lorentz_mul_le_centeredHLMaximal`: sharp pointwise Lorentz
  majorant inequality controlled by $\pi$ times `centeredHLMaximal`.
* `PaperLib.Analysis.Fourier.eLpNorm_periodicLiftWindow_le`,
  `PaperLib.Analysis.Fourier.centeredHLMaximal_periodicLiftWindow_le_eLpNorm_top`: $L^q$ ($q \ge 1$)
  and $L^\infty$-maximal bounds for `periodicLiftWindow`.
* `PaperLib.Analysis.Fourier.sum_min_dyadic_le`: discrete Hedberg dyadic optimization inequality.
* `PaperLib.Analysis.Fourier.continuous_dyadicPartialSum`: continuity of `dyadicPartialSum`.
* `PaperLib.Analysis.Fourier.tendstoInMeasure_dyadicPartialSum`: convergence in Haar measure of
  `dyadicPartialSum j N ω` to `circleFracLaplacian j ω`.
* `PaperLib.Analysis.Fourier.exists_dyadicPartialSum_eLpNorm_bound`: uniform $L^{qm/j}(\mathbb{T})$
  interpolation bound for `dyadicPartialSum j N ω` for all $0 < j < m$ and $1 < q \le \infty$.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014.
  DOI: `10.1007/978-1-4939-1194-3`.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011.
  DOI: `10.1007/978-3-642-16830-7`.
* H. Brezis and P. Mironescu, *Gagliardo–Nirenberg inequalities and non-inequalities: The full
  story*, Ann. Inst. H. Poincaré C Anal. Non Linéaire 35(5) (2018), 1355–1376.
  DOI: `10.1016/j.anihpc.2017.11.007`.
* L. Grafakos and S. Oh, *The Kato–Ponce inequality*, Comm. Partial Differential Equations 39(6)
  (2014), 1128–1157. DOI: `10.1080/03605302.2013.822885`.
-/

open MeasureTheory AddCircle Filter Set
open PaperLib.Analysis.HarmonicAnalysis
open FractionalPrimitiveEquations
open scoped ENNReal ComplexConjugate Topology

namespace PaperLib.Analysis.Fourier

public section

/-! ### Smooth Dyadic Cutoff, $C^2$ Symbol Bounds, and Second Finite Differences -/

/-- Radial smooth bump function on $\mathbb{R}$ centered at $0$ with inner radius $1$ and outer
radius $2$. -/
noncomputable def dyadicBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- Smooth dyadic annulus cutoff $\psi(u) = \varphi(u) - \varphi(2u)$ built from `dyadicBump`. -/
noncomputable def dyadicPsi (u : ℝ) : ℝ :=
  dyadicBump u - dyadicBump (2 * u)

/-- Definitional unfolding of `dyadicPsi`. -/
lemma dyadicPsi_def (u : ℝ) : dyadicPsi u = dyadicBump u - dyadicBump (2 * u) := by rfl

/-- Rescaled dyadic symbol $F_\alpha(u) = (2\pi u)^\alpha \psi(u)$ for $u > 0$ and $0$ for
$u \le 0$. -/
noncomputable def dyadicSymbolFun (α u : ℝ) : ℝ :=
  if 0 < u then (2 * Real.pi * u) ^ α * dyadicPsi u else 0

/-- Definitional unfolding of `dyadicSymbolFun`. -/
lemma dyadicSymbolFun_def (α u : ℝ) :
    dyadicSymbolFun α u = if 0 < u then (2 * Real.pi * u) ^ α * dyadicPsi u else 0 := by rfl

/-- `dyadicBump` equals `1` on $[-1, 1]$. -/
theorem dyadicBump_eq_one {u : ℝ} (hu : |u| ≤ 1) : dyadicBump u = 1 :=
  dyadicBump.one_of_mem_closedBall
    (by simpa [dyadicBump, Metric.mem_closedBall, dist_zero_right] using hu)

/-- `dyadicBump` vanishes for $|u| \ge 2$. -/
theorem dyadicBump_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : dyadicBump u = 0 :=
  dyadicBump.zero_of_le_dist (by simpa [dyadicBump, dist_zero_right] using hu)

/-- `dyadicPsi` vanishes on $[-1/2, 1/2]$. -/
theorem dyadicPsi_eq_zero_of_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : dyadicPsi u = 0 := by
  have h1 : |u| ≤ 1 := hu.trans (by norm_num)
  have h2 : |2 * u| ≤ 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
  rw [dyadicPsi, dyadicBump_eq_one h1, dyadicBump_eq_one h2, sub_self]

/-- `dyadicPsi` vanishes for $|u| \ge 2$. -/
theorem dyadicPsi_eq_zero_of_two_le {u : ℝ} (hu : 2 ≤ |u|) : dyadicPsi u = 0 := by
  have h2 : 2 ≤ |2 * u| := by rw [abs_mul, abs_of_pos two_pos]; linarith
  rw [dyadicPsi, dyadicBump_eq_zero hu, dyadicBump_eq_zero h2, sub_self]

/-- `dyadicSymbolFun α` vanishes for $u \le 1/2$. -/
theorem dyadicSymbolFun_eq_zero_of_le_half (α : ℝ) {u : ℝ} (hu : u ≤ 1 / 2) :
    dyadicSymbolFun α u = 0 := by
  rw [dyadicSymbolFun]
  split_ifs with h0
  · rw [dyadicPsi_eq_zero_of_le_half (by rwa [abs_of_pos h0]), mul_zero]
  · rfl

/-- `dyadicSymbolFun α` vanishes for $u \ge 2$. -/
theorem dyadicSymbolFun_eq_zero_of_two_le (α : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    dyadicSymbolFun α u = 0 := by
  rw [dyadicSymbolFun]
  split_ifs with h0
  · rw [dyadicPsi_eq_zero_of_two_le (by rwa [abs_of_pos h0]), mul_zero]
  · rfl

/-- Dyadic telescoping identity $\sum_{\ell = 0}^N \psi(|k| / 2^\ell) = \varphi(|k| / 2^N)$ for
every nonzero integer frequency $k \ne 0$. -/
theorem sum_dyadicPsi_range (N : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ∑ ℓ ∈ Finset.range (N + 1), dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) =
      dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) := by
  induction N with
  | zero =>
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2k : 2 ≤ |2 * (|(k : ℝ)|)| := by
      rw [abs_mul, abs_of_pos two_pos, abs_abs]; linarith
    rw [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one, dyadicPsi,
      dyadicBump_eq_zero h2k, sub_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, dyadicPsi]
    have hmul : 2 * (|(k : ℝ)| / (2 : ℝ) ^ (N + 1)) = |(k : ℝ)| / (2 : ℝ) ^ N := by
      rw [pow_succ]; field_simp
    rw [hmul]; ring

/-- The rescaled dyadic symbol `dyadicSymbolFun α` is $C^2$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_dyadicSymbolFun (α : ℝ) : ContDiff ℝ 2 (dyadicSymbolFun α) := by
  have hpsi : ContDiff ℝ 2 dyadicPsi :=
    (dyadicBump.contDiff (n := 2)).sub
      ((dyadicBump.contDiff (n := 2)).comp (contDiff_const.mul contDiff_id))
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u < 1 / 2
  · have hev : dyadicSymbolFun α =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun t ht ↦
        dyadicSymbolFun_eq_zero_of_le_half α (le_of_lt ht)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hu_pos : 0 < u := by linarith
    have hev : dyadicSymbolFun α =ᶠ[𝓝 u] fun t : ℝ ↦ (2 * Real.pi * t) ^ α * dyadicPsi t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu_pos) fun t ht ↦ by
        rw [dyadicSymbolFun]; split_ifs with h
        · rfl
        · exact absurd ht h
    have hlin : ContDiffAt ℝ 2 (fun t : ℝ ↦ 2 * Real.pi * t) u :=
      contDiffAt_const.mul contDiffAt_id
    have hpow : ContDiffAt ℝ 2 (fun t : ℝ ↦ (2 * Real.pi * t) ^ α) u :=
      hlin.rpow_const_of_ne (by positivity)
    exact (hpow.mul hpsi.contDiffAt).congr_of_eventuallyEq hev

private lemma exists_bound_dyadicSymbolFun (α : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |dyadicSymbolFun α u| ≤ B := by
  have hcont : Continuous (dyadicSymbolFun α) := (contDiff_dyadicSymbolFun α).continuous
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases h1 : u ≤ 1 / 2
  · rw [dyadicSymbolFun_eq_zero_of_le_half α h1, abs_zero]; exact le_max_right _ _
  · by_cases h2 : 2 ≤ u
    · rw [dyadicSymbolFun_eq_zero_of_two_le α h2, abs_zero]; exact le_max_right _ _
    · exact (hB u ⟨le_of_not_ge h1, le_of_not_ge h2⟩).trans (le_max_left _ _)

private lemma exists_bound_deriv_deriv_dyadicSymbolFun (α : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, |deriv (deriv (dyadicSymbolFun α)) u| ≤ M := by
  have hF : ContDiff ℝ 2 (dyadicSymbolFun α) := contDiff_dyadicSymbolFun α
  have hF' : ContDiff ℝ 1 (deriv (dyadicSymbolFun α)) := hF.deriv'
  have hF''_cont : Continuous (deriv (deriv (dyadicSymbolFun α))) := hF'.continuous_deriv_one
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hF''_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u ↦ ?_⟩
  by_cases h1 : u < 1 / 2
  · have hF'_zero : deriv (dyadicSymbolFun α) =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht ↦ by
        have hev : dyadicSymbolFun α =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
            dyadicSymbolFun_eq_zero_of_le_half α (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
    rw [hF'_zero.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _
  · by_cases h2 : 2 < u
    · have hF'_zero : deriv (dyadicSymbolFun α) =ᶠ[𝓝 u] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht ↦ by
          have hev : dyadicSymbolFun α =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
              dyadicSymbolFun_eq_zero_of_two_le α (le_of_lt hs)
          rw [hev.deriv_eq, deriv_const]
      rw [hF'_zero.deriv_eq, deriv_const, abs_zero]
      exact le_max_right _ _
    · exact (hM u ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans (le_max_left _ _)

/-- **Second finite-difference bound for $C^2$ functions**: if $F \in C^2(\mathbb{R})$ satisfies
$|F''(u)| \le M$ everywhere, then $|F(u + 2h) - 2F(u + h) + F(u)| \le M h^2$ for every $u \in
\mathbb{R}$ and $h > 0$. -/
theorem abs_second_diff_le {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ}
    (hM : ∀ u : ℝ, |deriv (deriv F) u| ≤ M) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    |F (u + 2 * h) - 2 * F (u + h) + F u| ≤ M * h ^ 2 := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hF'_diff : Differentiable ℝ (deriv F) := hF'.differentiable one_ne_zero
  let G : ℝ → ℝ := fun t ↦ F (t + h) - F t
  have hG_deriv (t : ℝ) : HasDerivAt G (deriv F (t + h) - deriv F t) t := by
    have hshift : HasDerivAt (fun s : ℝ ↦ F (s + h)) (deriv F (t + h)) t := by
      have hcomp := (hF_diff (t + h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)
      rw [mul_one] at hcomp
      exact hcomp
    exact hshift.sub (hF_diff t).hasDerivAt
  have hG_cont : ContinuousOn G (Icc u (u + h)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt).continuousOn
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope G (fun t ↦ deriv F (t + h) - deriv F t)
    (by linarith : u < u + h) hG_cont (fun t _ ↦ hG_deriv t)
  obtain ⟨η, _, hη⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F))
    (by linarith : ξ < ξ + h) hF'.continuous.continuousOn
    (fun t _ ↦ (hF'_diff t).hasDerivAt)
  have hden1 : u + h - u = h := by ring
  have hden2 : ξ + h - ξ = h := by ring
  rw [hden1] at hξ
  rw [hden2] at hη
  have hG_diff : G (u + h) - G u = F (u + 2 * h) - 2 * F (u + h) + F u := by
    dsimp only [G]
    rw [show u + h + h = u + 2 * h by ring]
    ring
  have hval : F (u + 2 * h) - 2 * F (u + h) + F u = deriv (deriv F) η * h ^ 2 := by
    have h1 : G (u + h) - G u = (deriv F (ξ + h) - deriv F ξ) * h :=
      ((eq_div_iff hh.ne').mp hξ).symm
    have h2 : deriv F (ξ + h) - deriv F ξ = deriv (deriv F) η * h :=
      ((eq_div_iff hh.ne').mp hη).symm
    rw [← hG_diff, h1, h2]; ring
  rw [hval, abs_mul, abs_of_pos (sq_pos_of_pos hh)]
  exact mul_le_mul_of_nonneg_right (hM η) (sq_nonneg h)

/-! ### Twice Summation by Parts and Dyadic Kernel Decay -/

/-- Real periodic dyadic convolution kernel of order $\alpha$ at dyadic scale $\ell$:
$K_{\alpha, \ell}(t) = 2 \cdot 2^{\ell \alpha} \sum_{n = 0}^{2^{\ell + 1} - 1}
F_\alpha((n + 1)/2^\ell) \cos(2\pi (n + 1) t)$. -/
noncomputable def dyadicKernelReal (α : ℝ) (ℓ : ℕ) (t : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
    ∑ n ∈ Finset.range (2 ^ (ℓ + 1)),
      dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)

/-- Definitional unfolding of `dyadicKernelReal`. -/
lemma dyadicKernelReal_def (α : ℝ) (ℓ : ℕ) (t : ℝ) :
    dyadicKernelReal α ℓ t =
      2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
        ∑ n ∈ Finset.range (2 ^ (ℓ + 1)),
          dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
            Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t) := by rfl

/-- Periodic dyadic convolution kernel on `UnitAddCircle` of order $\alpha$ at dyadic scale
$\ell$. -/
noncomputable def circleDyadicKernel (α : ℝ) (ℓ : ℕ) (u : UnitAddCircle) : ℝ :=
  2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
    ∑ n ∈ Finset.range (2 ^ (ℓ + 1)),
      dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
        (fourier (T := 1) ((n + 1 : ℕ) : ℤ) u).re

/-- Definitional unfolding of `circleDyadicKernel`. -/
lemma circleDyadicKernel_def (α : ℝ) (ℓ : ℕ) (u : UnitAddCircle) :
    circleDyadicKernel α ℓ u =
      2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
        ∑ n ∈ Finset.range (2 ^ (ℓ + 1)),
          dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
            (fourier (T := 1) ((n + 1 : ℕ) : ℤ) u).re := by rfl

/-- Evaluation of `circleDyadicKernel` on a coerced real representative agrees with
`dyadicKernelReal`. -/
theorem circleDyadicKernel_coe (α : ℝ) (ℓ : ℕ) (t : ℝ) :
    circleDyadicKernel α ℓ (t : UnitAddCircle) = dyadicKernelReal α ℓ t := by
  simp only [circleDyadicKernel, dyadicKernelReal]
  refine congr_arg _ (Finset.sum_congr rfl fun n _ ↦ congr_arg _ ?_)
  rw [fourier_coe_apply]
  have hexp : (2 : ℂ) * Real.pi * Complex.I * (((n + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]

private lemma one_sub_mul_sum_pow (b : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range (N + 1), b k * z ^ k =
      b 0 - b N * z ^ (N + 1) + ∑ k ∈ Finset.range N, (b (k + 1) - b k) * z ^ (k + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    ring

private lemma one_sub_sq_mul_sum_pow (b : ℕ → ℂ) (z : ℂ) (N : ℕ)
    (hb0 : b 0 = 0) (hb1 : b 1 = 0) (hbN1 : b (N + 1) = 0) (hbN2 : b (N + 2) = 0) :
    (1 - z) ^ 2 * ∑ k ∈ Finset.range (N + 3), b k * z ^ k =
      ∑ k ∈ Finset.range (N + 1), (b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 2) := by
  have h1 : (1 - z) * ∑ k ∈ Finset.range (N + 3), b k * z ^ k =
      z * ∑ k ∈ Finset.range (N + 2), (b (k + 1) - b k) * z ^ k := by
    rw [one_sub_mul_sum_pow b z (N + 2), hb0, hbN2, zero_mul, sub_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  let d : ℕ → ℂ := fun k ↦ b (k + 1) - b k
  have hd0 : d 0 = 0 := by simp [d, hb0, hb1]
  have hdN1 : d (N + 1) = 0 := by simp [d, hbN1, hbN2]
  have h2 : (1 - z) * ∑ k ∈ Finset.range (N + 2), d k * z ^ k =
      ∑ k ∈ Finset.range (N + 1), (b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 1) := by
    rw [one_sub_mul_sum_pow d z (N + 1), hd0, hdN1, zero_mul, sub_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [d]; ring
  calc (1 - z) ^ 2 * ∑ k ∈ Finset.range (N + 3), b k * z ^ k
      = (1 - z) * ((1 - z) * ∑ k ∈ Finset.range (N + 3), b k * z ^ k) := by ring
    _ = z * ((1 - z) * ∑ k ∈ Finset.range (N + 2), d k * z ^ k) := by rw [h1]; ring
    _ = z * ∑ k ∈ Finset.range (N + 1), (b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 1) := by
        rw [h2]
    _ = ∑ k ∈ Finset.range (N + 1), (b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]; ring

private lemma sixteen_sq_le_norm_one_sub_exp_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    16 * t ^ 2 ≤ ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have hnorm : ‖(1 : ℂ) - Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im, zero_add, zero_sub]
    have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    nlinarith
  rw [hnorm]
  have hsin_ge : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hbd := Real.mul_le_sin (x := Real.pi * |t|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have habs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hsn : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        rw [abs_of_nonneg ht0, abs_of_nonneg hsn]
      · have hsn : 0 ≤ Real.sin (Real.pi * (-t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hsn
        rw [abs_of_neg ht0, mul_neg, Real.sin_neg, abs_of_nonpos (by linarith)]
    calc 2 * |t| = 2 / Real.pi * (Real.pi * |t|) := by field_simp [Real.pi_pos.ne']
      _ ≤ Real.sin (Real.pi * |t|) := hbd
      _ = |Real.sin (Real.pi * t)| := habs
  have hsq : (2 * |t|) ^ 2 ≤ |Real.sin (Real.pi * t)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin_ge 2
  rw [sq_abs, mul_pow, sq_abs] at hsq
  linarith

/-- **Periodic dyadic kernel decay**: for every order $\alpha \in \mathbb{R}$, there exists
$C_\alpha > 0$ such that $|K_{\alpha, \ell}(t)| \le C_\alpha 2^{\ell \alpha} \cdot
2^\ell / (1 + (2^\ell t)^2)$ uniformly for all $\ell \in \mathbb{N}$ and $|t| \le 1/2$. -/
theorem exists_dyadicKernelReal_bound (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) (t : ℝ), |t| ≤ 1 / 2 →
      |dyadicKernelReal α ℓ t| ≤
        C * (2 : ℝ) ^ ((ℓ : ℝ) * α) * ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2)) := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_dyadicSymbolFun α
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_deriv_deriv_dyadicSymbolFun α
  have hF := contDiff_dyadicSymbolFun α
  refine ⟨2 * (2 * B + 3 / 16 * M) + 1, by positivity, fun ℓ t ht ↦ ?_⟩
  let N : ℕ := 2 ^ (ℓ + 1)
  let h : ℝ := ((2 : ℝ) ^ ℓ)⁻¹
  have hh_pos : 0 < h := by positivity
  let z : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let b : ℕ → ℂ := fun k ↦ (dyadicSymbolFun α (((k : ℝ) - 1) / (2 : ℝ) ^ ℓ) : ℂ)
  have hb0 : b 0 = 0 := by
    simp only [b, Nat.cast_zero, zero_sub]
    have hle : (-1 : ℝ) / (2 : ℝ) ^ ℓ ≤ 1 / 2 :=
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans (by norm_num)
    rw [dyadicSymbolFun_eq_zero_of_le_half α hle, Complex.ofReal_zero]
  have hb1 : b 1 = 0 := by
    simp only [b, Nat.cast_one, sub_self, zero_div]
    rw [dyadicSymbolFun_eq_zero_of_le_half α (by norm_num), Complex.ofReal_zero]
  have hbN1 : b (N + 1) = 0 := by
    simp only [b, N, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_pow, Nat.cast_ofNat]
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) / (2 : ℝ) ^ ℓ := by
      rw [le_div_iff₀ (by positivity), pow_succ]; linarith
    rw [dyadicSymbolFun_eq_zero_of_two_le α hge, Complex.ofReal_zero]
  have hbN2 : b (N + 2) = 0 := by
    simp only [b, N, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow]
    have hge : (2 : ℝ) ≤ ((2 : ℝ) ^ (ℓ + 1) + 2 - 1) / (2 : ℝ) ^ ℓ := by
      rw [le_div_iff₀ (by positivity), pow_succ]; linarith
    rw [dyadicSymbolFun_eq_zero_of_two_le α hge, Complex.ofReal_zero]
  let S : ℂ := ∑ k ∈ Finset.range (N + 3), b k * z ^ k
  have hS_eq : S = z * ∑ n ∈ Finset.range N,
      (dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) : ℂ) * z ^ (n + 1) := by
    dsimp only [S]
    rw [Finset.sum_range_succ, hbN2, zero_mul, add_zero, Finset.sum_range_succ', hb0, zero_mul,
      add_zero, Finset.sum_range_succ', hb1, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [b, Nat.cast_add, Nat.cast_one]
    rw [show (n : ℝ) + 1 + 1 - 1 = (n : ℝ) + 1 by ring, pow_succ, pow_succ]
    ring
  have hcos_le : |∑ n ∈ Finset.range N,
      dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)| ≤ ‖S‖ := by
    have hre : (∑ n ∈ Finset.range N,
        (dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) : ℂ) * z ^ (n + 1)).re =
        ∑ n ∈ Finset.range N, dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hzp : z ^ (n + 1) =
          Complex.exp (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hzp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, mul_zero, zero_mul, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [← hre, hS_eq, norm_mul, hz_norm, one_mul]
    exact Complex.abs_re_le_norm _
  have hS_triv : ‖S‖ ≤ 2 * B * (2 : ℝ) ^ ℓ := by
    rw [hS_eq, norm_mul, hz_norm, one_mul]
    calc ‖∑ n ∈ Finset.range N,
            (dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) : ℂ) * z ^ (n + 1)‖
        ≤ ∑ n ∈ Finset.range N,
            ‖(dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) : ℂ) * z ^ (n + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range N, B := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hB _
      _ = 2 * B * (2 : ℝ) ^ ℓ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N]
          push_cast
          rw [pow_succ]
          ring
  have hS_diff : ((2 : ℝ) ^ ℓ * t) ^ 2 * ‖S‖ ≤ (3 / 16 * M) * (2 : ℝ) ^ ℓ := by
    have hmul : 16 * t ^ 2 * ‖S‖ ≤ 3 * M * ((2 : ℝ) ^ ℓ)⁻¹ := by
      calc 16 * t ^ 2 * ‖S‖
          ≤ ‖(1 : ℂ) - z‖ ^ 2 * ‖S‖ :=
            mul_le_mul_of_nonneg_right (sixteen_sq_le_norm_one_sub_exp_sq ht) (norm_nonneg S)
        _ = ‖(1 - z) ^ 2 * S‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ k ∈ Finset.range (N + 1), (b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 2)‖ := by
            rw [one_sub_sq_mul_sum_pow b z N hb0 hb1 hbN1 hbN2]
        _ ≤ ∑ k ∈ Finset.range (N + 1), ‖(b (k + 2) - 2 * b (k + 1) + b k) * z ^ (k + 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range (N + 1), M * h ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one]
            let u_k : ℝ := ((k : ℝ) - 1) / (2 : ℝ) ^ ℓ
            have hu1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
            have hu2 : ((k + 2 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
            have harg1 : (((k + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ℓ = u_k + h := by
              rw [hu1]; dsimp only [u_k, h]; ring
            have harg2 : (((k + 2 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ ℓ = u_k + 2 * h := by
              rw [hu2]; dsimp only [u_k, h]; ring
            have hcast : b (k + 2) - 2 * b (k + 1) + b k =
                ((dyadicSymbolFun α (u_k + 2 * h) - 2 * dyadicSymbolFun α (u_k + h) +
                  dyadicSymbolFun α u_k : ℝ) : ℂ) := by
              simp only [b, harg1, harg2, Complex.ofReal_add, Complex.ofReal_sub,
                Complex.ofReal_mul, Complex.ofReal_ofNat]
              rfl
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
            exact abs_second_diff_le hF hM u_k hh_pos
        _ = ((N + 1 : ℕ) : ℝ) * (M * h ^ 2) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (3 * (2 : ℝ) ^ ℓ) * (M * h ^ 2) := by
            have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ ℓ := by
              have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
              simp only [N]
              push_cast
              rw [pow_succ]
              linarith
            exact mul_le_mul_of_nonneg_right hN1_le (by positivity)
        _ = 3 * M * ((2 : ℝ) ^ ℓ)⁻¹ := by
            dsimp only [h]
            have h2l : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
            field_simp [h2l]
    have h2l_sq : 0 ≤ ((2 : ℝ) ^ ℓ) ^ 2 / 16 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmul h2l_sq
    have h2l_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    have hL : ((2 : ℝ) ^ ℓ) ^ 2 / 16 * (16 * t ^ 2 * ‖S‖) = ((2 : ℝ) ^ ℓ * t) ^ 2 * ‖S‖ := by
      ring
    have hR : ((2 : ℝ) ^ ℓ) ^ 2 / 16 * (3 * M * ((2 : ℝ) ^ ℓ)⁻¹) =
        (3 / 16 * M) * (2 : ℝ) ^ ℓ := by field_simp [h2l_ne]
    linarith
  have hS_comb : ‖S‖ ≤ (2 * B + 3 / 16 * M) * ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2)) := by
    have hden_pos : 0 < 1 + ((2 : ℝ) ^ ℓ * t) ^ 2 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    linarith
  have hfac_pos : 0 < 2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) := by positivity
  rw [dyadicKernelReal, abs_mul, abs_of_pos hfac_pos]
  calc 2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
        |∑ n ∈ Finset.range N, dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * t)|
      ≤ 2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
          ((2 * B + 3 / 16 * M) * ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2))) :=
        mul_le_mul_of_nonneg_left (hcos_le.trans hS_comb) hfac_pos.le
    _ = (2 * (2 * B + 3 / 16 * M)) * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
          ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2)) := by ring
    _ ≤ (2 * (2 * B + 3 / 16 * M) + 1) * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
          ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2)) := by
        gcongr; linarith

/-! ### Lorentz-Majorant Maximal Bound and Periodic Window Lifting -/

/-- **Lorentz-majorant Hardy–Littlewood maximal inequality**: for every scale $R > 0$ and any
extended-norm-valued function $h : \mathbb{R} \to F$, convolution against the $L^1$-normalized
Lorentz kernel $R^{-1} / (1 + ((x - t)/R)^2)$ is bounded pointwise by $\pi$ times the centered
Hardy–Littlewood maximal function `centeredHLMaximal volume h x`. -/
theorem lintegral_lorentz_mul_le_centeredHLMaximal {F : Type*} [ENorm F]
    {R : ℝ} (hR : 0 < R) (h : ℝ → F) (x : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (R⁻¹ / (1 + ((x - t) / R) ^ 2)) * ‖h t‖ₑ ≤
      ENNReal.ofReal Real.pi * centeredHLMaximal volume h x := by
  let ψ : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
  have hψ_nn : ∀ y : ℝ, 0 ≤ ψ y := fun y ↦ by dsimp only [ψ]; positivity
  have hψ_rd : PaperLib.MeasureTheory.IsRadiallyDecreasing ψ := by
    rw [PaperLib.MeasureTheory.isRadiallyDecreasing_def]
    intro u v huv
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at huv
    have hsq : u ^ 2 ≤ v ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg u) huv 2
      rwa [sq_abs, sq_abs] at this
    exact inv_anti₀ (by positivity) (by linarith)
  have hψ_int : Integrable ψ (volume : Measure ℝ) := integrable_inv_one_add_sq
  have hψ_lint : ∫⁻ y : ℝ, ENNReal.ofReal (ψ y) = ENNReal.ofReal Real.pi := by
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (Eventually.of_forall hψ_nn),
      integral_univ_inv_one_add_sq]
  have hdom := lintegral_convDilate_le_mul_centeredHLMaximal hψ_nn hψ_rd hψ_int hR h x
  rw [hψ_lint] at hdom
  refine (le_of_eq ?_).trans hdom
  refine lintegral_congr fun t ↦ ?_
  rw [mul_comm, PaperLib.MeasureTheory.convDilate_apply]
  simp only [Module.finrank_self, pow_one, smul_eq_mul, ψ]
  congr 2
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (x - t)]

/-- Two-period indicator lift of a periodic function $g : \mathbb{T} \to F$ to
$(-1, 1] \subseteq \mathbb{R}$. -/
noncomputable def periodicLiftWindow {F : Type*} [Zero F] (g : UnitAddCircle → F) : ℝ → F :=
  (Ioc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ g (t : UnitAddCircle))

/-- Definitional unfolding of `periodicLiftWindow`. -/
lemma periodicLiftWindow_def {F : Type*} [Zero F] (g : UnitAddCircle → F) :
    periodicLiftWindow g = (Ioc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ g (t : UnitAddCircle)) := by
  rfl

private lemma measurePreserving_mk_Ioc_neg_one_zero :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (-1 : ℝ) 0)) volume := by
  simpa only [neg_add_cancel] using UnitAddCircle.measurePreserving_mk (-1)

private lemma measurePreserving_mk_Ioc_zero_one :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (0 : ℝ) 1)) volume := by
  simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0

private lemma periodicLiftWindow_eq_add {F : Type*} [AddMonoid F] (g : UnitAddCircle → F) :
    periodicLiftWindow g =
      (Ioc (-1 : ℝ) 0).indicator (fun t : ℝ ↦ g (t : UnitAddCircle)) +
      (Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ g (t : UnitAddCircle)) := by
  ext t
  simp only [periodicLiftWindow, Pi.add_apply, Set.indicator_apply, Set.mem_Ioc]
  by_cases h1 : -1 < t
  · by_cases h2 : t ≤ 0
    · have h3 : t ≤ 1 := by linarith
      have h4 : ¬ 0 < t := by linarith
      simp [h1, h2, h3, h4]
    · by_cases h3 : t ≤ 1
      · have h4 : 0 < t := by linarith
        simp [h1, h2, h3, h4]
      · simp [h1, h2, h3]
  · have h4 : ¬ 0 < t := by linarith
    simp [h1, h4]

/-- `periodicLiftWindow` preserves `AEStronglyMeasurable`. -/
@[fun_prop]
theorem aestronglyMeasurable_periodicLiftWindow {F : Type*} [NormedAddCommGroup F]
    {g : UnitAddCircle → F} (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (periodicLiftWindow g) (volume : Measure ℝ) := by
  rw [periodicLiftWindow_eq_add]
  have h1 : AEStronglyMeasurable
      ((Ioc (-1 : ℝ) 0).indicator (fun t : ℝ ↦ g (t : UnitAddCircle))) (volume : Measure ℝ) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hg.comp_measurePreserving measurePreserving_mk_Ioc_neg_one_zero)
  have h2 : AEStronglyMeasurable
      ((Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ g (t : UnitAddCircle))) (volume : Measure ℝ) :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      (hg.comp_measurePreserving measurePreserving_mk_Ioc_zero_one)
  exact h1.add h2

/-- For every exponent $1 \le q \le \infty$, the $L^q(\mathbb{R})$ norm of `periodicLiftWindow g`
is at most twice the $L^q(\mathbb{T})$ norm of $g$. -/
theorem eLpNorm_periodicLiftWindow_le {F : Type*} [NormedAddCommGroup F]
    {g : UnitAddCircle → F} {q : ℝ≥0∞} (hg : AEStronglyMeasurable g volume) (hq : 1 ≤ q) :
    eLpNorm (periodicLiftWindow g) q (volume : Measure ℝ) ≤ 2 * eLpNorm g q volume := by
  let h : ℝ → F := fun t ↦ g (t : UnitAddCircle)
  have hnorm1 : eLpNorm ((Ioc (-1 : ℝ) 0).indicator h) q volume = eLpNorm g q volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact eLpNorm_comp_measurePreserving hg measurePreserving_mk_Ioc_neg_one_zero
  have hnorm2 : eLpNorm ((Ioc (0 : ℝ) 1).indicator h) q volume = eLpNorm g q volume := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc.nullMeasurableSet]
    exact eLpNorm_comp_measurePreserving hg measurePreserving_mk_Ioc_zero_one
  calc eLpNorm (periodicLiftWindow g) q volume
      = eLpNorm ((Ioc (-1 : ℝ) 0).indicator h + (Ioc (0 : ℝ) 1).indicator h) q volume := by
        rw [periodicLiftWindow_eq_add]
    _ ≤ eLpNorm ((Ioc (-1 : ℝ) 0).indicator h) q volume +
          eLpNorm ((Ioc (0 : ℝ) 1).indicator h) q volume := eLpNorm_add_le hq
    _ = 2 * eLpNorm g q volume := by rw [hnorm1, hnorm2, two_mul]

/-- Pointwise $L^\infty$ bound for the centered Hardy–Littlewood maximal function of
`periodicLiftWindow ω`. -/
theorem centeredHLMaximal_periodicLiftWindow_le_eLpNorm_top {F : Type*} [NormedAddCommGroup F]
    {ω : UnitAddCircle → F} (hω : AEStronglyMeasurable ω volume) (x : ℝ) :
    centeredHLMaximal volume (periodicLiftWindow ω) x ≤
      eLpNorm ω ∞ (volume : Measure UnitAddCircle) := by
  have hae : ∀ᵐ u ∂(volume : Measure UnitAddCircle),
      ‖ω u‖ₑ ≤ eLpNorm ω ∞ (volume : Measure UnitAddCircle) := by
    rw [eLpNorm_exponent_top hω]
    exact ae_le_eLpNormEssSup
  have hae1 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioc (-1 : ℝ) 0)),
      ‖ω (t : UnitAddCircle)‖ₑ ≤ eLpNorm ω ∞ (volume : Measure UnitAddCircle) :=
    measurePreserving_mk_Ioc_neg_one_zero.quasiMeasurePreserving.ae hae
  have hae2 : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ‖ω (t : UnitAddCircle)‖ₑ ≤ eLpNorm ω ∞ (volume : Measure UnitAddCircle) :=
    measurePreserving_mk_Ioc_zero_one.quasiMeasurePreserving.ae hae
  have hae_all : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖periodicLiftWindow ω t‖ₑ ≤ eLpNorm ω ∞ (volume : Measure UnitAddCircle) := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae1 hae2
    filter_upwards [hae1, hae2] with t h1 h2
    by_cases ht : t ∈ Ioc (-1 : ℝ) 1
    · rw [periodicLiftWindow, Set.indicator_of_mem ht]
      rcases le_or_gt t 0 with ht0 | ht0
      · exact h1 ⟨ht.1, ht0⟩
      · exact h2 ⟨ht0, ht.2⟩
    · rw [periodicLiftWindow, Set.indicator_of_notMem ht, eNorm_zero]
      exact zero_le
  exact (centeredHLMaximal_le_eLpNormEssSup volume (periodicLiftWindow ω) x).trans
    (eLpNormEssSup_le_of_ae_eNorm_bound hae_all)

private lemma enorm_integral_circleDyadicKernel_le (α : ℝ) {Cα : ℝ} (hCα : 0 ≤ Cα)
    (hK : ∀ (ℓ : ℕ) (t : ℝ), |t| ≤ 1 / 2 →
      |dyadicKernelReal α ℓ t| ≤
        Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α) * ((2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * t) ^ 2)))
    (ℓ : ℕ) (f : UnitAddCircle → ℝ) {x : ℝ} (hx : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖∫ y : UnitAddCircle, circleDyadicKernel α ℓ ((x : UnitAddCircle) - y) * f y‖ₑ ≤
      ENNReal.ofReal (Real.pi * Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
        centeredHLMaximal volume (periodicLiftWindow f) x := by
  let R : ℝ := ((2 : ℝ) ^ ℓ)⁻¹
  have hR_pos : 0 < R := by positivity
  rw [← UnitAddCircle.integral_preimage (x - 1 / 2)]
  calc ‖∫ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          circleDyadicKernel α ℓ ((x : UnitAddCircle) - (t : UnitAddCircle)) *
            f (t : UnitAddCircle)‖ₑ
      ≤ ∫⁻ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          ‖circleDyadicKernel α ℓ ((x : UnitAddCircle) - (t : UnitAddCircle)) *
            f (t : UnitAddCircle)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Ioc (x - 1 / 2) (x - 1 / 2 + 1),
          ENNReal.ofReal (Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
            (ENNReal.ofReal (R⁻¹ / (1 + ((x - t) / R) ^ 2)) * ‖periodicLiftWindow f t‖ₑ) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        have hsub : ((x : UnitAddCircle) - (t : UnitAddCircle)) =
            ((x - t : ℝ) : UnitAddCircle) := (QuotientAddGroup.mk_sub _ x t).symm
        have hxt_abs : |x - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have ht_mem : t ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
        rw [hsub, circleDyadicKernel_coe, eNorm_mul,
          show periodicLiftWindow f t = f (t : UnitAddCircle) by
            simp [periodicLiftWindow, ht_mem],
          ← mul_assoc]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hR_eq : R⁻¹ / (1 + ((x - t) / R) ^ 2) =
            (2 : ℝ) ^ ℓ / (1 + ((2 : ℝ) ^ ℓ * (x - t)) ^ 2) := by
          simp only [R, inv_inv, div_inv_eq_mul, mul_comm (x - t)]
        rw [hR_eq]
        exact hK ℓ (x - t) hxt_abs
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
          (ENNReal.ofReal (R⁻¹ / (1 + ((x - t) / R) ^ 2)) * ‖periodicLiftWindow f t‖ₑ) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
          ∫⁻ t : ℝ, ENNReal.ofReal (R⁻¹ / (1 + ((x - t) / R) ^ 2)) *
            ‖periodicLiftWindow f t‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
          (ENNReal.ofReal Real.pi * centeredHLMaximal volume (periodicLiftWindow f) x) := by
        gcongr
        exact lintegral_lorentz_mul_le_centeredHLMaximal hR_pos (periodicLiftWindow f) x
    _ = ENNReal.ofReal (Real.pi * Cα * (2 : ℝ) ^ ((ℓ : ℝ) * α)) *
          centeredHLMaximal volume (periodicLiftWindow f) x := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]

/-! ### Dyadic Frequency Blocks, Convolution Representation, and $L^2$ Convergence -/

private lemma volume_eq_haar_periodicDyadic :
    (volume : Measure UnitAddCircle) = (haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma fourier_sub_periodicDyadic (m : ℤ) (u y : UnitAddCircle) :
    fourier (T := 1) m (u - y) = fourier (T := 1) (-m) y * fourier (T := 1) m u := by
  rw [fourier_apply, smul_sub, sub_eq_add_neg, toCircle_add, Circle.coe_mul, ← fourier_apply,
    fourier_neg', ← fourier_neg, mul_comm]

private lemma sum_Icc_neg_eq {M : Type*} [AddCommMonoid M] (F : ℤ → M) (N : ℕ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F k) =
      F 0 + ∑ n ∈ Finset.range N, (F ((n + 1 : ℕ) : ℤ) + F (-((n + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsub : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ))
          (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ))
        (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsub, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    ac_rfl

private noncomputable def dyadicBlock (j : ℝ) (ℓ : ℕ) (ω : UnitAddCircle → ℝ)
    (u : UnitAddCircle) : ℝ :=
  (∑ k ∈ Finset.Icc (-((2 ^ (ℓ + 1) : ℕ) : ℤ)) ((2 ^ (ℓ + 1) : ℕ) : ℤ),
    ((fracLaplacianSymbol j k * dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
      circleFourierCoeff ω k * fourier (T := 1) k u).re

/-- Smooth dyadic Littlewood–Paley partial sum
$\sum_{\ell = 0}^N \Delta_\ell \Lambda_h^j \omega$ on `UnitAddCircle`. -/
noncomputable def dyadicPartialSum (j : ℝ) (N : ℕ) (ω : UnitAddCircle → ℝ)
    (u : UnitAddCircle) : ℝ :=
  ∑ ℓ ∈ Finset.range (N + 1), dyadicBlock j ℓ ω u

private lemma continuous_dyadicBlock (j : ℝ) (ℓ : ℕ) (ω : UnitAddCircle → ℝ) :
    Continuous (dyadicBlock j ℓ ω) := by
  change Continuous fun u ↦
    (∑ k ∈ Finset.Icc (-((2 ^ (ℓ + 1) : ℕ) : ℤ)) ((2 ^ (ℓ + 1) : ℕ) : ℤ),
      ((fracLaplacianSymbol j k * dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
        circleFourierCoeff ω k * fourier (T := 1) k u).re
  fun_prop

/-- Every dyadic partial sum `dyadicPartialSum j N ω` is continuous on `UnitAddCircle`. -/
@[fun_prop]
theorem continuous_dyadicPartialSum (j : ℝ) (N : ℕ) (ω : UnitAddCircle → ℝ) :
    Continuous (dyadicPartialSum j N ω) := by
  have hblk (ℓ : ℕ) : Continuous (dyadicBlock j ℓ ω) := continuous_dyadicBlock j ℓ ω
  change Continuous fun u ↦ ∑ ℓ ∈ Finset.range (N + 1), dyadicBlock j ℓ ω u
  fun_prop

private lemma memLp_dyadicPartialSum_two (j : ℝ) (N : ℕ) (ω : UnitAddCircle → ℝ) :
    MemLp (dyadicPartialSum j N ω) 2 volume := by
  have hcont := continuous_dyadicPartialSum j N ω
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable B (Eventually.of_forall fun u ↦ hB u (mem_univ u))

private lemma circleDyadicKernel_conv_eq (α : ℝ) (ℓ : ℕ) {f : UnitAddCircle → ℝ}
    (hf_int : Integrable f volume) (u : UnitAddCircle) :
    ∫ y : UnitAddCircle, circleDyadicKernel α ℓ (u - y) * f y =
      (∑ k ∈ Finset.Icc (-((2 ^ (ℓ + 1) : ℕ) : ℤ)) ((2 ^ (ℓ + 1) : ℕ) : ℤ),
        ((fracLaplacianSymbol α k * dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
          circleFourierCoeff f k * fourier (T := 1) k u).re := by
  have hf_int_haar : Integrable f haarAddCircle := volume_eq_haar_periodicDyadic ▸ hf_int
  have hsym (n : ℕ) : (2 : ℝ) ^ ((ℓ : ℝ) * α) *
      dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) =
      fracLaplacianSymbol α ((n + 1 : ℕ) : ℤ) *
        dyadicPsi (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) := by
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ := by positivity
    have hsym_eval : dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) =
        (2 * Real.pi * (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ)) ^ α *
          dyadicPsi (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) := by
      rw [dyadicSymbolFun]; split_ifs; rfl
    rw [hsym_eval, fracLaplacianSymbol_apply, Int.cast_natCast,
      abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)), ← mul_assoc,
      Real.rpow_mul zero_le_two, Real.rpow_natCast,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    have h2l : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [h2l]
  have hpair (n : ℕ) :
      ((((fracLaplacianSymbol α ((n + 1 : ℕ) : ℤ) *
          dyadicPsi (|(((n + 1 : ℕ) : ℤ) : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
          circleFourierCoeff f ((n + 1 : ℕ) : ℤ) * fourier (T := 1) ((n + 1 : ℕ) : ℤ) u) +
        (((fracLaplacianSymbol α (-((n + 1 : ℕ) : ℤ)) *
          dyadicPsi (|((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
          circleFourierCoeff f (-((n + 1 : ℕ) : ℤ)) *
            fourier (T := 1) (-((n + 1 : ℕ) : ℤ)) u)).re =
      2 * ((2 : ℝ) ^ ((ℓ : ℝ) * α) * dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ)) *
        ∫ y : UnitAddCircle, (fourier (T := 1) ((n + 1 : ℕ) : ℤ) (u - y)).re * f y := by
    set m : ℤ := ((n + 1 : ℕ) : ℤ)
    have hm_abs : |(m : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
      simp only [m, Int.cast_natCast]
      exact abs_of_pos (by positivity)
    have hconj :
        (((fracLaplacianSymbol α (-m) * dyadicPsi (|((-m : ℤ) : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
          circleFourierCoeff f (-m) * fourier (T := 1) (-m) u) =
        conj ((((fracLaplacianSymbol α m * dyadicPsi (|(m : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
          circleFourierCoeff f m * fourier (T := 1) m u)) := by
      rw [fracLaplacianSymbol_neg, Int.cast_neg, abs_neg, circleFourierCoeff_neg_freq, fourier_neg,
        map_mul, map_mul, Complex.conj_ofReal]
    rw [hconj, Complex.add_conj, Complex.ofReal_re, hm_abs, ← hsym n, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_assoc]
    refine congr_arg _ ?_
    have hcoeff : circleFourierCoeff f m * fourier (T := 1) m u =
        ∫ y : UnitAddCircle, fourier (T := 1) m (u - y) * (f y : ℂ) ∂haarAddCircle := by
      rw [circleFourierCoeff_def, fourierCoeff, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [smul_eq_mul, fourier_sub_periodicDyadic]; ring
    have hintC : Integrable (fun y : UnitAddCircle ↦ fourier (T := 1) m (u - y) * (f y : ℂ))
        haarAddCircle := by
      have hfC : Integrable (fun y : UnitAddCircle ↦ (f y : ℂ)) haarAddCircle :=
        Complex.ofRealCLM.integrable_comp hf_int_haar
      have hcont : Continuous (fun y : UnitAddCircle ↦ fourier (T := 1) m (u - y)) :=
        (fourier (T := 1) m).continuous.comp (continuous_const.sub continuous_id)
      exact Integrable.bdd_mul (c := 1) hfC hcont.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by simp [fourier_apply])
    rw [hcoeff, volume_eq_haar_periodicDyadic, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hintC]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [sum_Icc_neg_eq, Complex.add_re, Complex.re_sum]
  have hzero : ((((fracLaplacianSymbol α 0 * dyadicPsi (|((0 : ℤ) : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
      circleFourierCoeff f 0 * fourier (T := 1) 0 u)).re = 0 := by
    simp only [Int.cast_zero, abs_zero, zero_div,
      dyadicPsi_eq_zero_of_le_half (by norm_num : |(0 : ℝ)| ≤ 1 / 2), mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.zero_re]
  rw [hzero, zero_add, Finset.sum_congr rfl fun n _ ↦ hpair n]
  simp_rw [circleDyadicKernel, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
  · intro n _
    have hcont : Continuous (fun y : UnitAddCircle ↦
        2 * (2 : ℝ) ^ ((ℓ : ℝ) * α) *
          (dyadicSymbolFun α (((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
            (fourier (T := 1) ((n + 1 : ℕ) : ℤ) (u - y)).re)) := by
      fun_prop
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine (Integrable.bdd_mul hf_int hcont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hB y (mem_univ y))).congr (Eventually.of_forall fun y ↦ ?_)
    ring

private lemma dyadicBlock_eq_integral_fracLaplacian (j m : ℝ) (ℓ : ℕ) {ω : UnitAddCircle → ℝ}
    (hdom_m : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) ω)
    (u : UnitAddCircle) :
    dyadicBlock j ℓ ω u =
      ∫ y : UnitAddCircle, circleDyadicKernel (j - m) ℓ (u - y) * circleFracLaplacian m ω y := by
  have hg_int : Integrable (circleFracLaplacian m ω) volume := by
    have hg2 : MemLp (circleFracLaplacian m ω) 2 volume := by
      rw [circleFracLaplacian_def]; exact memLp_circleMultiplier_two _ _
    exact hg2.integrable one_le_two
  rw [circleDyadicKernel_conv_eq (j - m) ℓ hg_int u, dyadicBlock]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, abs_zero, zero_div,
      dyadicPsi_eq_zero_of_le_half (by norm_num : |(0 : ℝ)| ≤ 1 / 2), mul_zero,
      Complex.ofReal_zero, zero_mul]
  · rw [circleFracLaplacian_def,
      circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm m) hdom_m k]
    have hpow : fracLaplacianSymbol (j - m) k * fracLaplacianSymbol m k =
        fracLaplacianSymbol j k := by
      rw [fracLaplacianSymbol_mul_of_ne_zero (j - m) m hk, sub_add_cancel]
    have hcoef : ((fracLaplacianSymbol (j - m) k *
        dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) * (fracLaplacianSymbol m k : ℂ) =
        ((fracLaplacianSymbol j k * dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, show fracLaplacianSymbol (j - m) k *
        dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) * fracLaplacianSymbol m k =
        (fracLaplacianSymbol (j - m) k * fracLaplacianSymbol m k) *
          dyadicPsi (|(k : ℝ)| / (2 : ℝ) ^ ℓ) by ring, hpow]
    rw [← mul_assoc _ (fracLaplacianSymbol m k : ℂ), hcoef]

private lemma circleFourierCoeff_dyadicPartialSum {j : ℝ} (hj : 0 < j) (N : ℕ)
    {ω : UnitAddCircle → ℝ}
    (hdom_j : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) ω) (k : ℤ) :
    circleFourierCoeff (dyadicPartialSum j N ω) k =
      ((dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) : ℝ) : ℂ) *
        circleFourierCoeff (circleFracLaplacian j ω) k := by
  let h := circleFracLaplacian j ω
  let M : ℕ := 2 ^ (N + 1)
  let c : ℤ → ℂ := fun n ↦
    ((dyadicBump (|(n : ℝ)| / (2 : ℝ) ^ N) : ℝ) : ℂ) * circleFourierCoeff h n
  have hcoeff_h (n : ℤ) :
      circleFourierCoeff h n = (fracLaplacianSymbol j n : ℂ) * circleFourierCoeff ω n := by
    rw [show h = circleMultiplier (fun n ↦ (fracLaplacianSymbol j n : ℂ)) ω from
      circleFracLaplacian_def j ω]
    exact circleFourierCoeff_circleMultiplier (fracLaplacianSymbol_conj_symm j) hdom_j n
  have hpartial_eq (u : UnitAddCircle) :
      dyadicPartialSum j N ω u =
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c n * fourier (T := 1) n u).re := by
    rw [dyadicPartialSum]
    have hblk (ℓ : ℕ) (hℓ : ℓ ∈ Finset.range (N + 1)) :
        dyadicBlock j ℓ ω u =
          (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((dyadicPsi (|(n : ℝ)| / (2 : ℝ) ^ ℓ) : ℝ) : ℂ) *
              circleFourierCoeff h n * fourier (T := 1) n u).re := by
      have hℓN : ℓ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      have hsub : Finset.Icc (-((2 ^ (ℓ + 1) : ℕ) : ℤ)) ((2 ^ (ℓ + 1) : ℕ) : ℤ) ⊆
          Finset.Icc (-(M : ℤ)) (M : ℤ) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        have hpow : ((2 ^ (ℓ + 1) : ℕ) : ℤ) ≤ (M : ℤ) :=
          Int.ofNat_le.mpr (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hℓN 1))
        exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
      rw [dyadicBlock]
      congr 1
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hcoeff_h n, Complex.ofReal_mul]; ring
      · intro n _ hn
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        have habs : ((2 ^ (ℓ + 1) : ℕ) : ℝ) ≤ |(n : ℝ)| := by
          have hnn : (0 : ℤ) ≤ ((2 ^ (ℓ + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
          have hlt : ((2 ^ (ℓ + 1) : ℕ) : ℤ) < |n| := by
            rcases hn with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          exact_mod_cast hlt.le
        have hdiv : 2 ≤ |(|(n : ℝ)| / (2 : ℝ) ^ ℓ)| := by
          rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity), mul_comm, ← pow_succ]
          exact_mod_cast habs
        rw [dyadicPsi_eq_zero_of_two_le hdiv, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl hblk, ← Complex.re_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp only [c, hcoeff_h 0, fracLaplacianSymbol_zero_freq_of_ne hj.ne',
        Complex.ofReal_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    · simp_rw [← Finset.sum_mul]
      rw [← Complex.ofReal_sum, sum_dyadicPsi_range N hn]
  have hc_neg (n : ℤ) : c (-n) = conj (c n) := by
    simp only [c, Int.cast_neg, abs_neg, circleFourierCoeff_neg_freq, map_mul, Complex.conj_ofReal]
  have hreal (u : UnitAddCircle) :
      (dyadicPartialSum j N ω u : ℂ) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c n * fourier (T := 1) n u := by
    rw [hpartial_eq u]
    refine Complex.conj_eq_iff_re.mp ?_
    rw [map_sum]
    refine (Finset.sum_bij (fun n _ ↦ -n) ?_ ?_ ?_ ?_).symm
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n₁ _ n₂ _ heq; omega
    · intro n hn; exact ⟨-n, by simp only [Finset.mem_Icc] at hn ⊢; omega, neg_neg n⟩
    · intro n _; rw [map_mul, ← fourier_neg, hc_neg n, starRingEnd_self_apply, neg_neg]
  rw [circleFourierCoeff_def, funext hreal, fourierCoeff]
  simp_rw [smul_eq_mul]
  have hpush : ∫ u : UnitAddCircle, fourier (T := 1) (-k) u *
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c n * fourier (T := 1) n u ∂haarAddCircle =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c n *
        fourierCoeff (T := 1) (fourier (T := 1) n) k := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [fourierCoeff, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      simp only [smul_eq_mul]; ring
    · intro n _
      have hcont : Continuous (fun u : UnitAddCircle ↦
          fourier (T := 1) (-k) u * (c n * fourier (T := 1) n u)) := by fun_prop
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hres : (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      c n * fourierCoeff (T := 1) (fourier (T := 1) n) k) = c k := by
    simp_rw [fourierCoeff_fourier, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hkM
    · rfl
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hkM
      have habs : (M : ℝ) ≤ |(k : ℝ)| := by
        have hnn : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg _
        have hlt : (M : ℤ) < |k| := by
          rcases hkM with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact_mod_cast hlt.le
      have hdiv : 2 ≤ |(|(k : ℝ)| / (2 : ℝ) ^ N)| := by
        rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity), mul_comm, ← pow_succ]
        exact_mod_cast habs
      simp only [c, dyadicBump_eq_zero hdiv, Complex.ofReal_zero, zero_mul]
  exact hpush.trans hres

/-- The smooth dyadic partial sums `dyadicPartialSum j N ω` converge in Haar measure to
`circleFracLaplacian j ω` as $N \to \infty$ whenever $j > 0$ and
$\omega \in \mathcal{D}(\Lambda_h^j)$. -/
theorem tendstoInMeasure_dyadicPartialSum {j : ℝ} (hj : 0 < j) {ω : UnitAddCircle → ℝ}
    (hdom_j : MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) ω) :
    TendstoInMeasure (volume : Measure UnitAddCircle) (fun N ↦ dyadicPartialSum j N ω)
      atTop (circleFracLaplacian j ω) := by
  let h := circleFracLaplacian j ω
  have hh2 : MemLp h 2 volume := by
    rw [show h = circleMultiplier (fun k ↦ (fracLaplacianSymbol j k : ℂ)) ω from
      circleFracLaplacian_def j ω]
    exact memLp_circleMultiplier_two _ _
  have hsum : Summable (fun k : ℤ ↦ ‖circleFourierCoeff h k‖ ^ 2) :=
    summable_sq_circleFourierCoeff hh2
  have hsq_eq (N : ℕ) : lpNorm (dyadicPartialSum j N ω - h) 2 volume ^ 2 =
      ∑' k : ℤ, |dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) - 1| ^ 2 *
        ‖circleFourierCoeff h k‖ ^ 2 := by
    have hSN2 : MemLp (dyadicPartialSum j N ω) 2 volume := memLp_dyadicPartialSum_two j N ω
    rw [lpNorm_two_sq_eq_tsum_circleFourierCoeff (hSN2.sub hh2)]
    congr 1 with k
    have hcoeff : circleFourierCoeff (dyadicPartialSum j N ω - h) k =
        ((dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) - 1 : ℝ) : ℂ) * circleFourierCoeff h k := by
      rw [show dyadicPartialSum j N ω - h = dyadicPartialSum j N ω + (-1 : ℝ) • h by
            ext u; simp [sub_eq_add_neg],
        circleFourierCoeff_add (hSN2.integrable one_le_two)
          ((hh2.integrable one_le_two).smul (-1)),
        circleFourierCoeff_dyadicPartialSum hj N hdom_j k, circleFourierCoeff_smul]
      push_cast; ring
    rw [hcoeff, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  have htend_sq : Tendsto (fun N : ℕ ↦ lpNorm (dyadicPartialSum j N ω - h) 2 volume ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hsq_eq]
    have htend' : Tendsto
        (fun N : ℕ ↦ ∑' k : ℤ, |dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) - 1| ^ 2 *
          ‖circleFourierCoeff h k‖ ^ 2)
        atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_)
        (Eventually.of_forall fun N k ↦ ?_)
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt |(k : ℝ)|
        refine Filter.eventually_atTop.mpr ⟨M, fun N hN ↦ ?_⟩
        have hle : |(k : ℝ)| / (2 : ℝ) ^ N ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ N := by
            have : M ≤ 2 ^ N := hN.trans (Nat.lt_two_pow_self.le)
            exact_mod_cast this
          exact hM.le.trans hM_le
        have h1 : dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) = 1 :=
          dyadicBump_eq_one (by rwa [abs_of_nonneg (by positivity)])
        simp [h1]
      · rw [Real.norm_of_nonneg (by positivity)]
        have hbd : |dyadicBump (|(k : ℝ)| / (2 : ℝ) ^ N) - 1| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [dyadicBump.nonneg (x := |(k : ℝ)| / (2 : ℝ) ^ N)],
            by linarith [dyadicBump.le_one (x := |(k : ℝ)| / (2 : ℝ) ^ N)]⟩
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by simpa using pow_le_pow_left₀ (abs_nonneg _) hbd 2)
    simpa only [tsum_zero] using htend'
  have htend_lp : Tendsto (fun N : ℕ ↦ lpNorm (dyadicPartialSum j N ω - h) 2 volume)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun N ↦ Real.sqrt_sq lpNorm_nonneg
  have htend_eLp : Tendsto (fun N : ℕ ↦ eLpNorm (dyadicPartialSum j N ω - h) 2 volume)
      atTop (𝓝 0) := by
    have hof := (ENNReal.continuous_ofReal.tendsto 0).comp htend_lp
    rw [ENNReal.ofReal_zero] at hof
    refine hof.congr fun N ↦ ?_
    exact ENNReal.ofReal_toReal ((memLp_dyadicPartialSum_two j N ω).sub hh2).eLpNorm_lt_top.ne
  exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend_eLp

/-! ### Hedberg Dyadic Optimization and Uniform $L^{qm/j}$ Estimate -/

/-- **Discrete Hedberg dyadic optimization inequality**: for $0 < j < m$ and constants
$C_1, C_2 > 0$, summing $\min(C_1 2^{\ell j} A, C_2 2^{\ell(j - m)} B)$ over $0 \le \ell \le N$ is
bounded uniformly in $N$ by a constant multiple of $A^{1 - j/m} B^{j/m}$. -/
theorem sum_min_dyadic_le {j m C₁ C₂ : ℝ} (hj : 0 < j) (hjm : j < m)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ) (A B : ℝ≥0∞) (hA_top : A ≠ ∞) :
    ∑ ℓ ∈ Finset.range (N + 1),
        min (ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j)) * A)
            (ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m))) * B) ≤
      ENNReal.ofReal (C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) + C₂ / (1 - (2 : ℝ) ^ (j - m))) *
        A ^ (1 - j / m) * B ^ (j / m) := by
  have hm : 0 < m := hj.trans hjm
  have hθ0 : 0 < j / m := div_pos hj hm
  have hθ1 : 0 < 1 - j / m := sub_pos.mpr ((div_lt_one hm).mpr hjm)
  have h2j_gt : 1 < (2 : ℝ) ^ j := Real.one_lt_rpow one_lt_two hj
  have h2jm_lt : (2 : ℝ) ^ (j - m) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hjm)
  set CH : ℝ := C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) + C₂ / (1 - (2 : ℝ) ^ (j - m))
  have hCH_pos : 0 < CH := add_pos (div_pos (mul_pos hC₁ (by positivity)) (sub_pos.mpr h2j_gt))
    (div_pos hC₂ (sub_pos.mpr h2jm_lt))
  rcases eq_or_ne A 0 with rfl | hA0
  · refine (Finset.sum_le_sum fun ℓ _ ↦ (min_le_left _ _).trans_eq (mul_zero _)).trans ?_
    simp
  rcases eq_or_ne B 0 with rfl | hB0
  · refine (Finset.sum_le_sum fun ℓ _ ↦ (min_le_right _ _).trans_eq (mul_zero _)).trans ?_
    simp
  rcases eq_or_ne B ∞ with rfl | hB_top
  · have hAθ : A ^ (1 - j / m) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact hA0 h; linarith]
    rw [ENNReal.top_rpow_of_pos hθ0,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hCH_pos).ne' hAθ)]
    exact le_top
  set a : ℝ := A.toReal
  set b : ℝ := B.toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hA_top
  have hb : 0 < b := ENNReal.toReal_pos hB0 hB_top
  have hA_eq : A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hA_top).symm
  have hB_eq : B = ENNReal.ofReal b := (ENNReal.ofReal_toReal hB_top).symm
  rw [hA_eq, hB_eq]
  have hRHS : ENNReal.ofReal CH * ENNReal.ofReal a ^ (1 - j / m) * ENNReal.ofReal b ^ (j / m) =
      ENNReal.ofReal (CH * a ^ (1 - j / m) * b ^ (j / m)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCH_pos.le,
      ENNReal.ofReal_rpow_of_pos ha, ENNReal.ofReal_rpow_of_pos hb]
  have hLHS : ∑ ℓ ∈ Finset.range (N + 1),
        min (ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j)) * ENNReal.ofReal a)
            (ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m))) * ENNReal.ofReal b) =
      ENNReal.ofReal (∑ ℓ ∈ Finset.range (N + 1),
        min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a)
            (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ le_min (by positivity) (by positivity))]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_min]
  rw [hLHS, hRHS]
  refine ENNReal.ofReal_le_ofReal ?_
  set r : ℝ := (2 : ℝ) ^ (j - m)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := h2jm_lt
  have hgeom_r (K : ℕ) : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne]
    have hnum : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr0.le K]
    rw [show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne; field_simp; ring]
    exact div_le_div_of_nonneg_right hnum (sub_pos.mpr hr1).le
  by_cases hba : b ≤ a
  · calc ∑ ℓ ∈ Finset.range (N + 1),
            min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)
        ≤ ∑ ℓ ∈ Finset.range (N + 1), C₂ * r ^ ℓ * b := by
          refine Finset.sum_le_sum fun ℓ _ ↦ (min_le_right _ _).trans_eq ?_
          rw [show (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) = r ^ ℓ by
            rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]]
      _ = C₂ * b * ∑ ℓ ∈ Finset.range (N + 1), r ^ ℓ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C₂ * b * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (hgeom_r (N + 1)) (by positivity)
      _ = C₂ / (1 - r) * b := by ring
      _ ≤ C₂ / (1 - r) * (a ^ (1 - j / m) * b ^ (j / m)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc b = b ^ (1 - j / m) * b ^ (j / m) := by
                rw [← Real.rpow_add hb, sub_add_cancel, Real.rpow_one]
            _ ≤ a ^ (1 - j / m) * b ^ (j / m) := by gcongr
      _ ≤ CH * a ^ (1 - j / m) * b ^ (j / m) := by
          rw [mul_assoc CH]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (div_nonneg (mul_nonneg hC₁.le (by positivity))
              (sub_pos.mpr h2j_gt).le))
            (by positivity)
  · push Not at hba
    set t : ℝ := (b / a) ^ (1 / m)
    have ht1 : 1 < t := Real.one_lt_rpow ((one_lt_div ha).mpr hba) (by positivity)
    have hex : ∃ n : ℕ, t < (2 : ℝ) ^ n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t one_lt_two
      exact ⟨n, hn⟩
    classical
    set K := Nat.find hex with hK_def
    have hK_pos : 0 < K := by
      by_contra h0
      have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : t < (2 : ℝ) ^ K := Nat.find_spec hex
      rw [hK0, pow_zero] at hspec
      linarith
    let L := K - 1
    have hL_succ : L + 1 = K := Nat.sub_add_cancel hK_pos
    have hL_le : (2 : ℝ) ^ L ≤ t := le_of_not_gt (Nat.find_min hex (by omega))
    have hL_gt : t < (2 : ℝ) ^ (L + 1) := by
      have hspec : t < (2 : ℝ) ^ K := Nat.find_spec hex
      rwa [← hL_succ] at hspec
    have hsplit : ∑ ℓ ∈ Finset.range (N + 1),
          min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b) =
        (∑ ℓ ∈ (Finset.range (N + 1)).filter (· ≤ L),
          min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)) +
        (∑ ℓ ∈ (Finset.range (N + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ L),
          min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hlow : (∑ ℓ ∈ (Finset.range (N + 1)).filter (· ≤ L),
          min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)) ≤
        C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) * (a ^ (1 - j / m) * b ^ (j / m)) := by
      have hsub : (Finset.range (N + 1)).filter (· ≤ L) ⊆ Finset.range (L + 1) := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ.2)
      calc ∑ ℓ ∈ (Finset.range (N + 1)).filter (· ≤ L),
              min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)
          ≤ ∑ ℓ ∈ (Finset.range (N + 1)).filter (· ≤ L), C₁ * ((2 : ℝ) ^ j) ^ ℓ * a := by
            refine Finset.sum_le_sum fun ℓ _ ↦ (min_le_left _ _).trans_eq ?_
            rw [show (2 : ℝ) ^ ((ℓ : ℝ) * j) = ((2 : ℝ) ^ j) ^ ℓ by
              rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]]
        _ ≤ ∑ ℓ ∈ Finset.range (L + 1), C₁ * ((2 : ℝ) ^ j) ^ ℓ * a :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = C₁ * a * ∑ ℓ ∈ Finset.range (L + 1), ((2 : ℝ) ^ j) ^ ℓ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = C₁ * a * ((((2 : ℝ) ^ j) ^ (L + 1) - 1) / ((2 : ℝ) ^ j - 1)) := by
            rw [geom_sum_eq h2j_gt.ne']
        _ ≤ C₁ * a * (((2 : ℝ) ^ j) ^ (L + 1) / ((2 : ℝ) ^ j - 1)) := by
            gcongr; linarith
        _ = C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) * (((2 : ℝ) ^ L) ^ j * a) := by
            rw [pow_succ, ← Real.rpow_natCast ((2 : ℝ) ^ j) L,
              ← Real.rpow_mul zero_le_two, mul_comm j (L : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_natCast]
            ring
        _ ≤ C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) * (a ^ (1 - j / m) * b ^ (j / m)) := by
            refine mul_le_mul_of_nonneg_left ?_
              (div_nonneg (mul_nonneg hC₁.le (by positivity)) (sub_pos.mpr h2j_gt).le)
            calc ((2 : ℝ) ^ L) ^ j * a
                ≤ t ^ j * a := by gcongr
              _ = (b / a) ^ (j / m) * a := by
                  dsimp only [t]
                  rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
              _ = a ^ (1 - j / m) * b ^ (j / m) := by
                  rw [Real.div_rpow hb.le ha.le, Real.rpow_sub ha, Real.rpow_one]
                  field_simp
    have hhigh : (∑ ℓ ∈ (Finset.range (N + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ L),
          min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)) ≤
        C₂ / (1 - r) * (a ^ (1 - j / m) * b ^ (j / m)) := by
      have hsub : (Finset.range (N + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ L) ⊆
          Finset.Ico (L + 1) (N + 1) := by
        intro ℓ hℓ
        rw [Finset.mem_filter, Finset.mem_range] at hℓ
        exact Finset.mem_Ico.mpr ⟨by omega, hℓ.1⟩
      have hico_le : ∑ ℓ ∈ Finset.Ico (L + 1) (N + 1), C₂ * r ^ ℓ * b ≤
          C₂ * b * (r ^ (L + 1) / (1 - r)) := by
        by_cases hLN : L + 1 ≤ N + 1
        · rw [Finset.sum_Ico_eq_sum_range]
          calc ∑ k ∈ Finset.range (N + 1 - (L + 1)), C₂ * r ^ (L + 1 + k) * b
              = C₂ * b * r ^ (L + 1) * ∑ k ∈ Finset.range (N + 1 - (L + 1)), r ^ k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
            _ ≤ C₂ * b * r ^ (L + 1) * (1 / (1 - r)) :=
                mul_le_mul_of_nonneg_left (hgeom_r _) (by positivity)
            _ = C₂ * b * (r ^ (L + 1) / (1 - r)) := by ring
        · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
          exact mul_nonneg (by positivity) (div_nonneg (pow_nonneg hr0.le _) (sub_pos.mpr hr1).le)
      calc ∑ ℓ ∈ (Finset.range (N + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ L),
              min (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j) * a) (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) * b)
          ≤ ∑ ℓ ∈ (Finset.range (N + 1)).filter (fun ℓ ↦ ¬ ℓ ≤ L), C₂ * r ^ ℓ * b := by
            refine Finset.sum_le_sum fun ℓ _ ↦ (min_le_right _ _).trans_eq ?_
            rw [show (2 : ℝ) ^ ((ℓ : ℝ) * (j - m)) = r ^ ℓ by
              rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]]
        _ ≤ ∑ ℓ ∈ Finset.Ico (L + 1) (N + 1), C₂ * r ^ ℓ * b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ ≤ C₂ * b * (r ^ (L + 1) / (1 - r)) := hico_le
        _ = C₂ / (1 - r) * (((2 : ℝ) ^ (L + 1)) ^ (j - m) * b) := by
            rw [← Real.rpow_natCast r (L + 1), show r = (2 : ℝ) ^ (j - m) from rfl,
              ← Real.rpow_mul zero_le_two, mul_comm (j - m), Real.rpow_mul zero_le_two,
              Real.rpow_natCast]
            ring
        _ ≤ C₂ / (1 - r) * (a ^ (1 - j / m) * b ^ (j / m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC₂.le (sub_pos.mpr hr1).le)
            calc ((2 : ℝ) ^ (L + 1)) ^ (j - m) * b
                ≤ t ^ (j - m) * b :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans ht1) hL_gt.le
                      (sub_nonpos.mpr hjm.le)) hb.le
              _ = (b / a) ^ (j / m - 1) * b := by
                  dsimp only [t]
                  rw [← Real.rpow_mul (by positivity),
                    show 1 / m * (j - m) = j / m - 1 by field_simp [hm.ne']]
              _ = a ^ (1 - j / m) * b ^ (j / m) := by
                  rw [Real.div_rpow hb.le ha.le, Real.rpow_sub_one hb.ne',
                    show j / m - 1 = -(1 - j / m) by ring, Real.rpow_neg ha.le,
                    div_inv_eq_mul, mul_right_comm, div_mul_cancel₀ _ hb.ne', mul_comm]
    rw [hsplit]
    calc _ ≤ C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) * (a ^ (1 - j / m) * b ^ (j / m)) +
            C₂ / (1 - r) * (a ^ (1 - j / m) * b ^ (j / m)) := add_le_add hlow hhigh
      _ = CH * a ^ (1 - j / m) * b ^ (j / m) := by ring

/-- **Uniform $L^{qm/j}(\mathbb{T})$ Brezis–Mironescu estimate for smooth dyadic partial sums**:
for all fractional orders $0 < j < m$ and every exponent $1 < q \le \infty$, there exists a
constant $C > 0$, independent of $N$ and $\omega$, such that
`eLpNorm (dyadicPartialSum j N ω) (q * ENNReal.ofReal (m / j)) volume` is controlled by
`ENNReal.ofReal C * eLpNorm ω ∞ volume ^ (1 - j / m) * eLpNorm (circleFracLaplacian m ω) q volume ^
(j / m)`. -/
theorem exists_dyadicPartialSum_eLpNorm_bound {j m : ℝ} {q : ℝ≥0∞}
    (hj : 0 < j) (hjm : j < m) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : UnitAddCircle → ℝ,
      MemLp ω ∞ volume →
      MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) ω →
      ∀ N : ℕ,
        eLpNorm (dyadicPartialSum j N ω) (q * ENNReal.ofReal (m / j)) volume ≤
          ENNReal.ofReal C * eLpNorm ω ∞ volume ^ (1 - j / m) *
            eLpNorm (circleFracLaplacian m ω) q volume ^ (j / m) := by
  have hm : 0 < m := hj.trans hjm
  have hθ0 : 0 < j / m := div_pos hj hm
  have hmj_pos : 0 < m / j := div_pos hm hj
  set p : ℝ≥0∞ := q * ENNReal.ofReal (m / j)
  obtain ⟨Cj, hCj_pos, hKj⟩ := exists_dyadicKernelReal_bound j
  obtain ⟨Cjm, hCjm_pos, hKjm⟩ := exists_dyadicKernelReal_bound (j - m)
  have h2j_gt : 1 < (2 : ℝ) ^ j := Real.one_lt_rpow one_lt_two hj
  have h2jm_lt : (2 : ℝ) ^ (j - m) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hjm)
  set C₁ : ℝ := Real.pi * Cj
  set C₂ : ℝ := Real.pi * Cjm
  have hC₁_pos : 0 < C₁ := mul_pos Real.pi_pos hCj_pos
  have hC₂_pos : 0 < C₂ := mul_pos Real.pi_pos hCjm_pos
  set CH : ℝ := C₁ * (2 : ℝ) ^ j / ((2 : ℝ) ^ j - 1) + C₂ / (1 - (2 : ℝ) ^ (j - m))
  have hCH_pos : 0 < CH := add_pos (div_pos (mul_pos hC₁_pos (by positivity)) (sub_pos.mpr h2j_gt))
    (div_pos hC₂_pos (sub_pos.mpr h2jm_lt))
  set K_HL : ℝ≥0∞ := hlStrongLpConst (3 ^ Module.finrank ℝ ℝ) q
  have hK_ne_top : K_HL ≠ ∞ := hlStrongLpConst_ne_top (by finiteness) hq
  set C_tot : ℝ := CH * (2 * (K_HL.toReal + 1)) ^ (j / m)
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot, hC_tot_pos, fun ω hω_top hdom_m N ↦ ?_⟩
  let g := circleFracLaplacian m ω
  have hω_int : Integrable ω volume := (hω_top.mono_exponent le_top).integrable one_le_two
  have hg2 : MemLp g 2 volume := by
    rw [show g = circleMultiplier (fun k ↦ (fracLaplacianSymbol m k : ℂ)) ω from
      circleFracLaplacian_def m ω]
    exact memLp_circleMultiplier_two _ _
  have hmp := UnitAddCircle.measurePreserving_mk (-(1 / 2 : ℝ))
  have hcontN := continuous_dyadicPartialSum j N ω
  have hcomp_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ dyadicPartialSum j N ω (x : UnitAddCircle))
      (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
    hcontN.aestronglyMeasurable.comp_measurePreserving hmp
  have hpt {x : ℝ} (hx : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
      ‖dyadicPartialSum j N ω (x : UnitAddCircle)‖ₑ ≤
        (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
          ‖centeredHLMaximal volume (periodicLiftWindow g) x‖ₑ ^ (j / m) := by
    calc ‖dyadicPartialSum j N ω (x : UnitAddCircle)‖ₑ
        ≤ ∑ ℓ ∈ Finset.range (N + 1), ‖dyadicBlock j ℓ ω (x : UnitAddCircle)‖ₑ :=
          eNorm_sum_le _ _
      _ ≤ ∑ ℓ ∈ Finset.range (N + 1),
            min (ENNReal.ofReal (C₁ * (2 : ℝ) ^ ((ℓ : ℝ) * j)) * eLpNorm ω ∞ volume)
                (ENNReal.ofReal (C₂ * (2 : ℝ) ^ ((ℓ : ℝ) * (j - m))) *
                  centeredHLMaximal volume (periodicLiftWindow g) x) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ le_min ?_ ?_
          · rw [dyadicBlock, ← circleDyadicKernel_conv_eq j ℓ hω_int (x : UnitAddCircle)]
            refine (enorm_integral_circleDyadicKernel_le j hCj_pos.le hKj ℓ ω hx).trans ?_
            gcongr
            exact centeredHLMaximal_periodicLiftWindow_le_eLpNorm_top
              hω_top.aestronglyMeasurable x
          · rw [dyadicBlock_eq_integral_fracLaplacian j m ℓ hdom_m (x : UnitAddCircle)]
            exact enorm_integral_circleDyadicKernel_le (j - m) hCjm_pos.le hKjm ℓ g hx
      _ ≤ ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m) *
            centeredHLMaximal volume (periodicLiftWindow g) x ^ (j / m) :=
          sum_min_dyadic_le hj hjm hC₁_pos hC₂_pos N _ _ hω_top.eLpNorm_lt_top.ne
      _ = (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            ‖centeredHLMaximal volume (periodicLiftWindow g) x‖ₑ ^ (j / m) := by
          simp only [eNorm_eq_self]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hp_top : p = ∞ := by
      simp only [p]
      exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr hmj_pos).ne'
    have hCH_le_Ctot : CH ≤ C_tot := by
      dsimp only [C_tot]
      have hge1 : (1 : ℝ) ≤ (2 * (K_HL.toReal + 1)) ^ (j / m) :=
        Real.one_le_rpow (by linarith [ENNReal.toReal_nonneg (a := K_HL)]) hθ0.le
      nlinarith
    rw [hp_top, ← eLpNorm_comp_measurePreserving hcontN.aestronglyMeasurable hmp,
      eLpNorm_exponent_top (hcontN.aestronglyMeasurable.comp_measurePreserving hmp)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
    calc ‖dyadicPartialSum j N ω (x : UnitAddCircle)‖ₑ
        ≤ (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            ‖centeredHLMaximal volume (periodicLiftWindow g) x‖ₑ ^ (j / m) := hpt hx'
      _ ≤ (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            eLpNorm g ∞ volume ^ (j / m) := by
          rw [eNorm_eq_self]
          gcongr
          exact centeredHLMaximal_periodicLiftWindow_le_eLpNorm_top hg2.aestronglyMeasurable x
      _ ≤ ENNReal.ofReal C_tot * eLpNorm ω ∞ volume ^ (1 - j / m) *
            eLpNorm g ∞ volume ^ (j / m) := by gcongr
  · have hp_pos : 0 < p :=
      ENNReal.mul_pos (zero_lt_one.trans hq).ne' (ENNReal.ofReal_pos.mpr hmj_pos).ne'
    have hp_mul : p * ENNReal.ofReal (j / m) = q := by
      dsimp only [p]
      rw [mul_assoc, ← ENNReal.ofReal_mul hmj_pos.le,
        show m / j * (j / m) = 1 by field_simp [hj.ne', hm.ne'], ENNReal.ofReal_one, mul_one]
    have hM_meas : AEStronglyMeasurable
        (centeredHLMaximal volume (periodicLiftWindow g)) (volume : Measure ℝ) :=
      (measurable_centeredHLMaximal volume (periodicLiftWindow g)).aestronglyMeasurable
    have hwin_meas : AEStronglyMeasurable (periodicLiftWindow g) (volume : Measure ℝ) :=
      aestronglyMeasurable_periodicLiftWindow hg2.aestronglyMeasurable
    have hHL : eLpNorm (centeredHLMaximal volume (periodicLiftWindow g)) q volume ≤
        K_HL * eLpNorm (periodicLiftWindow g) q volume :=
      hlMaximal_strong_lp volume hwin_meas.eNorm hq
    have hconst_le : ENNReal.ofReal CH * (K_HL * 2) ^ (j / m) ≤ ENNReal.ofReal C_tot := by
      have hK_le : K_HL * 2 ≤ ENNReal.ofReal (2 * (K_HL.toReal + 1)) := by
        calc K_HL * 2
            = ENNReal.ofReal (K_HL.toReal * 2) := by
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK_ne_top]
              norm_num
          _ ≤ ENNReal.ofReal (2 * (K_HL.toReal + 1)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
      calc ENNReal.ofReal CH * (K_HL * 2) ^ (j / m)
          ≤ ENNReal.ofReal CH * ENNReal.ofReal (2 * (K_HL.toReal + 1)) ^ (j / m) := by gcongr
        _ = ENNReal.ofReal C_tot := by
            dsimp only [C_tot]
            rw [ENNReal.ofReal_mul hCH_pos.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le]
    calc eLpNorm (dyadicPartialSum j N ω) p volume
        = eLpNorm (fun x : ℝ ↦ dyadicPartialSum j N ω (x : UnitAddCircle)) p
            (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) :=
          (eLpNorm_comp_measurePreserving hcontN.aestronglyMeasurable hmp).symm
      _ ≤ eLpNorm (fun x : ℝ ↦ (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            ‖centeredHLMaximal volume (periodicLiftWindow g) x‖ₑ ^ (j / m)) p
            (volume.restrict (Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))) := by
          refine eLpNorm_mono_eNorm_ae hcomp_meas ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
          have hx' : x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
          simpa only [eNorm_eq_self] using hpt hx'
      _ ≤ eLpNorm (fun x : ℝ ↦ (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            ‖centeredHLMaximal volume (periodicLiftWindow g) x‖ₑ ^ (j / m)) p
            (volume : Measure ℝ) := eLpNorm_restrict_le _ _ _ _
      _ = (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            eLpNorm (centeredHLMaximal volume (periodicLiftWindow g)) q volume ^ (j / m) := by
          rw [eLpNorm_const_mul_ennreal_of_pos hp_pos, eLpNorm_eNorm_rpow _ hM_meas hθ0, hp_mul]
      _ ≤ (ENNReal.ofReal CH * eLpNorm ω ∞ volume ^ (1 - j / m)) *
            (K_HL * (2 * eLpNorm g q volume)) ^ (j / m) := by
          gcongr
          exact hHL.trans (mul_le_mul_right (eLpNorm_periodicLiftWindow_le
            hg2.aestronglyMeasurable hq.le) _)
      _ = (ENNReal.ofReal CH * (K_HL * 2) ^ (j / m)) * eLpNorm ω ∞ volume ^ (1 - j / m) *
            eLpNorm g q volume ^ (j / m) := by
          rw [show K_HL * (2 * eLpNorm g q volume) = (K_HL * 2) * eLpNorm g q volume by ring,
            ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
          ring
      _ ≤ ENNReal.ofReal C_tot * eLpNorm ω ∞ volume ^ (1 - j / m) *
            eLpNorm g q volume ^ (j / m) := by gcongr

end

end PaperLib.Analysis.Fourier
