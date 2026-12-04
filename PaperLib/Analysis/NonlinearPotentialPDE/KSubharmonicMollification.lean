/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicAverage
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Smooth $k$-Admissible Mollification in $\Phi^k(\Omega)$

Convolving $\mathbf{1}_V \cdot u_{\mathbb{R}}$ with a standard radial mollifier produces $C^\infty$
functions that are $k$-admissible on any interior compact subset of $V \Subset \Omega$, converge
to $u_{\mathbb{R}}$ a.e. and in $L^1$, and satisfy $F_k[u_\varepsilon] \to F_k[u]$ uniformly on
compact subsets when $u \in C^2$.

## Main declarations

* `TauCeti.PDE.stdBump`, `TauCeti.PDE.mollify`, `TauCeti.PDE.mollify_eq_integral`,
  `TauCeti.PDE.mollify_zero`, `TauCeti.PDE.contDiff_mollify`,
  `TauCeti.PDE.mollify_tendsto_ae`, `TauCeti.PDE.mollify_tendsto_L1`.
* `TauCeti.PDE.laplacian_nonneg_of_le_setAverage_ball`: sub-mean-value implies $\Delta g(0) \ge 0$.
* `TauCeti.PDE.isKAdmissibleMatrix_hessianMatrix_mollify`: $k$-admissibility of mollifications.
* `TauCeti.PDE.hessianMatrix_mollify_eq_integral`,
  `TauCeti.PDE.tendsto_kHessianOp_mollify_of_contDiffOn`: classical $C^2$ consistency of
  mollified $k$-Hessian operators.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
  Metric Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### 2. Smooth $k$-Admissible Mollification -/

section Mollification

variable {N : ℕ}

/-- Standard smooth radial bump function centered at $0$ on $\mathbb{R}^N$ with inner radius
$\varepsilon / 2$ and outer radius $\varepsilon$. -/
def stdBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Standard smooth mollification $f_\varepsilon = \rho_\varepsilon * f$ on $\mathbb{R}^N$. -/
def mollify (ε : ℝ) (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  ((stdBump ε hε).normed volume) ⋆[lsmul ℝ ℝ, volume] f

/-- Integral representation of the standard mollification:
$f_\varepsilon(x) = \int_{\mathbb{R}^N} \rho_\varepsilon(y) f(x - y)\,dy$. -/
theorem mollify_eq_integral (ε : ℝ) (hε : 0 < ε) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    mollify ε hε f x = ∫ y, (stdBump ε hε).normed volume y * f (x - y) ∂volume := by
  simp only [mollify, convolution, lsmul_apply, smul_eq_mul]

/-- Mollification of the zero function vanishes identically. -/
@[simp]
theorem mollify_zero {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin N)) :
    mollify ε hε (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
  simp [mollify_eq_integral]

/-- Mollification of any locally integrable function is $C^\infty$ on $\mathbb{R}^N$. -/
theorem contDiff_mollify {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε hε f) :=
  (stdBump ε hε).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (stdBump ε hε).contDiff_normed hf

/-- Pointwise upper bound on $B_\varepsilon(x)$ preserved at $x$ under mollification of a locally
integrable function. -/
theorem mollify_le_const {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) {x : EuclideanSpace ℝ (Fin N)} {C : ℝ}
    (hC : ∀ y ∈ ball x ε, f y ≤ C) :
    mollify ε hε f x ≤ C := by
  rw [mollify_eq_integral]
  have hint1 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * f (x - y)) volume :=
    (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (stdBump ε hε).continuous_normed hf x
  have hρ_int : Integrable ((stdBump (N := N) ε hε).normed volume) volume :=
    (stdBump (N := N) ε hε).integrable_normed
  have hint2 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * C) volume :=
    hρ_int.mul_const C
  have hle : ∀ y, (stdBump ε hε).normed volume y * f (x - y) ≤
      (stdBump ε hε).normed volume y * C := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ε
    · have hxy : x - y ∈ ball x ε := by simpa [mem_ball, dist_eq_norm] using hy
      exact mul_le_mul_of_nonneg_left (hC (x - y) hxy) ((stdBump ε hε).nonneg_normed y)
    · have h0 : (stdBump ε hε).normed volume y = 0 := by
        by_contra hne
        have hsupp : y ∈ support ((stdBump ε hε).normed volume) := hne
        rw [ContDiffBump.support_normed_eq] at hsupp
        exact hy hsupp
      simp [h0]
  calc ∫ y, (stdBump ε hε).normed volume y * f (x - y) ∂volume
      ≤ ∫ y, (stdBump ε hε).normed volume y * C ∂volume := integral_mono hint1 hint2 hle
    _ = (∫ y, (stdBump ε hε).normed volume y ∂volume) * C := integral_mul_const _ _
    _ = C := by rw [(stdBump ε hε).integral_normed, one_mul]

/-- Pointwise lower bound on $B_\varepsilon(x)$ preserved at $x$ under mollification of a locally
integrable function. -/
theorem const_le_mollify {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) {x : EuclideanSpace ℝ (Fin N)} {C : ℝ}
    (hC : ∀ y ∈ ball x ε, C ≤ f y) :
    C ≤ mollify ε hε f x := by
  rw [mollify_eq_integral]
  have hρ_int : Integrable ((stdBump (N := N) ε hε).normed volume) volume :=
    (stdBump (N := N) ε hε).integrable_normed
  have hint1 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * C) volume :=
    hρ_int.mul_const C
  have hint2 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * f (x - y)) volume :=
    (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (stdBump ε hε).continuous_normed hf x
  have hle : ∀ y, (stdBump ε hε).normed volume y * C ≤
      (stdBump ε hε).normed volume y * f (x - y) := fun y ↦ by
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ε
    · have hxy : x - y ∈ ball x ε := by simpa [mem_ball, dist_eq_norm] using hy
      exact mul_le_mul_of_nonneg_left (hC (x - y) hxy) ((stdBump ε hε).nonneg_normed y)
    · have h0 : (stdBump ε hε).normed volume y = 0 := by
        by_contra hne
        have hsupp : y ∈ support ((stdBump ε hε).normed volume) := hne
        rw [ContDiffBump.support_normed_eq] at hsupp
        exact hy hsupp
      simp [h0]
  calc C = (∫ y, (stdBump ε hε).normed volume y ∂volume) * C := by
        rw [(stdBump ε hε).integral_normed, one_mul]
    _ = ∫ y, (stdBump ε hε).normed volume y * C ∂volume := (integral_mul_const _ _).symm
    _ ≤ ∫ y, (stdBump ε hε).normed volume y * f (x - y) ∂volume := integral_mono hint1 hint2 hle

/-- Linearity of mollification under subtraction of locally integrable functions. -/
theorem mollify_sub {ε : ℝ} (hε : 0 < ε) {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (x : EuclideanSpace ℝ (Fin N)) :
    mollify ε hε (fun y ↦ f y - g y) x = mollify ε hε f x - mollify ε hε g x := by
  have hint1 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * f (x - y)) volume :=
    (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (stdBump ε hε).continuous_normed hf x
  have hint2 : Integrable (fun y ↦ (stdBump ε hε).normed volume y * g (x - y)) volume :=
    (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      (stdBump ε hε).continuous_normed hg x
  simp only [mollify_eq_integral, mul_sub]
  exact integral_sub hint1 hint2

/-- Integrability of a mollified integrable function. -/
theorem integrable_mollify {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f volume) :
    Integrable (mollify ε hε f) volume :=
  (stdBump ε hε).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf

/-- Young's $L^1$ contraction bound for mollification:
$\|f_\varepsilon\|_{L^1} \le \|f\|_{L^1}$. -/
theorem integral_norm_mollify_le {ε : ℝ} (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f volume) :
    ∫ x, ‖mollify ε hε f x‖ ∂volume ≤ ∫ x, ‖f x‖ ∂volume := by
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := (stdBump ε hε).normed volume
  have hρ_int : Integrable ρ volume := (stdBump ε hε).integrable_normed
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      ρ p.2 * ‖f (p.1 - p.2)‖) (volume.prod volume) := by
    have h1 := hρ_int.convolution_integrand (lsmul ℝ ℝ) hf.norm
    have hswap : Integrable
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
          lsmul ℝ ℝ (ρ p.2) ‖f (p.1 - p.2)‖) (volume.prod volume) := h1
    simpa [lsmul_apply, smul_eq_mul] using hswap
  have hdom_int : Integrable (fun x ↦ ∫ y, ρ y * ‖f (x - y)‖ ∂volume) volume :=
    hprod_int.integral_prod_left
  have hpt : ∀ x, ‖mollify ε hε f x‖ ≤ ∫ y, ρ y * ‖f (x - y)‖ ∂volume := fun x ↦ by
    rw [mollify_eq_integral]
    calc ‖∫ y, ρ y * f (x - y) ∂volume‖
        ≤ ∫ y, ‖ρ y * f (x - y)‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ y, ρ y * ‖f (x - y)‖ ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg ((stdBump ε hε).nonneg_normed y)]
  calc ∫ x, ‖mollify ε hε f x‖ ∂volume
      ≤ ∫ x, ∫ y, ρ y * ‖f (x - y)‖ ∂volume ∂volume :=
        integral_mono (integrable_mollify hε hf).norm hdom_int hpt
    _ = ∫ y, ∫ x, ρ y * ‖f (x - y)‖ ∂volume ∂volume := integral_integral_swap hprod_int
    _ = ∫ y, ρ y * ∫ x, ‖f x‖ ∂volume ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) y]
    _ = (∫ y, ρ y ∂volume) * ∫ x, ‖f x‖ ∂volume := integral_mul_const _ _
    _ = ∫ x, ‖f x‖ ∂volume := by rw [(stdBump ε hε).integral_normed, one_mul]

/-- Almost everywhere convergence of mollifications $f_{\varepsilon_n} \to f$ as
$\varepsilon_n \to 0^+$ for any locally integrable $f$. -/
theorem mollify_tendsto_ae {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ mollify (ε n) (hε n) f x) atTop (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hε0
    (Eventually.of_forall fun n ↦ by simp [stdBump]; linarith) hf

/-- $L^1$ convergence of mollifications $\|f_{\varepsilon_n} - f\|_{L^1} \to 0$ as
$\varepsilon_n \to 0^+$ for any integrable $f \in L^1(\mathbb{R}^N)$. -/
theorem mollify_tendsto_L1 {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Integrable f volume)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖mollify (ε n) (hε n) f x - f x‖ ∂volume) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (show 0 < δ / 3 by positivity)
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := closedBall 0 (max R 0 + 1)
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall _ _
  have hK₁_meas : MeasurableSet K₁ := measurableSet_closedBall
  have hvol_nn : 0 ≤ volume.real K₁ := measureReal_nonneg
  set η : ℝ := δ / (3 * (volume.real K₁ + 1))
  have hη_pos : 0 < η := by positivity
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη_pos
  have hmin_pos : 0 < min r 1 := lt_min hr_pos one_pos
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hε0) (min r 1) hmin_pos
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hεn_lt : ε n < min r 1 := by
    have := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε n)] at this
    exact this
  have hεn_r : ε n < r := hεn_lt.trans_le (min_le_left _ _)
  have hεn_1 : ε n < 1 := hεn_lt.trans_le (min_le_right _ _)
  have hg_pt : ∀ x, ‖mollify (ε n) (hε n) g x - g x‖ ≤ K₁.indicator (fun _ ↦ η) x := fun x ↦ by
    by_cases hx : x ∈ K₁
    · rw [indicator_of_mem hx]
      have hdist := (stdBump (ε n) (hε n)).dist_normed_convolution_le (μ := volume) (x₀ := x)
        (ε := η) hg_cont.aestronglyMeasurable fun y hy ↦ by
          have hy' : dist y x < r := (mem_ball.mp hy).trans hεn_r
          exact (hr_uc hy').le
      simpa [mollify, Real.dist_eq] using hdist
    · rw [indicator_of_notMem hx]
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (by
        have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR h
        have h2 : ‖x‖ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
        simpa [K₁, mem_closedBall, dist_eq_norm] using h2)
      have hmgx : mollify (ε n) (hε n) g x = 0 := by
        rw [mollify_eq_integral]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Pi.zero_apply]
        by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (ε n)
        · have hy_lt : ‖y‖ < 1 :=
            (by simpa [mem_ball, dist_eq_norm] using hy : ‖y‖ < ε n).trans hεn_1
          have hxy_not : x - y ∉ tsupport g := fun h ↦ hx (by
            have h1 : ‖x - y‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hR h
            have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa using norm_add_le (x - y) y
            have h2 : ‖x‖ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
            simpa [K₁, mem_closedBall, dist_eq_norm] using h2)
          rw [image_eq_zero_of_notMem_tsupport hxy_not, mul_zero]
        · have h0 : (stdBump (ε n) (hε n)).normed volume y = 0 := by
            by_contra hne
            have hsupp : y ∈ support ((stdBump (ε n) (hε n)).normed volume) := hne
            rw [ContDiffBump.support_normed_eq] at hsupp
            exact hy hsupp
          rw [h0, zero_mul]
      simp [hgx, hmgx]
  have hg_moll_err : ∫ x, ‖mollify (ε n) (hε n) g x - g x‖ ∂volume < δ / 3 := by
    have hint_gdiff : Integrable (fun x ↦ ‖mollify (ε n) (hε n) g x - g x‖) volume :=
      ((integrable_mollify (hε n) hg_int).sub hg_int).norm
    have hint_ind : Integrable (K₁.indicator fun _ ↦ η) volume :=
      (integrable_indicator_iff hK₁_meas).mpr (integrableOn_const hK₁_comp.measure_lt_top.ne)
    calc ∫ x, ‖mollify (ε n) (hε n) g x - g x‖ ∂volume
        ≤ ∫ x, K₁.indicator (fun _ ↦ η) x ∂volume := integral_mono hint_gdiff hint_ind hg_pt
      _ = volume.real K₁ * η := by
          rw [integral_indicator hK₁_meas, setIntegral_const, smul_eq_mul]
      _ < (volume.real K₁ + 1) * η := by nlinarith
      _ = δ / 3 := by dsimp only [η]; field_simp [show volume.real K₁ + 1 ≠ 0 by linarith]
  have htri_int : ∫ x, ‖mollify (ε n) (hε n) f x - f x‖ ∂volume ≤
      (∫ x, ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ ∂volume) +
      (∫ x, ‖mollify (ε n) (hε n) g x - g x‖ ∂volume) +
      (∫ x, ‖f x - g x‖ ∂volume) := by
    have h1 : Integrable (fun x ↦ ‖mollify (ε n) (hε n) f x - f x‖) volume :=
      ((integrable_mollify (hε n) hf).sub hf).norm
    have h2 : Integrable (fun x ↦ ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖) volume :=
      (integrable_mollify (hε n) (hf.sub hg_int)).norm
    have h3 : Integrable (fun x ↦ ‖mollify (ε n) (hε n) g x - g x‖) volume :=
      ((integrable_mollify (hε n) hg_int).sub hg_int).norm
    have h4 : Integrable (fun x ↦ ‖f x - g x‖) volume := (hf.sub hg_int).norm
    have h23 : Integrable (fun x ↦ ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ +
        ‖mollify (ε n) (hε n) g x - g x‖) volume := h2.add h3
    have hpt : ∀ x, ‖mollify (ε n) (hε n) f x - f x‖ ≤
        ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ +
        ‖mollify (ε n) (hε n) g x - g x‖ + ‖f x - g x‖ := fun x ↦ by
      rw [mollify_sub (hε n) hf.locallyIntegrable hg_int.locallyIntegrable x]
      have hsplit : mollify (ε n) (hε n) f x - f x =
          (mollify (ε n) (hε n) f x - mollify (ε n) (hε n) g x) +
          ((mollify (ε n) (hε n) g x - g x) + (g x - f x)) := by ring
      rw [hsplit]
      calc ‖(mollify (ε n) (hε n) f x - mollify (ε n) (hε n) g x) +
              ((mollify (ε n) (hε n) g x - g x) + (g x - f x))‖
          ≤ ‖mollify (ε n) (hε n) f x - mollify (ε n) (hε n) g x‖ +
            ‖(mollify (ε n) (hε n) g x - g x) + (g x - f x)‖ := norm_add_le _ _
        _ ≤ ‖mollify (ε n) (hε n) f x - mollify (ε n) (hε n) g x‖ +
            (‖mollify (ε n) (hε n) g x - g x‖ + ‖g x - f x‖) := by gcongr; exact norm_add_le _ _
        _ = ‖mollify (ε n) (hε n) f x - mollify (ε n) (hε n) g x‖ +
            ‖mollify (ε n) (hε n) g x - g x‖ + ‖f x - g x‖ := by
              rw [norm_sub_rev (g x) (f x)]; ring
    calc ∫ x, ‖mollify (ε n) (hε n) f x - f x‖ ∂volume
        ≤ ∫ x, ((‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ +
            ‖mollify (ε n) (hε n) g x - g x‖) + ‖f x - g x‖) ∂volume :=
          integral_mono h1 (h23.add h4) hpt
      _ = (∫ x, (‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ +
            ‖mollify (ε n) (hε n) g x - g x‖) ∂volume) +
          (∫ x, ‖f x - g x‖ ∂volume) := integral_add h23 h4
      _ = (∫ x, ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ ∂volume) +
          (∫ x, ‖mollify (ε n) (hε n) g x - g x‖ ∂volume) +
          (∫ x, ‖f x - g x‖ ∂volume) := by rw [integral_add h2 h3]
  have hyoung : ∫ x, ‖mollify (ε n) (hε n) (fun y ↦ f y - g y) x‖ ∂volume ≤
      ∫ x, ‖f x - g x‖ ∂volume :=
    integral_norm_mollify_le (hε n) (hf.sub hg_int)
  have hnn : 0 ≤ ∫ x, ‖mollify (ε n) (hε n) f x - f x‖ ∂volume :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- On $\mathbb{R}^N$ ($N \neq 0$), if a function $g$ is $C^2$ at $0$ and satisfies the ball
sub-mean-value inequality $g(0) \le \fint_{B_r(0)} g$ for all $0 < r < r_0$, then
$\Delta g(0) \ge 0$. -/
theorem laplacian_nonneg_of_le_setAverage_ball (hN : N ≠ 0)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : ContDiffAt ℝ 2 g 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (havg : ∀ r : ℝ, 0 < r → r < r₀ →
      g 0 ≤ ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, g z ∂volume) :
    0 ≤ laplacian g 0 := by
  by_contra hneg
  push Not at hneg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hneg' : 0 < -laplacian g 0 := neg_pos.mpr hneg
  set η : ℝ := -laplacian g 0 / (4 * (N : ℝ))
  have hη_pos : 0 < η := by positivity
  have hg_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin N)), ContDiffAt ℝ 2 g z :=
    hg.eventually (by norm_num)
  have hlap_cont : ContinuousAt (fun z ↦ (euclidHessian g z).trace) 0 := by
    have hcont_entry : ∀ i j : Fin N, ContinuousAt (fun z ↦ euclidHessian g z i j) 0 := fun i j ↦ by
      have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) 0 :=
        ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuousAt
      have hev : (fun z ↦ euclidHessian g z i j) =ᶠ[𝓝 0]
          fun z ↦ fderiv ℝ (fderiv ℝ g) z (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) :=
        hg_ev.mono fun z hz ↦ hessianMatrix_eq_fderiv_fderiv hz i j
      exact (((hfd2.clm_apply continuousAt_const).clm_apply continuousAt_const)).congr hev.symm
    have hsum : ∀ s : Finset (Fin N), ContinuousAt (fun z ↦ ∑ i ∈ s, euclidHessian g z i i) 0 := by
      intro s
      refine Finset.induction_on s continuousAt_const fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact (hcont_entry a a).add ih
    simpa [Matrix.trace, Matrix.diag] using hsum Finset.univ
  have hnhds : {z | (euclidHessian g z).trace < laplacian g 0 / 2} ∈
      𝓝 (0 : EuclideanSpace ℝ (Fin N)) :=
    hlap_cont.eventually (gt_mem_nhds (by
      dsimp only; rw [← laplacian_eq_trace_hessianMatrix hg]; linarith))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hg_ev hnhds)
  set r : ℝ := min (r₀ / 2) (r₁ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁_pos)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_cl : closedBall (0 : EuclideanSpace ℝ (Fin N)) r ⊆ ball 0 r₁ :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ -g z - η * ‖z‖ ^ 2
  have hnorm_c2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) =
        fun z ↦ ∑ i : Fin N,
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) z) ^ 2 :=
      funext fun z ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.pow 2
  have hf_c2_cl : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r, ContDiffAt ℝ 2 f z :=
    fun z hz ↦
    (hr₁_sub (hr_cl hz)).1.neg.sub (contDiffAt_const.mul hnorm_c2.contDiffAt)
  have hf_c2 : ContDiffOn ℝ 2 f (ball 0 r) := fun z hz ↦
    (hf_c2_cl z (ball_subset_closedBall hz)).contDiffWithinAt
  have hf_cont : ContinuousOn f (closedBall 0 r) := fun z hz ↦
    (hf_c2_cl z hz).continuousAt.continuousWithinAt
  have hf_lap : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) r, 0 ≤ laplacian f z := fun z hz ↦ by
    have hz_c2 : ContDiffAt ℝ 2 g z := (hr₁_sub (hr_cl (ball_subset_closedBall hz))).1
    have hz_tr : (euclidHessian g z).trace < laplacian g 0 / 2 :=
      (hr₁_sub (hr_cl (ball_subset_closedBall hz))).2
    have hfz_c2 : ContDiffAt ℝ 2 f z := hf_c2_cl z (ball_subset_closedBall hz)
    rw [laplacian_eq_trace_hessianMatrix hfz_c2]
    have hfeq : f = fun w ↦ -g w - (2 * η) * ((1 / 2 : ℝ) * ‖w‖ ^ 2) :=
      funext fun w ↦ by dsimp only [f]; ring
    have hhalf_c2 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z :=
      (contDiff_const.mul hnorm_c2).contDiffAt
    rw [hfeq, hessianMatrix_sub' hz_c2.neg (contDiffAt_const.mul hhalf_c2),
      hessianMatrix_neg hz_c2, hessianMatrix_const_mul (2 * η) hhalf_c2,
      euclidHessian_half_norm_sq, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hη_eq : 2 * η * (N : ℝ) = -laplacian g 0 / 2 := by
      dsimp only [η]; field_simp [hNpos.ne']; ring
    linarith
  have hsub_mv : f 0 ≤ ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, f z ∂volume :=
    TauCeti.le_setAverage_ball_of_laplacian_nonneg hf_c2 hf_cont hf_lap hr_pos
  have hvol_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hr_pos).ne' measure_ball_lt_top.ne
  have hg_cont_cl : ContinuousOn g (closedBall 0 r) := fun z hz ↦ by
    have hcz : ContDiffAt ℝ 2 g z := (hr₁_sub (hr_cl hz)).1
    exact hcz.continuousAt.continuousWithinAt
  have hg_int : IntegrableOn g (ball 0 r) volume :=
    (hg_cont_cl.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hnorm_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ 2) (ball 0 r) volume :=
    (hnorm_c2.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have havg_f : ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, f z ∂volume =
      -(⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, g z ∂volume) -
        η * (⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, ‖z‖ ^ 2 ∂volume) := by
    simp only [setAverage_eq, smul_eq_mul, f]
    have hneg_int : IntegrableOn (fun z ↦ -g z) (ball 0 r) volume := hg_int.neg
    rw [integral_sub hneg_int (hnorm_int.const_mul η), integral_neg, integral_const_mul]
    ring
  have hf0 : f 0 = -g 0 := by simp [f]
  have hnorm_pos : 0 < ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, ‖z‖ ^ 2 ∂volume := by
    rw [setAverage_eq, smul_eq_mul]
    refine mul_pos (inv_pos.mpr hvol_pos) ?_
    let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    let c₀ : EuclideanSpace ℝ (Fin N) := (r / 2) • EuclideanSpace.single i₀ (1 : ℝ)
    have hc₀_norm : ‖c₀‖ = r / 2 := by
      simp [c₀, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le]
    have hsub_ball : ball c₀ (r / 4) ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) r := fun z hz ↦ by
      have h1 : ‖z - c₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - c₀‖ + ‖c₀‖ := by simpa using norm_add_le (z - c₀) c₀
      exact mem_ball_zero_iff.mpr (by linarith)
    have hlow : ∀ z ∈ ball c₀ (r / 4), (r / 4) ^ 2 ≤ ‖z‖ ^ 2 := fun z hz ↦ by
      have h1 : ‖z - c₀‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hz
      have htri : ‖c₀‖ ≤ ‖z‖ + ‖z - c₀‖ := by
        simpa [norm_sub_rev] using norm_add_le z (c₀ - z)
      have h2 : r / 4 ≤ ‖z‖ := by linarith
      nlinarith
    have hpos_sub : 0 < volume.real (ball c₀ (r / 4)) * (r / 4) ^ 2 := by
      have hm : 0 < volume.real (ball c₀ (r / 4)) := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos volume c₀ (by positivity)).ne'
          measure_ball_lt_top.ne
      positivity
    calc 0 < volume.real (ball c₀ (r / 4)) * (r / 4) ^ 2 := hpos_sub
      _ = ∫ _ in ball c₀ (r / 4), (r / 4) ^ 2 ∂volume := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in ball c₀ (r / 4), ‖z‖ ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hnorm_int.mono_set hsub_ball) measurableSet_ball hlow
      _ ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, ‖z‖ ^ 2 ∂volume :=
          setIntegral_mono_set hnorm_int (Eventually.of_forall fun z ↦ sq_nonneg ‖z‖)
            (Eventually.of_forall hsub_ball)
  have hg_avg := havg r hr_pos hr_lt_r₀
  rw [hf0, havg_f] at hsub_mv
  nlinarith

/-- **$k$-Admissibility of Smooth Mollifications**: for $1 \le k \le N$, $u \in \Phi^k(\Omega)$ on
an open connected set $\Omega$, and any precompact open set $V \Subset \Omega$, the smooth
mollification of $\mathbf{1}_V \cdot u_{\mathbb{R}}$ has $k$-admissible Hessian at every point
$x_0$ with $\overline{B}_\varepsilon(x_0) \subseteq V$. -/
theorem isKAdmissibleMatrix_hessianMatrix_mollify {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {ε : ℝ} (hε : 0 < ε) {x₀ : EuclideanSpace ℝ (Fin N)} (hball : closedBall x₀ ε ⊆ V) :
    IsKAdmissibleMatrix k
      (euclidHessian (mollify ε hε (V.indicator fun x ↦ (u x).toReal)) x₀) := by
  have hN : N ≠ 0 := by omega
  obtain ⟨hae_fin, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  let f : EuclideanSpace ℝ (Fin N) → ℝ := V.indicator fun x ↦ (u x).toReal
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff hV_open.measurableSet]
    exact (hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
  have hm_c2 : ContDiff ℝ 2 (mollify ε hε f) :=
    (contDiff_mollify hε hf_int.locallyIntegrable).of_le (by norm_num)
  refine (isKAdmissibleMatrix_iff_forall_trace_nonneg hk1 hkN
    (hessianMatrix_isHermitian hm_c2.contDiffAt)).mpr fun B hB ↦ ?_
  set M₀ : Matrix (Fin N) (Fin N) ℝ := newtonMatrix (k - 1) B
  have hM₀_psd : M₀.PosSemidef :=
    newtonMatrix_posSemidef (Nat.sub_lt hk1 zero_lt_one) hkN hB.isKAdmissible
  have htr_shift : ∀ t : ℝ, 0 < t →
      0 ≤ ((M₀ + t • (1 : Matrix (Fin N) (Fin N) ℝ)) *
        euclidHessian (mollify ε hε f) x₀).trace := by
    intro t ht
    set M : Matrix (Fin N) (Fin N) ℝ := M₀ + t • (1 : Matrix (Fin N) (Fin N) ℝ)
    have hM_pd : M.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hM₀_psd.isHermitian.add
        ((Matrix.isHermitian_one).smul (IsSelfAdjoint.all t)), fun x hx ↦ ?_⟩
      have h1 : 0 ≤ star x ⬝ᵥ (M₀ *ᵥ x) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM₀_psd).2 x
      have h2 : 0 < star x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
        have hpos_i : 0 < x i * x i := mul_self_pos.mpr hi
        have hle : x i * x i ≤ ∑ j : Fin N, x j * x j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct, star_trivial] using hpos_i.trans_le hle
      have hsplit : star x ⬝ᵥ (M *ᵥ x) = star x ⬝ᵥ (M₀ *ᵥ x) + t * (star x ⬝ᵥ x) := by
        simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      rw [hsplit]
      linarith [mul_pos ht h2]
    have hM_dual : ∀ A : Matrix (Fin N) (Fin N) ℝ, IsKAdmissibleMatrix k A →
        0 ≤ (M * A).trace := fun A hA ↦ by
      rw [show M * A = M₀ * A + t • A by simp [M, add_mul],
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      have htr1 : 0 ≤ A.trace := by
        rw [← elemSymmMatrix_one (hk1.trans hkN)]
        exact ((isKAdmissibleMatrix_iff k A).mp hA).2 1 le_rfl hk1
      exact add_nonneg (trace_newtonMatrix_mul_nonneg hk1 hkN hB.isKAdmissible hA)
        (mul_nonneg ht.le htr1)
    obtain ⟨S, Sinv, hSherm, hSS, hSSinv, hSinvS⟩ := exists_spd_sqrt hM_pd
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ mollify ε hε f (x₀ + matCLM S z)
    have hg_c2 : ContDiff ℝ 2 g :=
      hm_c2.comp (contDiff_const.add (matCLM S).contDiff)
    have hlap_eq : laplacian g 0 = (M * euclidHessian (mollify ε hε f) x₀).trace := by
      rw [laplacian_eq_trace_hessianMatrix hg_c2.contDiffAt,
        hessianMatrix_comp_affine S x₀ 0 (by simpa using hm_c2.contDiffAt)]
      simp only [map_zero, add_zero]
      rw [Matrix.trace_mul_cycle]
      have hS_sym : Sᵀ = S := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSherm
      rw [hS_sym, hSS]
    rw [← hlap_eq]
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      (isCompact_closedBall x₀ ε).exists_thickening_subset_open hV_open hball
    set r₀ : ℝ := δ / (‖matCLM S‖ + 1)
    have hr₀_pos : 0 < r₀ := by positivity
    refine laplacian_nonneg_of_le_setAverage_ball hN hg_c2.contDiffAt hr₀_pos
      fun r hr hrr₀ ↦ ?_
    have hin_V : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε,
        ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) r, x₀ - y + matCLM S z ∈ V := by
      intro y hy z hz
      apply hδ_sub
      refine Metric.mem_thickening_iff.mpr ⟨x₀ - y, ?_, ?_⟩
      · simpa [mem_closedBall, dist_eq_norm] using hy
      · rw [dist_eq_norm, add_sub_cancel_left]
        have h1 : ‖matCLM S z‖ ≤ ‖matCLM S‖ * ‖z‖ := (matCLM S).le_opNorm z
        have h2 : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
        have h3 : ‖matCLM S‖ * r < δ := by
          have hr_lt : r < δ / (‖matCLM S‖ + 1) := hrr₀
          have hpos1 : 0 < ‖matCLM S‖ + 1 := by positivity
          have hmul : r * (‖matCLM S‖ + 1) < δ := (lt_div_iff₀ hpos1).mp hr_lt
          nlinarith [norm_nonneg (matCLM S)]
        nlinarith [norm_nonneg (matCLM S)]
    let ρ : EuclideanSpace ℝ (Fin N) → ℝ := (stdBump ε hε).normed volume
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        ρ p.2 * f (x₀ + matCLM S p.1 - p.2))
        ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)).prod volume) := by
      obtain ⟨Mρ, hMρ⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).exists_bound_of_continuousOn
        (stdBump ε hε).continuous_normed.continuousOn
      have hρ_le : ∀ y, |ρ y| ≤ Mρ := fun y ↦ by
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · simpa [Real.norm_eq_abs] using hMρ y hy
        · have h0 : ρ y = 0 := by
            by_contra hne
            have hsupp : y ∈ support ρ := hne
            rw [ContDiffBump.support_normed_eq] at hsupp
            exact hy (ball_subset_closedBall hsupp)
          have hMρ_nn : 0 ≤ Mρ := (norm_nonneg (ρ 0)).trans (hMρ 0 (mem_closedBall_self hε.le))
          simpa [h0] using hMρ_nn
      have hmeas : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
            ρ p.2 * f (x₀ + matCLM S p.1 - p.2))
          ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)).prod volume) := by
        have h1 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ ρ p.2)
            ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)).prod volume) :=
          ((stdBump ε hε).continuous_normed.comp continuous_snd).aestronglyMeasurable
        have h2 : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
              f (x₀ + matCLM S p.1 - p.2))
            ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)).prod volume) := by
          have hqmp : QuasiMeasurePreserving
              (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
                x₀ + matCLM S p.1 - p.2)
              ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin N)) r)).prod volume) volume := by
            refine ⟨(continuous_const.add ((matCLM S).continuous.comp continuous_fst)).sub
              continuous_snd |>.measurable.aemeasurable,
              Measure.AbsolutelyContinuous.mk fun s hs hvol0 ↦ ?_⟩
            have hmap_m : Measurable
                (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
                  x₀ + matCLM S p.1 - p.2) :=
              (continuous_const.add ((matCLM S).continuous.comp continuous_fst)).sub
                continuous_snd |>.measurable
            rw [Measure.map_apply hmap_m hs, Measure.prod_apply (hmap_m hs)]
            refine lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmap_m hs)) |>.mpr
              (Eventually.of_forall fun z ↦ ?_)
            dsimp only
            have hpre : Prod.mk z ⁻¹'
                ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
                  x₀ + matCLM S p.1 - p.2) ⁻¹' s) =
                (fun y ↦ (x₀ + matCLM S z) - y) ⁻¹' s := rfl
            rw [hpre]
            have hmp := Measure.measurePreserving_sub_left (μ := volume) (x₀ + matCLM S z)
            simp [hmp.measure_preimage hs.nullMeasurableSet, hvol0]
          exact hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
        exact h1.mul h2
      refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
      · refine ((hf_int.comp_sub_left (x₀ + matCLM S z)).norm.const_mul Mρ).mono'
          (((stdBump ε hε).continuous_normed.aestronglyMeasurable).mul
            (hf_int.aestronglyMeasurable.comp_measurePreserving
              (Measure.measurePreserving_sub_left volume (x₀ + matCLM S z))))
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hρ_le y) (norm_nonneg _)
      · refine (integrableOn_const (C := Mρ * ∫ y, ‖f y‖ ∂volume) measure_ball_lt_top.ne).mono'
          (hmeas.norm.integral_prod_right') (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        calc ∫ y, ‖ρ y * f (x₀ + matCLM S z - y)‖ ∂volume
            ≤ ∫ y, Mρ * ‖f (x₀ + matCLM S z - y)‖ ∂volume := by
              refine integral_mono
                (((hf_int.comp_sub_left (x₀ + matCLM S z)).norm.const_mul Mρ).mono'
                  (((stdBump ε hε).continuous_normed.aestronglyMeasurable).mul
                    (hf_int.aestronglyMeasurable.comp_measurePreserving
                      (Measure.measurePreserving_sub_left volume (x₀ + matCLM S z)))).norm
                  (Eventually.of_forall fun y ↦ by
                    rw [norm_norm, norm_mul, Real.norm_eq_abs]
                    exact mul_le_mul_of_nonneg_right (hρ_le y) (norm_nonneg _)))
                ((hf_int.comp_sub_left (x₀ + matCLM S z)).norm.const_mul Mρ)
                fun y ↦ by
                  rw [norm_mul, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hρ_le y) (norm_nonneg _)
          _ = Mρ * ∫ y, ‖f (x₀ + matCLM S z - y)‖ ∂volume := integral_const_mul _ _
          _ = Mρ * ∫ y, ‖f y‖ ∂volume := by
              congr 1
              exact integral_sub_left_eq_self (fun w ↦ ‖f w‖) volume (x₀ + matCLM S z)
    have hswap : ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, g z ∂volume =
        ∫ y, ρ y * ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, f (x₀ - y + matCLM S z) ∂volume
          ∂volume := by
      have heq : ∀ z, g z = ∫ y, ρ y * f (x₀ + matCLM S z - y) ∂volume :=
        fun z ↦ mollify_eq_integral ε hε f (x₀ + matCLM S z)
      simp_rw [heq]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
      congr 2; abel
    have hae_xy_fin : ∀ᵐ y ∂volume,
        y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ε → u (x₀ - y) ≠ ⊥ := by
      have hmp := Measure.measurePreserving_sub_left (μ := volume) x₀
      have h1 : ∀ᵐ w ∂volume, w ∈ Ω → u w ≠ ⊥ :=
        (ae_restrict_iff' hΩ_open.measurableSet).mp hae_fin
      have h2 : ∀ᵐ y ∂volume, x₀ - y ∈ Ω → u (x₀ - y) ≠ ⊥ := hmp.quasiMeasurePreserving.ae h1
      filter_upwards [h2] with y hy hyb
      exact hy (hV_sub (subset_closure (hball (by
        simpa [mem_closedBall, dist_eq_norm] using ball_subset_closedBall hyb))))
    have hint_lhs : Integrable (fun y ↦ ρ y * f (x₀ - y)) volume :=
      (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
        (stdBump ε hε).continuous_normed hf_int.locallyIntegrable x₀
    have hint_rhs : Integrable (fun y ↦ ρ y *
        ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, f (x₀ - y + matCLM S z) ∂volume) volume := by
      have h1 : Integrable (fun y ↦ ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ρ y * f (x₀ + matCLM S z - y) ∂volume) volume := hprod_int.integral_prod_right
      have h2 : (fun y ↦ ρ y *
            ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, f (x₀ - y + matCLM S z) ∂volume) =
          fun y ↦ (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r))⁻¹ *
            ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
              ρ y * f (x₀ + matCLM S z - y) ∂volume := by
        ext y
        rw [setAverage_eq, smul_eq_mul, integral_const_mul]
        have hcongr : (fun z ↦ f (x₀ + matCLM S z - y)) = fun z ↦ f (x₀ - y + matCLM S z) :=
          funext fun z ↦ by congr 1; abel
        rw [hcongr]; ring
      rw [h2]
      exact h1.const_mul _
    have hle_ae : (fun y ↦ ρ y * f (x₀ - y)) ≤ᵐ[volume]
        fun y ↦ ρ y * ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
          f (x₀ - y + matCLM S z) ∂volume := by
      filter_upwards [hae_xy_fin] with y hy_fin
      by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) ε
      · refine mul_le_mul_of_nonneg_left ?_ ((stdBump ε hε).nonneg_normed y)
        have hxy_V : x₀ - y ∈ V := hball (by
          simpa [mem_closedBall, dist_eq_norm] using ball_subset_closedBall hy)
        have hfx : f (x₀ - y) = (u (x₀ - y)).toReal := indicator_of_mem hxy_V _
        have hmv := (ellipsoid_meanValue_toReal hk1 hkN ((mem_phiKSubharmonic_iff u).mp hu).1
          hM_pd hM_dual hSherm hSS hSSinv hSinvS hr
          (fun z hz ↦ hV_sub (subset_closure (hin_V y (ball_subset_closedBall hy) z hz)))
          (hy_fin hy)).2
        have havg_eq : (⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
              f (x₀ - y + matCLM S z) ∂volume) =
            ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
              (u (x₀ - y + matCLM S z)).toReal ∂volume := by
          simp only [setAverage_eq]
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
          exact indicator_of_mem
            (hin_V y (ball_subset_closedBall hy) z (ball_subset_closedBall hz)) _
        rw [hfx, havg_eq]
        exact hmv
      · have h0 : ρ y = 0 := by
          by_contra hne
          have hsupp : y ∈ support ρ := hne
          rw [ContDiffBump.support_normed_eq] at hsupp
          exact hy hsupp
        simp [h0]
    calc g 0 = ∫ y, ρ y * f (x₀ - y) ∂volume := by simp [g, mollify_eq_integral, ρ]
      _ ≤ ∫ y, ρ y * ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
            f (x₀ - y + matCLM S z) ∂volume ∂volume := integral_mono_ae hint_lhs hint_rhs hle_ae
      _ = (volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) r))⁻¹ *
            ∫ y, ρ y * ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) r,
              f (x₀ - y + matCLM S z) ∂volume ∂volume := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [setAverage_eq, smul_eq_mul]; ring
      _ = ⨍ z in ball (0 : EuclideanSpace ℝ (Fin N)) r, g z ∂volume := by
          rw [← hswap, setAverage_eq, smul_eq_mul]
  by_contra hneg
  push Not at hneg
  set H : Matrix (Fin N) (Fin N) ℝ := euclidHessian (mollify ε hε f) x₀
  set t : ℝ := -(M₀ * H).trace / (|H.trace| + 1)
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hneg) (by positivity)
  have hge := htr_shift t ht_pos
  have hsplit : ((M₀ + t • (1 : Matrix (Fin N) (Fin N) ℝ)) * H).trace =
      (M₀ * H).trace + t * H.trace := by
    rw [add_mul, Matrix.trace_add, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hsplit] at hge
  have hle : t * H.trace ≤ t * |H.trace| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
  have hlt : t * |H.trace| < t * (|H.trace| + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
  have hprod : t * (|H.trace| + 1) = -(M₀ * H).trace :=
    div_mul_cancel₀ _ (by positivity)
  linarith

/-- Differentiating the mollification of a locally integrable function `f` twice under the
integral sign at a point $x_0$ with $\overline{B}_\varepsilon(x_0) \subseteq U$ when `f` agrees
with a $C^2$ function `g` on an open set $U$. -/
theorem hessianMatrix_mollify_eq_integral {ε : ℝ} (hε : 0 < ε)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : ContDiffOn ℝ 2 g U) (heq : EqOn f g U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hball : closedBall x₀ ε ⊆ U) (i j : Fin N) :
    euclidHessian (mollify ε hε f) x₀ i j =
      ∫ y, (stdBump ε hε).normed volume y * euclidHessian g (x₀ - y) i j ∂volume := by
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := (stdBump ε hε).normed volume
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_closedBall x₀ ε).exists_thickening_subset_open hU hball
  set η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hK_sub : closedBall x₀ (ε + η) ⊆ U := fun z hz ↦ by
    apply hδ_sub
    refine Metric.mem_thickening_iff.mpr ?_
    by_cases h1 : ‖z - x₀‖ ≤ ε
    · exact ⟨z, by simpa [mem_closedBall, dist_eq_norm] using h1, by simpa using hδ_pos⟩
    · push Not at h1
      set w : EuclideanSpace ℝ (Fin N) := x₀ + (ε / ‖z - x₀‖) • (z - x₀)
      refine ⟨w, ?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]
      · have hdiff : z - w = (1 - ε / ‖z - x₀‖) • (z - x₀) := by
          simp only [w, sub_smul, one_smul]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg, div_le_one (by linarith)]; exact h1.le)]
        have hnz : ‖z - x₀‖ ≠ 0 := by linarith
        have hcalc : (1 - ε / ‖z - x₀‖) * ‖z - x₀‖ = ‖z - x₀‖ - ε := by
          field_simp [hnz]
        rw [hcalc]
        have hz_le : ‖z - x₀‖ ≤ ε + η := by simpa [mem_closedBall, dist_eq_norm] using hz
        have hη_def : η = δ / 2 := rfl
        linarith
  have hin_U : ∀ x ∈ ball x₀ η, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε, x - y ∈ U :=
    fun x hx y hy ↦ hK_sub (by
      have h1 : ‖x - x₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hx
      have h2 : ‖y‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
      have htri : ‖(x - y) - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using norm_sub_le (x - x₀) y
      exact mem_closedBall.mpr (by simpa [dist_eq_norm] using htri.trans (by linarith)))
  have hin_K : ∀ x ∈ ball x₀ η, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε,
      x - y ∈ closedBall x₀ (ε + η) := fun x hx y hy ↦ by
    have h1 : ‖x - x₀‖ < η := by simpa [mem_ball, dist_eq_norm] using hx
    have h2 : ‖y‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
    have htri : ‖(x - y) - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using norm_sub_le (x - x₀) y
    exact mem_closedBall.mpr (by simpa [dist_eq_norm] using htri.trans (by linarith))
  have hρ_zero : ∀ y ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε, ρ y = 0 := fun y hy ↦ by
    by_contra hne
    have hsupp : y ∈ support ρ := hne
    rw [ContDiffBump.support_normed_eq] at hsupp
    exact hy (ball_subset_closedBall hsupp)
  have hfd_cont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ (ε + η)).exists_bound_of_continuousOn
    (hfd_cont.mono hK_sub)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ x₀ (mem_closedBall_self (by positivity)))
  have hfd_moll : ∀ x ∈ ball x₀ η,
      fderiv ℝ (mollify ε hε f) x (EuclideanSpace.single j 1) =
        ∫ y, ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1) ∂volume := by
    intro x hx
    have hball_mem : ball x₀ η ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    have hhas : HasFDerivAt (mollify ε hε f)
        (∫ y, ρ y • fderiv ℝ g (x - y) ∂volume) x := by
      have hF : mollify ε hε f = fun x' ↦ ∫ y, ρ y * f (x' - y) ∂volume :=
        funext (mollify_eq_integral ε hε f)
      rw [hF]
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ η)
        (F := fun x' y ↦ ρ y * f (x' - y))
        (F' := fun x' y ↦ ρ y • fderiv ℝ g (x' - y))
        (bound := fun y ↦ |ρ y| * M₁) hball_mem ?_ ?_ ?_ ?_ ?_ ?_
      · exact Filter.eventually_of_mem hball_mem fun x' _ ↦
          ((stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
            (stdBump ε hε).continuous_normed hf x').aestronglyMeasurable
      · exact (stdBump ε hε).hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
          (stdBump ε hε).continuous_normed hf x
      · have hcomp_meas : AEStronglyMeasurable (fun y ↦ ρ y • fderiv ℝ g (x - y)) volume := by
          have hcont_on : ContinuousOn (fun y ↦ ρ y • fderiv ℝ g (x - y))
              (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
            (stdBump ε hε).continuous_normed.continuousOn.smul
              (hfd_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
                hin_U x hx y hy)
          have heq_ind : (fun y ↦ ρ y • fderiv ℝ g (x - y)) =
              (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
                (fun y ↦ ρ y • fderiv ℝ g (x - y)) := by
            ext y
            by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
            · simp [hy]
            · simp [hy, hρ_zero y hy]
          rw [heq_ind]
          exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
            (hcont_on.aestronglyMeasurable measurableSet_closedBall)
        exact hcomp_meas
      · refine Eventually.of_forall fun y x' hx' ↦ ?_
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM₁ (x' - y) (hin_K x' hx' y hy)) (abs_nonneg _)
        · simp [hρ_zero y hy]
      · exact ((stdBump ε hε).continuous_normed.integrable_of_hasCompactSupport
          (stdBump ε hε).hasCompactSupport_normed).norm.mul_const M₁
      · refine Eventually.of_forall fun y x' hx' ↦ ?_
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · have hsub_mem : x' - y ∈ U := hin_U x' hx' y hy
          have hdg : HasFDerivAt (fun w ↦ g (w - y)) (fderiv ℝ g (x' - y)) x' := by
            have hd := ((hg.contDiffAt (hU.mem_nhds hsub_mem)).differentiableAt
              (by norm_num)).hasFDerivAt
            simpa [Function.comp_def] using
              hd.comp x' ((hasFDerivAt_id x').sub (hasFDerivAt_const y x'))
          have hev_eq : (fun w ↦ ρ y * f (w - y)) =ᶠ[𝓝 x'] fun w ↦ ρ y * g (w - y) := by
            have hnh : (fun w ↦ w - y) ⁻¹' U ∈ 𝓝 x' :=
              (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
                (hU.mem_nhds hsub_mem)
            exact Filter.eventually_of_mem hnh fun w hw ↦ by dsimp only; rw [heq hw]
          exact (hdg.const_mul (ρ y)).congr_of_eventuallyEq hev_eq
        · have h0 : ρ y = 0 := hρ_zero y hy
          simp only [h0, zero_mul, zero_smul]
          exact hasFDerivAt_const 0 x'
    rw [hhas.fderiv]
    let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have hint_fderiv : Integrable (fun y ↦ ρ y • fderiv ℝ g (x - y)) volume := by
      have heq_ind : (fun y ↦ ρ y • fderiv ℝ g (x - y)) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
            (fun y ↦ ρ y • fderiv ℝ g (x - y)) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · simp [hy]
        · simp [hy, hρ_zero y hy]
      rw [heq_ind, integrable_indicator_iff measurableSet_closedBall]
      have hcont_on : ContinuousOn (fun y ↦ ρ y • fderiv ℝ g (x - y))
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
        (stdBump ε hε).continuous_normed.continuousOn.smul
          (hfd_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
            hin_U x hx y hy)
      exact hcont_on.integrableOn_compact (isCompact_closedBall 0 ε)
    have heval := ev.integral_comp_comm hint_fderiv
    simpa [ev, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] using heval.symm
  -- Differentiate `x ↦ ∫ y, ρ y * fderiv ℝ g (x - y) e_j` once more at `x₀`.
  let evj : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hfd2_cont : ContinuousOn
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) z)
      U := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) z :=
      evj.contDiff.contDiffAt.comp z
        ((hg.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by norm_num))
    exact (h1.fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ (ε + η)).exists_bound_of_continuousOn
    (hfd2_cont.mono hK_sub)
  have hhas2 : HasFDerivAt
      (fun x ↦ ∫ y, ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1) ∂volume)
      (∫ y, ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y) ∂volume)
      x₀ := by
    have hball_mem : ball x₀ η ∈ 𝓝 x₀ := isOpen_ball.mem_nhds (mem_ball_self hη_pos)
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ η)
      (F := fun x y ↦ ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1))
      (F' := fun x y ↦ ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x - y))
      (bound := fun y ↦ |ρ y| * M₂) hball_mem ?_ ?_ ?_ ?_ ?_ ?_
    · refine Filter.eventually_of_mem hball_mem fun x hx ↦ ?_
      have heq_ind : (fun y ↦ ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1)) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
            (fun y ↦ ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1)) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · simp [hy]
        · simp [hy, hρ_zero y hy]
      rw [heq_ind]
      have hcont_on : ContinuousOn (fun y ↦ ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1))
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
        (stdBump ε hε).continuous_normed.continuousOn.mul
          (evj.continuous.comp_continuousOn
            (hfd_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
              hin_U x hx y hy))
      exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (hcont_on.aestronglyMeasurable measurableSet_closedBall)
    · have heq_ind : (fun y ↦ ρ y * fderiv ℝ g (x₀ - y) (EuclideanSpace.single j 1)) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
            (fun y ↦ ρ y * fderiv ℝ g (x₀ - y) (EuclideanSpace.single j 1)) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · simp [hy]
        · simp [hy, hρ_zero y hy]
      rw [heq_ind, integrable_indicator_iff measurableSet_closedBall]
      have hcont_on : ContinuousOn (fun y ↦ ρ y * fderiv ℝ g (x₀ - y) (EuclideanSpace.single j 1))
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
        (stdBump ε hε).continuous_normed.continuousOn.mul
          (evj.continuous.comp_continuousOn
            (hfd_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
              hin_U x₀ (mem_ball_self hη_pos) y hy))
      exact hcont_on.integrableOn_compact (isCompact_closedBall 0 ε)
    · have heq_ind : (fun y ↦
            ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y)) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
            (fun y ↦
              ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y)) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
        · simp [hy]
        · simp [hy, hρ_zero y hy]
      rw [heq_ind]
      have hcont_on : ContinuousOn
          (fun y ↦ ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y))
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
        (stdBump ε hε).continuous_normed.continuousOn.smul
          (hfd2_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
            hin_U x₀ (mem_ball_self hη_pos) y hy)
      exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (hcont_on.aestronglyMeasurable measurableSet_closedBall)
    · refine Eventually.of_forall fun y x hx ↦ ?_
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM₂ (x - y) (hin_K x hx y hy)) (abs_nonneg _)
      · simp [hρ_zero y hy]
    · exact ((stdBump ε hε).continuous_normed.integrable_of_hasCompactSupport
        (stdBump ε hε).hasCompactSupport_normed).norm.mul_const M₂
    · refine Eventually.of_forall fun y x hx ↦ ?_
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
      · have hsub_mem : x - y ∈ U := hin_U x hx y hy
        have h1 : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x - y) :=
          evj.contDiff.contDiffAt.comp (x - y)
            ((hg.contDiffAt (hU.mem_nhds hsub_mem)).fderiv_right (m := 1) (by norm_num))
        have hd := (h1.differentiableAt one_ne_zero).hasFDerivAt
        have hcomp : HasFDerivAt (fun w ↦ fderiv ℝ g (w - y) (EuclideanSpace.single j 1))
            (fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x - y)) x := by
          simpa [Function.comp_def] using hd.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const y x))
        exact hcomp.const_mul (ρ y)
      · have h0 : ρ y = 0 := hρ_zero y hy
        simp only [h0, zero_mul, zero_smul]
        exact hasFDerivAt_const 0 x
  rw [euclidHessian_apply]
  have hev_par : (fun x ↦ fderiv ℝ (mollify ε hε f) x (EuclideanSpace.single j 1)) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ y, ρ y * fderiv ℝ g (x - y) (EuclideanSpace.single j 1) ∂volume :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hη_pos)) hfd_moll
  rw [hev_par.fderiv_eq, hhas2.fderiv]
  let evi : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hint_fd2 : Integrable
      (fun y ↦ ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y))
      volume := by
    have heq_ind : (fun y ↦
          ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y)) =
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε).indicator
          (fun y ↦ ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1))
            (x₀ - y)) := by
      ext y
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) ε
      · simp [hy]
      · simp [hy, hρ_zero y hy]
    rw [heq_ind, integrable_indicator_iff measurableSet_closedBall]
    have hcont_on : ContinuousOn
        (fun y ↦ ρ y • fderiv ℝ (fun w ↦ fderiv ℝ g w (EuclideanSpace.single j 1)) (x₀ - y))
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) ε) :=
      (stdBump ε hε).continuous_normed.continuousOn.smul
        (hfd2_cont.comp (continuous_const.sub continuous_id).continuousOn fun y hy ↦
          hin_U x₀ (mem_ball_self hη_pos) y hy)
    exact hcont_on.integrableOn_compact (isCompact_closedBall 0 ε)
  have heval := evi.integral_comp_comm hint_fd2
  simpa [evi, ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, euclidHessian_apply] using
    heval.symm

/-- For a function $f \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$ agreeing with a $C^2$ function $g$ on
an open set $U$, the $k$-Hessian operators $F_k[f_{\varepsilon_n}]$ converge uniformly to $F_k[g]$
on every compact $K \subseteq U$ as $\varepsilon_n \to 0^+$. -/
theorem tendsto_kHessianOp_mollify_of_contDiffOn {k : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : ContDiffOn ℝ 2 g U) (heq : EqOn f g U)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ K,
      |kHessianOp k (mollify (ε n) (hε n) f) x - kHessianOp k g x| < δ := by
  intro δ hδ
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK.exists_thickening_subset_open hU hKU
  set K₁ : Set (EuclideanSpace ℝ (Fin N)) := cthickening (r₀ / 2) K
  have hK₁_comp : IsCompact K₁ := hK.cthickening
  have hK₁_sub : K₁ ⊆ U :=
    (cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) K).trans hr₀_sub
  let gMat : EuclideanSpace ℝ (Fin N) → (Fin N → Fin N → ℝ) := fun z i j ↦ euclidHessian g z i j
  have hhess_cont : ContinuousOn gMat U := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    let evj : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    let evi : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    have h1 : ContinuousOn
        (fun w ↦ fderiv ℝ (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j 1)) w) U := by
      intro w hw
      have hcd : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ g z (EuclideanSpace.single j 1)) w :=
        evj.contDiff.contDiffAt.comp w
          ((hg.contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 1) (by norm_num))
      exact (hcd.fderiv_right (m := 0) le_rfl).continuousAt.continuousWithinAt
    simpa only [gMat, Function.comp_def, euclidHessian_apply, evi,
      ContinuousLinearMap.apply_apply] using evi.continuous.comp_continuousOn h1
  have hK₁_img_comp : IsCompact (gMat '' K₁) :=
    hK₁_comp.image_of_continuousOn (hhess_cont.mono hK₁_sub)
  set MK : Set (Fin N → Fin N → ℝ) := cthickening 1 (gMat '' K₁)
  have hMK_comp : IsCompact MK := hK₁_img_comp.cthickening
  let elemPi : (Fin N → Fin N → ℝ) → ℝ := fun A ↦ elemSymmMatrix k (Matrix.of A)
  have helemPi_cont : Continuous elemPi := continuous_elemSymmMatrix k
  have hS_uc : UniformContinuousOn elemPi MK :=
    hMK_comp.uniformContinuousOn_of_continuous helemPi_cont.continuousOn
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hS_uc δ hδ
  set η : ℝ := min η₀ 1
  have hη_pos : 0 < η := lt_min hη₀_pos one_pos
  have hhess_uc : UniformContinuousOn gMat K₁ :=
    hK₁_comp.uniformContinuousOn_of_continuous (hhess_cont.mono hK₁_sub)
  obtain ⟨r₁, hr₁_pos, hr₁_uc⟩ := Metric.uniformContinuousOn_iff.mp hhess_uc η hη_pos
  have hε_small : ∀ᶠ n in atTop, ε n < min (r₀ / 2) r₁ := by
    have hpos : 0 < min (r₀ / 2) r₁ := lt_min (half_pos hr₀_pos) hr₁_pos
    filter_upwards [Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hε0 (min (r₀ / 2) r₁) hpos)] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hε n)] at hn
  filter_upwards [hε_small] with n hεn x hx
  have hεn_r0 : ε n < r₀ / 2 := hεn.trans_le (min_le_left _ _)
  have hεn_r1 : ε n < r₁ := hεn.trans_le (min_le_right _ _)
  have hball_K₁ : closedBall x (ε n) ⊆ K₁ :=
    (closedBall_subset_cthickening hx (ε n)).trans (cthickening_mono hεn_r0.le K)
  have hball_U : closedBall x (ε n) ⊆ U := hball_K₁.trans hK₁_sub
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ := (stdBump (ε n) (hε n)).normed volume
  have hA_eq : ∀ i j, euclidHessian (mollify (ε n) (hε n) f) x i j =
      ∫ y, ρ y * euclidHessian g (x - y) i j ∂volume := fun i j ↦
    hessianMatrix_mollify_eq_integral (hε n) hU hf hg heq hball_U i j
  let Am : Fin N → Fin N → ℝ := fun i j ↦ euclidHessian (mollify (ε n) (hε n) f) x i j
  have hA_dist : dist Am (gMat x) < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro i
    rw [dist_pi_lt_iff hη_pos]
    intro j
    rw [Real.dist_eq]
    dsimp only [Am, gMat]
    rw [hA_eq i j]
    have hEntry_cont : ContinuousOn (fun y ↦ euclidHessian g (x - y) i j)
        (closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)) := by
      have hsub_cont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin N) ↦ x - y)
          (closedBall 0 (ε n)) := (continuous_const.sub continuous_id).continuousOn
      have hcomp := hhess_cont.comp hsub_cont fun y hy ↦
        hball_U (by simpa [mem_closedBall, dist_eq_norm] using hy)
      have heval : Continuous (fun M : Fin N → Fin N → ℝ ↦ M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact heval.comp_continuousOn hcomp
    have hint1 : Integrable (fun y ↦ ρ y * euclidHessian g (x - y) i j) volume := by
      have heq_ind : (fun y ↦ ρ y * euclidHessian g (x - y) i j) =
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)).indicator
            (fun y ↦ ρ y * euclidHessian g (x - y) i j) := by
        ext y
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)
        · simp [hy]
        · have h0 : ρ y = 0 := by
            by_contra hne
            have hsupp : y ∈ support ρ := hne
            rw [ContDiffBump.support_normed_eq] at hsupp
            exact hy (ball_subset_closedBall hsupp)
          simp [hy, h0]
      rw [heq_ind, integrable_indicator_iff measurableSet_closedBall]
      have hcont : ContinuousOn (fun y ↦ ρ y * euclidHessian g (x - y) i j)
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)) :=
        (stdBump (ε n) (hε n)).continuous_normed.continuousOn.mul hEntry_cont
      exact hcont.integrableOn_compact (isCompact_closedBall 0 (ε n))
    have hρ_int : Integrable ρ volume := (stdBump (ε n) (hε n)).integrable_normed
    have hint2 : Integrable (fun y ↦ ρ y * euclidHessian g x i j) volume :=
      hρ_int.mul_const _
    have hsub : (∫ y, ρ y * euclidHessian g (x - y) i j ∂volume) - euclidHessian g x i j =
        ∫ y, ρ y * (euclidHessian g (x - y) i j - euclidHessian g x i j) ∂volume := by
      have h1 : euclidHessian g x i j = ∫ y, ρ y * euclidHessian g x i j ∂volume := by
        rw [integral_mul_const, (stdBump (ε n) (hε n)).integral_normed, one_mul]
      conv_lhs => rw [h1]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hsub]
    have hsup_lt : ∃ η' : ℝ, η' < η ∧
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n),
          |euclidHessian g (x - y) i j - euclidHessian g x i j| ≤ η' := by
      have hcont : ContinuousOn (fun y ↦ |euclidHessian g (x - y) i j - euclidHessian g x i j|)
          (closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)) :=
        (hEntry_cont.sub continuousOn_const).abs
      obtain ⟨yMax, hyMax_mem, hyMax⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)).exists_isMaxOn
          ⟨0, mem_closedBall_self (hε n).le⟩ hcont
      refine ⟨|euclidHessian g (x - yMax) i j - euclidHessian g x i j|, ?_, fun y hy ↦ hyMax hy⟩
      have hdist_y : dist (x - yMax) x < r₁ := by
        have h1 : ‖yMax‖ ≤ ε n := by simpa [mem_closedBall, dist_eq_norm] using hyMax_mem
        simpa [dist_eq_norm] using h1.trans_lt hεn_r1
      have hxK₁ : x ∈ K₁ := self_subset_cthickening _ hx
      have hxyK₁ : x - yMax ∈ K₁ :=
        hball_K₁ (by simpa [mem_closedBall, dist_eq_norm] using hyMax_mem)
      have hMdist := hr₁_uc (x - yMax) hxyK₁ x hxK₁ hdist_y
      have h1 : dist (gMat (x - yMax) i j) (gMat x i j) ≤ dist (gMat (x - yMax)) (gMat x) :=
        (dist_le_pi_dist _ _ j).trans (dist_le_pi_dist _ _ i)
      simpa [gMat, Real.dist_eq] using h1.trans_lt hMdist
    obtain ⟨η', hη'_lt, hη'_bd⟩ := hsup_lt
    calc |∫ y, ρ y * (euclidHessian g (x - y) i j - euclidHessian g x i j) ∂volume|
        ≤ ∫ y, |ρ y * (euclidHessian g (x - y) i j - euclidHessian g x i j)| ∂volume := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun y ↦ ρ y * (euclidHessian g (x - y) i j - euclidHessian g x i j))
      _ ≤ ∫ y, ρ y * η' ∂volume := by
          refine integral_mono (by
            simpa [mul_sub] using (hint1.sub hint2).abs)
            (hρ_int.mul_const η') fun y ↦ ?_
          by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (ε n)
          · rw [abs_mul, abs_of_nonneg ((stdBump (ε n) (hε n)).nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left (hη'_bd y hy) ((stdBump (ε n) (hε n)).nonneg_normed y)
          · have h0 : ρ y = 0 := by
              by_contra hne
              have hsupp : y ∈ support ρ := hne
              rw [ContDiffBump.support_normed_eq] at hsupp
              exact hy (ball_subset_closedBall hsupp)
            simp [h0]
      _ = η' := by rw [integral_mul_const, (stdBump (ε n) (hε n)).integral_normed, one_mul]
      _ < η := hη'_lt
  have hx_img : gMat x ∈ gMat '' K₁ := ⟨x, self_subset_cthickening _ hx, rfl⟩
  have hA_mem : Am ∈ MK :=
    closedBall_subset_cthickening hx_img 1
      (mem_closedBall.mpr (hA_dist.le.trans (min_le_right _ _)))
  have hx_mem : gMat x ∈ MK := self_subset_cthickening _ hx_img
  rw [kHessianOp_def, kHessianOp_def]
  exact hη₀_uc Am hA_mem (gMat x) hx_mem (hA_dist.trans_le (min_le_left _ _))

end Mollification

end TauCeti.PDE
