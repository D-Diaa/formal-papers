/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicComparison
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Trudinger–Wang Moser Iteration, Higher-Moment Bounds, and Local Mass Estimates

This module completes the a priori local mass and higher-integrability theory for smooth
$k$-admissible functions $u < 0$ on balls $B_R(x_0) \subset \mathbb{R}^N$ ($1 \le k \le N$),
combining the Trudinger–Wang master Caccioppoli estimate (`KHessianCaccioppoli`) with a unified
Sobolev boost across all dimensions $N \ge 1$.

## Main declarations

- `TauCeti.PDE.hessianMatrix_eq_zero_of_notMem_tsupport`: vanishing of the Hessian matrix outside
  the topological support.
- `TauCeti.PDE.exists_smooth_cutoff_ball`: $C^2$ compactly supported cutoff on concentric balls
  $B_r(x_0) \Subset B_R(x_0)$ with uniform gradient and Hessian bounds.
- `TauCeti.PDE.integral_rpow_le_rpow_integral`: concave-power integral inequality
  $\int_s f^\theta \le |s|^{1-\theta} (\int_s f)^\theta$ for $\theta \in (0, 1)$.
- `TauCeti.PDE.sobolevChi`, `TauCeti.PDE.one_lt_sobolevChi`,
  `TauCeti.PDE.sobolev_compact_boost`: unified Sobolev exponent gain $\chi(N, k) > 1$ and boost
  $\int_{B_R} |v|^{2k\chi} \le C (\int_{B_R} |\nabla v|^{2k})^\chi$ for all $1 \le k \le N$
  (Gagliardo–Nirenberg–Sobolev for $N \ge 2$ and 1D FTC for $N = 1$).
- `TauCeti.PDE.moser_Lp_bound`: finite-step Moser iteration yielding $\varepsilon_0 > 0$ with
  $\int_{B_r} (-u)^{k+\varepsilon_0} \le C (\int_{B_R} (-u))^{k+\varepsilon_0}$.
- `TauCeti.PDE.higher_moment_bound`: $\varepsilon_1 > 0$ with
  $\int_{B_r} (-u)^{1+\varepsilon_1} S_{k-1}(D^2 u) \le C (\int_{B_R} (-u))^{k+\varepsilon_1}$.
- `TauCeti.PDE.local_total_mass_bound`: uniform local total mass bound
  $\int_{B_r} F_k[u] \le C (\int_{B_R} (-u))^k$.
-/

noncomputable section

open Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

section HessianMassEstimate

variable {N : ℕ}

/-! ### Smooth Radial Cutoffs and Concave-Power Integral Bound -/

/-- If $x \notin \mathrm{tsupport}\,f$, then the Hessian matrix of $f$ vanishes at $x$. -/
public theorem hessianMatrix_eq_zero_of_notMem_tsupport
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∉ tsupport f) : euclidHessian f x = 0 := by
  have hf0 : f =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd0 : fderiv ℝ f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf0.fderiv (𝕜 := ℝ)] with y hy
    simpa [fderiv_const] using hy
  ext i j
  have hpd0 :
      (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hfd0] with y hy
    simp [hy]
  rw [euclidHessian_apply, hpd0.fderiv_eq]
  simp

/-- Continuity of a finite sum of continuous real-valued functions. -/
private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hadd

/-- Existence of a $C^2$ compactly supported cutoff $\eta$ on concentric balls
$B_r(x_0) \Subset B_R(x_0)$ ($0 < r < R$) with $0 \le \eta \le 1$, $\eta \equiv 1$ on
$\overline{B}_r(x_0)$, and uniform bounds $|\nabla\eta|^2 \le L^2$ and
$|(D^2\eta)_{ij}| \le L^2$. -/
public theorem exists_smooth_cutoff_ball (x₀ : EuclideanSpace ℝ (Fin N))
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ η : EuclideanSpace ℝ (Fin N) → ℝ, ∃ L : ℝ,
      ContDiff ℝ 2 η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall x₀ r, η x = 1) ∧
      HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball x₀ R ∧
      0 ≤ L ∧
      (∀ x, gradSq η x ≤ L ^ 2) ∧
      (∀ x i j, |euclidHessian η x i j| ≤ L ^ 2) := by
  let χ : ContDiffBump x₀ := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hχ3 : ContDiff ℝ 3 (χ : EuclideanSpace ℝ (Fin N) → ℝ) := χ.contDiff
  have hχ2 : ContDiff ℝ 2 (χ : EuclideanSpace ℝ (Fin N) → ℝ) := χ.contDiff
  have hsupp : HasCompactSupport (χ : EuclideanSpace ℝ (Fin N) → ℝ) := χ.hasCompactSupport
  have hsub : tsupport (χ : EuclideanSpace ℝ (Fin N) → ℝ) ⊆ Metric.ball x₀ R := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (r + R) / 2 < R by linarith)
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    gradSq (χ : EuclideanSpace ℝ (Fin N) → ℝ) x +
      ∑ i : Fin N, ∑ j : Fin N, |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i j|
  have hG_cont : Continuous G :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_gradSq hχ2.contDiffAt).continuousAt).add
      (continuous_finset_sum_aux Finset.univ fun i _ ↦
        continuous_finset_sum_aux Finset.univ fun j _ ↦
          continuous_iff_continuousAt.mpr fun x ↦
            (contDiffAt_hessianMatrix_apply hχ3.contDiffAt i j).continuousAt.abs)
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuousOn hG_cont.continuousOn
  set M' : ℝ := max M 0
  set L : ℝ := Real.sqrt M' + 1
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hL_nn : 0 ≤ L := by positivity
  have hML2 : M' ≤ L ^ 2 := by
    dsimp only [L]; nlinarith [Real.sq_sqrt hM'_nn, Real.sqrt_nonneg M']
  have hG_le : ∀ x, G x ≤ L ^ 2 := fun x ↦ by
    by_cases hx : x ∈ tsupport (χ : EuclideanSpace ℝ (Fin N) → ℝ)
    · exact ((le_abs_self (G x)).trans (hM x hx)).trans ((le_max_left M 0).trans hML2)
    · have hg0 : gradSq (χ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
        gradSq_eq_zero_of_notMem_tsupport hx
      have hh0 : euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
        hessianMatrix_eq_zero_of_notMem_tsupport hx
      rw [show G x = 0 by dsimp only [G]; rw [hg0, hh0]; simp]
      exact sq_nonneg L
  refine ⟨χ, L, hχ2, fun x ↦ ⟨χ.nonneg, χ.le_one⟩,
    fun x hx ↦ χ.one_of_mem_closedBall hx, hsupp, hsub, hL_nn, fun x ↦ ?_, fun x i j ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [hG_le x]
  · have h1 : |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i j| ≤
        ∑ a : Fin N, ∑ b : Fin N,
          |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x a b| := by
      have hinner : |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i j| ≤
          ∑ b : Fin N, |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i b| :=
        Finset.single_le_sum
          (f := fun b ↦ |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x i b|)
          (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)
      exact hinner.trans (Finset.single_le_sum
        (f := fun a ↦ ∑ b : Fin N, |euclidHessian (χ : EuclideanSpace ℝ (Fin N) → ℝ) x a b|)
        (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))
    have h2 : 0 ≤ gradSq (χ : EuclideanSpace ℝ (Fin N) → ℝ) x := gradSq_nonneg _ x
    linarith [hG_le x]

/-- Concave-power integral inequality (Jensen / Hölder for $\theta \in (0, 1)$): for any
nonnegative integrable function $f$ on a finite-measure measurable set $s$,
$$
  \int_s f^\theta \le |s|^{1 - \theta} \Bigl(\int_s f\Bigr)^\theta.
$$ -/
public theorem integral_rpow_le_rpow_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hs_fin : μ s ≠ ⊤)
    {f : α → ℝ} (hf_nn : ∀ x ∈ s, 0 ≤ f x) (hf_int : IntegrableOn f s μ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∫ x in s, (f x) ^ θ ∂μ ≤ (μ.real s) ^ (1 - θ) * (∫ x in s, f x ∂μ) ^ θ := by
  have hI_nn : 0 ≤ ∫ x in s, f x ∂μ := setIntegral_nonneg hs hf_nn
  have hV_nn : 0 ≤ μ.real s := ENNReal.toReal_nonneg
  have hf_meas : AEStronglyMeasurable (fun x ↦ (f x) ^ θ) (μ.restrict s) :=
    hf_int.aestronglyMeasurable.aemeasurable.pow_const θ |>.aestronglyMeasurable
  have hpt_dom : ∀ᵐ x ∂(μ.restrict s), ‖(f x) ^ θ‖ ≤ 1 + f x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hfx : 0 ≤ f x := hf_nn x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx θ)]
    have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
      hfx zero_le_one (by ring : θ + (1 - θ) = 1)
    rw [Real.one_rpow, mul_one] at hy
    nlinarith
  have hfθ_int : IntegrableOn (fun x ↦ (f x) ^ θ) s μ := by
    have hdom : IntegrableOn (fun x ↦ 1 + f x) s μ :=
      (integrableOn_const (hs := hs_fin)).add hf_int
    exact hdom.mono' hf_meas hpt_dom
  by_cases hV0 : μ.real s = 0
  · have hμ0 : μ s = 0 := ((ENNReal.toReal_eq_zero_iff (μ s)).mp hV0).resolve_right hs_fin
    have hzero : ∫ x in s, (f x) ^ θ ∂μ = 0 := by simp [Measure.restrict_eq_zero.mpr hμ0]
    rw [hzero, hV0, Real.zero_rpow (by linarith), zero_mul]
  have hV_pos : 0 < μ.real s := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  by_cases hI0 : ∫ x in s, f x ∂μ = 0
  · have hae0 : ∀ᵐ x ∂(μ.restrict s), f x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hs).mono fun x hx ↦ hf_nn x hx) hf_int).mp hI0
    have hlhs0 : ∫ x in s, (f x) ^ θ ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with x hx
      change (f x) ^ θ = 0
      rw [hx, Real.zero_rpow hθ0.ne']
    rw [hlhs0, hI0, Real.zero_rpow hθ0.ne', mul_zero]
  have hI_pos : 0 < ∫ x in s, f x ∂μ := lt_of_le_of_ne hI_nn (Ne.symm hI0)
  set c : ℝ := (∫ x in s, f x ∂μ) / μ.real s
  have hc_pos : 0 < c := div_pos hI_pos hV_pos
  have hpt : ∀ x ∈ s, (f x) ^ θ ≤ c ^ θ * (θ * (f x / c) + (1 - θ)) := fun x hx ↦ by
    have hfx : 0 ≤ f x := hf_nn x hx
    have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le (by linarith : 0 ≤ 1 - θ)
      (div_nonneg hfx hc_pos.le) zero_le_one (by ring : θ + (1 - θ) = 1)
    rw [Real.one_rpow, mul_one, mul_one] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hc_pos.le θ)
    have hfac : c ^ θ * (f x / c) ^ θ = (f x) ^ θ := by
      rw [← Real.mul_rpow hc_pos.le (div_nonneg hfx hc_pos.le), mul_div_cancel₀ _ hc_pos.ne']
    rwa [hfac] at hmul
  have hrhs_int : IntegrableOn (fun x ↦ c ^ θ * (θ * (f x / c) + (1 - θ))) s μ :=
    (((hf_int.div_const c).const_mul θ).add (integrableOn_const (hs := hs_fin))).const_mul (c ^ θ)
  have hint := setIntegral_mono_on hfθ_int hrhs_int hs hpt
  have hcalc : ∫ x in s, c ^ θ * (θ * (f x / c) + (1 - θ)) ∂μ =
      (μ.real s) ^ (1 - θ) * (∫ x in s, f x ∂μ) ^ θ := by
    rw [integral_const_mul,
      integral_add ((hf_int.div_const c).const_mul θ) (integrableOn_const (hs := hs_fin)),
      integral_const_mul, integral_div, setIntegral_const, smul_eq_mul]
    have hIc : (∫ x in s, f x ∂μ) / c = μ.real s := by
      dsimp only [c]; field_simp [hI_pos.ne', hV_pos.ne']
    rw [hIc]
    have h1 : θ * μ.real s + μ.real s * (1 - θ) = μ.real s := by ring
    rw [h1]
    dsimp only [c]
    rw [Real.div_rpow hI_pos.le hV_pos.le, Real.rpow_sub hV_pos, Real.rpow_one]
    have hpow_ne : (μ.real s) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hV_pos θ).ne'
    field_simp [hpow_ne]
  linarith

/-! ### Unified Sobolev Boost for All Dimensions $N \ge 1$ -/

/-- Operator norm bound $\|\nabla v(x)\|_{\mathrm{op}} \le \sqrt{|\nabla v(x)|^2}$ on
$\mathbb{R}^N$. -/
private lemma norm_fderiv_le_sqrt_gradSq {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} :
    ‖fderiv ℝ v x‖ ≤ Real.sqrt (gradSq v x) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  have hw : w = ∑ i : Fin N, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hval : fderiv ℝ v x w = ∑ i : Fin N, w i * pderiv i v x := by
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, pderiv_def]
  have hcs : (fderiv ℝ v x w) ^ 2 ≤ (∑ i : Fin N, (w i) ^ 2) * gradSq v x := by
    rw [hval, gradSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ w i) (fun i ↦ pderiv i v x)
  have hwnorm : ∑ i : Fin N, (w i) ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hwnorm] at hcs
  have hsq : |fderiv ℝ v x w| ^ 2 ≤ (Real.sqrt (gradSq v x) * ‖w‖) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (gradSq_nonneg v x)]
    linarith
  have hle := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))]
    at hle
  simpa [Real.norm_eq_abs] using hle

/-- Unified Sobolev exponent gain $\chi(N, k) > 1$ for $N \in \mathbb{N}$ and $k \ge 1$:
for $N \le 1$ we set $\chi(N, k) = 2$; for $N \ge 2$ we choose
$p_0 = \frac{1}{2}\bigl(\frac{2kN}{N + 2k} + \min(2k, N)\bigr) \in (1, \min(2k, N))$
and set $\chi(N, k) = (p_0^{-1} - N^{-1})^{-1} / (2k) > 1$. -/
public noncomputable def sobolevChi (N k : ℕ) : ℝ :=
  if N ≤ 1 then 2
  else
    let p₀ : ℝ := ((2 * (k : ℝ) * (N : ℝ)) / ((N : ℝ) + 2 * (k : ℝ)) +
      min (2 * (k : ℝ)) (N : ℝ)) / 2
    ((p₀⁻¹ - (N : ℝ)⁻¹)⁻¹) / (2 * (k : ℝ))

/-- In dimension $N = 1$, the Sobolev exponent gain equals $2$ for every $k \in \mathbb{N}$. -/
@[simp]
public theorem sobolevChi_one (k : ℕ) : sobolevChi 1 k = 2 := by
  simp [sobolevChi]

/-- Auxiliary bounds on the intermediate Sobolev exponent $p_0$ when $N \ge 2$ and $k \ge 1$. -/
private lemma sobolev_p0_bounds {N k : ℕ} (hk1 : 1 ≤ k) (hN2 : 2 ≤ N) :
    let p₀ : ℝ := ((2 * (k : ℝ) * (N : ℝ)) / ((N : ℝ) + 2 * (k : ℝ)) +
      min (2 * (k : ℝ)) (N : ℝ)) / 2
    1 < p₀ ∧ p₀ < 2 * (k : ℝ) ∧ p₀ < (N : ℝ) ∧
      0 < p₀⁻¹ - (N : ℝ)⁻¹ ∧ p₀⁻¹ - (N : ℝ)⁻¹ < (2 * (k : ℝ))⁻¹ := by
  intro p₀
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (N : ℝ) + 2 * (k : ℝ) := by linarith
  set a : ℝ := (2 * (k : ℝ) * (N : ℝ)) / ((N : ℝ) + 2 * (k : ℝ))
  set b : ℝ := min (2 * (k : ℝ)) (N : ℝ)
  have ha_ge1 : 1 ≤ a := by rw [le_div_iff₀ hden_pos]; nlinarith
  have hb_ge2 : 2 ≤ b := le_min (by linarith) hNR
  have ha_lt_2k : a < 2 * (k : ℝ) := by rw [div_lt_iff₀ hden_pos]; nlinarith
  have ha_lt_N : a < (N : ℝ) := by rw [div_lt_iff₀ hden_pos]; nlinarith
  have ha_lt_b : a < b := lt_min ha_lt_2k ha_lt_N
  have hp0_eq : p₀ = (a + b) / 2 := rfl
  have h1 : 1 < p₀ := by linarith
  have h2 : p₀ < b := by linarith
  have h3 : p₀ < 2 * (k : ℝ) := h2.trans_le (min_le_left _ _)
  have h4 : p₀ < (N : ℝ) := h2.trans_le (min_le_right _ _)
  have ha_lt_p0 : a < p₀ := by linarith
  have hp0_pos : 0 < p₀ := by linarith
  have ha_pos : 0 < a := by linarith
  have h5 : 0 < p₀⁻¹ - (N : ℝ)⁻¹ := by
    rw [sub_pos, inv_lt_inv₀ hN_pos hp0_pos]; exact h4
  have h6 : p₀⁻¹ - (N : ℝ)⁻¹ < (2 * (k : ℝ))⁻¹ := by
    have hinv : p₀⁻¹ < a⁻¹ := (inv_lt_inv₀ hp0_pos ha_pos).mpr ha_lt_p0
    have ha_inv : a⁻¹ = (2 * (k : ℝ))⁻¹ + (N : ℝ)⁻¹ := by
      dsimp only [a]
      field_simp [h2k_pos.ne', hN_pos.ne', hden_pos.ne']
    linarith
  exact ⟨h1, h3, h4, h5, h6⟩

/-- The Sobolev gain satisfies $\chi(N, k) > 1$ for every $N \in \mathbb{N}$ and $1 \le k$. -/
public theorem one_lt_sobolevChi {N k : ℕ} (hk1 : 1 ≤ k) :
    1 < sobolevChi N k := by
  by_cases hN1 : N ≤ 1
  · simp [sobolevChi, hN1]
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨_, _, _, hdiff_pos, hdiff_lt⟩ := sobolev_p0_bounds hk1 hN2
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hchi : sobolevChi N k =
        ((((2 * (k : ℝ) * (N : ℝ)) / ((N : ℝ) + 2 * (k : ℝ)) +
            min (2 * (k : ℝ)) (N : ℝ)) / 2)⁻¹ - (N : ℝ)⁻¹)⁻¹ / (2 * (k : ℝ)) := by
      simp [sobolevChi, hN1]
    rw [hchi, one_lt_div h2k_pos]
    have hinv := (inv_lt_inv₀ (inv_pos.mpr h2k_pos) hdiff_pos).mpr hdiff_lt
    rwa [inv_inv] at hinv

/-- 1D Sobolev boost ($N = 1$, $k = 1$, $\chi = 2$): via 1D FTC and Cauchy–Schwarz,
$\int_{B_R} |v|^4 \le C(R) (\int_{B_R} |\nabla v|^2)^2$. -/
private lemma sobolev_compact_boost_N1 (hN : N = 1) (x₀ : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Metric.ball x₀ R →
        ∫ x in Metric.ball x₀ R, |v x| ^ (4 : ℝ) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, gradSq v x ∂volume) ^ (2 : ℝ) := by
  let idx : Fin N := ⟨0, by omega⟩
  have hfin : ∀ i : Fin N, i = idx := fun i ↦ Fin.ext (by omega)
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun t ↦ EuclideanSpace.single idx t
      invFun := fun y ↦ y idx
      map_add' := fun a b ↦ by ext i; rw [hfin i]; simp [EuclideanSpace.single]
      map_smul' := fun c a ↦ by ext i; rw [hfin i]; simp [EuclideanSpace.single]
      left_inv := fun t ↦ by simp [EuclideanSpace.single]
      right_inv := fun y ↦ by ext i; rw [hfin i]; simp [EuclideanSpace.single]
      norm_map' := fun t ↦ by
        rw [EuclideanSpace.norm_eq, Finset.sum_eq_single idx]
        · simp [EuclideanSpace.single, Real.sqrt_sq_eq_abs]
        · intro b _ hb; exact absurd (hfin b) hb
        · intro h; exact absurd (Finset.mem_univ idx) h }
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  let a : ℝ := x₀ idx
  refine ⟨volume.real (Metric.ball x₀ R) * (2 * R) ^ 2, by positivity,
    fun v hv _hv_supp hv_sub ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ v (e t)
  have hg_cd : ContDiff ℝ 1 g := hv.comp e.toContinuousLinearEquiv.contDiff
  have hpre : e ⁻¹' Metric.ball x₀ R = Set.Ioo (a - R) (a + R) := by
    ext t
    have hdist : dist (e t) x₀ = |t - a| := by
      have hx0 : x₀ = e a := (e.apply_symm_apply x₀).symm
      rw [hx0, e.isometry.dist_eq, Real.dist_eq]
    simp only [Set.mem_preimage, Metric.mem_ball, hdist, Set.mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hga : g (a - R) = 0 := by
    have hnot : e (a - R) ∉ Metric.ball x₀ R := by
      have hx0 : x₀ = e a := (e.apply_symm_apply x₀).symm
      rw [Metric.mem_ball, hx0, e.isometry.dist_eq, Real.dist_eq]
      have : |a - R - a| = R := by rw [show a - R - a = -R by ring, abs_neg, abs_of_pos hR]
      linarith
    exact image_eq_zero_of_notMem_tsupport (f := v) fun h ↦ hnot (hv_sub h)
  have hderiv_sq : ∀ t : ℝ, (deriv g t) ^ 2 = gradSq v (e t) := fun t ↦ by
    have hhas : HasDerivAt g (pderiv idx v (e t)) t := by
      have h1 : HasFDerivAt v (fderiv ℝ v (e t)) (e t) :=
        (hv.differentiable one_ne_zero (e t)).hasFDerivAt
      have h2 : HasDerivAt e (EuclideanSpace.single idx (1 : ℝ)) t := by
        have hlin := e.toContinuousLinearEquiv.hasFDerivAt (x := t)
        simpa [e, HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter] using hlin.hasDerivAt
      exact h1.comp_hasDerivAt t h2
    rw [hhas.deriv, gradSq_def]
    rw [Finset.sum_eq_single idx]
    · intro b _ hb; exact absurd (hfin b) hb
    · intro h; exact absurd (Finset.mem_univ idx) h
  have hdg_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  have hgrad_int_I : IntegrableOn (fun t ↦ (deriv g t) ^ 2) (Set.Ioo (a - R) (a + R)) volume :=
    (hdg_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hgrad_eq : ∫ t in Set.Ioo (a - R) (a + R), (deriv g t) ^ 2 ∂volume =
      ∫ y in Metric.ball x₀ R, gradSq v y ∂volume := by
    rw [← hpre]
    have hcomp := he_mp.setIntegral_preimage_emb
      e.toHomeomorph.isOpenEmbedding.measurableEmbedding (fun y ↦ gradSq v y) (Metric.ball x₀ R)
    rw [← hcomp]
    refine setIntegral_congr_fun (by rw [hpre]; exact measurableSet_Ioo) fun t _ ↦ hderiv_sq t
  have hpt_sq : ∀ x ∈ Metric.ball x₀ R,
      |v x| ^ 2 ≤ (2 * R) * ∫ y in Metric.ball x₀ R, gradSq v y ∂volume := fun x hx ↦ by
    set t₀ : ℝ := x idx
    have hx_eq : x = e t₀ := (e.apply_symm_apply x).symm
    have ht₀_mem : t₀ ∈ Set.Ioo (a - R) (a + R) := by
      rw [← hpre, Set.mem_preimage, ← hx_eq]; exact hx
    have hftc : ∫ t in (a - R)..t₀, deriv g t = g t₀ - g (a - R) :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ (hg_cd.differentiable one_ne_zero t))
        (hdg_cont.intervalIntegrable _ _)
    have hvx : v x = ∫ t in (a - R)..t₀, deriv g t := by
      rw [hftc, hga, sub_zero]; simp [g, ← hx_eq]
    have habs_le : |v x| ≤ ∫ t in Set.Ioo (a - R) (a + R), |deriv g t| ∂volume := by
      rw [hvx, intervalIntegral.integral_of_le ht₀_mem.1.le]
      calc |∫ t in Set.Ioc (a - R) t₀, deriv g t|
          ≤ ∫ t in Set.Ioc (a - R) t₀, |deriv g t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioo (a - R) (a + R), |deriv g t| := by
            have hsub' : Set.Ioc (a - R) t₀ ⊆ Set.Icc (a - R) (a + R) := fun t ht ↦
              ⟨ht.1.le, ht.2.trans ht₀_mem.2.le⟩
            rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc]
            exact setIntegral_mono_set (hdg_cont.abs.continuousOn.integrableOn_Icc)
              (Eventually.of_forall fun t ↦ abs_nonneg _) (Eventually.of_forall hsub')
    have hcs := integral_rpow_le_rpow_integral measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (fun t _ ↦ sq_nonneg (deriv g t)) hgrad_int_I (θ := 1 / 2) (by norm_num) (by norm_num)
    have hvol : volume.real (Set.Ioo (a - R) (a + R)) = 2 * R := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hsqrt_id : ∫ t in Set.Ioo (a - R) (a + R), ((deriv g t) ^ 2) ^ (1 / 2 : ℝ) ∂volume =
        ∫ t in Set.Ioo (a - R) (a + R), |deriv g t| ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hsqrt_id, hvol, hgrad_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcs
    have hgrad_nn : 0 ≤ ∫ y in Metric.ball x₀ R, gradSq v y ∂volume :=
      setIntegral_nonneg measurableSet_ball fun y _ ↦ gradSq_nonneg v y
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (habs_le.trans hcs) 2
    rw [mul_pow, ← Real.rpow_natCast ((2 * R) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by linarith : 0 ≤ 2 * R),
      ← Real.rpow_natCast ((∫ y in Metric.ball x₀ R, gradSq v y ∂volume) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hgrad_nn] at hsq
    norm_num at hsq
    simpa [sq_abs] using hsq
  have hpt_4 : ∀ x ∈ Metric.ball x₀ R,
      |v x| ^ (4 : ℝ) ≤
        ((2 * R) * ∫ y in Metric.ball x₀ R, gradSq v y ∂volume) ^ (2 : ℝ) := fun x hx ↦ by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (hpt_sq x hx) 2
    have h4 : |v x| ^ (4 : ℝ) = (|v x| ^ 2) ^ 2 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [h4, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h1
  have hball_fin : volume (Metric.ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
  have hv4_int : IntegrableOn (fun x ↦ |v x| ^ (4 : ℝ)) (Metric.ball x₀ R) volume :=
    ((hv.continuous.abs.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
  have hmono := setIntegral_mono_on hv4_int (integrableOn_const (hs := hball_fin))
    measurableSet_ball hpt_4
  rw [setIntegral_const, smul_eq_mul] at hmono
  have hgrad_nn : 0 ≤ ∫ y in Metric.ball x₀ R, gradSq v y ∂volume :=
    setIntegral_nonneg measurableSet_ball fun y _ ↦ gradSq_nonneg v y
  rw [Real.mul_rpow (by linarith : 0 ≤ 2 * R) hgrad_nn,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hmono
  calc ∫ x in Metric.ball x₀ R, |v x| ^ (4 : ℝ) ∂volume
      ≤ volume.real (Metric.ball x₀ R) *
          ((2 * R) ^ 2 * (∫ y in Metric.ball x₀ R, gradSq v y ∂volume) ^ (2 : ℝ)) := by
        simpa [Real.rpow_natCast] using hmono
    _ = volume.real (Metric.ball x₀ R) * (2 * R) ^ 2 *
          (∫ y in Metric.ball x₀ R, gradSq v y ∂volume) ^ (2 : ℝ) := by ring

/-- Continuity of $|\nabla v|^2$ for $v \in C^1(\mathbb{R}^N)$. -/
private lemma continuous_gradSq_of_contDiff1 {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContDiff ℝ 1 v) : Continuous (gradSq v) := by
  refine continuous_finset_sum_aux Finset.univ fun i _ ↦ ?_
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  exact (ev.continuous.comp (hv.continuous_fderiv one_ne_zero)).pow 2

/-- Unified Sobolev boost for all dimensions $N \ge 1$ and $1 \le k \le N$: for every
$v \in C_c^1(B_R(x_0))$,
$$
  \int_{B_R(x_0)} |v|^{2k\chi(N, k)} \le C(N, k, R)
    \Bigl(\int_{B_R(x_0)} |\nabla v|^{2k}\Bigr)^{\chi(N, k)}.
$$ -/
public theorem sobolev_compact_boost {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 1 v → HasCompactSupport v → tsupport v ⊆ Metric.ball x₀ R →
        ∫ x in Metric.ball x₀ R, |v x| ^ (2 * (k : ℝ) * sobolevChi N k) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume) ^ (sobolevChi N k) := by
  by_cases hN1 : N ≤ 1
  · have hN_eq : N = 1 := by omega
    have hk_eq : k = 1 := by omega
    subst hk_eq
    obtain ⟨C, hC_nn, hC⟩ := sobolev_compact_boost_N1 hN_eq x₀ hR
    refine ⟨C, hC_nn, fun v hv hv_supp hv_sub ↦ ?_⟩
    have hchi : sobolevChi N 1 = 2 := by rw [hN_eq]; exact sobolevChi_one 1
    have h4 : 2 * ((1 : ℕ) : ℝ) * sobolevChi N 1 = 4 := by rw [hchi]; norm_num
    rw [h4, hchi]
    simpa only [pow_one] using hC v hv hv_supp hv_sub
  · have hN2 : 2 ≤ N := by omega
    obtain ⟨hp0_gt1, hp0_lt2k, hp0_ltN, hdiff_pos, hdiff_lt⟩ := sobolev_p0_bounds hk1 hN2
    set p₀_r : ℝ := ((2 * (k : ℝ) * (N : ℝ)) / ((N : ℝ) + 2 * (k : ℝ)) +
      min (2 * (k : ℝ)) (N : ℝ)) / 2
    set p₀'_r : ℝ := (p₀_r⁻¹ - (N : ℝ)⁻¹)⁻¹
    have hp0_pos : 0 < p₀_r := by linarith
    have hp0'_pos : 0 < p₀'_r := inv_pos.mpr hdiff_pos
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hchi_eq : sobolevChi N k = p₀'_r / (2 * (k : ℝ)) := by
      simp [sobolevChi, hN1, p₀_r, p₀'_r]
    have h2kchi : 2 * (k : ℝ) * sobolevChi N k = p₀'_r := by
      rw [hchi_eq]; field_simp [h2k_pos.ne']
    let p₀ : ℝ≥0 := ⟨p₀_r, hp0_pos.le⟩
    let p₀' : ℝ≥0 := ⟨p₀'_r, hp0'_pos.le⟩
    have hp0_ge1 : (1 : ℝ≥0) ≤ p₀ := by exact_mod_cast hp0_gt1.le
    have hp0_ne : p₀ ≠ 0 := fun h ↦ hp0_pos.ne' (congrArg NNReal.toReal h)
    have hp0'_ne : p₀' ≠ 0 := fun h ↦ hp0'_pos.ne' (congrArg NNReal.toReal h)
    have hfinrank : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
    have hn_pos : 0 < finrank ℝ (EuclideanSpace ℝ (Fin N)) := by rw [hfinrank]; omega
    have hp'_eq :
        (p₀' : ℝ)⁻¹ = (p₀ : ℝ)⁻¹ - (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ := by
      rw [hfinrank]
      change p₀'_r⁻¹ = p₀_r⁻¹ - (N : ℝ)⁻¹
      dsimp only [p₀'_r]
      exact inv_inv _
    set CGNS : ℝ := (eLpNormLESNormFDerivOfEqInnerConst (E := EuclideanSpace ℝ (Fin N))
      volume (p₀ : ℝ) : ℝ)
    have hCGNS_nn : 0 ≤ CGNS := NNReal.coe_nonneg _
    set V : ℝ := volume.real (Metric.ball x₀ R)
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    set θ : ℝ := p₀_r / (2 * (k : ℝ))
    have hθ0 : 0 < θ := div_pos hp0_pos h2k_pos
    have hθ1 : θ < 1 := (div_lt_one h2k_pos).mpr hp0_lt2k
    refine ⟨CGNS ^ p₀'_r * (V ^ (1 - θ)) ^ (p₀'_r / p₀_r), by positivity,
      fun v hv hv_supp hv_sub ↦ ?_⟩
    have hgns :=
      eLpNorm_le_eLpNorm_fderiv_of_eq_inner (μ := volume) hv hv_supp hp0_ge1 hn_pos hp'_eq
    have hv_aem : AEStronglyMeasurable v volume := hv.continuous.aestronglyMeasurable
    have hfd_aem : AEStronglyMeasurable (fderiv ℝ v) volume :=
      (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
    rw [eLpNorm_nnreal_eq_lintegral hp0'_ne hv_aem,
      eLpNorm_nnreal_eq_lintegral hp0_ne hfd_aem] at hgns
    have hpow := ENNReal.rpow_le_rpow hgns hp0'_pos.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0'_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hpow
    have hcan1 : (1 / (p₀' : ℝ)) * p₀'_r = 1 := by
      change (1 / p₀'_r) * p₀'_r = 1; field_simp [hp0'_pos.ne']
    have hcan2 : (1 / (p₀ : ℝ)) * p₀'_r = p₀'_r / p₀_r := by
      change (1 / p₀_r) * p₀'_r = p₀'_r / p₀_r; ring
    rw [hcan1, ENNReal.rpow_one, hcan2] at hpow
    have hball_fin : volume (Metric.ball x₀ R) ≠ ⊤ := measure_ball_lt_top.ne
    have hv_int : IntegrableOn (fun x ↦ |v x| ^ p₀'_r) (Metric.ball x₀ R) volume :=
      ((hv.continuous.abs.rpow_const fun _ ↦ Or.inr hp0'_pos.le).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hfd_int :
        IntegrableOn (fun x ↦ ‖fderiv ℝ v x‖ ^ p₀_r) (Metric.ball x₀ R) volume :=
      (((hv.continuous_fderiv one_ne_zero).norm.rpow_const
        fun _ ↦ Or.inr hp0_pos.le).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hlhs_eq : ∫⁻ x, ‖v x‖ₑ ^ (p₀' : ℝ) ∂volume =
        ENNReal.ofReal (∫ x in Metric.ball x₀ R, |v x| ^ p₀'_r ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hv_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball x₀ R
      · rw [indicator_of_mem hx, Real.eNorm_eq_ofReal_abs]
        change ENNReal.ofReal |v x| ^ p₀'_r = ENNReal.ofReal (|v x| ^ p₀'_r)
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0'_pos.le]
      · rw [indicator_of_notMem hx]
        have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hv_sub h)
        rw [hv0, eNorm_zero]
        exact ENNReal.zero_rpow_of_pos (show (0 : ℝ) < (p₀' : ℝ) from hp0'_pos)
    have hrhs_eq : ∫⁻ x, ‖fderiv ℝ v x‖ₑ ^ (p₀ : ℝ) ∂volume =
        ENNReal.ofReal (∫ x in Metric.ball x₀ R, ‖fderiv ℝ v x‖ ^ p₀_r ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hfd_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Metric.ball x₀ R
      · rw [indicator_of_mem hx, eNorm_eq_nnNorm,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0_pos.le,
          ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
        rfl
      · rw [indicator_of_notMem hx]
        have hfd0 : fderiv ℝ v x = 0 :=
          fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hv_sub h)
        rw [hfd0, eNorm_zero]
        exact ENNReal.zero_rpow_of_pos (show (0 : ℝ) < (p₀ : ℝ) from hp0_pos)
    rw [hlhs_eq, hrhs_eq] at hpow
    have hfd_int_nn : 0 ≤ ∫ x in Metric.ball x₀ R, ‖fderiv ℝ v x‖ ^ p₀_r ∂volume :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hCGNS_eq : ((eLpNormLESNormFDerivOfEqInnerConst (E := EuclideanSpace ℝ (Fin N))
        volume (p₀ : ℝ) : ℝ≥0∞)) ^ p₀'_r = ENNReal.ofReal (CGNS ^ p₀'_r) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg hCGNS_nn hp0'_pos.le]
    rw [hCGNS_eq, ENNReal.ofReal_rpow_of_nonneg hfd_int_nn (div_nonneg hp0'_pos.le hp0_pos.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hCGNS_nn _)] at hpow
    have hreal : ∫ x in Metric.ball x₀ R, |v x| ^ p₀'_r ∂volume ≤
        CGNS ^ p₀'_r *
          (∫ x in Metric.ball x₀ R,
            ‖fderiv ℝ v x‖ ^ p₀_r ∂volume) ^ (p₀'_r / p₀_r) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hCGNS_nn _)
        (Real.rpow_nonneg hfd_int_nn _))).mp hpow
    have hgrad_cont : Continuous (fun x ↦ gradSq v x ^ k) :=
      (continuous_gradSq_of_contDiff1 hv).pow k
    have hgrad_int : IntegrableOn (fun x ↦ gradSq v x ^ k) (Metric.ball x₀ R) volume :=
      (hgrad_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hpt_fd : ∀ x ∈ Metric.ball x₀ R,
        ‖fderiv ℝ v x‖ ^ p₀_r ≤ (gradSq v x ^ k) ^ θ := fun x _ ↦ by
      have hle := norm_fderiv_le_sqrt_gradSq (v := v) (x := x)
      have h1 := Real.rpow_le_rpow (norm_nonneg _) hle hp0_pos.le
      have h2 : (Real.sqrt (gradSq v x)) ^ p₀_r = (gradSq v x ^ k) ^ θ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (gradSq_nonneg v x),
          ← Real.rpow_natCast, ← Real.rpow_mul (gradSq_nonneg v x)]
        congr 1
        dsimp only [θ]
        field_simp [h2k_pos.ne']
      linarith
    have hfdθ_int :
        IntegrableOn (fun x ↦ (gradSq v x ^ k) ^ θ) (Metric.ball x₀ R) volume :=
      ((hgrad_cont.rpow_const fun _ ↦ Or.inr hθ0.le).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have hstep1 := setIntegral_mono_on hfd_int hfdθ_int measurableSet_ball hpt_fd
    have hstep2 := integral_rpow_le_rpow_integral measurableSet_ball hball_fin
      (fun x _ ↦ pow_nonneg (gradSq_nonneg v x) k) hgrad_int hθ0 hθ1
    have hgrad_nn : 0 ≤ ∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ pow_nonneg (gradSq_nonneg v x) k
    have hpow2 := Real.rpow_le_rpow hfd_int_nn (hstep1.trans hstep2)
      (div_nonneg hp0'_pos.le hp0_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hV_nn _) (Real.rpow_nonneg hgrad_nn _),
      ← Real.rpow_mul hgrad_nn] at hpow2
    have hexp : θ * (p₀'_r / p₀_r) = sobolevChi N k := by
      rw [hchi_eq]; dsimp only [θ]; field_simp [hp0_pos.ne', h2k_pos.ne']
    rw [hexp] at hpow2
    rw [h2kchi]
    calc ∫ x in Metric.ball x₀ R, |v x| ^ p₀'_r ∂volume
        ≤ CGNS ^ p₀'_r *
            (∫ x in Metric.ball x₀ R,
              ‖fderiv ℝ v x‖ ^ p₀_r ∂volume) ^ (p₀'_r / p₀_r) := hreal
      _ ≤ CGNS ^ p₀'_r *
            ((V ^ (1 - θ)) ^ (p₀'_r / p₀_r) *
              (∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume) ^ sobolevChi N k) :=
          mul_le_mul_of_nonneg_left hpow2 (Real.rpow_nonneg hCGNS_nn _)
      _ = CGNS ^ p₀'_r * (V ^ (1 - θ)) ^ (p₀'_r / p₀_r) *
            (∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume) ^ sobolevChi N k := by ring

/-! ### Finite-Step Moser Iteration -/

/-- One step of Moser iteration: for $0 < \delta < k$ and concentric balls
$B_r(x_0) \Subset B_R(x_0)$,
$$
  \int_{B_r} (-u)^{\delta \chi(N, k)} \le C(N, k, \delta, r, R)
    \Bigl(\int_{B_R} (-u)^\delta\Bigr)^{\chi(N, k)}.
$$ -/
private lemma moser_one_step {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hδk : δ < (k : ℝ))
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ (-u x) ^ δ) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ r, (-u x) ^ (δ * sobolevChi N k) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume) ^ (sobolevChi N k) := by
  obtain ⟨η, L, hη2, hη_rng, hη_one, hη_supp, hη_sub, hL_nn, hgrad, _⟩ :=
    exists_smooth_cutoff_ball x₀ hr hrR
  obtain ⟨CS, hCS_nn, hCS⟩ := sobolev_compact_boost hk1 hkN x₀ (hr.trans hrR)
  obtain ⟨CMC, hCMC_nn, hMC⟩ := master_caccioppoli_estimate (N := N) hk1 hkN hδk
  set α : ℝ := δ / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := div_pos hδ0 (by positivity)
  have hχ_pos : 0 < sobolevChi N k := zero_lt_one.trans (one_lt_sobolevChi hk1)
  set A₁ : ℝ := 2 ^ (2 * k) * L ^ (2 * k)
  set A₂ : ℝ := 2 ^ (2 * k) * α ^ (2 * k)
  set Cgrad : ℝ := A₁ + A₂ * CMC * L ^ (2 * k)
  refine ⟨CS * Cgrad ^ (sobolevChi N k), by positivity, fun {u} hu hu_adm hu_neg hu_int ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin N) → ℝ :=
    Set.indicator (Metric.ball x₀ R) fun x ↦ η x * (-u x) ^ α
  have hv_cdOn : ContDiffOn ℝ 1 (fun x ↦ η x * (-u x) ^ α) (Metric.ball x₀ R) := by
    refine (hη2.of_le (by norm_num)).contDiffOn.mul ?_
    refine ContDiffOn.rpow_const_of_ne ((hu.of_le (by norm_num)).neg) fun x hx ↦ ?_
    linarith [hu_neg x hx]
  have hv_supp_sub : tsupport v ⊆ tsupport η := by
    refine closure_minimal (fun x hx ↦ subset_closure ?_) (isClosed_tsupport η)
    simp only [Function.mem_support, v] at hx ⊢
    intro hη0
    by_cases hmem : x ∈ Metric.ball x₀ R
    · rw [indicator_of_mem hmem, hη0, zero_mul] at hx; exact hx rfl
    · rw [indicator_of_notMem hmem] at hx; exact hx rfl
  have hv_cd : ContDiff ℝ 1 v :=
    contDiff_of_contDiffOn_of_tsupport_subset isOpen_ball
      (hv_cdOn.congr fun x hx ↦ indicator_of_mem hx _) (hv_supp_sub.trans hη_sub)
  have hv_supp : HasCompactSupport v :=
    hη_supp.of_isClosed_subset (isClosed_tsupport v) hv_supp_sub
  have hv_sub : tsupport v ⊆ Metric.ball x₀ R := hv_supp_sub.trans hη_sub
  have hsobo := hCS v hv_cd hv_supp hv_sub
  have hpt_grad : ∀ x ∈ tsupport η,
      gradSq v x ^ k ≤
        A₁ * (-u x) ^ δ +
        A₂ * (η x ^ (2 * k) * (-u x) ^ (δ - (k : ℝ) - (k : ℝ)) * gradSq u x ^ k *
          elemSymmMatrix (k - k) (euclidHessian u x)) := fun x hx ↦ by
    have hxB : x ∈ Metric.ball x₀ R := hη_sub hx
    have hneg_pos : 0 < -u x := by linarith [hu_neg x hxB]
    have hveq_nhds : v =ᶠ[𝓝 x] (fun y ↦ η y * (-u y) ^ α) := by
      filter_upwards [isOpen_ball.mem_nhds hxB] with y hy
      exact indicator_of_mem hy _
    have hη_diff : DifferentiableAt ℝ η x := (hη2.differentiable (by norm_num) x)
    have hu_diff : DifferentiableAt ℝ u x :=
      ((hu.of_le (by norm_num)).differentiableOn one_ne_zero x hxB).differentiableAt
        (isOpen_ball.mem_nhds hxB)
    have hpderiv_v : ∀ i : Fin N,
        pderiv i v x = pderiv i η x * (-u x) ^ α +
          η x * (α * (-u x) ^ (α - 1) * (-pderiv i u x)) := fun i ↦ by
      have hpd_eq : pderiv i v x = pderiv i (fun y ↦ η y * (-u y) ^ α) x := by
        simp [pderiv_def, hveq_nhds.fderiv_eq]
      have hpd_rpow : pderiv i (fun y ↦ (-u y) ^ α) x =
          α * (-u x) ^ (α - 1) * (-pderiv i u x) := by
        have h1 := pderiv_rpow (i := i) (f := fun y ↦ -u y) (β := α) hu_diff.neg hneg_pos.ne'
        simpa [pderiv_neg] using h1
      rw [hpd_eq, pderiv_mul (f := η) (g := fun y ↦ (-u y) ^ α) hη_diff
        (hu_diff.neg.rpow_const (Or.inl hneg_pos.ne')), hpd_rpow]
    have hgradSq_v : gradSq v x ≤
        2 * gradSq η x * (-u x) ^ (2 * α) +
        2 * α ^ 2 * η x ^ 2 * (-u x) ^ (2 * (α - 1)) * gradSq u x := by
      have hsum : gradSq v x ≤
          ∑ i : Fin N, (2 * (pderiv i η x * (-u x) ^ α) ^ 2 +
            2 * (η x * (α * (-u x) ^ (α - 1) * (-pderiv i u x))) ^ 2) := by
        rw [gradSq_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hpderiv_v i]
        nlinarith [sq_nonneg (pderiv i η x * (-u x) ^ α -
          η x * (α * (-u x) ^ (α - 1) * (-pderiv i u x)))]
      rw [Finset.sum_add_distrib] at hsum
      have hpart1 : ∑ i : Fin N, 2 * (pderiv i η x * (-u x) ^ α) ^ 2 =
          2 * gradSq η x * (-u x) ^ (2 * α) := by
        have hrp : ((-u x) ^ α) ^ 2 = (-u x) ^ (2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hneg_pos.le]; congr 1; ring
        simp only [mul_pow, hrp, gradSq_def, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hpart2 : ∑ i : Fin N, 2 * (η x * (α * (-u x) ^ (α - 1) * (-pderiv i u x))) ^ 2 =
          2 * α ^ 2 * η x ^ 2 * (-u x) ^ (2 * (α - 1)) * gradSq u x := by
        have hrp : ((-u x) ^ (α - 1)) ^ 2 = (-u x) ^ (2 * (α - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hneg_pos.le]; congr 1; ring
        simp only [mul_pow, neg_sq, hrp, gradSq_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hgrad_le_L : 2 * gradSq η x * (-u x) ^ (2 * α) ≤ 2 * L ^ 2 * (-u x) ^ (2 * α) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgrad x) zero_le_two) (Real.rpow_nonneg hneg_pos.le _)
    set P : ℝ := 2 * L ^ 2 * (-u x) ^ (2 * α)
    set Q : ℝ := 2 * α ^ 2 * η x ^ 2 * (-u x) ^ (2 * (α - 1)) * gradSq u x
    have hP_nn : 0 ≤ P := by positivity
    have hQ_nn : 0 ≤ Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg α))
        (sq_nonneg (η x))) (Real.rpow_nonneg hneg_pos.le _)) (gradSq_nonneg u x)
    have hpow_le : gradSq v x ^ k ≤ 2 ^ k * (P ^ k + Q ^ k) := by
      have h1 : gradSq v x ^ k ≤ (P + Q) ^ k :=
        pow_le_pow_left₀ (gradSq_nonneg v x) (by linarith) k
      have h2 : (P + Q) ^ k ≤ 2 ^ k * (P ^ k + Q ^ k) := by
        have hmax : P + Q ≤ 2 * max P Q := by
          have := le_max_left P Q; have := le_max_right P Q; linarith
        calc (P + Q) ^ k ≤ (2 * max P Q) ^ k :=
              pow_le_pow_left₀ (add_nonneg hP_nn hQ_nn) hmax k
          _ = 2 ^ k * (max P Q) ^ k := mul_pow _ _ _
          _ ≤ 2 ^ k * (P ^ k + Q ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total P Q with hPQ | hQP
              · rw [max_eq_right hPQ]; linarith [pow_nonneg hP_nn k]
              · rw [max_eq_left hQP]; linarith [pow_nonneg hQ_nn k]
      exact h1.trans h2
    have h2pow : (2 : ℝ) ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    have hPk : 2 ^ k * P ^ k = A₁ * (-u x) ^ δ := by
      dsimp only [P, A₁]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((-u x) ^ (2 * α)),
        ← Real.rpow_mul hneg_pos.le]
      have hexp : 2 * α * (k : ℝ) = δ := by dsimp only [α]; field_simp [hk_pos.ne']
      rw [hexp, h2pow, pow_mul]
      ring
    have hQk : 2 ^ k * Q ^ k =
        A₂ * (η x ^ (2 * k) * (-u x) ^ (δ - (k : ℝ) - (k : ℝ)) * gradSq u x ^ k *
          elemSymmMatrix (k - k) (euclidHessian u x)) := by
      dsimp only [Q, A₂]
      rw [Nat.sub_self, elemSymmMatrix_zero, mul_one, mul_pow, mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((-u x) ^ (2 * (α - 1))), ← Real.rpow_mul hneg_pos.le]
      have hexp : 2 * (α - 1) * (k : ℝ) = δ - (k : ℝ) - (k : ℝ) := by
        dsimp only [α]; field_simp [hk_pos.ne']; ring
      rw [hexp, h2pow, pow_mul, pow_mul]
      ring
    linarith
  have hgrad_ball_eq : ∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume =
      ∫ x in tsupport η, gradSq v x ^ k ∂volume := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_indicator (isClosed_tsupport η).measurableSet]
    congr 1
    ext x
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem (hη_sub hx), indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have hnot : x ∉ tsupport v := fun h ↦ hx (hv_supp_sub h)
      have hg0 : gradSq v x = 0 := gradSq_eq_zero_of_notMem_tsupport hnot
      by_cases hmem : x ∈ Metric.ball x₀ R
      · rw [indicator_of_mem hmem, hg0, zero_pow (by omega)]
      · rw [indicator_of_notMem hmem]
  have hv_grad_int : IntegrableOn (fun x ↦ gradSq v x ^ k) (tsupport η) volume :=
    ((continuous_gradSq_of_contDiff1 hv_cd).pow k).continuousOn.integrableOn_compact hη_supp
  have hterm1_int : IntegrableOn (fun x ↦ A₁ * (-u x) ^ δ) (tsupport η) volume :=
    (hu_int.mono_set hη_sub).const_mul A₁
  have hterm2_int : IntegrableOn (fun x ↦ A₂ *
      (η x ^ (2 * k) * (-u x) ^ (δ - (k : ℝ) - (k : ℝ)) * gradSq u x ^ k *
        elemSymmMatrix (k - k) (euclidHessian u x))) (tsupport η) volume :=
    (twJ_integrableOn isOpen_ball hu hu_neg (hη2.of_le (by norm_num))
      hη_supp hη_sub k k δ).const_mul A₂
  have hint_grad : ∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume ≤
      Cgrad * ∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume := by
    rw [hgrad_ball_eq]
    have hmono := setIntegral_mono_on hv_grad_int (hterm1_int.add hterm2_int)
      (isClosed_tsupport η).measurableSet hpt_grad
    simp only [Pi.add_apply] at hmono
    rw [integral_add hterm1_int hterm2_int, integral_const_mul, integral_const_mul,
      ← twJ_def η u k k δ] at hmono
    have hmc := hMC isOpen_ball hu hu_adm hu_neg (hη2.of_le (by norm_num))
      (fun x ↦ (hη_rng x).1) hη_supp hη_sub hL_nn hgrad
    have hsingle : twJ η u k k δ ≤ ∑ j ∈ Finset.range (k + 1), twJ η u k j δ :=
      Finset.single_le_sum (fun j _ ↦ twJ_nonneg (k := k) (r := k) (j := j) (by omega) hu_adm
        hu_neg (fun x ↦ (hη_rng x).1) hη_sub δ) (Finset.mem_range.mpr (by omega))
    have hsub_int : ∫ x in tsupport η, (-u x) ^ δ ∂volume ≤
        ∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume :=
      setIntegral_mono_set hu_int
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          show 0 ≤ (-u x) ^ δ from Real.rpow_nonneg (by linarith [hu_neg x hx]) _)
        (Eventually.of_forall hη_sub)
    have htw_le : twJ η u k k δ ≤
        CMC * L ^ (2 * k) * ∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume :=
      hsingle.trans (hmc.trans (mul_le_mul_of_nonneg_left hsub_int (by positivity)))
    have hA1_nn : 0 ≤ A₁ := by positivity
    have hA2_nn : 0 ≤ A₂ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsub_int hA1_nn
    have h2 := mul_le_mul_of_nonneg_left htw_le hA2_nn
    dsimp only [Cgrad]
    linarith
  have hlhs_le : ∫ x in Metric.ball x₀ r, (-u x) ^ (δ * sobolevChi N k) ∂volume ≤
      ∫ x in Metric.ball x₀ R, |v x| ^ (2 * (k : ℝ) * sobolevChi N k) ∂volume := by
    have hv_pow_cont : Continuous (fun x ↦ |v x| ^ (2 * (k : ℝ) * sobolevChi N k)) :=
      hv_cd.continuous.abs.rpow_const fun _ ↦ Or.inr (by positivity)
    have hv_pow_int : IntegrableOn (fun x ↦ |v x| ^ (2 * (k : ℝ) * sobolevChi N k))
        (Metric.ball x₀ R) volume :=
      (hv_pow_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
    have h1 : ∫ x in Metric.ball x₀ r, (-u x) ^ (δ * sobolevChi N k) ∂volume =
        ∫ x in Metric.ball x₀ r, |v x| ^ (2 * (k : ℝ) * sobolevChi N k) ∂volume := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le hx
      have hneg_pos : 0 < -u x := by linarith [hu_neg x hxR]
      have hη1 : η x = 1 := hη_one x (Metric.ball_subset_closedBall hx)
      have hvx : |v x| = (-u x) ^ α := by
        rw [show v x = η x * (-u x) ^ α from indicator_of_mem hxR _, hη1, one_mul,
          abs_of_nonneg (Real.rpow_nonneg hneg_pos.le α)]
      rw [hvx, ← Real.rpow_mul hneg_pos.le]
      congr 1
      dsimp only [α]
      field_simp [hk_pos.ne']
    rw [h1]
    exact setIntegral_mono_set hv_pow_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (Metric.ball_subset_ball hrR.le))
  have hgrad_nn : 0 ≤ ∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x _ ↦ pow_nonneg (gradSq_nonneg v x) k
  have hu_int_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x hx ↦
      Real.rpow_nonneg (by linarith [hu_neg x hx]) _
  have hpow := Real.rpow_le_rpow hgrad_nn hint_grad hχ_pos.le
  rw [Real.mul_rpow (by positivity : 0 ≤ Cgrad) hu_int_nn] at hpow
  calc ∫ x in Metric.ball x₀ r, (-u x) ^ (δ * sobolevChi N k) ∂volume
      ≤ ∫ x in Metric.ball x₀ R, |v x| ^ (2 * (k : ℝ) * sobolevChi N k) ∂volume := hlhs_le
    _ ≤ CS * (∫ x in Metric.ball x₀ R, gradSq v x ^ k ∂volume) ^ (sobolevChi N k) := hsobo
    _ ≤ CS * (Cgrad ^ (sobolevChi N k) *
          (∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume) ^ (sobolevChi N k)) :=
        mul_le_mul_of_nonneg_left hpow hCS_nn
    _ = CS * Cgrad ^ (sobolevChi N k) *
          (∫ x in Metric.ball x₀ R, (-u x) ^ δ ∂volume) ^ (sobolevChi N k) := by ring

/-- **Moser $L^{k+\varepsilon_0}$ Integrability Bound**: for every $1 \le k \le N$ and
concentric balls $B_r(x_0) \Subset B_R(x_0)$, there exist $\varepsilon_0 > 0$ and
$C = C(N, k, r, R) \ge 0$ such that for every smooth $k$-admissible $u < 0$ on $B_R(x_0)$
with $-u \in L^1(B_R(x_0))$,
$$
  \int_{B_r(x_0)} (-u)^{k + \varepsilon_0}
  \le C \Bigl(\int_{B_R(x_0)} (-u)\Bigr)^{k + \varepsilon_0}.
$$ -/
public theorem moser_Lp_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ r, (-u x) ^ ((k : ℝ) + ε₀) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε₀) := by
  set χ : ℝ := sobolevChi N k
  have hχ : 1 < χ := one_lt_sobolevChi hk1
  have hχ_pos : 0 < χ := zero_lt_one.trans hχ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨m, hm⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hχ).eventually_gt_atTop (2 * (k : ℝ))).exists
  set δ₀ : ℝ := (k : ℝ) * (1 + χ) / (2 * χ ^ (m + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos (by positivity) (by positivity)
  have hδ₀_lt1 : δ₀ < 1 := by
    rw [div_lt_one (by positivity)]
    have hpow : χ ^ (m + 1) = χ ^ m * χ := pow_succ χ m
    rw [hpow]
    nlinarith
  set ε₀ : ℝ := (k : ℝ) * (χ - 1) / 2
  have hε₀_pos : 0 < ε₀ := div_pos (mul_pos hk_pos (by linarith)) two_pos
  let rad : ℕ → ℝ := fun j ↦ R - (j : ℝ) / ((m + 1 : ℕ) : ℝ) * (R - r)
  let δ : ℕ → ℝ := fun j ↦ χ ^ j * δ₀
  have hrad_pos : ∀ j : ℕ, j ≤ m + 1 → 0 < rad j := fun j hj ↦ by
    have hfrac : (j : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (Nat.succ_pos m))]
      exact_mod_cast hj
    dsimp only [rad]
    nlinarith
  have hrad_le : ∀ j : ℕ, rad j ≤ R := fun j ↦ by
    have hnn : 0 ≤ (j : ℝ) / ((m + 1 : ℕ) : ℝ) * (R - r) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg _)) (by linarith)
    dsimp only [rad]; linarith
  have hrad_dec : ∀ j : ℕ, rad (j + 1) < rad j := fun j ↦ by
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    dsimp only [rad]
    have hlt :
        (j : ℝ) / ((m + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hm1_pos]
      push_cast; linarith
    nlinarith
  have hδ_lt_k : ∀ j : ℕ, j ≤ m → δ j < (k : ℝ) := fun j hj ↦ by
    have hpow_ge : χ ^ (j + 1) ≤ χ ^ (m + 1) := pow_le_pow_right₀ hχ.le (by omega)
    dsimp only [δ, δ₀]
    have hcalc : χ ^ j * ((k : ℝ) * (1 + χ) / (2 * χ ^ (m + 1))) =
        (k : ℝ) * (1 + χ) * χ ^ j / (2 * χ ^ (m + 1)) := by ring
    rw [hcalc, div_lt_iff₀ (by positivity)]
    have h1 : χ ^ (j + 1) = χ ^ j * χ := pow_succ χ j
    have h2 : (1 + χ) * χ ^ j < 2 * χ ^ (j + 1) := by
      have hjp : 0 < χ ^ j := pow_pos hχ_pos j
      rw [h1]; nlinarith
    nlinarith
  have hiter : ∀ j : ℕ, j ≤ m + 1 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ (rad j), (-u x) ^ (δ j) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ (δ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨(volume.real (Metric.ball x₀ R)) ^ (1 - δ₀),
        Real.rpow_nonneg ENNReal.toReal_nonneg _, fun {u} _ _ hu_neg hu_int ↦ ?_⟩
      have hrad0 : rad 0 = R := by simp [rad]
      have hδ0_eq : δ 0 = δ₀ := by simp [δ]
      rw [hrad0, hδ0_eq]
      exact integral_rpow_le_rpow_integral measurableSet_ball measure_ball_lt_top.ne
        (fun x hx ↦ by linarith [hu_neg x hx]) hu_int hδ₀_pos hδ₀_lt1
    | succ j ih =>
      intro hj_le
      obtain ⟨Cprev, hCprev_nn, hprev⟩ := ih (by omega)
      have hδj_pos : 0 < δ j := mul_pos (pow_pos hχ_pos j) hδ₀_pos
      have hδj_lt : δ j < (k : ℝ) := hδ_lt_k j (by omega)
      obtain ⟨Cstep, hCstep_nn, hstep⟩ := moser_one_step hk1 hkN hδj_pos hδj_lt x₀
        (hrad_pos (j + 1) hj_le) (hrad_dec j)
      refine ⟨Cstep * Cprev ^ χ, by positivity, fun {u} hu hu_adm hu_neg hu_int ↦ ?_⟩
      have hsub_R : Metric.ball x₀ (rad j) ⊆ Metric.ball x₀ R :=
        Metric.ball_subset_ball (hrad_le j)
      have hu_int_j :
          IntegrableOn (fun x ↦ (-u x) ^ (δ j)) (Metric.ball x₀ (rad j)) volume := by
        by_cases hj0 : j = 0
        · subst hj0
          have hrad0 : rad 0 = R := by simp [rad]
          have hδ0_eq : δ 0 = δ₀ := by simp [δ]
          rw [hrad0, hδ0_eq]
          have hmeas : AEStronglyMeasurable (fun x ↦ (-u x) ^ δ₀)
              (volume.restrict (Metric.ball x₀ R)) :=
            hu_int.aestronglyMeasurable.aemeasurable.pow_const δ₀ |>.aestronglyMeasurable
          have hdom : IntegrableOn (fun x ↦ 1 + (-u x)) (Metric.ball x₀ R) volume :=
            (integrableOn_const (hs := measure_ball_lt_top.ne)).add hu_int
          refine hdom.mono' hmeas ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          have hfx : 0 ≤ -u x := by linarith [hu_neg x hx]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hfx δ₀)]
          have hy := Real.geom_mean_le_arith_mean2_weighted hδ₀_pos.le
            (by linarith : 0 ≤ 1 - δ₀) hfx zero_le_one (by ring : δ₀ + (1 - δ₀) = 1)
          rw [Real.one_rpow, mul_one] at hy
          nlinarith
        · have hrad_lt : rad j < R := by
            have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)
            have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
            dsimp only [rad]
            have : 0 < (j : ℝ) / ((m + 1 : ℕ) : ℝ) * (R - r) :=
              mul_pos (div_pos hjp hm1_pos) (by linarith)
            linarith
          have hcl_sub : Metric.closedBall x₀ (rad j) ⊆ Metric.ball x₀ R :=
            Metric.closedBall_subset_ball hrad_lt
          have hcont : ContinuousOn (fun x ↦ (-u x) ^ (δ j)) (Metric.closedBall x₀ (rad j)) :=
            (hu.continuousOn.mono hcl_sub).neg.rpow_const fun _ _ ↦ Or.inr hδj_pos.le
          exact (hcont.integrableOn_compact (isCompact_closedBall x₀ (rad j))).mono_set
            Metric.ball_subset_closedBall
      have hst := hstep (hu.mono hsub_R) (fun x hx ↦ hu_adm x (hsub_R hx))
        (fun x hx ↦ hu_neg x (hsub_R hx)) hu_int_j
      have hpr := hprev hu hu_adm hu_neg hu_int
      have hj_nn : 0 ≤ ∫ x in Metric.ball x₀ (rad j), (-u x) ^ (δ j) ∂volume :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦
          Real.rpow_nonneg (by linarith [hu_neg x (hsub_R hx)]) _
      have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-u x) ∂volume :=
        setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hu_neg x hx]
      have hpow := Real.rpow_le_rpow hj_nn hpr hχ_pos.le
      rw [Real.mul_rpow hCprev_nn (Real.rpow_nonneg hI_nn _), ← Real.rpow_mul hI_nn] at hpow
      have hδ_succ : δ (j + 1) = δ j * χ := by dsimp only [δ]; rw [pow_succ]; ring
      rw [hδ_succ]
      calc ∫ x in Metric.ball x₀ (rad (j + 1)), (-u x) ^ (δ j * χ) ∂volume
          ≤ Cstep * (∫ x in Metric.ball x₀ (rad j), (-u x) ^ (δ j) ∂volume) ^ χ := hst
        _ ≤ Cstep *
              (Cprev ^ χ * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ (δ j * χ)) :=
            mul_le_mul_of_nonneg_left hpow hCstep_nn
        _ = Cstep * Cprev ^ χ *
              (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ (δ j * χ) := by ring
  obtain ⟨C, hC_nn, hC⟩ := hiter (m + 1) le_rfl
  refine ⟨ε₀, hε₀_pos, C, hC_nn, fun {u} hu hu_adm hu_neg hu_int ↦ ?_⟩
  have hrad_end : rad (m + 1) = r := by
    dsimp only [rad]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos m)).ne'
    rw [div_self hne, one_mul]; ring
  have hδ_end : δ (m + 1) = (k : ℝ) + ε₀ := by
    dsimp only [δ, δ₀, ε₀]
    have hne : χ ^ (m + 1) ≠ 0 := (pow_pos hχ_pos (m + 1)).ne'
    field_simp [hne]; ring
  simpa [hrad_end, hδ_end] using hC hu hu_adm hu_neg hu_int

/-! ### Higher-Moment Bound and Local Total Mass Bound -/

/-- A continuous strictly negative function on a nonempty open ball has strictly positive $L^1$
integral on that ball. -/
private lemma pos_integral_neg_of_neg_on_ball {x₀ : EuclideanSpace ℝ (Fin N)}
    {R : ℝ} (hR : 0 < R) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn u (Metric.ball x₀ R)) (hu_neg : ∀ x ∈ Metric.ball x₀ R, u x < 0)
    (hu_int : IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume) :
    0 < ∫ x in Metric.ball x₀ R, (-u x) ∂volume := by
  have hx0 : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR
  have hpos0 : 0 < -u x₀ := by linarith [hu_neg x₀ hx0]
  have hcont_at : ContinuousAt (fun x ↦ -u x) x₀ :=
    (hu.neg x₀ hx0).continuousAt (isOpen_ball.mem_nhds hx0)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont_at ((-u x₀) / 2) (half_pos hpos0)
  set ρ : ℝ := min δ R
  have hρ_pos : 0 < ρ := lt_min hδ_pos hR
  have hρ_sub : Metric.ball x₀ ρ ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hge : ∀ x ∈ Metric.ball x₀ ρ, (-u x₀) / 2 ≤ -u x := fun x hx ↦ by
    have hdist : dist x x₀ < δ := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
    have h1 := hδ hdist
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  have hmono1 : ∫ x in Metric.ball x₀ ρ, ((-u x₀) / 2) ∂volume ≤
      ∫ x in Metric.ball x₀ ρ, (-u x) ∂volume :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hu_int.mono_set hρ_sub) measurableSet_ball hge
  have hmono2 : ∫ x in Metric.ball x₀ ρ, (-u x) ∂volume ≤
      ∫ x in Metric.ball x₀ R, (-u x) ∂volume :=
    setIntegral_mono_set hu_int
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        show 0 ≤ -u x by linarith [hu_neg x hx])
      (Eventually.of_forall hρ_sub)
  rw [setIntegral_const, smul_eq_mul] at hmono1
  have hvol_pos : 0 < volume.real (Metric.ball x₀ ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hρ_pos).ne' measure_ball_lt_top.ne
  have hprod : 0 < volume.real (Metric.ball x₀ ρ) * ((-u x₀) / 2) :=
    mul_pos hvol_pos (half_pos hpos0)
  linarith

/-- Normalized shift-and-scale $\tilde{u} = \lambda^{-1} u - 1$ for
$\lambda = |B_R|^{-1} \int_{B_R} (-u) > 0$. -/
private lemma shifted_rescaled_kAdm {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {R : ℝ} (hR : 0 < R) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContDiffOn ℝ 3 u (Metric.ball x₀ R))
    (hu_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x))
    (hu_neg : ∀ x ∈ Metric.ball x₀ R, u x < 0)
    (hu_int : IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume) :
    let V : ℝ := volume.real (Metric.ball x₀ R)
    let I : ℝ := ∫ x in Metric.ball x₀ R, (-u x) ∂volume
    let lam : ℝ := I / V
    let ut : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ lam⁻¹ * u x + (-1)
    0 < V ∧ 0 < I ∧ 0 < lam ∧
      ContDiffOn ℝ 3 ut (Metric.ball x₀ R) ∧
      (∀ x ∈ Metric.ball x₀ R, euclidHessian ut x = lam⁻¹ • euclidHessian u x) ∧
      (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian ut x)) ∧
      (∀ x ∈ Metric.ball x₀ R, 1 ≤ -ut x) ∧
      (∀ x ∈ Metric.ball x₀ R, ut x < 0) ∧
      IntegrableOn (fun x ↦ -ut x) (Metric.ball x₀ R) volume ∧
      ∫ x in Metric.ball x₀ R, (-ut x) ∂volume = 2 * V := by
  intro V I lam ut
  have hV_pos : 0 < V := by
    dsimp only [V]; rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  have hI_pos : 0 < I := pos_integral_neg_of_neg_on_ball hR hu.continuousOn hu_neg hu_int
  have hlam_pos : 0 < lam := div_pos hI_pos hV_pos
  have hut_cd : ContDiffOn ℝ 3 ut (Metric.ball x₀ R) :=
    (contDiffOn_const.mul hu).add contDiffOn_const
  have hut_hess : ∀ x ∈ Metric.ball x₀ R,
      euclidHessian ut x = lam⁻¹ • euclidHessian u x := fun x hx ↦ by
    have hu_c2 : ContDiffAt ℝ 2 u x :=
      (hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)
    dsimp only [ut]
    rw [euclidHessian_add_const, hessianMatrix_const_mul lam⁻¹ hu_c2]
  have hut_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian ut x) :=
    fun x hx ↦ by
      rw [hut_hess x hx]
      exact (hu_adm x hx).smul (inv_nonneg.mpr hlam_pos.le)
  have hut_ge1 : ∀ x ∈ Metric.ball x₀ R, 1 ≤ -ut x := fun x hx ↦ by
    have hneg : 0 < -u x := by linarith [hu_neg x hx]
    have h1 : -ut x = lam⁻¹ * (-u x) + 1 := by dsimp only [ut]; ring
    rw [h1]
    have : 0 ≤ lam⁻¹ * (-u x) := mul_nonneg (inv_nonneg.mpr hlam_pos.le) hneg.le
    linarith
  have hut_neg : ∀ x ∈ Metric.ball x₀ R, ut x < 0 := fun x hx ↦ by linarith [hut_ge1 x hx]
  have heq : (fun x ↦ -ut x) = fun x ↦ lam⁻¹ * (-u x) + 1 := by
    ext x; dsimp only [ut]; ring
  have hut_int : IntegrableOn (fun x ↦ -ut x) (Metric.ball x₀ R) volume := by
    rw [heq]
    exact (hu_int.const_mul lam⁻¹).add (integrableOn_const (hs := measure_ball_lt_top.ne))
  have hut_I : ∫ x in Metric.ball x₀ R, (-ut x) ∂volume = 2 * V := by
    rw [heq,
      integral_add (hu_int.const_mul lam⁻¹) (integrableOn_const (hs := measure_ball_lt_top.ne)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    change lam⁻¹ * I + V = 2 * V
    dsimp only [lam]
    field_simp [hI_pos.ne', hV_pos.ne']
    ring
  exact ⟨hV_pos, hI_pos, hlam_pos, hut_cd, hut_hess, hut_adm, hut_ge1, hut_neg, hut_int, hut_I⟩

/-- For a $k$-admissible matrix $A$, $S_{k-1}(A) \ge 0$. -/
private lemma elemSymmMatrix_pred_nonneg {k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsKAdmissibleMatrix k A) : 0 ≤ elemSymmMatrix (k - 1) A := by
  by_cases h0 : k - 1 = 0
  · simp [h0, elemSymmMatrix_zero]
  · exact ((isKAdmissibleMatrix_iff k A).mp hA).2 (k - 1) (by omega) (by omega)

/-- Integrability of $(-f)^p S_{k-1}(D^2 f)$ on a strictly smaller ball $B_r(x_0) \Subset B_R(x_0)$
for $f \in C^3(B_R(x_0))$ and $p \ge 0$. -/
private lemma integrableOn_rpow_elemSymm {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)}
    {r R p : ℝ} (hrR : r < R) (hp : 0 ≤ p) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ R)) :
    IntegrableOn (fun x ↦ (-f x) ^ p * elemSymmMatrix (k - 1) (euclidHessian f x))
      (Metric.ball x₀ r) volume := by
  have hcl : Metric.closedBall x₀ r ⊆ Metric.ball x₀ R := Metric.closedBall_subset_ball hrR
  have hcont : ContinuousOn
      (fun x ↦ (-f x) ^ p * elemSymmMatrix (k - 1) (euclidHessian f x))
      (Metric.closedBall x₀ r) :=
    ((hf.continuousOn.mono hcl).neg.rpow_const fun _ _ ↦ Or.inr hp).mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix (hf.contDiffAt (isOpen_ball.mem_nhds (hcl hx)))
        (k - 1)).continuousAt.continuousWithinAt
  exact (hcont.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
    Metric.ball_subset_closedBall

/-- **Higher-Moment Bound**: for every $1 \le k \le N$ and concentric balls
$B_r(x_0) \Subset B_R(x_0)$, there exist $\varepsilon_1 > 0$ and $C = C(N, k, r, R) \ge 0$ such
that for every smooth $k$-admissible $u < 0$ on $B_R(x_0)$ with $-u \in L^1(B_R(x_0))$,
$$
  \int_{B_r(x_0)} (-u)^{1 + \varepsilon_1} S_{k-1}(D^2 u)
  \le C \Bigl(\int_{B_R(x_0)} (-u)\Bigr)^{k + \varepsilon_1}.
$$ -/
public theorem higher_moment_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ r,
            (-u x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian u x) ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ ((k : ℝ) + ε₁) := by
  set r' : ℝ := (r + R) / 2
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_R : r' < R := by dsimp only [r']; linarith
  have hR_pos : 0 < R := hr.trans hrR
  obtain ⟨ε₀, hε₀_pos, CM, hCM_nn, hM⟩ :=
    moser_Lp_bound (N := N) hk1 hkN x₀ (hr.trans hr_r') hr'_R
  obtain ⟨η, L, hη2, hη_rng, hη_one, hη_supp, hη_sub, hL_nn, hgrad, _⟩ :=
    exists_smooth_cutoff_ball x₀ hr hr_r'
  obtain ⟨CH, hCH_nn, hH⟩ := higher_moment_estimate_ge_one (N := N) hk1 hkN hε₀_pos hL_nn
    (k - 1) (by omega)
  set ε₁ : ℝ := ε₀ / ((2 * (k : ℝ)) ^ (k - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε₁_pos : 0 < ε₁ := div_pos hε₀_pos (pow_pos (by positivity) (k - 1))
  set V : ℝ := volume.real (Metric.ball x₀ R)
  have hV_pos : 0 < V := by
    dsimp only [V]; rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hR_pos).ne' measure_ball_lt_top.ne
  set Ctot : ℝ := CH * CM * (2 * V) ^ ((k : ℝ) + ε₀) / V ^ ((k : ℝ) + ε₁)
  refine ⟨ε₁, hε₁_pos, Ctot, by positivity, fun {u} hu hu_adm hu_neg hu_int ↦ ?_⟩
  obtain ⟨_, hI_pos, hlam_pos, hut_cd, hut_hess, hut_adm, hut_ge1, hut_neg, hut_int, hut_I⟩ :=
    shifted_rescaled_kAdm hR_pos hu hu_adm hu_neg hu_int
  set I : ℝ := ∫ x in Metric.ball x₀ R, (-u x) ∂volume
  set lam : ℝ := I / V
  let ut : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ lam⁻¹ * u x + (-1)
  have hmoser := hM hut_cd hut_adm hut_neg hut_int
  rw [hut_I] at hmoser
  have hsub_r' : Metric.ball x₀ r' ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hr'_R.le
  have hhi := hH isOpen_ball (hut_cd.mono hsub_r') (fun x hx ↦ hut_adm x (hsub_r' hx))
    (fun x hx ↦ hut_ge1 x (hsub_r' hx)) (hη2.of_le (by norm_num)) (fun x ↦ (hη_rng x).1)
    hη_supp hη_sub hgrad
  have htsupp_le : ∫ x in tsupport η, (-ut x) ^ ((k : ℝ) + ε₀) ∂volume ≤
      ∫ x in Metric.ball x₀ r', (-ut x) ^ ((k : ℝ) + ε₀) ∂volume := by
    have hcl : Metric.closedBall x₀ r' ⊆ Metric.ball x₀ R := Metric.closedBall_subset_ball hr'_R
    have hcont : ContinuousOn (fun x ↦ (-ut x) ^ ((k : ℝ) + ε₀)) (Metric.closedBall x₀ r') :=
      (hut_cd.continuousOn.mono hcl).neg.rpow_const fun _ _ ↦ Or.inr (by positivity)
    have hint_r' : IntegrableOn (fun x ↦ (-ut x) ^ ((k : ℝ) + ε₀)) (Metric.ball x₀ r') volume :=
      (hcont.integrableOn_compact (isCompact_closedBall x₀ r')).mono_set
        Metric.ball_subset_closedBall
    exact setIntegral_mono_set hint_r'
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦
        show 0 ≤ (-ut x) ^ ((k : ℝ) + ε₀) from
          Real.rpow_nonneg (by linarith [hut_neg x (hsub_r' hx)]) _)
      (Eventually.of_forall hη_sub)
  have htw_le :
      twJ η ut (k - 1) 0 ((k : ℝ) + ε₁) ≤ CH * CM * (2 * V) ^ ((k : ℝ) + ε₀) := by
    have h1 := hhi.trans (mul_le_mul_of_nonneg_left (htsupp_le.trans hmoser) hCH_nn)
    linarith
  have hball_le_twJ : ∫ x in Metric.ball x₀ r,
      (-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x) ∂volume ≤
      twJ η ut (k - 1) 0 ((k : ℝ) + ε₁) := by
    rw [twJ_def]
    have htw_int := twJ_integrableOn isOpen_ball (hut_cd.mono hsub_r')
      (fun x hx ↦ hut_neg x (hsub_r' hx)) (hη2.of_le (by norm_num)) hη_supp hη_sub
      (k - 1) 0 ((k : ℝ) + ε₁)
    have hr_sub_tsupp : Metric.ball x₀ r ⊆ tsupport η := fun x hx ↦
      subset_closure (by rw [Function.mem_support, hη_one x (Metric.ball_subset_closedBall hx)]
                         exact one_ne_zero)
    have hexp : ((k : ℝ) + ε₁) - ((k - 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = 1 + ε₁ := by
      rw [Nat.cast_sub hk1, Nat.cast_one, Nat.cast_zero]; ring
    have heq_r : ∫ x in Metric.ball x₀ r,
        (-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x) ∂volume =
        ∫ x in Metric.ball x₀ r,
          η x ^ (2 * (k - 1)) * (-ut x) ^ (((k : ℝ) + ε₁) - ((k - 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) *
            gradSq ut x ^ 0 * elemSymmMatrix ((k - 1) - 0) (euclidHessian ut x) ∂volume := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [hη_one x (Metric.ball_subset_closedBall hx), one_pow, one_mul, hexp, pow_zero, mul_one,
        Nat.sub_zero]
    rw [heq_r]
    refine setIntegral_mono_set htw_int ?_ (Eventually.of_forall hr_sub_tsupp)
    filter_upwards [ae_restrict_mem (isClosed_tsupport η).measurableSet] with x hx
    have hxR : x ∈ Metric.ball x₀ R := hsub_r' (hη_sub hx)
    change 0 ≤ η x ^ (2 * (k - 1)) *
      (-ut x) ^ (((k : ℝ) + ε₁) - ((k - 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) *
      gradSq ut x ^ 0 * elemSymmMatrix ((k - 1) - 0) (euclidHessian ut x)
    rw [hexp, pow_zero, mul_one, Nat.sub_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (hη_rng x).1 _)
      (Real.rpow_nonneg (by linarith [hut_neg x hxR]) _))
      (elemSymmMatrix_pred_nonneg (hut_adm x hxR))
  have hscale_pt : ∀ x ∈ Metric.ball x₀ r,
      (-u x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian u x) ≤
        lam ^ ((k : ℝ) + ε₁) *
          ((-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x)) := fun x hx ↦ by
    have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le hx
    have hneg_pos : 0 < -u x := by linarith [hu_neg x hxR]
    have hle_ut : lam⁻¹ * (-u x) ≤ -ut x := by
      have : -ut x = lam⁻¹ * (-u x) + 1 := by dsimp only [ut]; ring
      linarith
    have hpow_le : (-u x) ^ (1 + ε₁) ≤ lam ^ (1 + ε₁) * (-ut x) ^ (1 + ε₁) := by
      have h1 := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hneg_pos.le)
        hle_ut (by positivity : 0 ≤ 1 + ε₁)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hlam_pos.le (1 + ε₁))
      rw [← Real.mul_rpow hlam_pos.le (mul_nonneg (inv_nonneg.mpr hlam_pos.le) hneg_pos.le),
        ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at h2
      exact h2
    have hS_scale : elemSymmMatrix (k - 1) (euclidHessian u x) =
        lam ^ (k - 1) * elemSymmMatrix (k - 1) (euclidHessian ut x) := by
      rw [hut_hess x hxR, elemSymmMatrix_smul, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hlam_pos _).ne', one_mul]
    have hS_nn : 0 ≤ elemSymmMatrix (k - 1) (euclidHessian ut x) :=
      elemSymmMatrix_pred_nonneg (hut_adm x hxR)
    have hlam_pow : lam ^ (1 + ε₁) * lam ^ (k - 1) = lam ^ ((k : ℝ) + ε₁) := by
      rw [← Real.rpow_natCast lam (k - 1), ← Real.rpow_add hlam_pos,
        Nat.cast_sub hk1, Nat.cast_one]
      congr 1; ring
    rw [hS_scale]
    have hmul := mul_le_mul_of_nonneg_right hpow_le
      (mul_nonneg (pow_nonneg hlam_pos.le (k - 1)) hS_nn)
    have hrew : lam ^ (1 + ε₁) * (-ut x) ^ (1 + ε₁) *
          (lam ^ (k - 1) * elemSymmMatrix (k - 1) (euclidHessian ut x)) =
        lam ^ ((k : ℝ) + ε₁) *
          ((-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x)) := by
      rw [← hlam_pow]; ring
    linarith
  have hmono_scale := setIntegral_mono_on
    (integrableOn_rpow_elemSymm hrR (by positivity) hu)
    ((integrableOn_rpow_elemSymm hrR (by positivity) hut_cd).const_mul _)
    measurableSet_ball hscale_pt
  rw [integral_const_mul] at hmono_scale
  have hfinal := hmono_scale.trans (mul_le_mul_of_nonneg_left (hball_le_twJ.trans htw_le)
    (Real.rpow_nonneg hlam_pos.le _))
  have hrearrange : lam ^ ((k : ℝ) + ε₁) * (CH * CM * (2 * V) ^ ((k : ℝ) + ε₀)) =
      Ctot * I ^ ((k : ℝ) + ε₁) := by
    dsimp only [lam, Ctot]
    rw [Real.div_rpow hI_pos.le hV_pos.le]
    have hVpow_ne : V ^ ((k : ℝ) + ε₁) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
    field_simp [hVpow_ne]
  rwa [hrearrange] at hfinal

/-- **Local Total Mass Bound**: for every $1 \le k \le N$ and concentric balls
$B_r(x_0) \Subset B_R(x_0)$, there exists $C = C(N, k, r, R) \ge 0$ such that for every smooth
$k$-admissible $u < 0$ on $B_R(x_0)$ with $-u \in L^1(B_R(x_0))$,
$$
  \int_{B_r(x_0)} F_k[u] \le C \Bigl(\int_{B_R(x_0)} (-u)\Bigr)^k.
$$ -/
public theorem local_total_mass_bound {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ r, kHessianOp k u x ∂volume ≤
          C * (∫ x in Metric.ball x₀ R, (-u x) ∂volume) ^ k := by
  set r' : ℝ := (r + R) / 2
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_R : r' < R := by dsimp only [r']; linarith
  have hR_pos : 0 < R := hr.trans hrR
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨φ, L, hφ2, hφ_rng, hφ_one, hφ_supp, hφ_sub, hL_nn, _, hhess⟩ :=
    exists_smooth_cutoff_ball x₀ hr hr_r'
  obtain ⟨ε₁, hε₁_pos, CH, hCH_nn, hH⟩ :=
    higher_moment_bound (N := N) hk1 hkN x₀ (hr.trans hr_r') hr'_R
  set V : ℝ := volume.real (Metric.ball x₀ R)
  have hV_pos : 0 < V := by
    dsimp only [V]; rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hR_pos).ne' measure_ball_lt_top.ne
  set M_tr : ℝ := ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) / (k : ℝ)
  set Ctot : ℝ := M_tr * CH * (2 * V) ^ ((k : ℝ) + ε₁) / V ^ k
  refine ⟨Ctot, by positivity, fun {u} hu hu_adm hu_neg hu_int ↦ ?_⟩
  obtain ⟨_, hI_pos, hlam_pos, hut_cd, hut_hess, hut_adm, hut_ge1, hut_neg, hut_int, hut_I⟩ :=
    shifted_rescaled_kAdm hR_pos hu hu_adm hu_neg hu_int
  set I : ℝ := ∫ x in Metric.ball x₀ R, (-u x) ∂volume
  set lam : ℝ := I / V
  let ut : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ lam⁻¹ * u x + (-1)
  have hsub_r' : Metric.ball x₀ r' ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hr'_R.le
  have hibp :=
    two_ibp_elemSymmMatrix isOpen_ball (hut_cd.mono hsub_r') hφ2 hφ_supp hφ_sub (k - 1)
  rw [Nat.sub_add_cancel hk1] at hibp
  have hr_sub_tsupp : Metric.ball x₀ r ⊆ tsupport φ := fun x hx ↦
    subset_closure (by rw [Function.mem_support, hφ_one x (Metric.ball_subset_closedBall hx)]
                       exact one_ne_zero)
  have hSk_int : IntegrableOn
      (fun x ↦ φ x * elemSymmMatrix k (euclidHessian ut x)) (tsupport φ) volume :=
    (hφ2.continuous.continuousOn.mul fun x hx ↦
      (contDiffAt_elemSymmMatrix_hessianMatrix
        (hut_cd.contDiffAt (isOpen_ball.mem_nhds (hsub_r' (hφ_sub hx))))
        k).continuousAt.continuousWithinAt).integrableOn_compact hφ_supp
  have hlhs_ge : ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume ≤
      ∫ x in tsupport φ, φ x * elemSymmMatrix k (euclidHessian ut x) ∂volume := by
    have heq_r : ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume =
        ∫ x in Metric.ball x₀ r, φ x * elemSymmMatrix k (euclidHessian ut x) ∂volume :=
      setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        rw [hφ_one x (Metric.ball_subset_closedBall hx), one_mul]
    rw [heq_r]
    refine setIntegral_mono_set hSk_int ?_ (Eventually.of_forall hr_sub_tsupp)
    filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
    exact mul_nonneg (hφ_rng x).1
      (((isKAdmissibleMatrix_iff k _).mp (hut_adm x (hsub_r' (hφ_sub hx)))).2 k hk1 le_rfl)
  have htr_pt : ∀ x ∈ tsupport φ,
      ut x * (newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace ≤
        ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
          ((-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x)) := fun x hx ↦ by
    have hxR : x ∈ Metric.ball x₀ R := hsub_r' (hφ_sub hx)
    have htr_le := abs_trace_mul_le_of_posSemidef
      (newtonMatrix_posSemidef (m := k - 1) (by omega) hkN (hut_adm x hxR)) (euclidHessian φ x)
    have htr_T : (newtonMatrix (k - 1) (euclidHessian ut x)).trace =
        ((N - (k - 1) : ℕ) : ℝ) * elemSymmMatrix (k - 1) (euclidHessian ut x) :=
      trace_newtonMatrix (by omega) (euclidHessian ut x)
    have hsum_H :
        ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x i j| ≤ (N : ℝ) ^ 2 * L ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, |euclidHessian φ x i j|
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, L ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hhess x i j
        _ = (N : ℝ) ^ 2 * L ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hS_nn : 0 ≤ elemSymmMatrix (k - 1) (euclidHessian ut x) :=
      elemSymmMatrix_pred_nonneg (hut_adm x hxR)
    have htr_nn : 0 ≤ (newtonMatrix (k - 1) (euclidHessian ut x)).trace := by
      rw [htr_T]; exact mul_nonneg (Nat.cast_nonneg _) hS_nn
    have habs_tr : |(newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace| ≤
        ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
          elemSymmMatrix (k - 1) (euclidHessian ut x) := by
      have h1 := htr_le.trans (mul_le_mul_of_nonneg_left hsum_H htr_nn)
      rw [htr_T] at h1; linarith
    have hu_le : -ut x ≤ (-ut x) ^ (1 + ε₁) := by
      have h1 :=
        Real.rpow_le_rpow_of_exponent_le (hut_ge1 x hxR) (by linarith : (1 : ℝ) ≤ 1 + ε₁)
      rwa [Real.rpow_one] at h1
    have hneg_ut : 0 ≤ -ut x := by linarith [hut_ge1 x hxR]
    calc ut x * (newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace
        = (-ut x) *
            (-(newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace) := by ring
      _ ≤ (-ut x) * |(newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hneg_ut
      _ ≤ (-ut x) * (((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
            elemSymmMatrix (k - 1) (euclidHessian ut x)) :=
          mul_le_mul_of_nonneg_left habs_tr hneg_ut
      _ ≤ (-ut x) ^ (1 + ε₁) * (((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
            elemSymmMatrix (k - 1) (euclidHessian ut x)) :=
          mul_le_mul_of_nonneg_right hu_le (mul_nonneg (by positivity) hS_nn)
      _ = ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
            ((-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x)) := by ring
  have htr_int : IntegrableOn
      (fun x ↦ ut x * (newtonMatrix (k - 1) (euclidHessian ut x) * euclidHessian φ x).trace)
      (tsupport φ) volume := by
    refine ((hut_cd.continuousOn.mono (hφ_sub.trans hsub_r')).mul fun x hx ↦ ?_)
      |>.integrableOn_compact hφ_supp
    have hu3 : ContDiffAt ℝ 3 ut x :=
      hut_cd.contDiffAt (isOpen_ball.mem_nhds (hsub_r' (hφ_sub hx)))
    have hH_c : ∀ i j, ContDiffAt ℝ 0 (fun y ↦ euclidHessian φ y i j) x := fun i j ↦ by
      rw [show (fun y ↦ euclidHessian φ y i j) = pderiv i (pderiv j φ) from
        funext fun y ↦ (pderiv_pderiv_eq_hessianMatrix i j φ y).symm]
      exact contDiffAt_pderiv (m := 0) (contDiffAt_pderiv (m := 1) hφ2.contDiffAt)
    have hcd : ContDiffAt ℝ 0 (fun y ↦ ∑ i : Fin N, ∑ j : Fin N,
        newtonMatrix (k - 1) (euclidHessian ut y) i j * euclidHessian φ y j i) x :=
      ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
        ((contDiffAt_newtonMatrix_hessianMatrix hu3 (k - 1) i j).of_le (by norm_num)).mul
          (hH_c j i)
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
      hcd.continuousAt.continuousWithinAt
  have hmom_int_r' := integrableOn_rpow_elemSymm (k := k) hr'_R (by positivity : 0 ≤ 1 + ε₁) hut_cd
  have hmono_tr := setIntegral_mono_on htr_int ((hmom_int_r'.mono_set hφ_sub).const_mul _)
    (isClosed_tsupport φ).measurableSet htr_pt
  rw [integral_const_mul] at hmono_tr
  have htsupp_r' : ∫ x in tsupport φ,
      (-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x) ∂volume ≤
      ∫ x in Metric.ball x₀ r',
        (-ut x) ^ (1 + ε₁) * elemSymmMatrix (k - 1) (euclidHessian ut x) ∂volume := by
    refine setIntegral_mono_set hmom_int_r' ?_ (Eventually.of_forall hφ_sub)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hut_neg x (hsub_r' hx)]) _)
      (elemSymmMatrix_pred_nonneg (hut_adm x (hsub_r' hx)))
  have hhi_ut := hH hut_cd hut_adm hut_neg hut_int
  rw [hut_I] at hhi_ut
  have hut_mass : ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume ≤
      M_tr * CH * (2 * V) ^ ((k : ℝ) + ε₁) := by
    have h1 :
        (k : ℝ) * ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume ≤
        ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
          (CH * (2 * V) ^ ((k : ℝ) + ε₁)) :=
      calc (k : ℝ) * ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume
          ≤ (k : ℝ) *
              ∫ x in tsupport φ, φ x * elemSymmMatrix k (euclidHessian ut x) ∂volume :=
            mul_le_mul_of_nonneg_left hlhs_ge hk_pos.le
        _ = ∫ x in tsupport φ,
              ut x * (newtonMatrix (k - 1) (euclidHessian ut x) *
                euclidHessian φ x).trace ∂volume := hibp
        _ ≤ ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
              ∫ x in tsupport φ,
                (-ut x) ^ (1 + ε₁) *
                  elemSymmMatrix (k - 1) (euclidHessian ut x) ∂volume := hmono_tr
        _ ≤ ((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
              (CH * (2 * V) ^ ((k : ℝ) + ε₁)) :=
            mul_le_mul_of_nonneg_left (htsupp_r'.trans hhi_ut) (by positivity)
    have hdiv := (le_div_iff₀' hk_pos).mpr h1
    dsimp only [M_tr]
    linarith [show (((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) *
        (CH * (2 * V) ^ ((k : ℝ) + ε₁))) / (k : ℝ) =
      (((N - (k - 1) : ℕ) : ℝ) * ((N : ℝ) ^ 2 * L ^ 2) / (k : ℝ)) *
        CH * (2 * V) ^ ((k : ℝ) + ε₁) by ring]
  have hscale_eq : ∫ x in Metric.ball x₀ r, kHessianOp k u x ∂volume =
      lam ^ k * ∫ x in Metric.ball x₀ r, elemSymmMatrix k (euclidHessian ut x) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le hx
    rw [kHessianOp_def, hut_hess x hxR, elemSymmMatrix_smul, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hlam_pos k).ne', one_mul]
  rw [hscale_eq]
  have hfinal := mul_le_mul_of_nonneg_left hut_mass (pow_nonneg hlam_pos.le k)
  have hrearrange : lam ^ k * (M_tr * CH * (2 * V) ^ ((k : ℝ) + ε₁)) = Ctot * I ^ k := by
    dsimp only [lam, Ctot]
    rw [div_pow]
    have hVk_ne : V ^ k ≠ 0 := (pow_pos hV_pos k).ne'
    field_simp [hVk_ne]
  rwa [hrearrange] at hfinal

end HessianMassEstimate

end TauCeti.PDE
