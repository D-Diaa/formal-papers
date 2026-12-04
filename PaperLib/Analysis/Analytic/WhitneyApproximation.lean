/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Strong

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open
import TauCeti.Topology.LocallyFinite.Basic

/-!
# Multivariable Whitney–Grauert real-analytic approximation and strong Whitney density

Every `C^k` function `f : E → F` on an open subset `U` of a finite-dimensional real normed space
`E`, taking values in a finite-dimensional real normed space `F`, can be approximated through
derivative order `k` by a real-analytic function `h : E → F` on `U` within any positive continuous
tolerance `ε : U → ℝ`. This is the multivariable, arbitrary-order Whitney–Grauert analytic
approximation theorem on open subsets of Euclidean spaces, generalizing the one-variable `C¹`
approximation on `ℝ` in `TauCeti.Analysis.Analytic.Approximation`.

As an immediate consequence, real-analytic maps form a dense subset of
`C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯` equipped with the strong Whitney topology
`ContMDiffMap.manifoldStrongWhitneyTopology`, and the preimage of any open dense subset under the
inclusion of real-analytic maps remains open and dense in the subspace topology.

## Proof outline

1. **Multivariable Gaussian transforms on `EuclideanSpace ℝ (Fin d)`**: for a compactly supported
   `C^k` function `g : EuclideanSpace ℝ (Fin d) → ℝ` and `t > 0`, the heat kernel convolution
   `heatKernel t ⋆ g` extends to the entire function
   `F_t(z) = ∫ y, (g y : ℂ) * (4πt)^(-d/2) * exp(-(4t)⁻¹ ∑_j (z_j - y_j)²)`.
   All iterated derivatives through order `k` converge uniformly on `ℝ^d` as `t → 0⁺`, while off
   `tsupport g` at distance `D` the complex extension decays like `(4πt)^(-d/2) exp(-3 D² / (16t))`
   on the tube `‖Im z‖ ≤ D / 2`.
2. **Constant-tolerance approximation on an open set `U ⊆ EuclideanSpace ℝ (Fin d)`**: a compact
   exhaustion `L : CompactExhaustion U` and a smooth partition of unity subordinate to the open
   annuli `interior (L (m + 2)) \ L (m - 1)` decompose `f` into compactly supported `C^k` pieces
   `g_m`. Choosing `t_m > 0` small enough gives entire approximations `F_m` whose sum
   `H = ∑' m, F_m` converges normally on complex open tubes `Ω_N` exhausting `U`, so `H` is
   holomorphic on `⋃_N Ω_N`, its real part `h` is real-analytic on `U`, and Cauchy estimates yield
   termwise `C^k` differentiation on `U`.
3. **Variable-tolerance approximation on `U`**: a smooth partition of unity on `U` produces a
   positive `C^k` function `Ψ ≤ min (ε / M) 1` with `‖D^m Ψ‖ ≤ 1` for `1 ≤ m ≤ k`. Approximating
   `φ = -(k + 1) * log ∘ Ψ` within constant `C^k`-tolerance `1` by analytic `ψ`, the weight
   `e = exp ∘ (-ψ)` satisfies `‖D^m e‖ ≤ B_k * Ψ` for `m ≤ k`; approximating `f * exp ∘ ψ` within
   `1` by analytic `q` gives `h = q * e`.
4. **Transport to finite-dimensional `E, F` and strong Whitney density**: coordinate bases
   transfer the approximation theorem to arbitrary finite-dimensional real normed spaces `E, F`,
   and `LocallyFinite.exists_continuous_pos_lt` upgrades any `ContMDiffMap.StrongCkControl` ball to
   a positive continuous `C^k`-tolerance on `U`.

## Main declarations

* `ContDiffOn.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt`: variable-tolerance `C^k`
  real-analytic approximation of scalar functions on open subsets of `Fin d → ℝ`.
* `ContDiffOn.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_normed`: variable-tolerance `C^k`
  real-analytic approximation between arbitrary finite-dimensional real normed spaces `E, F`.
* `TauCeti.dense_setOf_analyticOnNhd_manifoldStrongWhitney`: density of real-analytic maps in
  `C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯` with `ContMDiffMap.manifoldStrongWhitneyTopology`.
* `TauCeti.isOpen_and_dense_preimage_analyticOnNhd_manifoldStrongWhitney`: open dense sets in the
  strong Whitney topology restrict to open dense sets in the subspace of real-analytic maps.
-/

public section

open Complex MeasureTheory Metric Filter Set Topology Real TopologicalSpace
open scoped Convolution ContDiff Manifold NNReal BigOperators

namespace TauCeti

/-! ### Auxiliary lemmas on geometric tails, holomorphic series, and Cauchy derivative bounds -/

private theorem hasSum_half_pow_succ : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) 1 := by
  have h1 : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [hval] at h
  have h2 := h1.mul_right (1 / 2 : ℝ)
  have hfun : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) = fun m ↦ (1 / 2 : ℝ) ^ (m + 1) :=
    funext fun m ↦ by rw [pow_succ]
  rw [hfun] at h2
  simpa using h2

private theorem tendsto_rpow_neg_half_mul_exp_nhdsGT_zero (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(c / t)))
      (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) c hc).comp
    tendsto_inv_nhdsGT_zero).const_mul ((4 * π) ^ (-(d : ℝ) / 2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Function.comp_apply, Real.mul_rpow (by positivity) ht.le, Real.inv_rpow ht.le, neg_div,
    Real.rpow_neg ht.le]
  ring_nf

private theorem norm_iteratedFDeriv_complex_le_of_forall_mem_ball (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
        {f : V → E} {c : V} {r M : ℝ},
        DifferentiableOn ℂ f (ball c r) → 0 < r → (∀ z ∈ ball c r, ‖f z‖ ≤ M) →
          ‖iteratedFDeriv ℂ j f c‖ ≤ C / r ^ j * M := by
  induction j with
  | zero =>
    exact ⟨1, zero_le_one, fun {V E _ _ _ _ _ _ f c r M} _ hr hM ↦ by
      simpa [norm_iteratedFDeriv_zero] using hM c (mem_ball_self hr)⟩
  | succ j ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C * 2 ^ (j + 2), by positivity, fun {V E _ _ _ _ _ _ f c r M} hf hr hM ↦ ?_⟩
    have hr2 : 0 < r / 2 := half_pos hr
    have hf_sub (z : V) (hz : z ∈ ball c (r / 2)) : ball z (r / 2) ⊆ ball c r :=
      ball_subset_ball' (by linarith [mem_ball.mp hz])
    have hf' : DifferentiableOn ℂ (fderiv ℂ f) (ball c (r / 2)) := by
      have hcd : ContDiffOn ℂ 2 f (ball c r) := hf.contDiffOn_of_finiteDimensional isOpen_ball
      exact ((hcd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).mono (ball_subset_ball (half_le_self hr.le))
    have hstep := hC hf' hr2 fun z hz ↦
      norm_fderiv_le_of_forall_mem_ball_norm_le (hf.mono (hf_sub z hz)) hr2
        fun y hy ↦ hM y (hf_sub z hz hy)
    rw [norm_iteratedFDeriv_fderiv] at hstep
    refine hstep.trans_eq ?_
    rw [div_pow, pow_succ]; field_simp [hr.ne']; ring

private theorem differentiableOn_and_hasSum_iteratedFDeriv_tsum {V E : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℕ → V → E} {u : ℕ → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hu : Summable u)
    (hF : ∀ m, DifferentiableOn ℂ (F m) Ω) (hbound : ∀ m, ∀ z ∈ Ω, ‖F m z‖ ≤ u m) :
    DifferentiableOn ℂ (fun z ↦ ∑' m, F m z) Ω ∧
      ∀ j : ℕ, ∀ z ∈ Ω,
        HasSum (fun m ↦ iteratedFDeriv ℂ j (F m) z)
          (iteratedFDeriv ℂ j (fun w ↦ ∑' m, F m w) z) := by
  have hHdiff : DifferentiableOn ℂ (fun z ↦ ∑' m, F m z) Ω :=
    (tendstoUniformlyOn_tsum_nat hu hbound).differentiableOn
      (Eventually.of_forall fun N ↦ DifferentiableOn.fun_sum fun m _ ↦ hF m) hΩ
  refine ⟨hHdiff, fun j z hz ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨C, _, hC⟩ := norm_iteratedFDeriv_complex_le_of_forall_mem_ball j
  have hFcd (m : ℕ) : ContDiffOn ℂ j (F m) (ball z r) :=
    ((hF m).mono hball).contDiffOn_of_finiteDimensional isOpen_ball
  have hHcd : ContDiffOn ℂ j (fun w ↦ ∑' m, F m w) (ball z r) :=
    (hHdiff.mono hball).contDiffOn_of_finiteDimensional isOpen_ball
  have hsum_j : Summable (fun m ↦ iteratedFDeriv ℂ j (F m) z) :=
    Summable.of_norm_bounded (hu.mul_left (C / r ^ j)) fun m ↦
      hC ((hF m).mono hball) hr fun w hw ↦ hbound m w (hball hw)
  have htail : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, iteratedFDeriv ℂ j (F m) z)
      atTop (𝓝 (iteratedFDeriv ℂ j (fun w ↦ ∑' m, F m w) z)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htail_sc : Tendsto (fun N ↦ C / r ^ j * ∑' m, u (m + N)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add u).const_mul (C / r ^ j)
    filter_upwards [(tendsto_order.1 htail_sc).2 ε hε] with N hN
    rw [dist_eq_norm, norm_sub_rev]
    have hz_nhds : ball z r ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self hr)
    have hsum_eq : ∑ m ∈ Finset.range N, iteratedFDeriv ℂ j (F m) z =
        iteratedFDeriv ℂ j (fun w ↦ ∑ m ∈ Finset.range N, F m w) z :=
      (iteratedFDeriv_fun_sum_apply fun m _ ↦ (hFcd m).contDiffAt hz_nhds).symm
    have hsub_eq : iteratedFDeriv ℂ j (fun w ↦ ∑' m, F m w) z -
        iteratedFDeriv ℂ j (fun w ↦ ∑ m ∈ Finset.range N, F m w) z =
        iteratedFDeriv ℂ j (fun w ↦ (∑' m, F m w) - ∑ m ∈ Finset.range N, F m w) z :=
      (iteratedFDeriv_sub_apply (hHcd.contDiffAt hz_nhds)
        (ContDiffAt.sum fun m _ ↦ (hFcd m).contDiffAt hz_nhds)).symm
    rw [hsum_eq, hsub_eq]
    have hdiff_tail : DifferentiableOn ℂ
        (fun w ↦ (∑' m, F m w) - ∑ m ∈ Finset.range N, F m w) (ball z r) :=
      (hHdiff.mono hball).sub (DifferentiableOn.fun_sum fun m _ ↦ (hF m).mono hball)
    refine (hC hdiff_tail hr fun w hw ↦ ?_).trans_lt hN
    have hsw_norm : Summable (fun m ↦ ‖F m w‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hbound m w (hball hw)) hu
    have hsw_shift : Summable (fun m ↦ ‖F (m + N) w‖) :=
      hsw_norm.comp_injective (add_left_injective N)
    rw [← hsw_norm.of_norm.sum_add_tsum_nat_add N, add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm hsw_shift).trans
      (Summable.tsum_le_tsum (fun m ↦ hbound (m + N) w (hball hw))
        hsw_shift (hu.comp_injective (add_left_injective N)))
  rw [← tendsto_nhds_unique hsum_j.hasSum.tendsto_sum_nat htail]
  exact hsum_j.hasSum

/-! ### Real-to-complex restriction of iterated Fréchet derivatives -/

private noncomputable def euclideanToComplexPi (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun j ↦
    Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)

private theorem euclideanToComplexPi_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    euclideanToComplexPi d x j = (x.ofLp j : ℂ) := rfl

private theorem norm_euclideanToComplexPi_le (d : ℕ) : ‖euclideanToComplexPi d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j; rw [euclideanToComplexPi_apply, Complex.norm_real]; exact PiLp.norm_apply_le x j

private theorem iteratedFDeriv_re_comp_euclideanToComplexPi {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : euclideanToComplexPi d x ∈ Ω) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ (F (euclideanToComplexPi d y)).re) x =
      Complex.reCLM.compContinuousMultilinearMap
        (((iteratedFDeriv ℂ j F
          (euclideanToComplexPi d x)).restrictScalars ℝ).compContinuousLinearMap
          (fun _ ↦ euclideanToComplexPi d)) := by
  have hFcd : ContDiffAt ℂ j F (euclideanToComplexPi d x) :=
    (hF.contDiffOn_of_finiteDimensional hΩ).contDiffAt (hΩ.mem_nhds hx)
  have hcomp : ContDiffAt ℝ j (F ∘ euclideanToComplexPi d) x :=
    (hFcd.restrict_scalars ℝ).comp x (euclideanToComplexPi d).contDiff.contDiffAt
  have h1 : iteratedFDeriv ℝ j (fun y ↦ (F (euclideanToComplexPi d y)).re) x =
      Complex.reCLM.compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (F ∘ euclideanToComplexPi d) x) :=
    Complex.reCLM.iteratedFDeriv_comp_left hcomp le_rfl
  rw [h1]
  congr 1
  have hFcdOn : ContDiffOn ℝ j F Ω :=
    (hF.contDiffOn_of_finiteDimensional hΩ).restrict_scalars ℝ
  have hcomp_ts := (hFcdOn.ftaylorSeriesWithin hΩ.uniqueDiffOn).compContinuousLinearMap
    (euclideanToComplexPi d)
  have hpre_open : IsOpen (euclideanToComplexPi d ⁻¹' Ω) :=
    hΩ.preimage (euclideanToComplexPi d).continuous
  have heq := hcomp_ts.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) le_rfl
    hpre_open.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen j hpre_open hx] at heq
  rw [← heq]
  simp only [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen j hΩ hx]
  have hres : iteratedFDeriv ℝ j F (euclideanToComplexPi d x) =
      (iteratedFDeriv ℂ j F (euclideanToComplexPi d x)).restrictScalars ℝ := by
    simpa [Function.comp_apply] using (hFcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
  rw [hres]

private theorem hasSum_iteratedFDeriv_re_comp_euclideanToComplexPi {d : ℕ}
    {F : ℕ → (Fin d → ℂ) → ℂ} {u : ℕ → ℝ} {Ω : Set (Fin d → ℂ)}
    (hΩ : IsOpen Ω) (hu : Summable u) (hF : ∀ m, DifferentiableOn ℂ (F m) Ω)
    (hbound : ∀ m, ∀ z ∈ Ω, ‖F m z‖ ≤ u m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : euclideanToComplexPi d x ∈ Ω) (j : ℕ) :
    HasSum (fun m ↦ iteratedFDeriv ℝ j (fun y ↦ (F m (euclideanToComplexPi d y)).re) x)
      (iteratedFDeriv ℝ j (fun y ↦ (∑' m, F m (euclideanToComplexPi d y)).re) x) := by
  obtain ⟨hHdiff, hHsum⟩ := differentiableOn_and_hasSum_iteratedFDeriv_tsum hΩ hu hF hbound
  let Llin : ((Fin d → ℂ) [×j]→L[ℂ] ℂ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ) :=
    { toFun := fun M ↦ Complex.reCLM.compContinuousMultilinearMap
        ((M.restrictScalars ℝ).compContinuousLinearMap fun _ ↦ euclideanToComplexPi d)
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  let L : ((Fin d → ℂ) [×j]→L[ℂ] ℂ) →L[ℝ] (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ) :=
    Llin.mkContinuous 1 fun M ↦ by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg M) fun v ↦ ?_
      refine (Complex.abs_re_le_norm _).trans ((M.le_opNorm _).trans ?_)
      gcongr with i
      exact ((euclideanToComplexPi d).le_opNorm (v i)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_euclideanToComplexPi_le d))
  have hmapped := (hHsum j (euclideanToComplexPi d x) hx).mapL L
  have hfun : (fun m ↦ L (iteratedFDeriv ℂ j (F m) (euclideanToComplexPi d x))) =
      fun m ↦ iteratedFDeriv ℝ j (fun y ↦ (F m (euclideanToComplexPi d y)).re) x :=
    funext fun m ↦ (iteratedFDeriv_re_comp_euclideanToComplexPi hΩ (hF m) hx j).symm
  have hval : L (iteratedFDeriv ℂ j (fun w ↦ ∑' m, F m w) (euclideanToComplexPi d x)) =
      iteratedFDeriv ℝ j (fun y ↦ (∑' m, F m (euclideanToComplexPi d y)).re) x :=
    (iteratedFDeriv_re_comp_euclideanToComplexPi hΩ hHdiff hx j).symm
  rwa [hfun, hval] at hmapped

/-! ### Step 1: Multivariable Gaussian transforms of compactly supported `C^k` functions -/

private noncomputable def gaussianTransform (d : ℕ) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (z : Fin d → ℂ) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin d),
    (((4 * π * t) ^ (-(d : ℝ) / 2) * g y : ℝ) : ℂ) *
      Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * ∑ j : Fin d, (z j - (y.ofLp j : ℂ)) ^ 2)

private theorem differentiable_gaussianTransform {d : ℕ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hcs : HasCompactSupport g) :
    Differentiable ℂ (gaussianTransform d t g) := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport g
  let kernel : (Fin d → ℂ) × (Fin d → ℂ) → ℂ := fun p ↦
    Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * ∑ j : Fin d, (p.1 j - p.2 j) ^ 2)
  have hkernel : AnalyticOnNhd ℂ kernel univ := by
    refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun p _ ↦ ?_) isOpen_univ
    refine DifferentiableAt.differentiableWithinAt
      ((DifferentiableAt.fun_sum fun j _ ↦ ?_).const_mul _).cexp
    have h1 : DifferentiableAt ℂ (fun q : (Fin d → ℂ) × (Fin d → ℂ) ↦ q.1 j) p :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).comp
        (ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin d → ℂ))).differentiableAt
    have h2 : DifferentiableAt ℂ (fun q : (Fin d → ℂ) × (Fin d → ℂ) ↦ q.2 j) p :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).comp
        (ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin d → ℂ))).differentiableAt
    exact (h1.sub h2).pow 2
  intro z₀
  let G : (Fin d → ℂ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] ℂ := fun p ↦
    (fderiv ℂ kernel p).comp (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin d → ℂ))
  have hGcont : Continuous G := by
    have hcd : ContDiff ℂ 2 kernel :=
      contDiffOn_univ.mp (hkernel.differentiableOn.contDiffOn_of_finiteDimensional isOpen_univ)
    exact (hcd.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hK_prod : IsCompact (closedBall z₀ 1 ×ˢ (euclideanToComplexPi d '' K)) :=
    (isCompact_closedBall z₀ 1).prod (hcs.image (euclideanToComplexPi d).continuous)
  obtain ⟨C, hC⟩ := hK_prod.exists_bound_of_continuousOn hGcont.continuousOn
  obtain ⟨B, hB⟩ := hK_prod.exists_bound_of_continuousOn (hkernel.continuousOn.mono (subset_univ _))
  set w : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ (((4 * π * t) ^ (-(d : ℝ) / 2) * g y : ℝ) : ℂ)
  have hw_int : Integrable w volume :=
    (Complex.continuous_ofReal.comp (continuous_const.mul hg)).integrable_of_hasCompactSupport
      (hcs.mul_left.comp_left Complex.ofReal_zero)
  have hdiff_at : HasFDerivAt (gaussianTransform d t g)
      (∫ y : EuclideanSpace ℝ (Fin d), w y • G (z₀, euclideanToComplexPi d y)) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun z y ↦ w y • G (z, euclideanToComplexPi d y))
      (bound := fun y ↦ ‖w y‖ * max C 0) (ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall fun z ↦ hw_int.aestronglyMeasurable.mul
        (hkernel.continuousOn.comp_continuous
          (continuous_const.prodMk (euclideanToComplexPi d).continuous)
          fun _ ↦ mem_univ _).aestronglyMeasurable)
      ?_ ?_ ?_ (hw_int.norm.mul_const (max C 0)) ?_
    · refine (hw_int.norm.mul_const (max B 0)).mono'
        (hw_int.aestronglyMeasurable.mul
          (hkernel.continuousOn.comp_continuous
            (continuous_const.prodMk (euclideanToComplexPi d).continuous)
            fun _ ↦ mem_univ _).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ K
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          ((hB (z₀, euclideanToComplexPi d y) ⟨mem_closedBall_self zero_le_one, ⟨y, hy, rfl⟩⟩).trans
            (le_max_left _ _)) (norm_nonneg _)
      · simp [w, image_eq_zero_of_notMem_tsupport hy]
    · exact hw_int.aestronglyMeasurable.smul
        (hGcont.comp (continuous_const.prodMk
          (euclideanToComplexPi d).continuous)).aestronglyMeasurable
    · refine ae_of_all _ fun y z hz ↦ ?_
      by_cases hy : y ∈ K
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hC (z, euclideanToComplexPi d y) ⟨ball_subset_closedBall hz, ⟨y, hy, rfl⟩⟩).trans
            (le_max_left _ _)) (norm_nonneg _)
      · simp [w, image_eq_zero_of_notMem_tsupport hy]
    · refine ae_of_all _ fun y z _ ↦ ?_
      have h1 := (hkernel (z, euclideanToComplexPi d y) (mem_univ _)).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (fun q : Fin d → ℂ ↦ (q, euclideanToComplexPi d y))
          (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin d → ℂ)) z :=
        hasFDerivAt_prodMk_left z (euclideanToComplexPi d y)
      have hkd : HasFDerivAt (fun q : Fin d → ℂ ↦ kernel (q, euclideanToComplexPi d y))
          (G (z, euclideanToComplexPi d y)) z := by
        simpa [G, Function.comp_def] using h1.comp z h2
      have hmul : HasFDerivAt (fun q : Fin d → ℂ ↦ w y * kernel (q, euclideanToComplexPi d y))
          (w y • G (z, euclideanToComplexPi d y)) z :=
        hkd.const_smul (w y)
      simpa [w, kernel, euclideanToComplexPi_apply, Complex.ofReal_mul, mul_assoc] using hmul
  exact hdiff_at.differentiableAt

private theorem gaussianTransform_ofReal_eq_heatKernel_convolution {d : ℕ} {t : ℝ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianTransform d t g (euclideanToComplexPi d x) =
      (((heatKernel t ⋆ g) x : ℝ) : ℂ) := by
  rw [gaussianTransform, convolution_lsmul_swap, ← integral_complex_ofReal]
  congr 1; funext y
  rw [heatKernel_apply, finrank_euclideanSpace_fin, smul_eq_mul,
    show ‖x - y‖ ^ 2 = ∑ j : Fin d, (x.ofLp j - y.ofLp j) ^ 2 by
      simp [EuclideanSpace.real_norm_sq_eq]]
  have hexp : Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin d, (euclideanToComplexPi d x j - (y.ofLp j : ℂ)) ^ 2) =
      (Real.exp (-(∑ j : Fin d, (x.ofLp j - y.ofLp j) ^ 2) / (4 * t)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    simp only [euclideanToComplexPi_apply]; push_cast; ring
  rw [hexp]; push_cast; ring

private theorem norm_gaussianTransform_le {d : ℕ} {t M D : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hcs : HasCompactSupport g) (hM : ∀ y, ‖g y‖ ≤ M)
    {z : Fin d → ℂ}
    (hquad : ∀ y ∈ tsupport g,
      3 * D ^ 2 / 4 ≤ ∑ j : Fin d, (((z j).re - y.ofLp j) ^ 2 - (z j).im ^ 2)) :
    ‖gaussianTransform d t g z‖ ≤
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(3 * D ^ 2 / 16) / t) *
        (M * (volume (tsupport g)).toReal) := by
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  rw [gaussianTransform, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g)]
  · set B : ℝ := (4 * π * t) ^ (-(d : ℝ) / 2) * M * Real.exp (-(3 * D ^ 2 / 16) / t)
    have hbound : ‖∫ y in tsupport g,
        (((4 * π * t) ^ (-(d : ℝ) / 2) * g y : ℝ) : ℂ) *
          Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * ∑ j : Fin d, (z j - (y.ofLp j : ℂ)) ^ 2)‖ ≤
        B * volume.real (tsupport g) := by
      refine norm_setIntegral_le_of_norm_le_const hcs.measure_lt_top fun y hy ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : 0 < (4 * π * t) ^ (-(d : ℝ) / 2)), Complex.norm_exp]
      have hre : (-(((4 * t)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin d, (z j - (y.ofLp j : ℂ)) ^ 2).re =
          -(4 * t)⁻¹ * ∑ j : Fin d, (((z j).re - y.ofLp j) ^ 2 - (z j).im ^ 2) := by
        rw [Complex.mul_re]
        simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
          neg_zero, zero_mul, sub_zero, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
      rw [hre]
      have hexp_le : -(4 * t)⁻¹ * ∑ j : Fin d, (((z j).re - y.ofLp j) ^ 2 - (z j).im ^ 2) ≤
          -(3 * D ^ 2 / 16) / t := by
        have h4t : 0 < 4 * t := by positivity
        rw [show -(3 * D ^ 2 / 16) / t = -(4 * t)⁻¹ * (3 * D ^ 2 / 4) by field_simp [ht.ne']; ring]
        nlinarith [inv_pos.mpr h4t, hquad y hy]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM y) (by positivity))
        (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
    rw [Measure.real_def] at hbound
    exact hbound.trans_eq (by simp only [B]; ring)
  · intro y hy; simp [image_eq_zero_of_notMem_tsupport hy]

private theorem exists_entire_approx_of_hasCompactSupport {d k : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ k g) (hcs : HasCompactSupport g)
    {η δ D : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ F : (Fin d → ℂ) → ℂ, Differentiable ℂ F ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun y ↦ (F (euclideanToComplexPi d y)).re) x -
          iteratedFDeriv ℝ j g x‖ < η) ∧
      ∀ z : Fin d → ℂ,
        (∀ y ∈ tsupport g,
          3 * D ^ 2 / 4 ≤ ∑ j : Fin d, (((z j).re - y.ofLp j) ^ 2 - (z j).im ^ 2)) →
        ‖F z‖ ≤ δ := by
  have hconv_j (j : ℕ) (hj : j ≤ k) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
        ‖(heatKernel t ⋆ iteratedFDeriv ℝ j g) x - iteratedFDeriv ℝ j g x‖ < η := by
    have hcj : Continuous (iteratedFDeriv ℝ j g) :=
      hg.continuous_iteratedFDeriv (by exact_mod_cast hj)
    have hcsj : HasCompactSupport (iteratedFDeriv ℝ j g) := hcs.iteratedFDeriv j
    obtain ⟨Mj, hMj⟩ := hcj.bounded_above_of_compact_support hcsj
    let bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d) [×j]→L[ℝ] ℝ) :=
      .ofNormedAddCommGroup (iteratedFDeriv ℝ j g) hcj Mj hMj
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_heatKernel_convolution bcf
        (hcsj.uniformContinuous_of_continuous hcj)) η hη] with t ht x
    have htx := ht x
    rw [dist_eq_norm, norm_sub_rev] at htx
    exact htx
  have hconv_all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j ≤ k, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(heatKernel t ⋆ iteratedFDeriv ℝ j g) x - iteratedFDeriv ℝ j g x‖ < η := by
    filter_upwards [Filter.eventually_all_finset (Finset.range (k + 1)) |>.2 fun j hj ↦
      hconv_j j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))] with t ht j hj x
    exact ht j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) x
  obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hcs
  have htail : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-(3 * D ^ 2 / 16) / t) *
        (M * (volume (tsupport g)).toReal) < δ := by
    have h0 := (tendsto_rpow_neg_half_mul_exp_nhdsGT_zero d
      (c := 3 * D ^ 2 / 16) (by positivity)).mul_const (M * (volume (tsupport g)).toReal)
    rw [zero_mul] at h0
    filter_upwards [h0.eventually (gt_mem_nhds hδ)] with t ht
    simpa only [neg_div] using ht
  obtain ⟨t, ⟨⟨ht_conv, ht_tail⟩, ht : 0 < t⟩⟩ :=
    ((hconv_all.and htail).and self_mem_nhdsWithin).exists
  refine ⟨gaussianTransform d t g, differentiable_gaussianTransform hg.continuous hcs,
    fun x j hj ↦ ?_, fun z hquad ↦ (norm_gaussianTransform_le ht hcs hM hquad).trans ht_tail.le⟩
  have hre_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      (gaussianTransform d t g (euclideanToComplexPi d y)).re) = heatKernel t ⋆ g :=
    funext fun y ↦ by rw [gaussianTransform_ofReal_eq_heatKernel_convolution, Complex.ofReal_re]
  have hKloc : LocallyIntegrable (heatKernel t : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 0) t).continuous.locallyIntegrable
  have hlsmul : (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin d)) ℝ ℝ).comp
      (ContinuousLinearMap.lsmul ℝ ℝ) = ContinuousLinearMap.lsmul ℝ ℝ := by ext a M; simp
  rw [hre_eq, hcs.iteratedFDeriv_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hKloc hg (by exact_mod_cast hj), hlsmul]
  exact ht_conv j hj x

/-! ### Step 2: Constant-tolerance `C^k` analytic approximation on an open set in `ℝ^d` -/

private theorem exists_smoothPartitionOfUnity_compactExhaustion {d : ℕ}
    (Uo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ (L : CompactExhaustion Uo)
      (ρ : SmoothPartitionOfUnity ℕ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Uo),
      ρ.IsSubordinate fun m ↦ match m with
        | 0 => interior (L 1)
        | m + 1 => interior (L (m + 2)) \ L m := by
  classical
  have : LocallyCompactSpace Uo := Uo.isOpen.locallyCompactSpace
  let L : CompactExhaustion Uo := CompactExhaustion.choice Uo
  let W : ℕ → Set Uo := fun m ↦ match m with
    | 0 => interior (L 1)
    | m + 1 => interior (L (m + 2)) \ L m
  have hW_open (m : ℕ) : IsOpen (W m) := by
    cases m with
    | zero => exact isOpen_interior
    | succ m => exact isOpen_interior.sdiff (L.isCompact m).isClosed
  have hW_cover : (univ : Set Uo) ⊆ ⋃ m, W m := fun x _ ↦ by
    have hx : ∃ n, x ∈ L n := mem_iUnion.mp (by rw [L.iUnion_eq]; exact mem_univ _)
    have hn₀ : x ∈ L (Nat.find hx) := Nat.find_spec hx
    cases hn : Nat.find hx with
    | zero => exact mem_iUnion.mpr ⟨0, L.subset_interior_succ 0 (hn ▸ hn₀)⟩
    | succ m =>
      exact mem_iUnion.mpr ⟨m + 1, L.subset_interior_succ (m + 1) (hn ▸ hn₀),
        Nat.find_min hx (by omega)⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
    (M := Uo) isClosed_univ W hW_open hW_cover
  exact ⟨L, ρ, hρ⟩

/-- Extending a partition-of-unity function `ρ n` by `0` outside `Uo` yields a globally `C^k`
compactly supported function with `tsupport` inside the corresponding annulus. -/
private theorem tsupport_and_contDiff_extend_partition {d k : ℕ}
    {Uo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {L : CompactExhaustion Uo}
    {ρ : SmoothPartitionOfUnity ℕ 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Uo}
    (hρ : ρ.IsSubordinate fun m ↦ match m with
      | 0 => interior (L 1)
      | m + 1 => interior (L (m + 2)) \ L m)
    (n : ℕ) :
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := Function.extend Subtype.val (ρ n) (fun _ ↦ 0)
    tsupport φ ⊆ Subtype.val '' (match n with
        | 0 => interior (L 1)
        | m + 1 => interior (L (m + 2)) \ L m) ∧
      tsupport φ ⊆ Subtype.val '' L (n + 1) ∧
      ContDiff ℝ k φ := by
  intro φ
  have hW_sub_L : (match n with
      | 0 => interior (L 1)
      | m + 1 => interior (L (m + 2)) \ L m) ⊆ L (n + 1) := by
    cases n with
    | zero => exact interior_subset
    | succ _ => exact sdiff_subset.trans interior_subset
  have hts_L : tsupport (ρ n) ⊆ L (n + 1) := (hρ n).trans hW_sub_L
  have hsub : Function.support φ ⊆ Subtype.val '' tsupport (ρ n) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    by_cases hxU : x ∈ (Uo : Set (EuclideanSpace ℝ (Fin d)))
    · refine ⟨⟨x, hxU⟩, subset_tsupport _ fun h0 ↦ hx ?_, rfl⟩
      exact (Subtype.val_injective.extend_apply (ρ n) (fun _ ↦ 0) ⟨x, hxU⟩).trans h0
    · exact (hx (Function.extend_apply' (ρ n) (fun _ ↦ 0) x fun ⟨y, hy⟩ ↦ hxU (hy ▸ y.2))).elim
  have hts_cpt : IsCompact (Subtype.val '' tsupport (ρ n)) :=
    ((L.isCompact (n + 1)).of_isClosed_subset (isClosed_tsupport _) hts_L).image
      continuous_subtype_val
  have hts_W : tsupport φ ⊆ Subtype.val '' (match n with
      | 0 => interior (L 1)
      | m + 1 => interior (L (m + 2)) \ L m) :=
    (closure_minimal hsub hts_cpt.isClosed).trans (image_mono (hρ n))
  refine ⟨hts_W, hts_W.trans (image_mono hW_sub_L), contDiff_iff_contDiffAt.mpr fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport φ
  · have hxU : x ∈ (Uo : Set (EuclideanSpace ℝ (Fin d))) := by
      obtain ⟨y, -, rfl⟩ := hts_W hx; exact y.2
    exact ((ContMDiffMap.contMDiffOn_extend Uo (ρ n) (fun _ ↦ 0)).contMDiffAt
      (Uo.isOpen.mem_nhds hxU)).contDiffAt.of_le (by exact_mod_cast le_top)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy

private lemma hasSum_iteratedFDeriv_extend_partition_mul {d k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ρ : SmoothPartitionOfUnity ℕ 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (⟨U, hU⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) univ)
    (hgcd : ∀ m, ContDiff ℝ k (fun x ↦ Function.extend Subtype.val (ρ m) (fun _ ↦ 0) x * f x))
    {x : EuclideanSpace ℝ (Fin d)} (hxU : x ∈ U) {j : ℕ} (hj : j ≤ k) :
    HasSum (fun m ↦ iteratedFDeriv ℝ j
      (fun y ↦ Function.extend Subtype.val (ρ m) (fun _ ↦ 0) y * f y) x)
      (iteratedFDeriv ℝ j f x) := by
  classical
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ Function.extend Subtype.val (ρ m) (fun _ ↦ 0)
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m y ↦ φ m y * f y
  obtain ⟨W₀, hW₀, hfin⟩ := ρ.locallyFinite ⟨x, hxU⟩
  obtain ⟨O, hO, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hW₀
  have hO_nhds : Subtype.val '' O ∈ 𝓝 x :=
    (hU.isOpenMap_subtype_val O hOopen).mem_nhds ⟨⟨x, hxU⟩, hxO, rfl⟩
  let I : Finset ℕ := hfin.toFinset
  have hzero_off (m : ℕ) (hm : m ∉ I) : g m =ᶠ[𝓝 x] 0 := by
    filter_upwards [hO_nhds] with y hy
    obtain ⟨z, hzO, rfl⟩ := hy
    have hρ0 : ρ m z = 0 := by
      by_contra hne; exact hm (hfin.mem_toFinset.mpr ⟨z, Function.mem_support.mpr hne, hO hzO⟩)
    simp [g, φ, hρ0]
  have hfeq : f =ᶠ[𝓝 x] fun y ↦ ∑ m ∈ I, g m y := by
    filter_upwards [hO_nhds] with y hy
    obtain ⟨z, hzO, rfl⟩ := hy
    have hsum1 : ∑ m ∈ I, ρ m z = 1 := by
      rw [← ρ.sum_eq_one (mem_univ z), finsum_eq_sum_of_support_subset]
      exact fun m hm ↦ hfin.mem_toFinset.mpr ⟨z, hm, hO hzO⟩
    have : ∑ m ∈ I, g m z = (∑ m ∈ I, ρ m z) * f z := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [g, φ]
    rw [this, hsum1, one_mul]
  rw [(hfeq.iteratedFDeriv ℝ j).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun m _ ↦ (hgcd m).contDiffAt.of_le (by exact_mod_cast hj)]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [((hzero_off m hm).iteratedFDeriv ℝ j).eq_of_nhds]; ext v; simp

private lemma exists_summable_bound_on_complexTube {d : ℕ}
    {V K : Set (EuclideanSpace ℝ (Fin d))} (hK_cpt : IsCompact K) (hVK : V ⊆ K)
    {r : ℝ} (hr : 0 < r) {N : ℕ} {F : ℕ → (Fin d → ℂ) → ℂ} (hFd : ∀ m, Differentiable ℂ (F m))
    (hFtail : ∀ m, N + 2 ≤ m →
      ∀ z ∈ {z : Fin d → ℂ | (WithLp.toLp 2 fun j ↦ (z j).re) ∈ V ∧
        ∑ j : Fin d, (z j).im ^ 2 < r ^ 2 / 4},
      ‖F m z‖ ≤ (1 / 2 : ℝ) ^ (m + 1)) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ m, ∀ z ∈ {z : Fin d → ℂ | (WithLp.toLp 2 fun j ↦ (z j).re) ∈ V ∧
        ∑ j : Fin d, (z j).im ^ 2 < r ^ 2 / 4},
      ‖F m z‖ ≤ u m := by
  let Ω : Set (Fin d → ℂ) :=
    {z : Fin d → ℂ | (WithLp.toLp 2 fun j ↦ (z j).re) ∈ V ∧
      ∑ j : Fin d, (z j).im ^ 2 < r ^ 2 / 4}
  have hΩ_bdd : Bornology.IsBounded Ω := by
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max R 0 + r, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff,
      pi_norm_le_iff_of_nonneg (add_nonneg (le_max_right R 0) hr.le)]
    intro j
    have hnorm_le : ‖(WithLp.toLp 2 fun i ↦ (z i).re)‖ ≤ R := by
      simpa [mem_closedBall, dist_zero_right] using hR (hVK hz.1)
    have hre_le : |(z j).re| ≤ max R 0 :=
      (PiLp.norm_apply_le (WithLp.toLp 2 fun i ↦ (z i).re) j).trans
        (hnorm_le.trans (le_max_left R 0))
    have hsq_j : (z j).im ^ 2 ≤ ∑ i : Fin d, (z i).im ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg ((z i).im)) (Finset.mem_univ j)
    have hsq_lt : |(z j).im| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs]; nlinarith [hz.2, sq_nonneg r]
    exact (Complex.norm_le_abs_re_add_abs_im (z j)).trans
      (add_le_add hre_le (le_of_sq_le_sq hsq_lt hr.le))
  choose C hC using fun m ↦ (hΩ_bdd.isCompact_closure).exists_bound_of_continuousOn
    (hFd m).continuous.continuousOn
  refine ⟨fun m ↦ if m < N + 2 then C m else (1 / 2 : ℝ) ^ (m + 1), ?_, fun m z hz ↦ ?_⟩
  · refine hasSum_half_pow_succ.summable.congr_cofinite ?_
    change ∀ᶠ m in Filter.cofinite,
      (1 / 2 : ℝ) ^ (m + 1) = if m < N + 2 then C m else (1 / 2 : ℝ) ^ (m + 1)
    rw [Filter.eventually_cofinite]
    refine (Set.finite_lt_nat (N + 2)).subset fun m hm ↦ ?_
    by_contra hge; rw [Set.mem_ofPred_eq] at hge hm; exact hm (by simp [hge])
  · dsimp only; split_ifs with hm
    · exact hC m z (subset_closure hz)
    · exact hFtail m (by omega) z hz

private theorem exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_const {d k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ k f U) {η : ℝ} (hη : 0 < η) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ, AnalyticOnNhd ℝ h U ∧
      ∀ x ∈ U, ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j f x‖ < η := by
  classical
  let Uo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  obtain ⟨L, ρ, hρ⟩ := exists_smoothPartitionOfUnity_compactExhaustion Uo
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Subtype.val '' (L n)
  let V : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Subtype.val '' interior (L n)
  have hK_cpt (n : ℕ) : IsCompact (K n) := (L.isCompact n).image continuous_subtype_val
  have hV_open (n : ℕ) : IsOpen (V n) := hU.isOpenMap_subtype_val _ isOpen_interior
  have hKV (n : ℕ) : K n ⊆ V (n + 1) := image_mono (L.subset_interior_succ n)
  have hVK (n : ℕ) : V n ⊆ K n := image_mono interior_subset
  have hV_cover : U ⊆ ⋃ n, V n := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [L.iUnion_eq]; exact mem_univ (⟨x, hx⟩ : Uo))
    exact mem_iUnion.mpr ⟨n + 1, ⟨⟨x, hx⟩, L.subset_interior_succ n hn, rfl⟩⟩
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ Function.extend Subtype.val (ρ m) (fun _ ↦ 0)
  have hφ_prop (m : ℕ) := tsupport_and_contDiff_extend_partition (k := k) hρ m
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦ φ m x * f x
  have hgsupp (m : ℕ) : tsupport (g m) ⊆ Subtype.val '' (match m with
      | 0 => interior (L 1)
      | m + 1 => interior (L (m + 2)) \ L m) :=
    (tsupport_mul_subset_left (f := φ m) (g := f)).trans (hφ_prop m).1
  have hgcs (m : ℕ) : HasCompactSupport (g m) :=
    (hK_cpt (m + 1)).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_mul_subset_left (f := φ m) (g := f)).trans (hφ_prop m).2.1)
  have hgcd (m : ℕ) : ContDiff ℝ k (g m) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ tsupport (φ m)
    · have hxU : x ∈ U := by obtain ⟨y, -, rfl⟩ := (hφ_prop m).2.1 hx; exact y.2
      exact (hφ_prop m).2.2.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hxU))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (φ m)).isOpen_compl.mem_nhds hx] with y hy
      simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hloc_sum (x : EuclideanSpace ℝ (Fin d)) (hxU : x ∈ U) (j : ℕ) (hj : j ≤ k) :
      HasSum (fun m ↦ iteratedFDeriv ℝ j (g m) x) (iteratedFDeriv ℝ j f x) :=
    hasSum_iteratedFDeriv_extend_partition_mul hU ρ hgcd hxU hj
  choose δ₀ hδ₀_pos hδ₀_sub using fun N ↦
    (hK_cpt N).exists_thickening_subset_open (hV_open (N + 1)) (hKV N)
  let δ : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).inf' Finset.nonempty_range_add_one δ₀
  have hδ_pos (N : ℕ) : 0 < δ N := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ₀_pos i
  have hδ_le_self (N : ℕ) : δ N ≤ δ₀ N :=
    Finset.inf'_le δ₀ (Finset.mem_range.mpr (Nat.lt_succ_self N))
  have hδ_anti : Antitone δ := fun a b hab ↦ Finset.le_inf' _ _ fun i hi ↦
    Finset.inf'_le δ₀ (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi)
      (Nat.add_le_add_right hab 1)))
  let Ω : ℕ → Set (Fin d → ℂ) := fun N ↦
    {z : Fin d → ℂ | (WithLp.toLp 2 fun j ↦ (z j).re) ∈ V N ∧
      ∑ j : Fin d, (z j).im ^ 2 < (δ N) ^ 2 / 4}
  have hΩ_open (N : ℕ) : IsOpen (Ω N) := by
    have hcont_re : Continuous (fun z : Fin d → ℂ ↦ WithLp.toLp 2 fun j ↦ (z j).re) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun j ↦ Complex.continuous_re.comp (continuous_apply j))
    have hcont_im : Continuous (fun z : Fin d → ℂ ↦ ∑ j : Fin d, (z j).im ^ 2) := by fun_prop
    exact (hV_open N).preimage hcont_re |>.inter (isOpen_lt hcont_im continuous_const)
  have hdist_far (N m : ℕ) (hNm : N + 2 ≤ m) {z : Fin d → ℂ} (hz : z ∈ Ω N)
      {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ tsupport (g m)) :
      (δ N) ^ 2 ≤ ∑ j : Fin d, ((z j).re - y.ofLp j) ^ 2 := by
    set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (z j).re
    have hy_not : y ∉ V (N + 1) := by
      obtain ⟨w, hwW, rfl⟩ := hgsupp m hy
      cases m with
      | zero => omega
      | succ m' =>
        rintro ⟨u, huI, hu_eq⟩
        obtain rfl : w = u := Subtype.ext hu_eq.symm
        exact hwW.2 ((L.subset (by omega)) (interior_subset huI))
    have hdist_ge : δ₀ N ≤ dist x y := by
      by_contra hlt; push Not at hlt
      exact hy_not (hδ₀_sub N (mem_thickening_iff.mpr ⟨x, hVK N hz.1, by rwa [dist_comm]⟩))
    have hsq : (δ N) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ (hδ_pos N).le ((hδ_le_self N).trans hdist_ge) 2
    simpa [x, EuclideanSpace.real_norm_sq_eq] using hsq
  have hF_ex (m : ℕ) : ∃ F : (Fin d → ℂ) → ℂ, Differentiable ℂ F ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun y ↦ (F (euclideanToComplexPi d y)).re) x -
          iteratedFDeriv ℝ j (g m) x‖ < (η / 2) * (1 / 2 : ℝ) ^ (m + 1)) ∧
      (∀ N : ℕ, N + 2 ≤ m → ∀ z ∈ Ω N, ‖F z‖ ≤ (1 / 2 : ℝ) ^ (m + 1)) := by
    obtain ⟨F, hFd, hFapprox, hFtail⟩ := exists_entire_approx_of_hasCompactSupport
      (hgcd m) (hgcs m) (η := (η / 2) * (1 / 2 : ℝ) ^ (m + 1))
      (δ := (1 / 2 : ℝ) ^ (m + 1)) (D := δ (m - 2)) (by positivity) (by positivity) (hδ_pos _)
    refine ⟨F, hFd, hFapprox, fun N hNm z hz ↦ hFtail z fun y hy ↦ ?_⟩
    have hsq_ge : δ (m - 2) ^ 2 ≤ (δ N) ^ 2 :=
      pow_le_pow_left₀ (hδ_pos _).le (hδ_anti (by omega)) 2
    rw [Finset.sum_sub_distrib]
    linarith [hz.2, hdist_far N m hNm hz hy, hsq_ge]
  choose F hFd hFapprox hFtail using hF_ex
  have hdom_N (N : ℕ) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ z ∈ Ω N, ‖F m z‖ ≤ u m :=
    exists_summable_bound_on_complexTube (hK_cpt N) (hVK N) (hδ_pos N) hFd
      fun m hNm z hz ↦ hFtail m N hNm z hz
  have hx_mem_Ω (N : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hNx : x ∈ V N) :
      euclideanToComplexPi d x ∈ Ω N := by
    refine ⟨?_, by simp [euclideanToComplexPi_apply, hδ_pos N]⟩
    rwa [show (WithLp.toLp 2 fun j ↦ (euclideanToComplexPi d x j).re) = x by
      ext j; simp [euclideanToComplexPi_apply]]
  set H : (Fin d → ℂ) → ℂ := fun z ↦ ∑' m, F m z
  refine ⟨fun x ↦ (H (euclideanToComplexPi d x)).re, fun x hx ↦ ?_, fun x hx j hj ↦ ?_⟩
  · obtain ⟨N, hNx⟩ := mem_iUnion.mp (hV_cover hx)
    obtain ⟨u, hu, hFu⟩ := hdom_N N
    have hHan : AnalyticAt ℂ H (euclideanToComplexPi d x) :=
      (differentiableOn_and_hasSum_iteratedFDeriv_tsum (hΩ_open N) hu
        (fun m ↦ (hFd m).differentiableOn) hFu).1.analyticAt_of_finiteDimensional
        ((hΩ_open N).mem_nhds (hx_mem_Ω N hNx))
    exact (Complex.reCLM.analyticAt _).comp
      (hHan.restrictScalars.comp ((euclideanToComplexPi d).analyticAt x))
  · obtain ⟨N, hNx⟩ := mem_iUnion.mp (hV_cover hx)
    obtain ⟨u, hu, hFu⟩ := hdom_N N
    have hHsum := hasSum_iteratedFDeriv_re_comp_euclideanToComplexPi (hΩ_open N) hu
      (fun m ↦ (hFd m).differentiableOn) hFu (hx_mem_Ω N hNx) j
    have hgeom : HasSum (fun m : ℕ ↦ (η / 2) * (1 / 2 : ℝ) ^ (m + 1)) (η / 2) := by
      simpa using hasSum_half_pow_succ.mul_left (η / 2)
    have hle := (hHsum.sub (hloc_sum x hx j hj)).norm_le_of_bounded hgeom
      fun m ↦ (hFapprox m x j hj).le
    linarith

/-! ### Step 3: Variable-tolerance `C^k` analytic approximation on an open set in `ℝ^d` -/

private theorem iteratedDeriv_log_eq_of_pos (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv (m + 1) Real.log t = (-1 : ℝ) ^ m * (m.factorial : ℝ) / t ^ (m + 1) := by
  induction m generalizing t with
  | zero => simp [Real.deriv_log]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (m + 1) Real.log =ᶠ[𝓝 t]
        fun s ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * (s ^ (m + 1))⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; rw [ih hs, div_eq_mul_inv]
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have hd : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ m * (m.factorial : ℝ) * (s ^ (m + 1))⁻¹)
        ((-1 : ℝ) ^ m * (m.factorial : ℝ) *
          (-(((m + 1 : ℕ) : ℝ) * t ^ m) / (t ^ (m + 1)) ^ 2)) t :=
      (hp.inv (pow_ne_zero (m + 1) ht.ne')).const_mul _
    rw [heq.deriv_eq, hd.deriv,
      show (t ^ (m + 1)) ^ 2 = t ^ m * t ^ (m + 1 + 1) by ring, pow_succ, Nat.factorial_succ]
    push_cast; field_simp [ht.ne']; ring

private theorem exists_contDiffOn_pos_le_norm_iteratedFDeriv_le_one {d k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {δ : U → ℝ} (hδ_cont : Continuous δ)
    (hδ_pos : ∀ x : U, 0 < δ x) :
    ∃ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ k Ψ U ∧
      (∀ x (hx : x ∈ U), 0 < Ψ x ∧ Ψ x ≤ δ ⟨x, hx⟩) ∧
      (∀ x ∈ U, ∀ m, 1 ≤ m → m ≤ k → ‖iteratedFDeriv ℝ m Ψ x‖ ≤ 1) := by
  classical
  let Uo : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU⟩
  obtain ⟨L, ρ, hρ⟩ := exists_smoothPartitionOfUnity_compactExhaustion Uo
  let φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ Function.extend Subtype.val (ρ n) (fun _ ↦ 0)
  have hφ_prop (n : ℕ) := tsupport_and_contDiff_extend_partition (k := k) hρ n
  have hφ_sub (n : ℕ) : tsupport (φ n) ⊆ Subtype.val '' L (n + 1) := (hφ_prop n).2.1
  have hφ_cd (n : ℕ) : ContDiff ℝ k (φ n) := (hφ_prop n).2.2
  have hδ_min (n : ℕ) : ∃ m > 0, ∀ z ∈ L (n + 1), m ≤ δ z := by
    by_cases hne : (L (n + 1) : Set Uo).Nonempty
    · obtain ⟨z₀, _, hmin⟩ := (L.isCompact (n + 1)).exists_isMinOn hne hδ_cont.continuousOn
      exact ⟨δ z₀, hδ_pos z₀, fun z hz ↦ hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun z hz ↦ by simp [hne] at hz⟩
  choose mδ hmδ_pos hmδ_le using hδ_min
  have hB_ex (n : ℕ) : ∃ B ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (φ n) x‖ ≤ B := by
    have hBj (j : Fin (k + 1)) : ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ j.1 (φ n) x‖ ≤ B := by
      have hcpt : IsCompact (Subtype.val '' L (n + 1)) :=
        (L.isCompact (n + 1)).image continuous_subtype_val
      have hcont : Continuous (fun x ↦ iteratedFDeriv ℝ j.1 (φ n) x) :=
        (hφ_cd n).continuous_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp j.2)
      obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B 0, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport (φ n)
      · exact (hB x (hφ_sub n hx)).trans (le_max_left _ _)
      · have hzero : φ n =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport (φ n)).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [(hzero.iteratedFDeriv ℝ j.1).eq_of_nhds,
          show iteratedFDeriv ℝ j.1 (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 by ext; simp,
          norm_zero]
        exact le_max_right _ _
    choose Bj hBj using hBj
    refine ⟨(Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty (fun j ↦ max (Bj j) 0),
      (le_max_right (Bj ⟨0, Nat.succ_pos k⟩) 0).trans
        (Finset.le_sup' (f := fun j : Fin (k + 1) ↦ max (Bj j) 0) (Finset.mem_univ _)),
      fun x j hj ↦ (hBj ⟨j, Nat.lt_succ_of_le hj⟩ x).trans ((le_max_left _ _).trans
        (Finset.le_sup' (f := fun i : Fin (k + 1) ↦ max (Bj i) 0) (Finset.mem_univ _)))⟩
  choose B hB_nn hB_le using hB_ex
  let c : ℕ → ℝ := fun n ↦ min (mδ n) ((1 / 2 : ℝ) ^ (n + 1) / (B n + 1))
  have hc_pos (n : ℕ) : 0 < c n :=
    lt_min (hmδ_pos n) (div_pos (by positivity) (by linarith [hB_nn n]))
  let Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ᶠ n, c n * φ n x
  have hloc (x : EuclideanSpace ℝ (Fin d)) (hxU : x ∈ U) :
      ∃ I : Finset ℕ, Ψ =ᶠ[𝓝 x] (fun y ↦ ∑ n ∈ I, c n * φ n y) ∧
        (∀ n, ρ n ⟨x, hxU⟩ ≠ 0 → n ∈ I) ∧
        (∀ n ∈ I, ρ n ⟨x, hxU⟩ ≠ 0 → ⟨x, hxU⟩ ∈ L (n + 1)) := by
    obtain ⟨W₀, hW₀, hfin⟩ := ρ.locallyFinite ⟨x, hxU⟩
    obtain ⟨O, hO, hOopen, hxO⟩ := _root_.mem_nhds_iff.mp hW₀
    have hO_nhds : Subtype.val '' O ∈ 𝓝 x :=
      (hU.isOpenMap_subtype_val O hOopen).mem_nhds ⟨⟨x, hxU⟩, hxO, rfl⟩
    refine ⟨hfin.toFinset, ?_, fun n hn ↦ hfin.mem_toFinset.mpr ⟨⟨x, hxU⟩, hn, hO hxO⟩,
      fun n _ hn ↦ ?_⟩
    · filter_upwards [hO_nhds] with y hy
      obtain ⟨z, hzO, rfl⟩ := hy
      exact finsum_eq_sum_of_support_subset _ fun n hn ↦
        hfin.mem_toFinset.mpr ⟨z, Function.mem_support.mpr fun h0 ↦
          (Function.mem_support.mp hn) (by simp [φ, h0]), hO hzO⟩
    · have hsub := (hρ n) (subset_tsupport _ hn)
      cases n with
      | zero => exact interior_subset hsub
      | succ _ => exact (sdiff_subset.trans interior_subset) hsub
  refine ⟨Ψ, fun x hxU ↦ ?_, fun x hxU ↦ ?_, fun x hxU m _ hm ↦ ?_⟩
  · obtain ⟨I, hI, -, -⟩ := hloc x hxU
    exact ((ContDiffAt.sum fun n _ ↦ contDiffAt_const.mul (hφ_cd n).contDiffAt
      ).congr_of_eventuallyEq hI).contDiffWithinAt
  · obtain ⟨I, hI, hI_supp, hI_L⟩ := hloc x hxU
    have hΨx : Ψ x = ∑ n ∈ I, c n * ρ n ⟨x, hxU⟩ := by
      rw [hI.eq_of_nhds]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [mul_eq_mul_left_iff]
        exact Or.inl (Subtype.val_injective.extend_apply (ρ n) (fun _ ↦ 0) ⟨x, hxU⟩)
    have hsum1 : ∑ n ∈ I, ρ n ⟨x, hxU⟩ = 1 := by
      rw [← ρ.sum_eq_one (mem_univ ⟨x, hxU⟩)]
      exact (finsum_eq_sum_of_support_subset _ hI_supp).symm
    have hρ_nn (n : ℕ) : 0 ≤ ρ n ⟨x, hxU⟩ := ρ.nonneg n ⟨x, hxU⟩
    have hpos_ex : ∃ n ∈ I, 0 < ρ n ⟨x, hxU⟩ := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun n hn ↦ le_antisymm (hno n hn) (hρ_nn n)]
    refine ⟨?_, ?_⟩
    · obtain ⟨n₀, hn₀, hρ0⟩ := hpos_ex
      rw [hΨx]
      linarith [mul_pos (hc_pos n₀) hρ0,
        Finset.single_le_sum (fun n _ ↦ mul_nonneg (hc_pos n).le (hρ_nn n)) hn₀]
    · rw [hΨx]
      calc ∑ n ∈ I, c n * ρ n ⟨x, hxU⟩
          ≤ ∑ n ∈ I, δ ⟨x, hxU⟩ * ρ n ⟨x, hxU⟩ := Finset.sum_le_sum fun n hn ↦ by
            by_cases h0 : ρ n ⟨x, hxU⟩ = 0
            · simp [h0]
            · exact mul_le_mul_of_nonneg_right
                ((min_le_left _ _).trans (hmδ_le n _ (hI_L n hn h0))) (hρ_nn n)
        _ = δ ⟨x, hxU⟩ := by rw [← Finset.mul_sum, hsum1, mul_one]
  · obtain ⟨I, hI, -, -⟩ := hloc x hxU
    rw [(hI.iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply fun n _ ↦ (contDiffAt_const.mul (hφ_cd n).contDiffAt).of_le
        (by exact_mod_cast hm)]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
      ((hasSum_half_pow_succ.summable.sum_le_tsum I fun _ _ ↦ by positivity).trans_eq
        hasSum_half_pow_succ.tsum_eq))
    have hconst : (fun y ↦ c n * φ n y) = (c n • φ n) := rfl
    rw [hconst, iteratedFDeriv_const_smul_apply
      ((hφ_cd n).contDiffAt.of_le (by exact_mod_cast hm)),
      norm_smul, Real.norm_of_nonneg (hc_pos n).le]
    have hdiv_nn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) / (B n + 1) :=
      div_nonneg (by positivity) (by linarith [hB_nn n])
    refine (mul_le_mul (min_le_right _ _) (hB_le n x m hm) (norm_nonneg _) hdiv_nn).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hB_nn n])]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1), hB_nn n]

private lemma exists_norm_iteratedFDeriv_log_comp_le (d k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m, 1 ≤ m → m ≤ k →
      ∀ (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        0 < Ψ x → Ψ x ≤ 1 → ContDiffAt ℝ m Ψ x →
        (∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j Ψ x‖ ≤ 1) →
        ‖iteratedFDeriv ℝ m (Real.log ∘ Ψ) x‖ ≤ A / Ψ x ^ m := by
  let Am : ℕ → ℝ := fun m ↦ ∑ _c : OrderedFinpartition m, ((m - 1).factorial : ℝ)
  have hAm_nn (m : ℕ) : 0 ≤ Am m := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨∑ m ∈ Finset.range (k + 1), Am m, Finset.sum_nonneg fun m _ ↦ hAm_nn m,
    fun m hm1 hmk Ψ x hΨ0 hΨ1 hΨcd hΨder ↦ ?_⟩
  have hfaa := (Real.contDiffAt_log.mpr hΨ0.ne').norm_iteratedFDeriv_comp_le_sum hΨcd
    (B := 1) hΨder
  simp only [max_self, one_pow, one_mul] at hfaa
  have hle : ‖iteratedFDeriv ℝ m (Real.log ∘ Ψ) x‖ ≤ Am m / Ψ x ^ m := by
    refine hfaa.trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hcpos : 1 ≤ c.length := c.length_pos hm1
    have hcle : c.length ≤ m := c.length_le
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hcpos
    rw [hl, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_log_eq_of_pos l hΨ0,
      norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_natCast, Real.norm_of_nonneg (pow_pos hΨ0 _).le]
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
      (pow_pos hΨ0 _) (pow_le_pow_of_le_one hΨ0.le hΨ1 (by omega))
  exact hle.trans (div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ hAm_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)))
    (pow_pos hΨ0 m).le)

private lemma norm_iteratedFDeriv_exp_neg_le_of_approx_log {d k : ℕ} {A : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {Ψ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΨ_cd : ContDiffOn ℝ k Ψ U) (hΨ_pos : ∀ x ∈ U, 0 < Ψ x) (hΨ_le_one : ∀ x ∈ U, Ψ x ≤ 1)
    (hlog_bound : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j (Real.log ∘ Ψ) x‖ ≤ A / Ψ x ^ j)
    (hψ_an : AnalyticOnNhd ℝ ψ U)
    (hψ_approx : ∀ x ∈ U, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j ψ x -
        iteratedFDeriv ℝ j (fun y ↦ -((k + 1 : ℝ) * Real.log (Ψ y))) x‖ < 1)
    {B : ℕ → ℝ} (hB0 : Real.exp 1 ≤ B 0) (hB_nn : ∀ m, 0 ≤ B m) (hB_mono : Monotone B)
    (hB_step : ∀ m,
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B m * (1 + (k + 1 : ℝ) * A) ≤ B (m + 1)) :
    ∀ m ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (fun y ↦ Real.exp (-ψ y)) x‖ ≤
      B m * Ψ x ^ (k + 1 - m) := by
  let C' : ℝ := 1 + (k + 1 : ℝ) * A
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -((k + 1 : ℝ) * Real.log (Ψ x))
  let e : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-ψ x)
  have hφ_cd : ContDiffOn ℝ k φ U :=
    (contDiffOn_const.mul fun x hx ↦
      (Real.contDiffAt_log.mpr (hΨ_pos x hx).ne').comp_contDiffWithinAt x (hΨ_cd x hx)).neg
  have he_an : AnalyticOnNhd ℝ e U := fun x hx ↦ (hψ_an x hx).neg.rexp'
  have hψ_cdU : ContDiffOn ℝ k ψ U :=
    ((hψ_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn) : ContDiffOn ℝ ⊤ ψ U).of_le
      (by exact_mod_cast le_top)
  have he_cdU : ContDiffOn ℝ k e U :=
    ((he_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn) : ContDiffOn ℝ ⊤ e U).of_le
      (by exact_mod_cast le_top)
  have hψ_der (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j ψ x‖ ≤ C' / Ψ x ^ j := by
    have hφ_eq : φ = (-(k + 1 : ℝ)) • (Real.log ∘ Ψ) := by
      funext y; simp only [φ, Pi.smul_apply, smul_eq_mul, Function.comp_apply]; ring
    have hφ_norm : ‖iteratedFDeriv ℝ j φ x‖ ≤ (k + 1 : ℝ) * (A / Ψ x ^ j) := by
      rw [hφ_eq, iteratedFDeriv_const_smul_apply
        ((Real.contDiffAt_log.mpr (hΨ_pos x hx).ne').comp x
          ((hΨ_cd.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjk))),
        norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]
      exact mul_le_mul_of_nonneg_left (hlog_bound x hx j hj1 hjk) (by positivity)
    have hone : 1 ≤ 1 / Ψ x ^ j :=
      (one_le_div (pow_pos (hΨ_pos x hx) j)).mpr (pow_le_one₀ (hΨ_pos x hx).le (hΨ_le_one x hx))
    have htri : ‖iteratedFDeriv ℝ j ψ x‖ ≤
        ‖iteratedFDeriv ℝ j ψ x - iteratedFDeriv ℝ j φ x‖ + ‖iteratedFDeriv ℝ j φ x‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (iteratedFDeriv ℝ j ψ x - iteratedFDeriv ℝ j φ x) (iteratedFDeriv ℝ j φ x)
    calc ‖iteratedFDeriv ℝ j ψ x‖
        ≤ 1 + (k + 1 : ℝ) * (A / Ψ x ^ j) :=
          htri.trans (add_le_add (hψ_approx x hx j hjk).le hφ_norm)
      _ ≤ 1 / Ψ x ^ j + (k + 1 : ℝ) * (A / Ψ x ^ j) := add_le_add hone le_rfl
      _ = C' / Ψ x ^ j := by simp only [C']; ring
  have he_base (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U) :
      e x ≤ Real.exp 1 * Ψ x ^ (k + 1) := by
    have h0 := hψ_approx x hx 0 (Nat.zero_le k)
    have hcd_ψ : ContDiffAt ℝ 0 ψ x := (hψ_an x hx).contDiffAt.of_le (by exact_mod_cast le_top)
    have hcd_φ : ContDiffAt ℝ 0 φ x := (hφ_cd.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    rw [← iteratedFDeriv_sub_apply hcd_ψ hcd_φ, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      Pi.sub_apply] at h0
    have hle : -ψ x ≤ 1 - φ x := by linarith [(abs_le.mp h0.le).1]
    calc e x ≤ Real.exp (1 - φ x) := Real.exp_le_exp.mpr hle
      _ = Real.exp 1 * Real.exp (((k + 1 : ℕ) : ℝ) * Real.log (Ψ x)) := by
          rw [sub_eq_add_neg, Real.exp_add]; simp [φ]
      _ = Real.exp 1 * Ψ x ^ (k + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (hΨ_pos x hx)]; ring_nf
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm x hx
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (he_base x hx).trans
        (mul_le_mul_of_nonneg_right hB0 (pow_nonneg (hΨ_pos x hx).le _))
    | succ m =>
      have hfderiv_e : fderiv ℝ e =ᶠ[𝓝 x] fun y ↦ (-e y) • fderiv ℝ ψ y := by
        filter_upwards [hU.mem_nhds hx] with y hy
        have hd : HasFDerivAt (Real.exp ∘ fun z ↦ -ψ z)
            (Real.exp (-ψ y) • (-fderiv ℝ ψ y)) y :=
          (Real.hasDerivAt_exp (-ψ y)).comp_hasFDerivAt y
            (hψ_an y hy).differentiableAt.hasFDerivAt.neg
        change fderiv ℝ (Real.exp ∘ fun z ↦ -ψ z) y = (-e y) • fderiv ℝ ψ y
        rw [hd.fderiv, smul_neg, neg_smul]
      rw [← norm_iteratedFDeriv_fderiv, (hfderiv_e.iteratedFDeriv ℝ m).eq_of_nhds]
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hle := norm_iteratedFDerivWithin_smul_le (s := U)
        (he_cdU.neg.of_le (by exact_mod_cast hm_le))
        (hψ_cdU.fderiv_of_isOpen hU (by exact_mod_cast hm))
        hU.uniqueDiffOn hx (n := m) le_rfl
      rw [iteratedFDerivWithin_of_isOpen m hU hx] at hle
      refine hle.trans ?_
      have hterm (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
          (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ -e y) U x‖ *
            ‖iteratedFDerivWithin ℝ (m - i) (fderiv ℝ ψ) U x‖ ≤
          (m.choose i : ℝ) * B m * C' * Ψ x ^ (k + 1 - (m + 1)) := by
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedFDerivWithin_of_isOpen i hU hx,
          iteratedFDerivWithin_of_isOpen (m - i) hU hx,
          show (fun y ↦ -e y) = -e from rfl, iteratedFDeriv_neg_apply, norm_neg]
        have he_i : ‖iteratedFDeriv ℝ i e x‖ ≤ B m * Ψ x ^ (k + 1 - i) :=
          (ih i (Nat.lt_succ_of_le hi_le) (hi_le.trans hm_le) x hx).trans
            (mul_le_mul_of_nonneg_right (hB_mono hi_le) (pow_nonneg (hΨ_pos x hx).le _))
        have hψ_j : ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ ψ) x‖ ≤ C' / Ψ x ^ (m - i + 1) := by
          rw [norm_iteratedFDeriv_fderiv]
          exact hψ_der x hx (m - i + 1) (Nat.succ_pos _) (by omega)
        have hpow : Ψ x ^ (k + 1 - i) * (1 / Ψ x ^ (m - i + 1)) = Ψ x ^ (k + 1 - (m + 1)) := by
          have hne : Ψ x ≠ 0 := (hΨ_pos x hx).ne'
          rw [show k + 1 - i = (k + 1 - (m + 1)) + (m - i + 1) by omega, pow_add]
          field_simp [hne]
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i e x‖ *
              ‖iteratedFDeriv ℝ (m - i) (fderiv ℝ ψ) x‖
            ≤ (m.choose i : ℝ) * (B m * Ψ x ^ (k + 1 - i)) * (C' / Ψ x ^ (m - i + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he_i (Nat.cast_nonneg _)) hψ_j
                (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (hB_nn m) (pow_nonneg (hΨ_pos x hx).le _)))
          _ = (m.choose i : ℝ) * B m * C' * Ψ x ^ (k + 1 - (m + 1)) := by
              rw [← hpow]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB_step m) (pow_nonneg (hΨ_pos x hx).le _)

private lemma norm_iteratedFDeriv_mul_exp_neg_sub_lt {d k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f Ψ ψ q : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : U → ℝ} {Bk M : ℝ} (hf : ContDiffOn ℝ k f U) (hBk_nn : 0 ≤ Bk) (hM_pos : 0 < M)
    (hM_gt : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bk < M)
    (hΨ_pos : ∀ x ∈ U, 0 < Ψ x) (hΨ_le_one : ∀ x ∈ U, Ψ x ≤ 1)
    (hΨ_le_eps : ∀ x (hx : x ∈ U), Ψ x ≤ ε ⟨x, hx⟩ / M)
    (hψ_an : AnalyticOnNhd ℝ ψ U) (hq_an : AnalyticOnNhd ℝ q U)
    (hq_approx : ∀ x ∈ U, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j q x - iteratedFDeriv ℝ j (fun y ↦ f y * Real.exp (ψ y)) x‖ < 1)
    (he_der : ∀ m ≤ k, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (fun y ↦ Real.exp (-ψ y)) x‖ ≤ Bk * Ψ x ^ (k + 1 - m))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {j : ℕ} (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j (fun y ↦ q y * Real.exp (-ψ y)) x - iteratedFDeriv ℝ j f x‖ <
      ε ⟨x, hx⟩ := by
  let e : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-ψ y)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y * Real.exp (ψ y)
  have he_an : AnalyticOnNhd ℝ e U := fun y hy ↦ (hψ_an y hy).neg.rexp'
  have hψ_cdU : ContDiffOn ℝ k ψ U :=
    ((hψ_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn) : ContDiffOn ℝ ⊤ ψ U).of_le
      (by exact_mod_cast le_top)
  have he_cdU : ContDiffOn ℝ k e U :=
    ((he_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn) : ContDiffOn ℝ ⊤ e U).of_le
      (by exact_mod_cast le_top)
  have hG_cd : ContDiffOn ℝ k G U := hf.mul (Real.contDiff_exp.comp_contDiffOn hψ_cdU)
  have heq : (fun y ↦ q y * e y - f y) =ᶠ[𝓝 x] fun y ↦ (q y - G y) * e y := by
    filter_upwards with y; simp only [G, e]
    rw [sub_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hsub : iteratedFDeriv ℝ j (fun y ↦ q y * e y) x - iteratedFDeriv ℝ j f x =
      iteratedFDeriv ℝ j (fun y ↦ q y * e y - f y) x :=
    (iteratedFDeriv_sub_apply
      (((hq_an x hx).mul (he_an x hx)).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj))).symm
  rw [hsub, (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hcd_diff : ContDiffOn ℝ j (fun y ↦ q y - G y) U :=
    (((hq_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn : ContDiffOn ℝ ⊤ q U).of_le
      (by exact_mod_cast le_top)).sub hG_cd).of_le (by exact_mod_cast hj)
  have hmul_le := norm_iteratedFDerivWithin_mul_le hcd_diff (he_cdU.of_le (by exact_mod_cast hj))
    hU.uniqueDiffOn hx (n := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hmul_le
  refine hmul_le.trans_lt ?_
  have hsum_le : ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ q y - G y) U x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) e U x‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bk) * Ψ x := by
    have hterm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ q y - G y) U x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) e U x‖ ≤
        (k.choose i : ℝ) * Bk * Ψ x := by
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx]
      have hqG : ‖iteratedFDeriv ℝ i (fun y ↦ q y - G y) x‖ ≤ 1 := by
        change ‖iteratedFDeriv ℝ i (q - G) x‖ ≤ 1
        rw [iteratedFDeriv_sub_apply
          ((hq_an x hx).contDiffAt.of_le (by exact_mod_cast le_top))
          ((hG_cd.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hi_le.trans hj))]
        exact (hq_approx x hx i (hi_le.trans hj)).le
      have he_ji : ‖iteratedFDeriv ℝ (j - i) e x‖ ≤ Bk * Ψ x := by
        have hpow_le : Ψ x ^ (k + 1 - (j - i)) ≤ Ψ x ^ 1 :=
          pow_le_pow_of_le_one (hΨ_pos x hx).le (hΨ_le_one x hx) (by omega)
        rw [pow_one] at hpow_le
        exact (he_der (j - i) (by omega) x hx).trans
          (mul_le_mul_of_nonneg_left hpow_le hBk_nn)
      have hch : (j.choose i : ℝ) ≤ (k.choose i : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose i hj)
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ q y - G y) x‖ *
            ‖iteratedFDeriv ℝ (j - i) e x‖
          ≤ (k.choose i : ℝ) * 1 * (Bk * Ψ x) := by gcongr
        _ = (k.choose i : ℝ) * Bk * Ψ x := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj))
        fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hBk_nn)
      (hΨ_pos x hx).le
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ q y - G y) U x‖ *
          ‖iteratedFDerivWithin ℝ (j - i) e U x‖
      ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bk) * Ψ x := hsum_le
    _ < M * Ψ x := mul_lt_mul_of_pos_right hM_gt (hΨ_pos x hx)
    _ ≤ M * (ε ⟨x, hx⟩ / M) := mul_le_mul_of_nonneg_left (hΨ_le_eps x hx) hM_pos.le
    _ = ε ⟨x, hx⟩ := mul_div_cancel₀ _ hM_pos.ne'

private theorem exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_euclidean {d k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ k f U) {ε : U → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x : U, 0 < ε x) :
    ∃ h : EuclideanSpace ℝ (Fin d) → ℝ, AnalyticOnNhd ℝ h U ∧
      ∀ x (hx : x ∈ U), ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j f x‖ < ε ⟨x, hx⟩ := by
  classical
  obtain ⟨A, -, hA_bound⟩ := exists_norm_iteratedFDeriv_log_comp_le d k
  let C' : ℝ := 1 + (k + 1 : ℝ) * A
  let B : ℕ → ℝ := Nat.rec (Real.exp 1)
    fun m b ↦ max b (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * b * C')
  have hB_nn (m : ℕ) : 0 ≤ B m := by
    induction m with | zero => exact (Real.exp_pos 1).le | succ _ ih => exact le_max_of_le_left ih
  have hB_mono : Monotone B := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  let M : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B k + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nn k)) one_pos
  obtain ⟨Ψ, hΨ_cd, hΨ_le, hΨ_der⟩ :=
    exists_contDiffOn_pos_le_norm_iteratedFDeriv_le_one hU
      ((hε_cont.div_const M).min continuous_const)
      (fun x ↦ lt_min (div_pos (hε_pos x) hM_pos) one_pos)
  have hΨ_pos (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U) : 0 < Ψ x := (hΨ_le x hx).1
  have hΨ_le_one (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U) : Ψ x ≤ 1 :=
    (hΨ_le x hx).2.trans (min_le_right _ _)
  have hΨ_le_eps (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ U) : Ψ x ≤ ε ⟨x, hx⟩ / M :=
    (hΨ_le x hx).2.trans (min_le_left _ _)
  have hφ_cd : ContDiffOn ℝ k (fun x ↦ -((k + 1 : ℝ) * Real.log (Ψ x))) U :=
    (contDiffOn_const.mul fun x hx ↦
      (Real.contDiffAt_log.mpr (hΨ_pos x hx).ne').comp_contDiffWithinAt x (hΨ_cd x hx)).neg
  obtain ⟨ψ, hψ_an, hψ_approx⟩ :=
    exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_const hU hφ_cd zero_lt_one
  have he_der : ∀ m ≤ k, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (fun y ↦ Real.exp (-ψ y)) x‖ ≤ B k * Ψ x ^ (k + 1 - m) := by
    have hraw := norm_iteratedFDeriv_exp_neg_le_of_approx_log hU hΨ_cd hΨ_pos hΨ_le_one
      (fun x hx j hj1 hjk ↦ hA_bound j hj1 hjk Ψ x (hΨ_pos x hx) (hΨ_le_one x hx)
        ((hΨ_cd.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hjk))
        (fun i hi1 hij ↦ hΨ_der x hx i hi1 (hij.trans hjk)))
      hψ_an hψ_approx le_rfl hB_nn hB_mono (fun _ ↦ le_max_right _ _)
    exact fun m hm x hx ↦ (hraw m hm x hx).trans
      (mul_le_mul_of_nonneg_right (hB_mono hm) (pow_nonneg (hΨ_pos x hx).le _))
  have hψ_cdU : ContDiffOn ℝ k ψ U :=
    ((hψ_an.contDiffOn (𝕜 := ℝ) hU.uniqueDiffOn) : ContDiffOn ℝ ⊤ ψ U).of_le
      (by exact_mod_cast le_top)
  have hG_cd : ContDiffOn ℝ k (fun x ↦ f x * Real.exp (ψ x)) U :=
    hf.mul (Real.contDiff_exp.comp_contDiffOn hψ_cdU)
  obtain ⟨q, hq_an, hq_approx⟩ :=
    exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_const hU hG_cd zero_lt_one
  refine ⟨fun x ↦ q x * Real.exp (-ψ x), fun x hx ↦ (hq_an x hx).mul (hψ_an x hx).neg.rexp',
    fun x hx j hj ↦ ?_⟩
  exact norm_iteratedFDeriv_mul_exp_neg_sub_lt hU hf (hB_nn k) hM_pos (by simp [M])
    hΨ_pos hΨ_le_one hΨ_le_eps hψ_an hq_an hq_approx he_der hx hj

/-! ### Step 4: Public API on normed spaces `E, F`, `Fin d → ℝ`, and strong Whitney density -/

/-- **Whitney–Grauert `C^k` real-analytic approximation on open sets in finite-dimensional real
normed spaces.** Every `C^k` map `f : E → F` on an open subset `U ⊆ E` between finite-dimensional
real normed spaces can be approximated through derivative order `k` by a map `h : E → F` that is
real-analytic on `U`, within any positive continuous tolerance `ε : U → ℝ`. -/
theorem _root_.ContDiffOn.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_normed
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ k f U)
    {ε : U → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x : U, 0 < ε x) :
    ∃ h : E → F, AnalyticOnNhd ℝ h U ∧
      ∀ x (hx : x ∈ U), ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j f x‖ < ε ⟨x, hx⟩ := by
  classical
  let dE := Module.finrank ℝ E
  let mF := Module.finrank ℝ F
  let eE : EuclideanSpace ℝ (Fin dE) ≃L[ℝ] E :=
    (EuclideanSpace.equiv (Fin dE) ℝ).trans (Module.finBasis ℝ E).equivFunL.symm
  let eF : F ≃L[ℝ] (Fin mF → ℝ) := (Module.finBasis ℝ F).equivFunL
  rcases Nat.eq_zero_or_pos mF with hm0 | hm_pos
  · have : Subsingleton F := Module.finrank_zero_iff.mp hm0
    refine ⟨f, fun x _ ↦ ?_, fun x hx j _ ↦ ?_⟩
    · rw [show f = fun _ ↦ (0 : F) from funext fun _ ↦ Subsingleton.elim _ _]
      exact analyticAt_const
    · rw [show iteratedFDeriv ℝ j f x = 0 by ext; exact Subsingleton.elim _ _, sub_self, norm_zero]
      exact hε_pos ⟨x, hx⟩
  · have : Nonempty (Fin mF) := ⟨⟨0, hm_pos⟩⟩
    let U' : Set (EuclideanSpace ℝ (Fin dE)) := eE ⁻¹' U
    have hU' : IsOpen U' := hU.preimage eE.continuous
    let C_E : ℝ := max (1 : ℝ) (‖(eE.symm : E →L[ℝ] EuclideanSpace ℝ (Fin dE))‖ ^ k)
    have hCE_pos : 0 < C_E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let C_F : ℝ := ‖(eF.symm : (Fin mF → ℝ) →L[ℝ] F)‖ + 1
    have hCF_pos : 0 < C_F := by positivity
    let D : ℝ := C_E * C_F * (mF : ℝ)
    have hD_pos : 0 < D := mul_pos (mul_pos hCE_pos hCF_pos) (by exact_mod_cast hm_pos)
    let ε' : U' → ℝ := fun y ↦ ε ⟨eE y.1, y.2⟩ / D
    have hε'_cont : Continuous ε' :=
      (hε_cont.comp ((eE.continuous.comp continuous_subtype_val).subtype_mk _)).div_const D
    have hε'_pos (y : U') : 0 < ε' y := div_pos (hε_pos ⟨eE y.1, y.2⟩) hD_pos
    have hfi_cd (i : Fin mF) : ContDiffOn ℝ k (fun z ↦ eF (f (eE z)) i) U' := by
      have h1 : ContDiff ℝ k (fun w : F ↦ eF w i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mF ↦ ℝ) i).comp
          (eF : F →L[ℝ] Fin mF → ℝ)).contDiff
      exact (h1.comp_contDiffOn hf).comp eE.contDiff.contDiffOn fun _ hy ↦ hy
    choose hcoord_fn hcoord_an hcoord_approx using fun i ↦
      exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_euclidean hU' (hfi_cd i) hε'_cont hε'_pos
    let h : E → F := fun x ↦ eF.symm (fun i ↦ hcoord_fn i (eE.symm x))
    have hh_an_at {x : E} (hx : x ∈ U) : AnalyticAt ℝ h x :=
      (eF.symm.analyticAt _).comp (AnalyticAt.pi fun i ↦
        (hcoord_an i (eE.symm x) (by simpa [U'] using hx)).comp (eE.symm.analyticAt x))
    refine ⟨h, fun x hx ↦ hh_an_at hx, fun x hx j hj ↦ ?_⟩
    have hmem : eE.symm x ∈ U' := by simpa [U'] using hx
    have hh_cd : ContDiffAt ℝ j h x :=
      (hh_an_at hx).contDiffAt.of_le (by exact_mod_cast le_top)
    have hf_cd : ContDiffAt ℝ j f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj)
    rw [← iteratedFDeriv_sub_apply hh_cd hf_cd]
    let gvec : EuclideanSpace ℝ (Fin dE) → (Fin mF → ℝ) :=
      fun y i ↦ hcoord_fn i y - eF (f (eE y)) i
    have hcomp_eq : h - f = ((eF.symm : (Fin mF → ℝ) →L[ℝ] F) ∘ gvec) ∘ eE.symm := by
      funext z
      change eF.symm (fun i ↦ hcoord_fn i (eE.symm z)) - f z = eF.symm (gvec (eE.symm z))
      have hfz : f z = eF.symm (fun i ↦ eF (f (eE (eE.symm z))) i) := by
        simp [eE.apply_symm_apply, eF.symm_apply_apply]
      nth_rw 1 [hfz]; rw [← map_sub]; rfl
    rw [hcomp_eq]
    have hle_E := eE.symm.norm_iteratedFDeriv_comp_right_le
      ((eF.symm : (Fin mF → ℝ) →L[ℝ] F) ∘ gvec) x j
    have hpow_E : ‖(eE.symm : E →L[ℝ] EuclideanSpace ℝ (Fin dE))‖ ^ j ≤ C_E := by
      rcases le_total 1 ‖(eE.symm : E →L[ℝ] EuclideanSpace ℝ (Fin dE))‖ with h1 | h1
      · exact (pow_le_pow_right₀ h1 hj).trans (le_max_right _ _)
      · exact (pow_le_one₀ (norm_nonneg _) h1).trans (le_max_left _ _)
    have ha_cd (i : Fin mF) : ContDiffAt ℝ j (hcoord_fn i) (eE.symm x) :=
      (hcoord_an i (eE.symm x) hmem).contDiffAt.of_le (by exact_mod_cast le_top)
    have hb_cd (i : Fin mF) : ContDiffAt ℝ j (fun z ↦ eF (f (eE z)) i) (eE.symm x) :=
      ((hfi_cd i).contDiffAt (hU'.mem_nhds hmem)).of_le (by exact_mod_cast hj)
    have hgvec_cd : ContDiffAt ℝ j gvec (eE.symm x) :=
      contDiffAt_pi.mpr fun i ↦ (ha_cd i).sub (hb_cd i)
    have hgvec_norm : ‖iteratedFDeriv ℝ j gvec (eE.symm x)‖ ≤
        ∑ i : Fin mF, ‖iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun v ↦ ?_
      have hv : iteratedFDeriv ℝ j gvec (eE.symm x) v =
          fun i ↦ iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x) v := by
        ext i
        let pi_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin mF ↦ ℝ) i
        have hpi : pi_i ∘ gvec = fun y ↦ gvec y i := rfl
        rw [← hpi, pi_i.iteratedFDeriv_comp_left hgvec_cd le_rfl]; rfl
      rw [hv, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun q ↦ ‖iteratedFDeriv ℝ j (fun y ↦ gvec y q) (eE.symm x)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    have hsum_lt : ∑ i : Fin mF, ‖iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x)‖ <
        (mF : ℝ) * (ε ⟨x, hx⟩ / D) := by
      have hterm (i : Fin mF) :
          ‖iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x)‖ < ε ⟨x, hx⟩ / D := by
        have hsub_i : iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x) =
            iteratedFDeriv ℝ j (hcoord_fn i) (eE.symm x) -
              iteratedFDeriv ℝ j (fun z ↦ eF (f (eE z)) i) (eE.symm x) :=
          iteratedFDeriv_sub_apply (ha_cd i) (hb_cd i)
        rw [hsub_i]
        simpa [ε', eE.apply_symm_apply] using hcoord_approx i (eE.symm x) hmem j hj
      calc ∑ i : Fin mF, ‖iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x)‖
          < ∑ _i : Fin mF, (ε ⟨x, hx⟩ / D) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
        _ = (mF : ℝ) * (ε ⟨x, hx⟩ / D) := by simp [mF]
    have hcoord_sum_lt :
        ‖iteratedFDeriv ℝ j ((eF.symm : (Fin mF → ℝ) →L[ℝ] F) ∘ gvec) (eE.symm x)‖ <
          C_F * (mF : ℝ) * (ε ⟨x, hx⟩ / D) := by
      rw [(eF.symm : (Fin mF → ℝ) →L[ℝ] F).iteratedFDeriv_comp_left hgvec_cd le_rfl]
      calc ‖(eF.symm : (Fin mF → ℝ) →L[ℝ] F).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j gvec (eE.symm x))‖
          ≤ ‖(eF.symm : (Fin mF → ℝ) →L[ℝ] F)‖ * ‖iteratedFDeriv ℝ j gvec (eE.symm x)‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ C_F * ‖iteratedFDeriv ℝ j gvec (eE.symm x)‖ :=
            mul_le_mul_of_nonneg_right
              (by linarith [norm_nonneg (eF.symm : (Fin mF → ℝ) →L[ℝ] F)]) (norm_nonneg _)
        _ ≤ C_F * ∑ i : Fin mF, ‖iteratedFDeriv ℝ j (fun y ↦ gvec y i) (eE.symm x)‖ :=
            mul_le_mul_of_nonneg_left hgvec_norm hCF_pos.le
        _ < C_F * ((mF : ℝ) * (ε ⟨x, hx⟩ / D)) := mul_lt_mul_of_pos_left hsum_lt hCF_pos
        _ = C_F * (mF : ℝ) * (ε ⟨x, hx⟩ / D) := by ring
    calc ‖iteratedFDeriv ℝ j (((eF.symm : (Fin mF → ℝ) →L[ℝ] F) ∘ gvec) ∘ eE.symm) x‖
        ≤ C_E * ‖iteratedFDeriv ℝ j ((eF.symm : (Fin mF → ℝ) →L[ℝ] F) ∘ gvec) (eE.symm x)‖ :=
          hle_E.trans (mul_le_mul_of_nonneg_right hpow_E (norm_nonneg _))
      _ < C_E * (C_F * (mF : ℝ) * (ε ⟨x, hx⟩ / D)) := mul_lt_mul_of_pos_left hcoord_sum_lt hCE_pos
      _ = ε ⟨x, hx⟩ := by
          rw [show C_E * (C_F * (mF : ℝ) * (ε ⟨x, hx⟩ / D)) = D * (ε ⟨x, hx⟩ / D) by
            simp only [D]; ring, mul_div_cancel₀ _ hD_pos.ne']

/-- **Whitney–Grauert `C^k` real-analytic approximation on open sets in `Fin d → ℝ`.**
Every `C^k` scalar function `f` on an open set `U ⊆ Fin d → ℝ` can be approximated through
derivative order `k` by a function `h` that is real-analytic on `U`, within any positive continuous
tolerance `ε : U → ℝ`. -/
theorem _root_.ContDiffOn.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt {d k : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ k f U)
    {ε : U → ℝ} (hε_cont : Continuous ε) (hε_pos : ∀ x : U, 0 < ε x) :
    ∃ h : (Fin d → ℝ) → ℝ, AnalyticOnNhd ℝ h U ∧
      ∀ x (hx : x ∈ U), ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j f x‖ < ε ⟨x, hx⟩ :=
  hf.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_normed hU hε_cont hε_pos

open scoped TauCeti.ManifoldStrongWhitney in
/-- **Density of real-analytic maps in the strong Whitney topology.** For any open subset `U` of
a finite-dimensional real normed space `E` and any finite-dimensional real normed space `F`, the
maps whose extension by `0` is real-analytic on `U` form a dense subset of
`C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯` equipped with `ContMDiffMap.manifoldStrongWhitneyTopology`. -/
theorem dense_setOf_analyticOnNhd_manifoldStrongWhitney
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : TopologicalSpace.Opens E) :
    @Dense C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯
      ContMDiffMap.manifoldStrongWhitneyTopology
      {f | AnalyticOnNhd ℝ (Function.extend Subtype.val f 0) (U : Set E)} := by
  let _ : TopologicalSpace C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯ :=
    ContMDiffMap.manifoldStrongWhitneyTopology
  intro f
  refine (mem_closure_iff_nhds_basis
    (ContMDiffMap.hasBasis_nhds_manifoldStrongWhitney f)).mpr fun c _ ↦ ?_
  let A : c.ι → Set U := fun i ↦ (extChartAt 𝓘(ℝ, E) (c.center i)).symm ''
    (Subtype.val '' (c.compact i : Set (extChartAt 𝓘(ℝ, E) (c.center i)).target))
  have hA_closed (i : c.ι) : IsClosed (A i) :=
    (((c.compact i).isCompact.image continuous_subtype_val).image_of_continuousOn
      ((continuousOn_extChartAt_symm (c.center i)).mono
        (by rintro _ ⟨z, -, rfl⟩; exact z.2))).isClosed
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := LocallyFinite.exists_continuous_pos_lt c.locallyFinite hA_closed
    (fun _ ↦ continuousOn_const) (fun i _ _ ↦ c.tolerance_pos i)
  let fext : E → F := Function.extend Subtype.val f (fun _ ↦ 0)
  have hfext_cd : ContDiffOn ℝ c.order fext (U : Set E) :=
    ((ContMDiffMap.contMDiffOn_extend U f (fun _ ↦ 0)).contDiffOn).of_le
      (by exact_mod_cast le_top)
  obtain ⟨h, hh_an, hh_approx⟩ :=
    hfext_cd.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt_normed U.isOpen δ.continuous hδ_pos
  have hh_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h (U : Set E) :=
    (hh_an.contDiffOn (𝕜 := ℝ) U.isOpen.uniqueDiffOn).contMDiffOn
  let g : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯ :=
    ⟨fun x ↦ h x.1, hh_cd.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2⟩
  refine ⟨g, fun x hxU ↦ (hh_an x hxU).congr ?_, ?_⟩
  · filter_upwards [U.isOpen.mem_nhds hxU] with y hy
    exact (Subtype.val_injective.extend_apply (⇑g) 0 ⟨y, hy⟩).symm
  · refine ContMDiffMap.StrongCkControl.mem_ball_iff_forall_norm_sub_lt.mpr fun i m hm z hz ↦ ?_
    have hz_mem : (z : E) ∈ (U : Set E) := by
      rw [← Opens.extChartAt_opens_target (𝕜 := ℝ) U (c.center i)]; exact z.2
    let xU : U := ⟨z.1, hz_mem⟩
    have hxU_A : xU ∈ A i := by
      refine ⟨z.1, ⟨z, hz, rfl⟩, Subtype.ext ?_⟩
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq] using
        U.coe_extChartAt_symm_apply (I := 𝓘(ℝ, E)) (c.center i)
          (by simpa only [Opens.extChartAt_opens_target] using z.2)
    rw [ContMDiffMap.chartIteratedFDeriv_opens_apply U g (c.center i) m _ z,
      ContMDiffMap.chartIteratedFDeriv_opens_apply U f (c.center i) m _ z,
      ContMDiffMap.openIteratedFDerivContinuousMap_apply,
      ContMDiffMap.openIteratedFDerivContinuousMap_apply]
    have hge_eq : Function.extend Subtype.val (⇑g) (fun _ ↦ 0) =ᶠ[𝓝 z.1] h := by
      filter_upwards [U.isOpen.mem_nhds hz_mem] with y hy
      exact Subtype.val_injective.extend_apply (⇑g) (fun _ ↦ 0) ⟨y, hy⟩
    have hfe_eq : Function.extend Subtype.val (⇑f) (fun _ ↦ 0) =ᶠ[𝓝 z.1] fext := by
      filter_upwards [U.isOpen.mem_nhds hz_mem] with _ _; rfl
    have h_coe_sub : (⟨z.1, by
        change (z : E) ∈ (U : Set E)
        rw [← Opens.extChartAt_opens_target (𝕜 := ℝ) U (c.center i)]
        exact z.2⟩ : U) = xU := rfl
    rw [h_coe_sub, iteratedFDerivWithin_of_isOpen m U.isOpen hz_mem,
      iteratedFDerivWithin_of_isOpen m U.isOpen hz_mem,
      (hge_eq.iteratedFDeriv ℝ m).eq_of_nhds, (hfe_eq.iteratedFDeriv ℝ m).eq_of_nhds]
    exact (hh_approx z.1 hz_mem m hm).trans (hδ_lt i xU hxU_A)

open scoped TauCeti.ManifoldStrongWhitney in
/-- **Open dense subsets restrict to open dense subsets of real-analytic maps.** For any open set
`S` that is dense in `C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯` with the strong Whitney topology, its preimage
in the subtype of real-analytic maps (with the subspace topology) is open and dense. -/
theorem isOpen_and_dense_preimage_analyticOnNhd_manifoldStrongWhitney
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : TopologicalSpace.Opens E)
    {S : Set C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯}
    (hS_open : @IsOpen C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯
      ContMDiffMap.manifoldStrongWhitneyTopology S)
    (hS_dense : @Dense C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯
      ContMDiffMap.manifoldStrongWhitneyTopology S) :
    @IsOpen {f : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯ //
        AnalyticOnNhd ℝ (Function.extend Subtype.val f 0) (U : Set E)}
      (@TopologicalSpace.induced _ _ Subtype.val ContMDiffMap.manifoldStrongWhitneyTopology)
      (Subtype.val ⁻¹' S) ∧
      @Dense {f : C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯ //
          AnalyticOnNhd ℝ (Function.extend Subtype.val f 0) (U : Set E)}
        (@TopologicalSpace.induced _ _ Subtype.val ContMDiffMap.manifoldStrongWhitneyTopology)
        (Subtype.val ⁻¹' S) := by
  let _ : TopologicalSpace C^∞⟮𝓘(ℝ, E), U; 𝓘(ℝ, F), F⟯ :=
    ContMDiffMap.manifoldStrongWhitneyTopology
  refine ⟨hS_open.preimage continuous_subtype_val, dense_iff_inter_open.mpr fun V hV hVne ↦ ?_⟩
  rw [isOpen_induced_iff] at hV
  obtain ⟨W, hW_open, rfl⟩ := hV
  obtain ⟨⟨f, _⟩, hfW⟩ := hVne
  obtain ⟨g, hgW, hgS⟩ := hS_dense.inter_open_nonempty W hW_open ⟨f, hfW⟩
  obtain ⟨a, ⟨haW, haS⟩, ha_an⟩ :=
    (dense_setOf_analyticOnNhd_manifoldStrongWhitney (F := F) U).inter_open_nonempty
      (W ∩ S) (hW_open.inter hS_open) ⟨g, hgW, hgS⟩
  exact ⟨⟨a, ha_an⟩, haW, haS⟩

section Witnesses

/-- Active witness instantiating `ContDiffOn.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt` for
`y ↦ (y 0) ^ 2` on the open interval `{x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 1}` through order `1`. -/
theorem exists_analyticOnNhd_approx_sq_unitInterval :
    ∃ h : (Fin 1 → ℝ) → ℝ, AnalyticOnNhd ℝ h {x | 0 < x 0 ∧ x 0 < 1} ∧
      ∀ x ∈ {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < 1},
        ∀ j ≤ 1, ‖iteratedFDeriv ℝ j h x - iteratedFDeriv ℝ j (fun y ↦ (y 0) ^ 2) x‖ < 1 :=
  ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2).contDiffOn
    |>.exists_analyticOnNhd_norm_iteratedFDeriv_sub_lt
      ((isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const))
      continuous_const (fun _ ↦ one_pos)

/-- Active witness instantiating `TauCeti.dense_setOf_analyticOnNhd_manifoldStrongWhitney` on
`U = Ioo (0 : ℝ) 1` with codomain `ℝ`. -/
theorem dense_analyticOnNhd_manifoldStrongWhitney_unitInterval :
    @Dense C^∞⟮𝓘(ℝ, ℝ), (⟨Ioo 0 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ); 𝓘(ℝ, ℝ), ℝ⟯
      ContMDiffMap.manifoldStrongWhitneyTopology
      {f | AnalyticOnNhd ℝ (Function.extend Subtype.val f 0) (Ioo (0 : ℝ) 1)} :=
  dense_setOf_analyticOnNhd_manifoldStrongWhitney ⟨Ioo 0 1, isOpen_Ioo⟩

end Witnesses

end TauCeti
