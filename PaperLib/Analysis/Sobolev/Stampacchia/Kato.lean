module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Holder

/-!
# Kato's Distributional Laplacian Inequality and Tent Witness in `W^{1,2}`

For `u ∈ W^{1,2}(Ω, μ)` solving `-Δu = f` weakly on an arbitrary open subset `Ω` of a
finite-dimensional real inner product space `E` with `f ∈ L²(Ω, μ)`, this module establishes
equivalence of weak Poisson testing over `W^{1,2}_0(Ω, μ)` and `𝓓(Ω, ℝ)`, Kato's inequality in
weak-gradient form for `u⁺` and `|u|` and in distributional Laplacian form for `|u|`, weak
subharmonicity of `|u|` and `u⁺` when `u` is weakly harmonic, and the active one-dimensional
tent/sign-change witness `x ↦ x` on `(-1, 1)` demonstrating strictness (`-Δ|x| = 2 δ₀`).

## Main declarations

* `TauCeti.W1p.weakPoisson_w1p0_iff_testFunction`: equivalence of weak Poisson testing against
  `W^{1,2}_0(Ω, μ)` and compactly supported smooth test functions `𝓓(Ω, ℝ)`.
* `TauCeti.W1p.kato_inequality_gradient_posPart`, `TauCeti.W1p.kato_inequality_gradient_abs`,
  `TauCeti.W1p.kato_inequality_laplacian_abs`: Kato's inequality for `u⁺` and `|u|`.
* `TauCeti.W1p.weaklySubharmonic_abs_of_weaklyHarmonic`,
  `TauCeti.W1p.weaklySubharmonic_posPart_of_weaklyHarmonic`: weak subharmonicity of `|u|` and `u⁺`
  for weakly harmonic `u ∈ W^{1,2}(Ω, μ)`.
* `TauCeti.exists_linearUnitInterval`, `TauCeti.linearUnitInterval`,
  `TauCeti.linearUnitInterval_def`, `TauCeti.value_linearUnitInterval_ae`,
  `TauCeti.gradient_linearUnitInterval_ae`, `TauCeti.weaklyHarmonic_linearUnitInterval`,
  `TauCeti.neg_setIntegral_gradient_abs_linearUnitInterval`,
  `TauCeti.exists_nonneg_testFunction_strict_kato_linearUnitInterval`: active tent/sign-change
  witness on `(-1, 1)`.
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Kato's distributional Laplacian inequality and weak subharmonicity -/

section KatoInequality

private def katoPosApprox (ε t : ℝ) : ℝ :=
  Real.smoothTransition (t / ε)

private theorem contDiff_katoPosApprox (ε : ℝ) : ContDiff ℝ 1 (katoPosApprox ε) :=
  (Real.smoothTransition.contDiff (n := (1 : ℕ))).comp (contDiff_id.div_const ε)

private theorem deriv_katoPosApprox {ε : ℝ} (t : ℝ) :
    deriv (katoPosApprox ε) t = deriv Real.smoothTransition (t / ε) / ε := by
  have hd := (((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero)
    (t / ε)).hasDerivAt.comp t ((hasDerivAt_id' t).div_const ε)
  exact (hd.congr_deriv (by ring)).deriv

private theorem deriv_katoPosApprox_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ deriv (katoPosApprox ε) t := by
  rw [deriv_katoPosApprox]
  exact div_nonneg Real.smoothTransition.monotone.deriv_nonneg hε.le

private theorem exists_nnnorm_deriv_katoPosApprox_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ≥0, ∀ t, ‖deriv (katoPosApprox ε) t‖₊ ≤ N := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (contDiff_one_iff_deriv.mp (Real.smoothTransition.contDiff (n := (1 : ℕ)))).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨(C / ε).toNNReal, fun t ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (div_nonneg hC0 hε.le),
    deriv_katoPosApprox, norm_div, Real.norm_of_nonneg hε.le]
  refine div_le_div_of_nonneg_right ?_ hε.le
  rcases lt_or_ge (t / ε) 0 with hs0 | hs0
  · have h0 : deriv Real.smoothTransition (t / ε) = 0 :=
      (Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ))
        (Filter.Eventually.mono (Iio_mem_nhds hs0) fun _ hs ↦
          Real.smoothTransition.zero_of_nonpos hs.le)).trans
        (deriv_const _ _)
    rw [h0, norm_zero]; exact hC0
  · rcases le_or_gt (t / ε) 1 with hs1 | hs1
    · exact hC (t / ε) ⟨hs0, hs1⟩
    · have h0 : deriv Real.smoothTransition (t / ε) = 0 :=
        (Filter.EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ))
          (Filter.Eventually.mono (Ioi_mem_nhds hs1) fun _ hs ↦
            Real.smoothTransition.one_of_one_le hs.le)).trans
          (deriv_const _ _)
      rw [h0, norm_zero]; exact hC0

private theorem abs_katoPosApprox_le_one (ε t : ℝ) : |katoPosApprox ε t| ≤ 1 := by
  rw [katoPosApprox, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem tendsto_katoPosApprox_inv_nat (t : ℝ) :
    Tendsto (fun k : ℕ ↦ katoPosApprox ((k : ℝ) + 1)⁻¹ t) atTop
      (𝓝 ({s : ℝ | 0 < s}.indicator (fun _ ↦ (1 : ℝ)) t)) := by
  have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
  rcases le_or_gt t 0 with ht | ht
  · rw [indicator_of_notMem (not_lt.mpr ht)]
    exact tendsto_const_nhds.congr fun k ↦
      (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ht (by positivity))).symm
  · rw [indicator_of_mem ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv0.eventually (gt_mem_nhds ht)] with k hk
    have hpos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    exact (Real.smoothTransition.one_of_one_le ((one_le_div hpos).mpr hk.le)).symm

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- A Sobolev function `u ∈ W^{1,2}(Ω, μ)` satisfies the weak Poisson equation against all
`w ∈ W^{1,2}_0(Ω, μ)` if and only if it satisfies the weak Poisson equation against all compactly
supported smooth test functions `ψ ∈ 𝓓(Ω, ℝ)`. -/
theorem W1p.weakPoisson_w1p0_iff_testFunction (u : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    (∀ w ∈ w1p0Submodule mu Omega 2,
      -∫ x in Omega, ⟪W1p.gradient w x, W1p.gradient u x⟫_ℝ ∂mu =
        ∫ x in Omega, W1p.value w x * f x ∂mu) ↔
      ∀ ψ : 𝓓(Omega, ℝ),
        -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
          ∫ x in Omega, ψ x * f x ∂mu := by
  let A : W1p mu Omega 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (E := E)).flip.lpPairing (mu.restrict Omega) 2 2
      (W1p.gradient u)).comp W1p.gradientL
  let B : W1p mu Omega 2 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).flip.lpPairing (mu.restrict Omega) 2 2 f).comp W1p.valueL
  have hA (w : W1p mu Omega 2) :
      A w = -∫ x in Omega, ⟪W1p.gradient w x, W1p.gradient u x⟫_ℝ ∂mu := by
    simp only [A, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral, W1p.gradientL_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply, real_inner_comm]
  have hB (w : W1p mu Omega 2) : B w = ∫ x in Omega, W1p.value w x * f x ∂mu := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
      W1p.valueL_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  have htest (ψ : 𝓓(Omega, ℝ)) :
      (A (W1p.ofTestFunctionₗ mu Omega 2 ψ) = B (W1p.ofTestFunctionₗ mu Omega 2 ψ)) ↔
        (-∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
          ∫ x in Omega, ψ x * f x ∂mu) := by
    rw [hA, hB]
    have hg : ∫ x in Omega, ⟪W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) x,
        W1p.gradient u x⟫_ℝ ∂mu = ∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx]
    have hv : ∫ x in Omega, W1p.value (W1p.ofTestFunctionₗ mu Omega 2 ψ) x * f x ∂mu =
        ∫ x in Omega, ψ x * f x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := mu) 2 ψ] with x hx
      rw [W1p.value_ofTestFunctionₗ, hx]
    rw [hg, hv]
  refine ⟨fun h ψ ↦ (htest ψ).mp
      (by rw [hA, hB]; exact h _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)),
    fun h w hw ↦ ?_⟩
  rw [← hA, ← hB]
  exact w1p0Submodule_subset_of_isClosed (isClosed_eq A.continuous B.continuous)
    (fun ψ ↦ (htest ψ).mpr (h ψ)) hw

private theorem integrable_inner_gradient_testFunction (u : W1p mu Omega 2) (φ : 𝓓(Omega, ℝ)) :
    Integrable (fun x ↦ ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ) (mu.restrict Omega) :=
  memLp_one_iff_integrable.mp ((innerSL ℝ (E := E)).memLp_of_bilin 1
    (memLp_gradient_testFunction (mu := mu) 2 φ) (Lp.memLp (W1p.gradient u)))

/-- **Kato's inequality for the positive part `u⁺` in `W^{1,2}(Ω, μ)`.** If `u ∈ W^{1,2}(Ω, μ)`
satisfies `-Δu = f` weakly on `Ω` for `f ∈ L²(Ω, μ)`, then every nonnegative test function
`φ ∈ 𝓓(Ω, ℝ)` satisfies `-∫_Ω ⟪∇φ, ∇(u⁺)⟫ dμ ≥ ∫_Ω φ · 1_{u > 0} · f dμ`. -/
theorem W1p.kato_inequality_gradient_posPart (u : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (hpde : ∀ ψ : 𝓓(Omega, ℝ),
      -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
        ∫ x in Omega, ψ x * f x ∂mu)
    {φ : 𝓓(Omega, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x in Omega,
        φ x * ({y | 0 < W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) * f x ∂mu ≤
      -∫ x in Omega, ⟪∇ (φ : E → ℝ) x,
        W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top u) x⟫_ℝ ∂mu := by
  have hpde0 := (W1p.weakPoisson_w1p0_iff_testFunction u f).mpr hpde
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  set θ : ℕ → ℝ → ℝ := fun k ↦ katoPosApprox ((k : ℝ) + 1)⁻¹
  set θ₀ : ℝ → ℝ := {s : ℝ | 0 < s}.indicator (fun _ ↦ (1 : ℝ))
  have hθ_cd (k : ℕ) : ContDiff ℝ 1 (θ k) := contDiff_katoPosApprox _
  have hstep (k : ℕ) :
      ∫ x in Omega, φ x * θ k (W1p.value u x) * f x ∂mu ≤
        -∫ x in Omega, θ k (W1p.value u x) * ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu := by
    obtain ⟨N, hN⟩ := exists_nnnorm_deriv_katoPosApprox_le (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
    let wk := W1p.testFunctionSMulComp hp2 φ (hθ_cd k) hN u
    have heq := hpde0 wk (W1p.testFunctionSMulComp_mem_w1p0Submodule hp2 φ (hθ_cd k) hN u)
    have hrhs_eq : ∫ x in Omega, W1p.value wk x * f x ∂mu =
        ∫ x in Omega, φ x * θ k (W1p.value u x) * f x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_testFunctionSMulComp_ae hp2 φ (hθ_cd k) hN u] with x hx
      rw [hx]
    have hlhs_int1 : Integrable
        (fun x ↦ φ x * deriv (θ k) (W1p.value u x) * ‖W1p.gradient u x‖ ^ 2)
        (mu.restrict Omega) := by
      obtain ⟨Mφ, hMφ0, hMφ, -⟩ :=
        (φ.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
      have hgrad_int : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1
          (Lp.memLp (W1p.gradient u))
      refine hgrad_int.bdd_mul (c := Mφ * (N : ℝ))
        (φ.continuous.aestronglyMeasurable.mul
          (((contDiff_one_iff_deriv.mp (hθ_cd k)).2).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (W1p.value u)))) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (deriv _ _)]
      exact mul_le_mul (hMφ x) (by simpa [← NNReal.coe_le_coe] using hN (W1p.value u x))
        (norm_nonneg _) hMφ0
    have hlhs_int2 : Integrable
        (fun x ↦ θ k (W1p.value u x) * ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ)
        (mu.restrict Omega) :=
      (integrable_inner_gradient_testFunction u φ).bdd_mul (c := 1)
        ((hθ_cd k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.value u)))
        (Eventually.of_forall fun x ↦ by
          simpa [θ, Real.norm_eq_abs] using abs_katoPosApprox_le_one _ (W1p.value u x))
    have hlhs_eq : ∫ x in Omega, ⟪W1p.gradient wk x, W1p.gradient u x⟫_ℝ ∂mu =
        (∫ x in Omega, φ x * deriv (θ k) (W1p.value u x) * ‖W1p.gradient u x‖ ^ 2 ∂mu) +
          ∫ x in Omega, θ k (W1p.value u x) * ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu := by
      rw [← integral_add hlhs_int1 hlhs_int2]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_testFunctionSMulComp_ae hp2 φ (hθ_cd k) hN u] with x hx
      rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ ∫ x in Omega, φ x * deriv (θ k) (W1p.value u x) * ‖W1p.gradient u x‖ ^ 2 ∂mu :=
      integral_nonneg fun x ↦ mul_nonneg
        (mul_nonneg (hφ x) (deriv_katoPosApprox_nonneg (by positivity) _)) (sq_nonneg _)
    rw [hrhs_eq, hlhs_eq] at heq
    linarith
  have hlim_rhs : Tendsto (fun k ↦ ∫ x in Omega, φ x * θ k (W1p.value u x) * f x ∂mu) atTop
      (𝓝 (∫ x in Omega, φ x * θ₀ (W1p.value u x) * f x ∂mu)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x * f x‖)
      (fun k ↦ (φ.continuous.aestronglyMeasurable.mul
        ((hθ_cd k).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.value u)))).mul (Lp.aestronglyMeasurable f))
      (((memLp_testFunction (mu := mu) 2 φ).integrable_mul (Lp.memLp f)).norm)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_katoPosApprox_le_one _ _) (abs_nonneg _))
          (abs_nonneg _))
      (Eventually.of_forall fun x ↦
        ((tendsto_katoPosApprox_inv_nat (W1p.value u x)).const_mul (φ x)).mul_const (f x))
  have hlim_lhs : Tendsto
      (fun k ↦ -∫ x in Omega, θ k (W1p.value u x) * ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu)
      atTop
      (𝓝 (-∫ x in Omega, θ₀ (W1p.value u x) * ⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu)) :=
    Filter.Tendsto.neg <| tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖⟪∇ (φ : E → ℝ) x, W1p.gradient u x⟫_ℝ‖)
      (fun k ↦ ((hθ_cd k).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (W1p.value u))).mul
          ((continuous_gradient_testFunction φ).aestronglyMeasurable.inner
            (Lp.aestronglyMeasurable (W1p.gradient u))))
      (integrable_inner_gradient_testFunction u φ).norm
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (abs_katoPosApprox_le_one _ _) (norm_nonneg _))
      (Eventually.of_forall fun x ↦ (tendsto_katoPosApprox_inv_nat (W1p.value u x)).mul_const _)
  have hraw := le_of_tendsto_of_tendsto hlim_rhs hlim_lhs (Eventually.of_forall hstep)
  have hlhs : ∫ x in Omega,
        φ x * ({y | 0 < W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) * f x ∂mu =
      ∫ x in Omega, φ x * θ₀ (W1p.value u x) * f x ∂mu :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      by_cases h : 0 < W1p.value u x <;> simp [θ₀, h])
  rw [hlhs]
  refine hraw.trans_eq ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_posPart_ae hp2 u] with x hx
  rw [hx]
  by_cases h : 0 < W1p.value u x <;> simp [θ₀, h]

/-- **Kato's inequality (weak-gradient form) for `|u|` in `W^{1,2}(Ω, μ)`.** If `u ∈ W^{1,2}(Ω, μ)`
satisfies `-Δu = f` weakly on `Ω` for `f ∈ L²(Ω, μ)`, then every nonnegative test function
`φ ∈ 𝓓(Ω, ℝ)` satisfies `-∫_Ω ⟪∇φ, ∇|u|⟫ dμ ≥ ∫_Ω φ · sgn₀(u) · f dμ`. -/
theorem W1p.kato_inequality_gradient_abs (u : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (hpde : ∀ ψ : 𝓓(Omega, ℝ),
      -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
        ∫ x in Omega, ψ x * f x ∂mu)
    {φ : 𝓓(Omega, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x in Omega, φ x * realSign (W1p.value u x) * f x ∂mu ≤
      -∫ x in Omega, ⟪∇ (φ : E → ℝ) x,
        W1p.gradient (W1p.abs ENNReal.ofNat_ne_top u) x⟫_ℝ ∂mu := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hpde_neg : ∀ ψ : 𝓓(Omega, ℝ),
      -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient (-u) x⟫_ℝ ∂mu =
        ∫ x in Omega, ψ x * (-f) x ∂mu := fun ψ ↦ by
    have hg : ∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient (-u) x⟫_ℝ ∂mu =
        -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_neg u ▸ Lp.coeFn_neg (W1p.gradient u)] with x hx
      rw [hx, Pi.neg_apply, inner_neg_right]
    have hf_neg : ∫ x in Omega, ψ x * (-f) x ∂mu = -∫ x in Omega, ψ x * f x ∂mu := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg f] with x hx; rw [hx, Pi.neg_apply, mul_neg]
    rw [hg, hf_neg, neg_neg, ← neg_eq_iff_eq_neg.mp (hpde ψ)]
  have hk_pos := W1p.kato_inequality_gradient_posPart u f hpde hφ
  have hk_neg := W1p.kato_inequality_gradient_posPart (-u) (-f) hpde_neg hφ
  have hint_ind (v : W1p mu Omega 2) (g : Lp ℝ 2 (mu.restrict Omega)) :
      Integrable (fun x ↦ φ x * ({y | 0 < W1p.value v y}.indicator (fun _ ↦ (1 : ℝ)) x) * g x)
        (mu.restrict Omega) := by
    have hbase : Integrable (fun x ↦ ({y | 0 < W1p.value v y}.indicator (fun _ ↦ (1 : ℝ)) x) *
        (φ x * g x)) (mu.restrict Omega) :=
      ((memLp_testFunction (mu := mu) 2 φ).integrable_mul (Lp.memLp g)).bdd_mul (c := 1)
        ((measurable_const.indicator
          (measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value v)).measurable))
          |>.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by by_cases h : 0 < W1p.value v x <;> simp [h])
    exact hbase.congr (Eventually.of_forall fun x ↦ by ring)
  have hlhs_sum : ∫ x in Omega, φ x * realSign (W1p.value u x) * f x ∂mu =
      (∫ x in Omega, φ x * ({y | 0 < W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) * f x ∂mu) +
        ∫ x in Omega,
          φ x * ({y | 0 < W1p.value (-u) y}.indicator (fun _ ↦ (1 : ℝ)) x) * (-f) x ∂mu := by
    rw [← integral_add (hint_ind u f) (hint_ind (-u) (-f))]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_neg_ae u, Lp.coeFn_neg f] with x hv hf
    rw [hf, Pi.neg_apply]
    rcases lt_trichotomy (W1p.value u x) 0 with hlt | heq | hgt
    · have hmem : x ∈ {y | 0 < W1p.value (-u) y} := by
        rw [mem_ofPred_eq, hv, Pi.neg_apply]; exact neg_pos.mpr hlt
      rw [realSign_of_neg hlt, indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hmem]; ring
    · have hn1 : x ∉ {y | 0 < W1p.value u y} := by simp [heq]
      have hn2 : x ∉ {y | 0 < W1p.value (-u) y} := by
        rw [mem_ofPred_eq, hv, Pi.neg_apply, heq]; simp
      rw [heq, realSign_zero, indicator_of_notMem hn1, indicator_of_notMem hn2]; ring
    · have hn2 : x ∉ {y | 0 < W1p.value (-u) y} := by
        rw [mem_ofPred_eq, hv, Pi.neg_apply]; exact not_lt.mpr (neg_nonpos.mpr hgt.le)
      rw [realSign_of_pos hgt, indicator_of_mem hgt, indicator_of_notMem hn2]; ring
  have hrhs_sum : -∫ x in Omega,
        ⟪∇ (φ : E → ℝ) x, W1p.gradient (W1p.abs hp2 u) x⟫_ℝ ∂mu =
      (-∫ x in Omega, ⟪∇ (φ : E → ℝ) x, W1p.gradient (W1p.posPart hp2 u) x⟫_ℝ ∂mu) +
        (-∫ x in Omega, ⟪∇ (φ : E → ℝ) x, W1p.gradient (W1p.posPart hp2 (-u)) x⟫_ℝ ∂mu) := by
    rw [← neg_add, ← integral_add (integrable_inner_gradient_testFunction _ φ)
      (integrable_inner_gradient_testFunction _ φ)]
    congr 1
    refine integral_congr_ae ?_
    rw [W1p.abs_def, W1p.negPart_def, W1p.gradient_add]
    filter_upwards [Lp.coeFn_add (W1p.gradient (W1p.posPart hp2 u))
      (W1p.gradient (W1p.posPart hp2 (-u)))] with x hx
    rw [hx, Pi.add_apply, inner_add_right]
  rw [hlhs_sum, hrhs_sum]
  exact add_le_add hk_pos hk_neg

/-- **Kato's distributional Laplacian inequality for `|u|` in `W^{1,2}(Ω, μ)`.** If
`u ∈ W^{1,2}(Ω, μ)` satisfies `-Δu = f` weakly on `Ω` for `f ∈ L²(Ω, μ)`, then every nonnegative
test function `φ ∈ 𝓓(Ω, ℝ)` satisfies `∫_Ω Δφ · |u| dμ ≥ ∫_Ω φ · sgn₀(u) · f dμ`. -/
theorem W1p.kato_inequality_laplacian_abs (u : W1p mu Omega 2)
    (f : Lp ℝ 2 (mu.restrict Omega))
    (hpde : ∀ ψ : 𝓓(Omega, ℝ),
      -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
        ∫ x in Omega, ψ x * f x ∂mu)
    {φ : 𝓓(Omega, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x in Omega, φ x * realSign (W1p.value u x) * f x ∂mu ≤
      ∫ x in Omega, Δ (φ : E → ℝ) x * |W1p.value u x| ∂mu := by
  refine (W1p.kato_inequality_gradient_abs u f hpde hφ).trans_eq ?_
  set au := W1p.abs ENNReal.ofNat_ne_top u
  have hlap := (W1p.hasWeakFDerivOn au).integral_laplacian_smul_eq_neg_integral_inner φ
  have hout_grad : ∫ x in Omega, ⟪∇ (φ : E → ℝ) x, W1p.gradient au x⟫_ℝ ∂mu =
      ∫ x, ⟪∇ (φ : E → ℝ) x, W1p.gradient au x⟫_ℝ ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [Function.notMem_support.mp fun h ↦ hx (support_gradient_testFunction_subset φ h),
        inner_zero_left]
  have hout_lap : ∫ x in Omega, Δ (φ : E → ℝ) x * W1p.value au x ∂mu =
      ∫ x, Δ (φ : E → ℝ) x * W1p.value au x ∂mu :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (φ.tsupport_subset (tsupport_laplacian_subset (φ : E → ℝ) h))), zero_mul]
  have hcongr : ∫ x in Omega, Δ (φ : E → ℝ) x * W1p.value au x ∂mu =
      ∫ x in Omega, Δ (φ : E → ℝ) x * |W1p.value u x| ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_abs_ae ENNReal.ofNat_ne_top u] with x hx
    rw [hx]
  rw [← hcongr, hout_lap, hout_grad]
  simpa only [smul_eq_mul] using hlap.symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private lemma integral_mul_zero_Lp (g : E → ℝ) :
    ∫ x in Omega, g x * (0 : Lp ℝ 2 (mu.restrict Omega)) x ∂mu = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private lemma weakPoisson_zero_of_weaklyHarmonic (u : W1p mu Omega 2)
    (hharm : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu = 0) (ψ : 𝓓(Omega, ℝ)) :
    -∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu =
      ∫ x in Omega, ψ x * (0 : Lp ℝ 2 (mu.restrict Omega)) x ∂mu := by
  rw [hharm ψ, neg_zero, integral_mul_zero_Lp]

/-- If `u ∈ W^{1,2}(Ω, μ)` is weakly harmonic (`∫_Ω ⟪∇ψ, ∇u⟫ dμ = 0` for all `ψ ∈ 𝓓(Ω, ℝ)`), then
`|u|` is weakly subharmonic: `∫_Ω ⟪∇φ, ∇|u|⟫ dμ ≤ 0` for every nonnegative `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem W1p.weaklySubharmonic_abs_of_weaklyHarmonic (u : W1p mu Omega 2)
    (hharm : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu = 0)
    {φ : 𝓓(Omega, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x in Omega, ⟪∇ (φ : E → ℝ) x,
      W1p.gradient (W1p.abs ENNReal.ofNat_ne_top u) x⟫_ℝ ∂mu ≤ 0 := by
  have hkato := W1p.kato_inequality_gradient_abs u 0
    (weakPoisson_zero_of_weaklyHarmonic u hharm) hφ
  rw [integral_mul_zero_Lp] at hkato; linarith

/-- If `u ∈ W^{1,2}(Ω, μ)` is weakly harmonic, then `u⁺` is weakly subharmonic:
`∫_Ω ⟪∇φ, ∇(u⁺)⟫ dμ ≤ 0` for every nonnegative `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem W1p.weaklySubharmonic_posPart_of_weaklyHarmonic (u : W1p mu Omega 2)
    (hharm : ∀ ψ : 𝓓(Omega, ℝ),
      ∫ x in Omega, ⟪∇ (ψ : E → ℝ) x, W1p.gradient u x⟫_ℝ ∂mu = 0)
    {φ : 𝓓(Omega, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x in Omega, ⟪∇ (φ : E → ℝ) x,
      W1p.gradient (W1p.posPart ENNReal.ofNat_ne_top u) x⟫_ℝ ∂mu ≤ 0 := by
  have hkato := W1p.kato_inequality_gradient_posPart u 0
    (weakPoisson_zero_of_weaklyHarmonic u hharm) hφ
  rw [integral_mul_zero_Lp] at hkato; linarith

end KatoInequality

/-! ### Active sign-change / tent witness on `(-1, 1)` for Kato's inequality -/

section TentWitness

/-- Existence of a Sobolev class on `(-1, 1)` with value `x ↦ x` and weak gradient `1`. -/
theorem exists_linearUnitInterval :
    ∃ v : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2,
      ⇑(W1p.value v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (id : ℝ → ℝ) ∧
        ⇑(W1p.gradient v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩) (p := 2)
    (Metric.isBounded_Ioo (-1 : ℝ) 1) (ContinuousLinearMap.id ℝ ℝ)
  have h1 : (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) = 1 :=
    (InnerProductSpace.toDual ℝ ℝ).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply]; exact ContinuousLinearMap.ext fun x ↦ by simp
  exact ⟨v, hv, hg.mono fun _ hx ↦ hx.trans h1⟩

/-- The canonical linear coordinate `x ↦ x` in `W^{1,2}((-1, 1), volume)`. -/
def linearUnitInterval : W1p volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  exists_linearUnitInterval.choose

/-- Definitional formula for `TauCeti.linearUnitInterval`. -/
theorem linearUnitInterval_def : linearUnitInterval = exists_linearUnitInterval.choose := rfl

/-- Almost everywhere on `(-1, 1)`, the value of `linearUnitInterval` is `x ↦ x`. -/
theorem value_linearUnitInterval_ae :
    ⇑(W1p.value linearUnitInterval) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] (id : ℝ → ℝ) :=
  exists_linearUnitInterval.choose_spec.1

/-- Almost everywhere on `(-1, 1)`, the weak gradient of `linearUnitInterval` is `1`. -/
theorem gradient_linearUnitInterval_ae :
    ⇑(W1p.gradient linearUnitInterval) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
  exists_linearUnitInterval.choose_spec.2

private lemma gradient_real_eq_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    ∇ f x = deriv f x :=
  (InnerProductSpace.toDual ℝ ℝ).injective <| ContinuousLinearMap.ext fun y ↦ by
    rw [toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, (hf x).hasDerivAt.hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]

/-- The linear coordinate `linearUnitInterval` is weakly harmonic on `(-1, 1)`. -/
theorem weaklyHarmonic_linearUnitInterval (ψ : 𝓓(⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, ⟪∇ (ψ : ℝ → ℝ) x, W1p.gradient linearUnitInterval x⟫_ℝ ∂volume =
      0 := by
  have hts : tsupport (ψ : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := ψ.tsupport_subset
  have hdiff : Differentiable ℝ (ψ : ℝ → ℝ) := ψ.contDiff.differentiable (by simp)
  have hint_d : Integrable (deriv (ψ : ℝ → ℝ)) volume :=
    ((contDiff_one_iff_deriv.mp (ψ.contDiff.of_le (by simp))).2).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv
  have hcongr : ∫ x in Set.Ioo (-1 : ℝ) 1,
        ⟪∇ (ψ : ℝ → ℝ) x, W1p.gradient linearUnitInterval x⟫_ℝ ∂volume =
      ∫ x in Set.Ioo (-1 : ℝ) 1, deriv (ψ : ℝ → ℝ) x ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [gradient_linearUnitInterval_ae] with x hg
    rw [hg, gradient_real_eq_deriv hdiff x, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real, one_mul]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x) hint_d.intervalIntegrable,
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hts h).2.ne' rfl),
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hts h).1.ne rfl), sub_zero]

/-- On `(-1, 1)`, the distributional Laplacian of the tent function `|linearUnitInterval|`
evaluates to the Dirac mass `2 φ(0)` on every test function `φ ∈ 𝓓((-1, 1), ℝ)`. -/
theorem neg_setIntegral_gradient_abs_linearUnitInterval
    (φ : 𝓓(⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    -∫ x in Set.Ioo (-1 : ℝ) 1,
        ⟪∇ (φ : ℝ → ℝ) x,
          W1p.gradient (W1p.abs ENNReal.ofNat_ne_top linearUnitInterval) x⟫_ℝ ∂volume =
      2 * φ 0 := by
  have hts : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := φ.tsupport_subset
  have hdiff : Differentiable ℝ (φ : ℝ → ℝ) := φ.contDiff.differentiable (by simp)
  have hint_d : Integrable (deriv (φ : ℝ → ℝ)) volume :=
    ((contDiff_one_iff_deriv.mp (φ.contDiff.of_le (by simp))).2).integrable_of_hasCompactSupport
      φ.hasCompactSupport.deriv
  have hint_full : Integrable (fun x : ℝ ↦ realSign x * deriv (φ : ℝ → ℝ) x) volume :=
    hint_d.bdd_mul (c := 1) measurable_realSign.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_realSign_le_one x)
  have hcongr : ∫ x in Set.Ioo (-1 : ℝ) 1,
        ⟪∇ (φ : ℝ → ℝ) x,
          W1p.gradient (W1p.abs ENNReal.ofNat_ne_top linearUnitInterval) x⟫_ℝ ∂volume =
      ∫ x in Set.Ioo (-1 : ℝ) 1, realSign x * deriv (φ : ℝ → ℝ) x ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_abs_ae ENNReal.ofNat_ne_top linearUnitInterval,
      value_linearUnitInterval_ae, gradient_linearUnitInterval_ae] with x hga hv hg
    rw [hga, hv, hg, id_eq, smul_eq_mul, mul_one, gradient_real_eq_deriv hdiff x,
      real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      hint_full.intervalIntegrable hint_full.intervalIntegrable]
  have hleft : (∫ x in (-1 : ℝ)..0, realSign x * deriv (φ : ℝ → ℝ) x) =
      ∫ x in (-1 : ℝ)..0, -deriv (φ : ℝ → ℝ) x := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ by
      rw [realSign_of_neg hx.2, neg_one_mul]
  have hright : (∫ x in (0 : ℝ)..1, realSign x * deriv (φ : ℝ → ℝ) x) =
      ∫ x in (0 : ℝ)..1, deriv (φ : ℝ → ℝ) x := by
    simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hx ↦ by rw [realSign_of_pos hx.1, one_mul]
  rw [hleft, hright, intervalIntegral.integral_neg,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x) hint_d.intervalIntegrable,
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x) hint_d.intervalIntegrable,
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hts h).1.ne rfl),
    image_eq_zero_of_notMem_tsupport (fun h ↦ (hts h).2.ne' rfl)]
  ring

/-- Concrete nonnegative test function `φ ∈ 𝓓((-1, 1), ℝ)` with `0 < φ 0` witnessing strict
inequality `0 < 2 * φ 0` in Kato's inequality for the harmonic function `linearUnitInterval`. -/
theorem exists_nonneg_testFunction_strict_kato_linearUnitInterval :
    ∃ φ : 𝓓(⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      (∀ x, 0 ≤ φ x) ∧ 0 < φ 0 ∧
        0 < -∫ x in Set.Ioo (-1 : ℝ) 1,
          ⟪∇ (φ : ℝ → ℝ) x,
            W1p.gradient (W1p.abs ENNReal.ofNat_ne_top linearUnitInterval) x⟫_ℝ ∂volume := by
  have hmem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ψ, hψ, hr, h1, hc, hs⟩ := isCompact_singleton.exists_contDiff_cutoff
    isOpen_Ioo (singleton_subset_iff.mpr hmem)
  let φ : 𝓓(⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩, ℝ) := ⟨ψ, hψ, hc, hs⟩
  have hφ0 : φ 0 = 1 := interior_subset (h1 rfl)
  refine ⟨φ, fun x ↦ (hr (mem_range_self x)).1, by linarith, ?_⟩
  rw [neg_setIntegral_gradient_abs_linearUnitInterval φ, hφ0]
  norm_num

end TentWitness

end TauCeti

end
