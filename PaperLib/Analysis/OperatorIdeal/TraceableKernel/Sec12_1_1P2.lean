/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P2.StrongConvergence
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P2.KernelIsometry
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P2.Smoothening
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P2.IndicatorApprox
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P2.Volterra

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.Schatten
import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Traceable Integral Kernels, Diagonal Trace Localization, and Basis Approximations

This module assembles the kernel-based localization and approximation theory along the global
diagonal for trace-class and locally trace-class integral operators on $L^2$-spaces:

1. **Extension of the diagonal trace identity from $C_c(G, [0, 1])$ to $L^\infty(G, \lambda)$**:
   Left multiplication by $L^\infty$-convergent symbols (e.g. simple functions) or compactly
   exhausted indicators acts continuously on Schatten ideals $\mathcal{S}_p(L^2(G, \lambda))$
   ($1 \le p < \infty$, in particular $p = 1, 2$). Consequently, for a trace-class operator $T$ on
   $L^2(G, \lambda; \mathbb{C})$ and an integrable diagonal function $d \in L^1(G, \lambda;
   \mathbb{C})$ satisfying $\int_G \rho(x)\,d(x)\,d\lambda(x) = \mathrm{tr}(M_\rho \circ T)$ for
   every $[0, 1]$-valued compactly supported continuous function $\rho$, the identity extends
   sequentially to indicators of finite-measure subsets, via compact exhaustions to general
   measurable indicators, and by density and continuity to all $\rho \in L^\infty(G, \lambda;
   \mathbb{C})$ (including $\rho = 1$, yielding $\int_G d\,d\lambda = \mathrm{tr}(T)$). A
   localized variant applies when only a truncated operator $M_{\mathbf{1}_K} \circ T$ is
   trace-class.
2. **Trace-class convergence and weak $L^1$ convergence of diagonal kernels**:
   Hilbert–Schmidt convergence of integral operators $T_m \to T$ is equivalent to $L^2(G \times G)$
   convergence of their kernels $K_m \to K$. In particular, trace-class convergence $T_m \to T$
   implies $K_m \to K$ (and $\tilde{k}_m \to \tilde{k}$ for any a.e.-equal smoothened
   representatives) in $L^2(G \times G)$, ideal convergence $M_\rho \circ T_m \to M_\rho \circ T$
   in $\mathcal{S}_1$ and $\mathcal{S}_2$, and weak $L^1(G, \lambda)$ convergence of any diagonal
   functions $d_m \to d$ satisfying the $L^\infty$ trace identity.
3. **Schauder basis projections $P_N$ and finite-rank kernel approximation**:
   Given sequences $(\varphi_m, \theta_m)$ in $L^2(G, \lambda; \mathbb{C})$ whose finite-rank basis
   projectors $P_N u = \sum_{m=0}^N \langle \theta_m, u \rangle\,\varphi_m$ converge strongly to
   $\mathrm{Id}$, the operators $T_N = P_N \circ T$ converge to $T$ in every Schatten ideal
   $\mathcal{S}_p$ ($1 \le p < \infty$, in particular $\mathcal{S}_1$ and $\mathcal{S}_2$), their
   finite-rank kernels $k_N$ converge to the kernel of $T$ in $L^2(G \times G)$, their diagonals
   $k_N(x, x)$ converge weakly in $L^1(G, \lambda)$ to $d$, and the group-smoothened diagonal of
   separable finite-rank kernels and `basisProjectorKernel` factorizes term-by-term.
4. **Lebesgue set, smoothening strict inclusion, closed modulus-shell truncation, and witnesses**:
   Packages the Vitali–Lebesgue set null-complement, measurability, and continuity-point inclusion
   properties together with the strict inclusion $L_\phi \subsetneq \mathrm{Dom}(\tilde{\phi})$ via
   the Heaviside function; proves quantitative cutoff trace difference bounds and asymptotic
   diagonal trace convergence for growing measurable sets and closed modulus shells
   `MeasureTheory.modShell` (compact whenever `mod` is proper into `(0, ∞)`, without requiring $T$
   itself to be globally trace-class); and exhibits both a nonzero continuous Gaussian rank-one
   trace-class kernel witness on $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$ with proper
   modulus $\exp$ and Brislawn's non-trace-class Volterra counterexample.

## Main declarations

- `MeasureTheory.tendsto_gauge_schatten_multiplicationOperator_comp_of_tendsto`,
  `MeasureTheory.tendsto_gauge_schatten_multiplicationOperator_compactExhaustion_comp`:
  Schatten-ideal continuity of left multiplication by $L^\infty$-convergent symbols and compactly
  exhausted indicators.
- `MeasureTheory.integral_indicator_mul_eq_operatorTrace_of_measure_lt_top`,
  `MeasureTheory.integral_indicator_mul_eq_operatorTrace`,
  `MeasureTheory.integral_mul_eq_operatorTrace_of_mem_traceClass`,
  `MeasureTheory.integral_eq_operatorTrace_of_mem_traceClass`,
  `MeasureTheory.integral_mul_eq_operatorTrace_of_cutoff_mem_traceClass`:
  extension of the diagonal trace identity from $C_c(G, [0, 1])$ to finite-measure indicators,
  general measurable indicators, all $\rho \in L^\infty(G, \lambda; \mathbb{C})$, $\rho = 1$, and
  locally trace-class truncations.
- `MeasureTheory.tendsto_hilbertSchmidtNorm_sub_iff_tendsto_kernel`,
  `MeasureTheory.tendsto_kernel_of_tendsto_nuclearENorm`,
  `MeasureTheory.tendsto_eLpNorm_smoothened_kernel_of_tendsto_nuclearENorm`,
  `MeasureTheory.tendsto_multiplicationOperator_comp_nuclearENorm`,
  `MeasureTheory.tendsto_multiplicationOperator_comp_hilbertSchmidtNorm`,
  `MeasureTheory.tendsto_integral_mul_of_tendsto_nuclearENorm`:
  Hilbert–Schmidt kernel convergence equivalence, trace-class to $L^2$ kernel and smoothened-kernel
  convergence, ideal convergence under $M_\rho$, and weak $L^1$ diagonal convergence.
- `MeasureTheory.tendsto_gauge_schatten_basisProjector_comp`,
  `MeasureTheory.tendsto_nuclearENorm_basisProjector_comp`,
  `MeasureTheory.tendsto_hilbertSchmidtNorm_basisProjector_comp`,
  `MeasureTheory.tendsto_basisProjectorKernel_of_isHilbertSchmidt`,
  `MeasureTheory.tendsto_integral_mul_basisProjectorDiag`,
  `MeasureTheory.groupSmoothening_basisProjectorKernel_diag`,
  `MeasureTheory.groupSmoothening_basisProjectorKernel`:
  finite-rank Schauder basis projector convergence in $\mathcal{S}_p$, kernel $L^2$ convergence,
  weak $L^1$ diagonal convergence, and group-smoothened diagonal identities.
- `MeasureTheory.vitaliLebesgueSet_null_compl_and_continuous_subset`,
  `MeasureTheory.exists_locallyIntegrable_vitaliLebesgueSet_ssubset_vitaliSmootheningDomain`:
  Vitali–Lebesgue set properties and strict inclusion in the smoothening domain.
- `MeasureTheory.norm_operatorTrace_cutoff_sub_indicator_le`,
  `MeasureTheory.tendsto_operatorTrace_cutoff_and_indicator`,
  `MeasureTheory.tendsto_operatorTrace_modShell_cutoff`:
  quantitative cutoff error bound and asymptotic diagonal trace limits for growing measurable sets
  and closed modulus shells.
- `MeasureTheory.GaussianRankOne.weight`, `MeasureTheory.GaussianRankOne.weightLp`,
  `MeasureTheory.GaussianRankOne.op`,
  `MeasureTheory.exists_nontrivial_traceClass_diagonal_witness`,
  `MeasureTheory.exists_hilbertSchmidt_integrableDiag_notMem_traceClass`:
  non-vacuous intended-domain witness on $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$ with
  proper exponential modulus and Brislawn's non-trace-class Volterra counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal

namespace MeasureTheory

/-! ### Part (2): Multiplication continuity and extension of the diagonal trace identity -/

section MultiplicationIdealConvergence

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- **Schatten-ideal continuity under $L^\infty$ symbol convergence.** If $\rho_i \to \rho_0$ in
$L^\infty(G, \mu; \mathbb{C})$ (for instance, along a sequence of complex simple functions) and
$T \in \mathcal{S}_p(L^2(G, \mu; \mathbb{C}))$ ($1 \le p < \infty$), then
$M_{\rho_i} \circ T \to M_{\rho_0} \circ T$ in the Schatten-$p$ gauge. -/
theorem tendsto_gauge_schatten_multiplicationOperator_comp_of_tendsto
    {ι : Type*} {l : Filter ι} {p : ℝ} {hp : 1 ≤ p}
    {ρ : ι → Lp ℂ ∞ μ} {ρ₀ : Lp ℂ ∞ μ} (hρ : Tendsto ρ l (𝓝 ρ₀))
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule) :
    Tendsto (fun i ↦
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
          (Lp.multiplicationOperator (ρ i) ∘L T - Lp.multiplicationOperator ρ₀ ∘L T))
      l (𝓝 0) := by
  have hT_ne : (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T ≠ ∞ := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply] at hT
    exact hT.ne
  have hnorm : Tendsto (fun i ↦ ‖ρ i - ρ₀‖ₑ) l (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.1 hρ
    simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  have hmul : Tendsto
      (fun i ↦ ‖ρ i - ρ₀‖ₑ * (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T) l (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hnorm (Or.inr hT_ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hsub : Lp.multiplicationOperator (E := ℂ) (ρ i) - Lp.multiplicationOperator (E := ℂ) ρ₀ =
      Lp.multiplicationOperator (E := ℂ) (ρ i - ρ₀) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Lp.multiplicationOperator_add]
    have hneg : Lp.multiplicationOperator (E := ℂ) (-ρ₀) =
        -Lp.multiplicationOperator (E := ℂ) ρ₀ := by
      rw [← neg_one_smul ℂ ρ₀, Lp.multiplicationOperator_smul, neg_one_smul]
    rw [hneg]
  rw [← ContinuousLinearMap.sub_comp, hsub]
  refine (TauCeti.OperatorIdealFamily.gauge_schatten_comp_left_le hp _ T).trans ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Lp.norm_multiplicationOperator_le (E := ℂ) (ρ i - ρ₀))

/-- **Schatten-ideal convergence along compact exhaustions.** Given a compact exhaustion $K$ of a
Hausdorff Borel space $G$, a measurable set $E \subseteq G$, and
$T \in \mathcal{S}_p(L^2(G, \mu; \mathbb{C}))$ ($1 \le p < \infty$), the truncated operators
$M_{\mathbf{1}_{E \cap K_n}} \circ T$ converge to $M_{\mathbf{1}_E} \circ T$ in $\mathcal{S}_p$. -/
theorem tendsto_gauge_schatten_multiplicationOperator_compactExhaustion_comp
    [TopologicalSpace G] [T2Space G] [BorelSpace G] {p : ℝ} {hp : 1 ≤ p}
    (K : CompactExhaustion G) {E : Set G} (hE : MeasurableSet E)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule) :
    Tendsto (fun n ↦
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge
          (Lp.multiplicationOperator
              (linftyIndicatorComplex μ (E ∩ K n) (hE.inter (K.isCompact n).measurableSet)) ∘L T -
            Lp.multiplicationOperator (linftyIndicatorComplex μ E hE) ∘L T))
      atTop (𝓝 0) := by
  have h := ContinuousLinearMap.tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply hT
    ⟨1, Eventually.of_forall fun n ↦ (Lp.norm_multiplicationOperator_le (E := ℂ) _).trans
      (norm_linftyIndicatorComplex_le μ (hE.inter (K.isCompact n).measurableSet))⟩
    (Lp.tendsto_multiplicationOperator_compactExhaustion K hE)
  simpa only [ContinuousLinearMap.sub_comp] using h

end MultiplicationIdealConvergence

private theorem integrable_coeFn_mul_of_integrable {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {d : G → ℂ} (hd : Integrable d μ) (ρ : Lp ℂ ∞ μ) :
    Integrable (fun x ↦ ρ x * d x) μ := by
  refine (hd.norm.const_mul ‖ρ‖).mono'
    ((Lp.aestronglyMeasurable ρ).mul hd.aestronglyMeasurable) ?_
  filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

section ExtensionToFiniteMeasureIndicator

variable {G : Type*} [TopologicalSpace G] [R1Space G] [WeaklyLocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.Regular]

/-- **Finite-measure indicator extension of the diagonal trace identity.** If $T$ is trace-class on
$L^2(G, \mu; \mathbb{C})$, $d \in L^1(G, \mu; \mathbb{C})$, and
$\int_G \rho(x)\,d(x)\,d\mu(x) = \mathrm{tr}(M_\rho \circ T)$ holds for every $[0, 1]$-valued
compactly supported continuous function $\rho$, then it holds for the indicator
`linftyIndicatorComplex` of every measurable subset $E \subseteq G$ of finite measure. -/
theorem integral_indicator_mul_eq_operatorTrace_of_measure_lt_top
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ} (hd : Integrable d μ)
    (hCc : ∀ (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L T).operatorTrace)
    {E : Set G} (hE : MeasurableSet E) (hμE : μ E < ∞) :
    ∫ x, (linftyIndicatorComplex μ E hE) x * d x ∂μ =
      (Lp.multiplicationOperator (linftyIndicatorComplex μ E hE) ∘L T).operatorTrace := by
  obtain ⟨f, hf_cont, hf_supp, hf01, hf_ae, -⟩ :=
    exists_seq_continuous_hasCompactSupport_tendsto_indicator (μ := μ) hE hμE
  let ρ : ℕ → Lp ℂ ∞ μ := fun n ↦
    continuousCompactSupportToLinftyC μ
      (Continuous.comp Complex.continuous_ofReal (hf_cont n))
      ((hf_supp n).comp_left Complex.ofReal_zero)
  let ρE : Lp ℂ ∞ μ := linftyIndicatorComplex μ E hE
  have hρ_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖ρ n x‖ ≤ 1 := by
    filter_upwards [coeFn_continuousCompactSupportToLinftyC (μ := μ)
      (Continuous.comp Complex.continuous_ofReal (hf_cont n))
      ((hf_supp n).comp_left Complex.ofReal_zero)] with x hx
    rw [hx, Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (hf01 n x).1]
    exact (hf01 n x).2
  have hρ_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) atTop (𝓝 (ρE x)) := by
    filter_upwards [ae_all_iff.2 fun n ↦ coeFn_continuousCompactSupportToLinftyC (μ := μ)
        (Continuous.comp Complex.continuous_ofReal (hf_cont n))
        ((hf_supp n).comp_left Complex.ofReal_zero),
      coeFn_linftyIndicatorComplex μ hE, hf_ae] with x hfn hE_ae hlim
    have hE_c : ((E.indicator (fun _ ↦ (1 : ℝ)) x : ℝ) : ℂ) = ρE x := by
      rw [hE_ae]
      by_cases hx : x ∈ E <;> simp [hx]
    have hlim_c : Tendsto (fun n ↦ ((f n x : ℝ) : ℂ)) atTop (𝓝 (ρE x)) := by
      simpa only [Function.comp_def, hE_c] using (Complex.continuous_ofReal.tendsto _).comp hlim
    exact hlim_c.congr fun n ↦ (hfn n).symm
  have h_eq (n : ℕ) :
      ∫ x, (ρ n) x * d x ∂μ = (Lp.multiplicationOperator (ρ n) ∘L T).operatorTrace := by
    have h1 : ∫ x, (ρ n) x * d x ∂μ = ∫ x, ((f n x : ℝ) : ℂ) * d x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_continuousCompactSupportToLinftyC (μ := μ)
        (Continuous.comp Complex.continuous_ofReal (hf_cont n))
        ((hf_supp n).comp_left Complex.ofReal_zero)] with x hx
      rw [hx, Function.comp_apply]
    exact h1.trans (hCc (f n) (hf_cont n) (hf_supp n) (hf01 n))
  have h_lhs :
      Tendsto (fun n ↦ ∫ x, (ρ n) x * d x ∂μ) atTop (𝓝 (∫ x, ρE x * d x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖d x‖)
      (fun n ↦ (Lp.aestronglyMeasurable (ρ n)).mul hd.aestronglyMeasurable) hd.norm ?_ ?_
    · intro n
      filter_upwards [hρ_bound n] with x hx
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hρ_ae] with x hx
      exact hx.mul_const (d x)
  have h_rhs :
      Tendsto (fun n ↦ (Lp.multiplicationOperator (ρ n) ∘L T).operatorTrace) atTop
        (𝓝 (Lp.multiplicationOperator ρE ∘L T).operatorTrace) := by
    refine ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_bounded_tendsto_apply hT
      ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      (Lp.tendsto_multiplicationOperator_of_ae_tendsto_of_bound hρ_bound hρ_ae)
    refine (Lp.norm_multiplicationOperator_le (E := ℂ) (ρ n)).trans ?_
    exact norm_continuousCompactSupportToLinftyC_le _ _ zero_le_one fun x ↦ by
      rw [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (hf01 n x).1]
      exact (hf01 n x).2
  exact tendsto_nhds_unique (h_lhs.congr h_eq) h_rhs

end ExtensionToFiniteMeasureIndicator

section ExtensionToLinfty

variable {G : Type*} [TopologicalSpace G] [T2Space G] [WeaklyLocallyCompactSpace G]
  [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.Regular]

/-- **General indicator extension of the diagonal trace identity.** Under the compactly supported
continuous cutoff identity on a $\sigma$-compact locally compact Hausdorff regular Borel space, the
diagonal trace identity extends to the indicator `linftyIndicatorComplex` of every measurable
subset $E \subseteq G$ (not necessarily of finite measure). -/
theorem integral_indicator_mul_eq_operatorTrace
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ} (hd : Integrable d μ)
    (hCc : ∀ (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L T).operatorTrace)
    (E : Set G) (hE : MeasurableSet E) :
    ∫ x, (linftyIndicatorComplex μ E hE) x * d x ∂μ =
      (Lp.multiplicationOperator (linftyIndicatorComplex μ E hE) ∘L T).operatorTrace := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let ρn : ℕ → Lp ℂ ∞ μ := fun n ↦
    linftyIndicatorComplex μ (E ∩ K n) (hE.inter (K.isCompact n).measurableSet)
  let ρE : Lp ℂ ∞ μ := linftyIndicatorComplex μ E hE
  have hμn (n : ℕ) : μ (E ∩ K n) < ∞ :=
    (measure_mono Set.inter_subset_right).trans_lt (K.isCompact n).measure_lt_top
  have h_eq (n : ℕ) :
      ∫ x, (ρn n) x * d x ∂μ = (Lp.multiplicationOperator (ρn n) ∘L T).operatorTrace :=
    integral_indicator_mul_eq_operatorTrace_of_measure_lt_top hT hd hCc
      (hE.inter (K.isCompact n).measurableSet) (hμn n)
  have h_lhs :
      Tendsto (fun n ↦ ∫ x, (ρn n) x * d x ∂μ) atTop (𝓝 (∫ x, ρE x * d x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖d x‖)
      (fun n ↦ (Lp.aestronglyMeasurable (ρn n)).mul hd.aestronglyMeasurable) hd.norm ?_ ?_
    · intro n
      filter_upwards [coeFn_linftyIndicatorComplex μ
        (hE.inter (K.isCompact n).measurableSet)] with x hx
      rw [norm_mul, hx]
      by_cases hmem : x ∈ E ∩ K n
      · simp [hmem]
      · simp [hmem, norm_nonneg]
    · filter_upwards [ae_all_iff.2 fun n ↦ coeFn_linftyIndicatorComplex μ
          (hE.inter (K.isCompact n).measurableSet),
        coeFn_linftyIndicatorComplex μ hE] with x hKn hE_ae
      obtain ⟨N, hN⟩ := K.exists_mem x
      refine Tendsto.mul_const (d x) ?_
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [hKn n, hE_ae]
      have hxKn : x ∈ K n := K.subset hn hN
      by_cases hxE : x ∈ E <;> simp [hxE, hxKn]
  have h_rhs :
      Tendsto (fun n ↦ (Lp.multiplicationOperator (ρn n) ∘L T).operatorTrace) atTop
        (𝓝 (Lp.multiplicationOperator ρE ∘L T).operatorTrace) := by
    refine ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_bounded_tendsto_apply hT
      ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      (Lp.tendsto_multiplicationOperator_compactExhaustion K hE)
    exact (Lp.norm_multiplicationOperator_le (E := ℂ) (ρn n)).trans
      (norm_linftyIndicatorComplex_le μ (hE.inter (K.isCompact n).measurableSet))
  exact tendsto_nhds_unique (h_lhs.congr h_eq) h_rhs

/-- **Full $L^\infty$ diagonal trace identity.** Under the hypotheses of
`integral_indicator_mul_eq_operatorTrace`, the identity
$\int_G \rho(x)\,d(x)\,d\mu(x) = \mathrm{tr}(M_\rho \circ T)$ holds for every
$\rho \in L^\infty(G, \mu; \mathbb{C})$. -/
theorem integral_mul_eq_operatorTrace_of_mem_traceClass
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ} (hd : Integrable d μ)
    (hCc : ∀ (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L T).operatorTrace)
    (ρ : Lp ℂ ∞ μ) :
    ∫ x, ρ x * d x ∂μ = (Lp.multiplicationOperator ρ ∘L T).operatorTrace := by
  have hT_lt : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hT
  let lhsCLM : Lp ℂ ∞ μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun σ ↦ ∫ x, σ x * d x ∂μ
        map_add' σ₁ σ₂ := by
          have h1 := integrable_coeFn_mul_of_integrable hd σ₁
          have h2 := integrable_coeFn_mul_of_integrable hd σ₂
          rw [← integral_add h1 h2]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add σ₁ σ₂] with x hx
          rw [hx, Pi.add_apply, add_mul]
        map_smul' c σ := by
          dsimp only [RingHom.id_apply]
          rw [← integral_smul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c σ] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
      (∫ x, ‖d x‖ ∂μ) fun σ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∫ x, σ x * d x ∂μ‖
            ≤ ∫ x, ‖σ x * d x‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖σ‖ * ‖d x‖ ∂μ := by
              refine integral_mono_ae ((integrable_coeFn_mul_of_integrable hd σ).norm)
                (hd.norm.const_mul ‖σ‖) ?_
              filter_upwards [Lp.ae_norm_le_norm_top σ] with x hx
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
          _ = ‖σ‖ * ∫ x, ‖d x‖ ∂μ := integral_const_mul _ _
          _ = (∫ x, ‖d x‖ ∂μ) * ‖σ‖ := mul_comm _ _
  let rhsCLM : Lp ℂ ∞ μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun σ ↦ (Lp.multiplicationOperator σ ∘L T).operatorTrace
        map_add' σ₁ σ₂ := by
          have h1 := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
            (Lp.multiplicationOperator (E := ℂ) σ₁)
          have h2 := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
            (Lp.multiplicationOperator (E := ℂ) σ₂)
          rw [Lp.multiplicationOperator_add, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.operatorTrace_add_of_mem_traceClass h1 h2]
        map_smul' c σ := by
          dsimp only [RingHom.id_apply]
          rw [Lp.multiplicationOperator_smul, ContinuousLinearMap.smul_comp,
            ContinuousLinearMap.operatorTrace_smul, smul_eq_mul] }
      T.nuclearENorm.toReal fun σ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hcomp := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
          (Lp.multiplicationOperator (E := ℂ) σ)
        calc ‖(Lp.multiplicationOperator σ ∘L T).operatorTrace‖
            ≤ (Lp.multiplicationOperator (E := ℂ) σ ∘L T).nuclearENorm.toReal :=
              ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hcomp
          _ ≤ ‖Lp.multiplicationOperator (E := ℂ) σ‖ * T.nuclearENorm.toReal := by
              have hmul : (Lp.multiplicationOperator (E := ℂ) σ ∘L T).nuclearENorm ≤
                  ‖Lp.multiplicationOperator (E := ℂ) σ‖ₑ * T.nuclearENorm := by
                simpa only [TauCeti.OperatorIdealFamily.schatten_one,
                  TauCeti.OperatorIdealFamily.gauge_traceClass] using
                  TauCeti.OperatorIdealFamily.gauge_schatten_comp_left_le le_rfl
                    (Lp.multiplicationOperator (E := ℂ) σ) T
              have htoReal := ENNReal.toReal_mono
                (ENNReal.mul_ne_top eNorm_ne_top hT_lt.ne) hmul
              simpa only [ENNReal.toReal_mul, toReal_eNorm] using htoReal
          _ ≤ ‖σ‖ * T.nuclearENorm.toReal :=
              mul_le_mul_of_nonneg_right (Lp.norm_multiplicationOperator_le (E := ℂ) σ)
                ENNReal.toReal_nonneg
          _ = T.nuclearENorm.toReal * ‖σ‖ := mul_comm _ _
  have heq : lhsCLM = rhsCLM :=
    ContinuousLinearMap.ext_linftyIndicatorComplex fun s hs ↦
      integral_indicator_mul_eq_operatorTrace hT hd hCc s hs
  exact DFunLike.congr_fun heq ρ

/-- **Global diagonal trace formula ($\rho = 1$).** Under the hypotheses of
`integral_mul_eq_operatorTrace_of_mem_traceClass`, integrating $d$ over $G$ computes the canonical
operator trace $\mathrm{tr}(T)$. -/
theorem integral_eq_operatorTrace_of_mem_traceClass
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ} (hd : Integrable d μ)
    (hCc : ∀ (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L T).operatorTrace) :
    ∫ x, d x ∂μ = T.operatorTrace := by
  have h1 := integral_mul_eq_operatorTrace_of_mem_traceClass hT hd hCc 1
  have h_lhs : ∫ x, (1 : Lp ℂ ∞ μ) x * d x ∂μ = ∫ x, d x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μ)] with x hx
    rw [hx, Pi.one_apply, one_mul]
  have h_rhs : Lp.multiplicationOperator (E := ℂ) (1 : Lp ℂ ∞ μ) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
    simpa only [map_one, one_smul] using
      Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := μ) 1
  rw [h_lhs, h_rhs, ContinuousLinearMap.id_comp] at h1
  exact h1

/-- **Localized diagonal trace identity for truncated trace-class operators.** Suppose $T$ is a
bounded operator (not necessarily globally trace-class) such that for a measurable subset
$K \subseteq G$, the truncated operator $M_{\mathbf{1}_K} \circ T$ is trace-class and satisfies
the $C_c(G, [0, 1])$ diagonal trace identity with diagonal $\mathbf{1}_K \cdot d$ (where $d$ is
integrable on $K$). Then for every $\rho \in L^\infty(G, \mu; \mathbb{C})$ vanishing almost
everywhere outside $K$, $\int_G \rho(x)\,d(x)\,d\mu(x) = \mathrm{tr}(M_\rho \circ T)$. -/
theorem integral_mul_eq_operatorTrace_of_cutoff_mem_traceClass
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : Set G} (hK : MeasurableSet K)
    (hTK : Lp.multiplicationOperator (linftyIndicatorComplex μ K hK) ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ} (hdK : IntegrableOn d K μ)
    (hCc : ∀ (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * K.indicator d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L
          (Lp.multiplicationOperator (linftyIndicatorComplex μ K hK) ∘L T)).operatorTrace)
    {ρ : Lp ℂ ∞ μ} (hρK : ∀ᵐ x ∂μ, x ∉ K → ρ x = 0) :
    ∫ x, ρ x * d x ∂μ = (Lp.multiplicationOperator ρ ∘L T).operatorTrace := by
  have h_id := integral_mul_eq_operatorTrace_of_mem_traceClass hTK
    ((integrable_indicator_iff hK).2 hdK) hCc ρ
  have h_lhs : ∫ x, ρ x * K.indicator d x ∂μ = ∫ x, ρ x * d x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hρK] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  have h_comp :
      Lp.multiplicationOperator (E := ℂ) ρ ∘L
          Lp.multiplicationOperator (E := ℂ) (linftyIndicatorComplex μ K hK) =
        Lp.multiplicationOperator (E := ℂ) ρ := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [Lp.multiplicationOperator_ae ρ
        (Lp.multiplicationOperator (linftyIndicatorComplex μ K hK) u),
      Lp.multiplicationOperator_ae (linftyIndicatorComplex μ K hK) u,
      Lp.multiplicationOperator_ae ρ u,
      coeFn_linftyIndicatorComplex μ hK, hρK] with x h1 h2 h3 hKx h0
    rw [ContinuousLinearMap.comp_apply, h1, h2, h3, hKx, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, h0 hxK]
  rw [h_lhs, ← ContinuousLinearMap.comp_assoc, h_comp] at h_id
  exact h_id

end ExtensionToLinfty

/-! ### Part (3): Trace-class convergence, kernel $L^2$ convergence, and weak $L^1$ convergence -/

section TraceClassConvergence

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- **Hilbert–Schmidt convergence is equivalent to $L^2$ kernel convergence.** For a $\sigma$-finite
measure $\mu$ and integral operators $T_i = \mathcal{T}_{K_i}$, $T_0 = \mathcal{T}_{K_0}$,
$\|T_i - T_0\|_{\mathrm{HS}} \to 0$ if and only if $K_i \to K_0$ in
$L^2(G \times G, \mu \otimes \mu; \mathbb{C})$. -/
theorem tendsto_hilbertSchmidtNorm_sub_iff_tendsto_kernel [SigmaFinite μ] {ι : Type*}
    {l : Filter ι} {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ι → Lp ℂ 2 (μ.prod μ)} {K₀ : Lp ℂ 2 (μ.prod μ)}
    (hTK : ∀ i, T i = hilbertSchmidtIntegralCLM (K i))
    (hT₀K₀ : T₀ = hilbertSchmidtIntegralCLM K₀) :
    Tendsto (fun i ↦ (T i - T₀).hilbertSchmidtNorm) l (𝓝 0) ↔ Tendsto K l (𝓝 K₀) := by
  have hnorm (i : ι) : (T i - T₀).hilbertSchmidtNorm = ‖K i - K₀‖ := by
    rw [hTK i, hT₀K₀, ← map_sub,
      PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM]
  simp_rw [hnorm, ← tendsto_iff_norm_sub_tendsto_zero]

/-- **Trace-class convergence implies $L^2$ convergence of integral kernels.** If $T_m \to T$ in
trace norm on $L^2(G, \mu; \mathbb{C})$ (with $\sigma$-finite $\mu$) and $T_m = \mathcal{T}_{K_m}$,
$T = \mathcal{T}_K$, then $K_m \to K$ in $L^2(G \times G, \mu \otimes \mu; \mathbb{C})$. -/
theorem tendsto_kernel_of_tendsto_nuclearENorm [SigmaFinite μ] {ι : Type*} {l : Filter ι}
    {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ι → Lp ℂ 2 (μ.prod μ)} {K₀ : Lp ℂ 2 (μ.prod μ)}
    (hTK : ∀ i, T i = hilbertSchmidtIntegralCLM (K i))
    (hT₀K₀ : T₀ = hilbertSchmidtIntegralCLM K₀)
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto K l (𝓝 K₀) := by
  have hHS : ∀ i, (T i).IsHilbertSchmidt := fun i ↦ by
    rw [hTK i]
    exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM (K i)
  have hT₀HS : T₀.IsHilbertSchmidt := by
    rw [hT₀K₀]
    exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K₀
  have hOp := ContinuousLinearMap.tendsto_hilbertSchmidtOp_of_tendsto_nuclearENorm hHS hT₀HS hlim
  rw [← tendsto_hilbertSchmidtIntegralOp_iff]
  refine hOp.congr' (Eventually.of_forall fun i ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · apply TauCeti.OperatorGauge.Carrier.ext
    rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      toContinuousLinearMap_hilbertSchmidtIntegralOp, hTK i]
  · apply TauCeti.OperatorGauge.Carrier.ext
    rw [TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      toContinuousLinearMap_hilbertSchmidtIntegralOp, hT₀K₀]

/-- **Trace-class convergence implies $L^2$ convergence of a.e.-equal smoothened kernels.** Under
the hypotheses of `tendsto_kernel_of_tendsto_nuclearENorm`, any pointwise representatives
$\tilde{k}_i =_{\text{a.e.}} K_i$ and $\tilde{k}_0 =_{\text{a.e.}} K_0$ satisfy
$\|\tilde{k}_i - \tilde{k}_0\|_{L^2(\mu \otimes \mu)} \to 0$. -/
theorem tendsto_eLpNorm_smoothened_kernel_of_tendsto_nuclearENorm [SigmaFinite μ] {ι : Type*}
    {l : Filter ι} {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : ι → Lp ℂ 2 (μ.prod μ)} {K₀ : Lp ℂ 2 (μ.prod μ)}
    (hTK : ∀ i, T i = hilbertSchmidtIntegralCLM (K i))
    (hT₀K₀ : T₀ = hilbertSchmidtIntegralCLM K₀)
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0))
    {kTilde : ι → G × G → ℂ} {kTilde₀ : G × G → ℂ}
    (hk : ∀ i, kTilde i =ᵐ[μ.prod μ] K i) (hk₀ : kTilde₀ =ᵐ[μ.prod μ] K₀) :
    Tendsto (fun i ↦ eLpNorm (fun p ↦ kTilde i p - kTilde₀ p) 2 (μ.prod μ)) l (𝓝 0) := by
  have hK : Tendsto K l (𝓝 K₀) := tendsto_kernel_of_tendsto_nuclearENorm hTK hT₀K₀ hlim
  have hnorm : Tendsto (fun i ↦ ‖K i - K₀‖ₑ) l (𝓝 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.1 hK
    simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  refine hnorm.congr fun i ↦ ?_
  have hae : (fun p ↦ (K i - K₀) p) =ᵐ[μ.prod μ] fun p ↦ kTilde i p - kTilde₀ p := by
    filter_upwards [Lp.coeFn_sub (K i) K₀, hk i, hk₀] with p hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (K i - K₀))]
  exact eLpNorm_congr_ae hae

/-- **Trace-class convergence under left $L^\infty$ multiplication.** If $T_m \to T$ in nuclear
gauge, then $M_\rho \circ T_m \to M_\rho \circ T$ in nuclear gauge for every
$\rho \in L^\infty(G, \mu; \mathbb{C})$. -/
theorem tendsto_multiplicationOperator_comp_nuclearENorm {ι : Type*} {l : Filter ι}
    (ρ : Lp ℂ ∞ μ) {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto
      (fun i ↦
        (Lp.multiplicationOperator ρ ∘L T i - Lp.multiplicationOperator ρ ∘L T₀).nuclearENorm)
      l (𝓝 0) :=
  ContinuousLinearMap.tendsto_nuclearENorm_comp_left_const
    (Lp.multiplicationOperator (E := ℂ) ρ) hlim

/-- **Hilbert–Schmidt convergence under left $L^\infty$ multiplication.** If $T_m \to T$ in nuclear
gauge, then $\|M_\rho \circ T_m - M_\rho \circ T\|_{\mathrm{HS}} \to 0$ for every
$\rho \in L^\infty(G, \mu; \mathbb{C})$. -/
theorem tendsto_multiplicationOperator_comp_hilbertSchmidtNorm {ι : Type*} {l : Filter ι}
    (ρ : Lp ℂ ∞ μ) {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto
      (fun i ↦
        (Lp.multiplicationOperator ρ ∘L T i -
          Lp.multiplicationOperator ρ ∘L T₀).hilbertSchmidtNorm)
      l (𝓝 0) :=
  ContinuousLinearMap.tendsto_hilbertSchmidtNorm_comp_left_of_tendsto_nuclearENorm
    (Lp.multiplicationOperator (E := ℂ) ρ) hlim

/-- **Weak convergence of diagonal trace pairings under trace-class convergence.** If $T_m \to T$
in nuclear gauge (with $T \in \mathcal{S}_1$) and functions $d_m, d : G \to \mathbb{C}$ satisfy
$\int_G \rho\,d_m\,d\mu = \mathrm{tr}(M_\rho \circ T_m)$ and
$\int_G \rho\,d\,d\mu = \mathrm{tr}(M_\rho \circ T)$ for all
$\rho \in L^\infty(G, \mu; \mathbb{C})$, then
$\int_G \rho(x)\,d_m(x)\,d\mu(x) \to \int_G \rho(x)\,d(x)\,d\mu(x)$ for every
$\rho \in L^\infty(G, \mu; \mathbb{C})$ (yielding weak $L^1$ convergence whenever
$d_m, d \in L^1(G, \mu; \mathbb{C})$). -/
theorem tendsto_integral_mul_of_tendsto_nuclearENorm {ι : Type*} {l : Filter ι}
    {T : ι → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {T₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT₀ : T₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0))
    {d : ι → G → ℂ} {d₀ : G → ℂ}
    (hd : ∀ i (ρ : Lp ℂ ∞ μ),
      ∫ x, ρ x * d i x ∂μ = (Lp.multiplicationOperator ρ ∘L T i).operatorTrace)
    (hd₀ : ∀ (ρ : Lp ℂ ∞ μ),
      ∫ x, ρ x * d₀ x ∂μ = (Lp.multiplicationOperator ρ ∘L T₀).operatorTrace)
    (ρ : Lp ℂ ∞ μ) :
    Tendsto (fun i ↦ ∫ x, ρ x * d i x ∂μ) l (𝓝 (∫ x, ρ x * d₀ x ∂μ)) := by
  have htr := ContinuousLinearMap.tendsto_operatorTrace_comp_of_tendsto_nuclearENorm
    (Lp.multiplicationOperator ρ) hT₀ hlim
  simpa only [hd _ ρ, hd₀ ρ] using htr

end TraceClassConvergence

/-! ### Part (4): Finite-rank Schauder basis projectors and diagonal kernel convergence -/

section BasisProjectorConvergence

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}

/-- **Finite-rank basis projector convergence in $\mathcal{S}_p$ ($1 \le p < \infty$).** If the
basis projectors $P_N = \sum_{m=0}^N \langle \theta_m, \cdot \rangle\,\varphi_m$ converge strongly
to $\mathrm{Id}$ on $L^2(G, \mu; \mathbb{C})$ and $T \in \mathcal{S}_p$, then
$P_N \circ T \to T$ in $\mathcal{S}_p$. -/
theorem tendsto_gauge_schatten_basisProjector_comp {p : ℝ} {hp : 1 ≤ p}
    (φ θ : ℕ → Lp ℂ 2 μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    (hstrong : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun N ↦ basisProjector φ θ N u) atTop (𝓝 u)) :
    Tendsto (fun N ↦
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (basisProjector φ θ N ∘L T - T))
      atTop (𝓝 0) := by
  have h := ContinuousLinearMap.tendsto_gauge_schatten_comp_left_of_tendsto_apply (T := T) hT
    (A := basisProjector φ θ) (A₀ := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) hstrong
  simpa only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] using h

/-- **Finite-rank basis projector convergence in trace norm.** If $P_N \to \mathrm{Id}$ strongly
and $T$ is trace-class on $L^2(G, \mu; \mathbb{C})$, then $(P_N \circ T - T).\mathrm{nuclearENorm}
\to 0$. -/
theorem tendsto_nuclearENorm_basisProjector_comp (φ θ : ℕ → Lp ℂ 2 μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    (hstrong : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun N ↦ basisProjector φ θ N u) atTop (𝓝 u)) :
    Tendsto (fun N ↦ (basisProjector φ θ N ∘L T - T).nuclearENorm) atTop (𝓝 0) := by
  have hT1 : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorIdealFamily.schatten_one]
  simpa only [TauCeti.OperatorIdealFamily.schatten_one,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using
    tendsto_gauge_schatten_basisProjector_comp φ θ hT1 hstrong

/-- **Finite-rank basis projector convergence in Hilbert–Schmidt norm.** If $P_N \to \mathrm{Id}$
strongly and $T$ is Hilbert–Schmidt on $L^2(G, \mu; \mathbb{C})$, then
$\|P_N \circ T - T\|_{\mathrm{HS}} \to 0$. -/
theorem tendsto_hilbertSchmidtNorm_basisProjector_comp (φ θ : ℕ → Lp ℂ 2 μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.IsHilbertSchmidt)
    (hstrong : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun N ↦ basisProjector φ θ N u) atTop (𝓝 u)) :
    Tendsto (fun N ↦ (basisProjector φ θ N ∘L T - T).hilbertSchmidtNorm) atTop (𝓝 0) := by
  have h := ContinuousLinearMap.tendsto_hilbertSchmidtNorm_sub_comp_of_tendsto_apply
    (A := basisProjector φ θ) (B := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)) hstrong hT
  simpa only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] using h

/-- **Finite-rank kernel convergence in $L^2(G \times G)$.** If $P_N \to \mathrm{Id}$ strongly and
$T = \mathcal{T}_K$ is Hilbert–Schmidt on $L^2(G, \mu; \mathbb{C})$ (with $\sigma$-finite $\mu$),
then the finite-rank kernels `basisProjectorKernel φ θ T N` converge to $K$ in
$L^2(G \times G, \mu \otimes \mu; \mathbb{C})$. -/
theorem tendsto_basisProjectorKernel_of_isHilbertSchmidt [SigmaFinite μ]
    (φ θ : ℕ → Lp ℂ 2 μ) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : Lp ℂ 2 (μ.prod μ)}
    (hTK : T = hilbertSchmidtIntegralCLM K)
    (hstrong : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun N ↦ basisProjector φ θ N u) atTop (𝓝 u)) :
    Tendsto (fun N ↦ basisProjectorKernel φ θ T N) atTop (𝓝 K) := by
  have hT : T.IsHilbertSchmidt := by
    rw [hTK]
    exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K
  have hOp := ContinuousLinearMap.tendsto_hilbertSchmidtOp_comp_left_of_tendsto_apply
    (A := basisProjector φ θ) (A₀ := ContinuousLinearMap.id ℂ (Lp ℂ 2 μ))
    (TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt T hT) hstrong
  rw [← tendsto_hilbertSchmidtIntegralOp_iff]
  refine hOp.congr' (Eventually.of_forall fun N ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_hilbertSchmidtIntegralOp,
      hilbertSchmidtIntegralCLM_basisProjectorKernel,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
  · apply TauCeti.OperatorGauge.Carrier.ext
    rw [toContinuousLinearMap_hilbertSchmidtIntegralOp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_postComp,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      ContinuousLinearMap.id_comp, hTK]

/-- **Weak convergence of finite-rank basis-projector diagonal trace pairings.** If
$P_N \to \mathrm{Id}$ strongly, $T$ is trace-class on $L^2(G, \mu; \mathbb{C})$, and
$d : G \to \mathbb{C}$ satisfies $\int_G \rho\,d\,d\mu = \mathrm{tr}(M_\rho \circ T)$ for all
$\rho \in L^\infty(G, \mu; \mathbb{C})$, then
$\int_G \rho(x)\,k_N(x, x)\,d\mu(x) \to \int_G \rho(x)\,d(x)\,d\mu(x)$ for every
$\rho \in L^\infty(G, \mu; \mathbb{C})$ (yielding weak $L^1$ convergence whenever
$d \in L^1(G, \mu; \mathbb{C})$). -/
theorem tendsto_integral_mul_basisProjectorDiag (φ θ : ℕ → Lp ℂ 2 μ)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ}
    (hd : ∀ ρ : Lp ℂ ∞ μ,
      ∫ x, ρ x * d x ∂μ = (Lp.multiplicationOperator ρ ∘L T).operatorTrace)
    (hstrong : ∀ u : Lp ℂ 2 μ,
      Tendsto (fun N ↦ basisProjector φ θ N u) atTop (𝓝 u))
    (ρ : Lp ℂ ∞ μ) :
    Tendsto (fun N ↦ ∫ x, ρ x * basisProjectorDiag φ θ T N x ∂μ) atTop
      (𝓝 (∫ x, ρ x * d x ∂μ)) := by
  have hlim := tendsto_nuclearENorm_basisProjector_comp φ θ hT hstrong
  exact tendsto_integral_mul_of_tendsto_nuclearENorm hT hlim
    (fun N σ ↦ (operatorTrace_multiplicationOperator_comp_basisProjector_comp σ φ θ T N).symm)
    hd ρ

/-- **Schauder basis projector convergence in $\mathcal{S}_p$ ($1 \le p < \infty$).** For any
`SchauderBasis ℂ (Lp ℂ 2 μ)` with canonical projections `b.proj (N + 1)` and any
$T \in \mathcal{S}_p(L^2(G, \mu; \mathbb{C}))$, `b.proj (N + 1) ∘L T → T` in $\mathcal{S}_p$. -/
theorem tendsto_gauge_schatten_schauderBasis_proj_comp {p : ℝ} {hp : 1 ≤ p}
    (b : SchauderBasis ℂ (Lp ℂ 2 μ)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule) :
    Tendsto (fun N ↦
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (b.proj (N + 1) ∘L T - T))
      atTop (𝓝 0) := by
  simpa only [basisProjector_schauderBasis] using
    tendsto_gauge_schatten_basisProjector_comp (fun m ↦ b m) (schauderBasisDual b) hT
      (tendsto_basisProjector_schauderBasis b)

/-- **Schauder basis projector convergence in trace norm.** For any `SchauderBasis ℂ (Lp ℂ 2 μ)`
and any trace-class operator $T$ on $L^2(G, \mu; \mathbb{C})$,
`(b.proj (N + 1) ∘L T - T).nuclearENorm → 0`. -/
theorem tendsto_nuclearENorm_schauderBasis_proj_comp
    (b : SchauderBasis ℂ (Lp ℂ 2 μ)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule) :
    Tendsto (fun N ↦ (b.proj (N + 1) ∘L T - T).nuclearENorm) atTop (𝓝 0) := by
  simpa only [basisProjector_schauderBasis] using
    tendsto_nuclearENorm_basisProjector_comp (fun m ↦ b m) (schauderBasisDual b) hT
      (tendsto_basisProjector_schauderBasis b)

/-- **Schauder basis projector convergence in Hilbert–Schmidt norm.** For any
`SchauderBasis ℂ (Lp ℂ 2 μ)` and any Hilbert–Schmidt operator $T$ on $L^2(G, \mu; \mathbb{C})$,
`‖b.proj (N + 1) ∘L T - T‖_HS → 0`. -/
theorem tendsto_hilbertSchmidtNorm_schauderBasis_proj_comp
    (b : SchauderBasis ℂ (Lp ℂ 2 μ)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT : T.IsHilbertSchmidt) :
    Tendsto (fun N ↦ (b.proj (N + 1) ∘L T - T).hilbertSchmidtNorm) atTop (𝓝 0) := by
  simpa only [basisProjector_schauderBasis] using
    tendsto_hilbertSchmidtNorm_basisProjector_comp (fun m ↦ b m) (schauderBasisDual b) hT
      (tendsto_basisProjector_schauderBasis b)

/-- **Schauder basis finite-rank kernel convergence in $L^2(G \times G)$.** For any
`SchauderBasis ℂ (Lp ℂ 2 μ)` and any Hilbert–Schmidt integral operator $T = \mathcal{T}_K$ on
$L^2(G, \mu; \mathbb{C})$ (with $\sigma$-finite $\mu$), the finite-rank kernels
`basisProjectorKernel (fun m ↦ b m) (schauderBasisDual b) T N` converge to $K$ in
$L^2(G \times G, \mu \otimes \mu; \mathbb{C})$. -/
theorem tendsto_basisProjectorKernel_schauderBasis [SigmaFinite μ]
    (b : SchauderBasis ℂ (Lp ℂ 2 μ)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {K : Lp ℂ 2 (μ.prod μ)}
    (hTK : T = hilbertSchmidtIntegralCLM K) :
    Tendsto (fun N ↦ basisProjectorKernel (fun m ↦ b m) (schauderBasisDual b) T N)
      atTop (𝓝 K) :=
  tendsto_basisProjectorKernel_of_isHilbertSchmidt (fun m ↦ b m) (schauderBasisDual b) hTK
    (tendsto_basisProjector_schauderBasis b)

/-- **Weak $L^1$ diagonal convergence for Schauder basis projections.** For any
`SchauderBasis ℂ (Lp ℂ 2 μ)`, any trace-class operator $T$ on $L^2(G, \mu; \mathbb{C})$, and any
diagonal function $d : G \to \mathbb{C}$ satisfying $\int_G \rho\,d\,d\mu = \mathrm{tr}(M_\rho
\circ T)$ for all $\rho \in L^\infty(G, \mu; \mathbb{C})$, the finite-rank Schauder diagonals
`basisProjectorDiag (fun m ↦ b m) (schauderBasisDual b) T N` converge weakly against every
$\rho \in L^\infty(G, \mu; \mathbb{C})$ to $d$. -/
theorem tendsto_integral_mul_basisProjectorDiag_schauderBasis
    (b : SchauderBasis ℂ (Lp ℂ 2 μ)) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    {d : G → ℂ}
    (hd : ∀ ρ : Lp ℂ ∞ μ,
      ∫ x, ρ x * d x ∂μ = (Lp.multiplicationOperator ρ ∘L T).operatorTrace)
    (ρ : Lp ℂ ∞ μ) :
    Tendsto (fun N ↦ ∫ x, ρ x * basisProjectorDiag (fun m ↦ b m) (schauderBasisDual b) T N x ∂μ)
      atTop (𝓝 (∫ x, ρ x * d x ∂μ)) :=
  tendsto_integral_mul_basisProjectorDiag (fun m ↦ b m) (schauderBasisDual b) hT hd
    (tendsto_basisProjector_schauderBasis b) ρ

/-- **Group-smoothened diagonal of separable finite-rank kernels.** Given sequences
`φRep ψRep : ℕ → G → ℂ` on a group `(G, μ)` with an `SFinite` measure `μ` and a sequence of
neighborhoods `V : ℕ → Set G`, if `x` lies in every `groupSmootheningDomain μ V (φRep m)` and
`groupSmootheningDomain μ V (ψRep m)` for `0 ≤ m ≤ N`, then `(x, x)` lies in the
`groupSmootheningDomain` of the finite sum
$(u, v) \mapsto \sum_{m=0}^N \varphi_m(u)\,\overline{\psi_m(v)}$ with smoothened diagonal equal to
$\sum_{m=0}^N \tilde{\varphi}_m(x)\,\overline{\tilde{\psi}_m(x)}$. -/
theorem groupSmoothening_basisProjectorKernel_diag [Group G] [SFinite μ]
    {V : ℕ → Set G} (φRep ψRep : ℕ → G → ℂ) (N : ℕ) {x : G}
    (hφ : ∀ m ∈ Finset.range (N + 1), x ∈ groupSmootheningDomain μ V (φRep m))
    (hψ : ∀ m ∈ Finset.range (N + 1), x ∈ groupSmootheningDomain μ V (ψRep m)) :
    (x, x) ∈ groupSmootheningDomain (μ.prod μ) (fun n ↦ V n ×ˢ V n)
        (fun p ↦ ∑ m ∈ Finset.range (N + 1), φRep m p.1 * star (ψRep m p.2)) ∧
      groupSmoothening (μ.prod μ) (fun n ↦ V n ×ˢ V n)
        (fun p ↦ ∑ m ∈ Finset.range (N + 1), φRep m p.1 * star (ψRep m p.2)) (x, x) =
        ∑ m ∈ Finset.range (N + 1),
          groupSmoothening μ V (φRep m) x * star (groupSmoothening μ V (ψRep m) x) := by
  have hterm : ∀ m ∈ Finset.range (N + 1),
      (x, x) ∈ groupSmootheningDomain (μ.prod μ) (fun n ↦ V n ×ˢ V n)
          (fun p : G × G ↦ φRep m p.1 * star (ψRep m p.2)) ∧
        groupSmoothening (μ.prod μ) (fun n ↦ V n ×ˢ V n)
          (fun p : G × G ↦ φRep m p.1 * star (ψRep m p.2)) (x, x) =
          groupSmoothening μ V (φRep m) x * star (groupSmoothening μ V (ψRep m) x) := by
    intro m hm
    have hstar := groupSmoothening_star (hψ m hm)
    have hprod := groupSmoothening_prod_mul (μ := μ) (hφ m hm) hstar.1
    refine ⟨hprod.1, hprod.2.trans ?_⟩
    rw [hstar.2]
  have hsum := groupSmoothening_sum (μ := μ.prod μ) (V := fun n ↦ V n ×ˢ V n)
    ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    (ϕ := fun m p ↦ φRep m p.1 * star (ψRep m p.2)) (x := (x, x))
    (fun m hm ↦ (hterm m hm).1)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  exact Finset.sum_congr rfl fun m hm ↦ (hterm m hm).2

/-- **Group-smoothened diagonal of `basisProjectorKernel`.** For `φ θ : ℕ → Lp ℂ 2 μ` and
`T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` on a group `(G, μ)` with an `SFinite` measure `μ`, if `x` lies in
every `groupSmootheningDomain μ V (φ m)` and `groupSmootheningDomain μ V (T^* (θ m))` for
`0 ≤ m ≤ N`, then `(x, x)` lies in the `groupSmootheningDomain` of `basisProjectorKernel φ θ T N`
with smoothened diagonal equal to
$\sum_{m=0}^N \tilde{\varphi}_m(x)\,\overline{\widetilde{T^* \theta_m}(x)}$. -/
theorem groupSmoothening_basisProjectorKernel [Group G] [SFinite μ]
    {V : ℕ → Set G} (φ θ : ℕ → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (N : ℕ) {x : G}
    (hφ : ∀ m ∈ Finset.range (N + 1), x ∈ groupSmootheningDomain μ V (φ m))
    (hψ : ∀ m ∈ Finset.range (N + 1),
      x ∈ groupSmootheningDomain μ V (ContinuousLinearMap.adjoint T (θ m))) :
    (x, x) ∈ groupSmootheningDomain (μ.prod μ) (fun n ↦ V n ×ˢ V n)
        (basisProjectorKernel φ θ T N) ∧
      groupSmoothening (μ.prod μ) (fun n ↦ V n ×ˢ V n)
        (basisProjectorKernel φ θ T N) (x, x) =
        ∑ m ∈ Finset.range (N + 1),
          groupSmoothening μ V (φ m) x *
            star (groupSmoothening μ V (ContinuousLinearMap.adjoint T (θ m)) x) := by
  have hae := (coeFn_basisProjectorKernel φ θ T N).symm
  have hraw := groupSmoothening_basisProjectorKernel_diag
    (fun m u ↦ φ m u) (fun m v ↦ ContinuousLinearMap.adjoint T (θ m) v) N hφ hψ
  rw [← groupSmootheningDomain_congr_ae hae, ← groupSmoothening_congr_ae hae]
  exact hraw

end BasisProjectorConvergence

/-! ### Lebesgue set, smoothening strict inclusion, and closed modulus-shell cutoffs -/

section LebesgueAndCutoffs

/-- **Vitali–Lebesgue set theorem and continuity inclusion.** For a locally integrable function
$\phi \colon X \to E$ on a second-countable locally finite open-positive Borel measure space, the
Vitali–Lebesgue set `vitaliLebesgueSet v ϕ` is null-measurable with $\mu$-null complement,
$\tilde{\phi} = \phi$ on `vitaliLebesgueSet v ϕ` and $\mu$-almost everywhere, and every point
admitting a neighborhood on which $\phi$ is continuous lies in `vitaliLebesgueSet v ϕ`. -/
theorem vitaliLebesgueSet_null_compl_and_continuous_subset
    {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (v : VitaliFamily μ) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ϕ : X → E} (hϕ : LocallyIntegrable ϕ μ) :
    NullMeasurableSet (vitaliLebesgueSet v ϕ) μ ∧
      μ (vitaliLebesgueSet v ϕ)ᶜ = 0 ∧
      Set.EqOn (vitaliSmoothening v ϕ) ϕ (vitaliLebesgueSet v ϕ) ∧
      {x : X | ∃ V ∈ 𝓝 x, ContinuousOn ϕ V} ⊆ vitaliLebesgueSet v ϕ ∧
      vitaliLebesgueSet v ϕ ⊆ vitaliSmootheningDomain v ϕ ∧
      vitaliSmoothening v ϕ =ᵐ[μ] ϕ :=
  ⟨(NullMeasurableSet.of_null (measure_compl_vitaliLebesgueSet_eq_zero v hϕ)).of_compl,
    measure_compl_vitaliLebesgueSet_eq_zero v hϕ,
    fun _ hx ↦ vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet v hx,
    fun _ hx ↦ (mem_vitaliLebesgueSet_of_continuousOn_nhds v hϕ hx).1,
    vitaliLebesgueSet_subset_vitaliSmootheningDomain v ϕ,
    vitaliSmoothening_ae_eq v hϕ⟩

/-- **Strict inclusion of the Lebesgue set inside the smoothening domain.** There exists a locally
integrable function $\phi \colon \mathbb{R} \to \mathbb{C}$ (namely `heavisideComplex`) whose
Besicovitch Vitali–Lebesgue set is strictly contained in its smoothening domain. -/
theorem exists_locallyIntegrable_vitaliLebesgueSet_ssubset_vitaliSmootheningDomain :
    ∃ ϕ : ℝ → ℂ, LocallyIntegrable ϕ volume ∧
      vitaliLebesgueSet (Besicovitch.vitaliFamily (volume : Measure ℝ)) ϕ ⊂
        vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure ℝ)) ϕ :=
  ⟨heavisideComplex, locallyIntegrable_heavisideComplex,
    vitaliLebesgueSet_ssubset_vitaliSmootheningDomain_heavisideComplex⟩

/-- **Quantitative cutoff trace difference estimate.** Given measurable subsets $A, B \subseteq G$,
an integrable diagonal $d \in L^1(G, \mu; \mathbb{C})$, and an $L^\infty$ symbol $\rho$ equal to
$1$ a.e. on $A$, vanishing a.e. outside $B$, and bounded a.e. by $1$, if the diagonal trace
identity holds for $\rho$ and $\mathbf{1}_A$ (without requiring $T$ itself to be globally
trace-class), then
$|\mathrm{tr}(M_\rho \circ T) - \mathrm{tr}(M_{\mathbf{1}_A} \circ T)| \le \int_{B \setminus A}
\|d\|\,d\mu$. -/
theorem norm_operatorTrace_cutoff_sub_indicator_le
    {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {d : G → ℂ} (hd : Integrable d μ)
    {A B : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ρ : Lp ℂ ∞ μ)
    (hρA : ∀ᵐ x ∂μ, x ∈ A → ρ x = 1)
    (hρB : ∀ᵐ x ∂μ, x ∉ B → ρ x = 0)
    (hρ1 : ∀ᵐ x ∂μ, ‖ρ x‖ ≤ 1)
    (hρ_tr : ∫ x, ρ x * d x ∂μ = (Lp.multiplicationOperator ρ ∘L T).operatorTrace)
    (hA_tr : ∫ x, (linftyIndicatorComplex μ A hA) x * d x ∂μ =
      (Lp.multiplicationOperator (linftyIndicatorComplex μ A hA) ∘L T).operatorTrace) :
    ‖(Lp.multiplicationOperator ρ ∘L T).operatorTrace -
        (Lp.multiplicationOperator (linftyIndicatorComplex μ A hA) ∘L T).operatorTrace‖ ≤
      ∫ x in B \ A, ‖d x‖ ∂μ := by
  have h1 := integrable_coeFn_mul_of_integrable hd ρ
  have h2 := integrable_coeFn_mul_of_integrable hd (linftyIndicatorComplex μ A hA)
  rw [← hρ_tr, ← hA_tr, ← integral_sub h1 h2]
  have h_ae :
      (fun x ↦ ρ x * d x - (linftyIndicatorComplex μ A hA) x * d x) =ᵐ[μ]
        (B \ A).indicator (fun x ↦ ρ x * d x) := by
    filter_upwards [hρA, hρB, coeFn_linftyIndicatorComplex μ hA] with x hxA hxB hAx
    rw [hAx]
    by_cases hx_in_A : x ∈ A
    · have hx_not : x ∉ B \ A := fun h ↦ h.2 hx_in_A
      simp [hxA hx_in_A, hx_in_A, hx_not]
    · by_cases hx_in_B : x ∈ B
      · have hx_in_diff : x ∈ B \ A := ⟨hx_in_B, hx_in_A⟩
        simp [hx_in_A, hx_in_diff]
      · have hx_not_diff : x ∉ B \ A := fun h ↦ hx_in_B h.1
        simp [hxB hx_in_B, hx_in_A, hx_not_diff]
  calc ‖∫ x, ρ x * d x - (linftyIndicatorComplex μ A hA) x * d x ∂μ‖
      = ‖∫ x, (B \ A).indicator (fun y ↦ ρ y * d y) x ∂μ‖ := by
          rw [integral_congr_ae h_ae]
    _ = ‖∫ x in B \ A, ρ x * d x ∂μ‖ := by
          rw [integral_indicator (hB.diff hA)]
    _ ≤ ∫ x in B \ A, ‖ρ x * d x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in B \ A, ‖d x‖ ∂μ := by
          refine integral_mono_ae ((h1.integrableOn).norm) (hd.norm.integrableOn) ?_
          filter_upwards [ae_restrict_of_ae hρ1] with x hx
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hx

/-- **Asymptotic diagonal trace equality for growing measurable sets and cutoffs.** Suppose
measurable subsets $A_i \subseteq G$ eventually cover $\mu$-almost every point along a countably
generated filter $l$, $d \in L^1(G, \mu; \mathbb{C})$, and $L^\infty$ cutoffs $\rho_i$ satisfy
$\rho_i = 1$ a.e. on $A_i$, $\|\rho_i\| \le 1$ a.e., and the diagonal trace identities for $\rho_i$
and $\mathbf{1}_{A_i}$ (without requiring $T$ itself to be globally trace-class). Then both
$\mathrm{tr}(M_{\mathbf{1}_{A_i}} \circ T)$ and $\mathrm{tr}(M_{\rho_i} \circ T)$ converge to
$\int_G d\,d\mu$, and their difference converges to $0$. -/
theorem tendsto_operatorTrace_cutoff_and_indicator
    {G ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [MeasurableSpace G] {μ : Measure G}
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {d : G → ℂ} (hd : Integrable d μ)
    {A : ι → Set G} (hA : ∀ i, MeasurableSet (A i)) (ρ : ι → Lp ℂ ∞ μ)
    (hρA : ∀ i, ∀ᵐ x ∂μ, x ∈ A i → ρ i x = 1)
    (hρ1 : ∀ i, ∀ᵐ x ∂μ, ‖ρ i x‖ ≤ 1)
    (hρ_tr : ∀ i, ∫ x, ρ i x * d x ∂μ = (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace)
    (hA_tr : ∀ i, ∫ x, (linftyIndicatorComplex μ (A i) (hA i)) x * d x ∂μ =
      (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L T).operatorTrace)
    (hcover : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ A i) :
    Tendsto (fun i ↦
        (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L T).operatorTrace)
      l (𝓝 (∫ x, d x ∂μ)) ∧
    Tendsto (fun i ↦ (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace)
      l (𝓝 (∫ x, d x ∂μ)) ∧
    Tendsto (fun i ↦
        (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace -
          (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L T).operatorTrace)
      l (𝓝 0) := by
  have h1 :
      Tendsto (fun i ↦
          (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L T).operatorTrace)
        l (𝓝 (∫ x, d x ∂μ)) := by
    have h_int :
        Tendsto (fun i ↦ ∫ x, (linftyIndicatorComplex μ (A i) (hA i)) x * d x ∂μ) l
          (𝓝 (∫ x, d x ∂μ)) := by
      have h_eq (i : ι) :
          ∫ x, (linftyIndicatorComplex μ (A i) (hA i)) x * d x ∂μ =
            ∫ x, (A i).indicator d x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_linftyIndicatorComplex μ (hA i)] with x hx
        rw [hx]
        by_cases hxA : x ∈ A i <;> simp [hxA]
      simp_rw [h_eq]
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖d x‖)
        (Eventually.of_forall fun i ↦ hd.aestronglyMeasurable.indicator (hA i))
        (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ by
          by_cases hxA : x ∈ A i <;> simp [hxA])
        hd.norm ?_
      filter_upwards [hcover] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun i hi ↦ by simp [hi])
    simpa only [hA_tr] using h_int
  have htail :
      Tendsto (fun i ↦ ∫ x in (A i)ᶜ, ‖d x‖ ∂μ) l (𝓝 0) := by
    have h_int :
        Tendsto (fun i ↦ ∫ x, (A i)ᶜ.indicator (fun y ↦ ‖d y‖) x ∂μ) l
          (𝓝 (∫ _x : G, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖d x‖)
        (Eventually.of_forall fun i ↦ hd.norm.aestronglyMeasurable.indicator (hA i).compl)
        (Eventually.of_forall fun i ↦ Eventually.of_forall fun x ↦ by
          by_cases hxA : x ∈ A i <;> simp [hxA])
        hd.norm ?_
      filter_upwards [hcover] with x hx
      exact tendsto_const_nhds.congr' (hx.mono fun i hi ↦ by simp [hi])
    simpa only [integral_indicator (hA _).compl, integral_zero] using h_int
  have hdiff_bound (i : ι) :
      ‖(Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace -
          (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L
            T).operatorTrace‖ ≤
        ∫ x in (A i)ᶜ, ‖d x‖ ∂μ := by
    have hle := norm_operatorTrace_cutoff_sub_indicator_le (T := T) hd (hA i) MeasurableSet.univ
      (ρ i) (hρA i) (Eventually.of_forall fun _ h ↦ (h trivial).elim) (hρ1 i) (hρ_tr i) (hA_tr i)
    rw [Set.compl_eq_univ_sdiff]
    exact hle
  have hdiff :
      Tendsto (fun i ↦
          (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace -
            (Lp.multiplicationOperator (linftyIndicatorComplex μ (A i) (hA i)) ∘L
              T).operatorTrace)
        l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_bound htail)
  have h2 :
      Tendsto (fun i ↦ (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace) l
        (𝓝 (∫ x, d x ∂μ)) := by
    simpa only [zero_add, sub_add_cancel] using hdiff.add h1
  exact ⟨h1, h2, hdiff⟩

/-- **Asymptotic diagonal trace equality for closed modulus-shell truncations and
$(\Lambda, \varepsilon)$-cutoffs.** On a $\sigma$-compact locally compact Hausdorff regular Borel
space $G$ with a continuous strictly positive modulus `mod : G → ℝ`, the shells
`modShell mod R` are closed Borel sets (and compact whenever `mod` is proper into $(0, \infty)$
by `isCompact_modShell`). Suppose $\Lambda_i \to +\infty$ along a countably generated filter $l$,
$\varepsilon_i > 0$, and $T$ is a bounded operator whose truncations $M_{\mathbf{1}_{B_i}} \circ T$
on the enlarged shells $B_i = \mathrm{modShell}(\mathrm{mod}, (1 + \varepsilon_i)\Lambda_i)$ are
trace-class and satisfy the $C_c(G, [0, 1])$ diagonal trace identity with
$\mathbf{1}_{B_i} \cdot d$ for a globally integrable diagonal $d \in L^1(G, \mu; \mathbb{C})$.
Then for any $L^\infty$ cutoffs $\rho_i$ equal to $1$ a.e. on
$A_i = \mathrm{modShell}(\mathrm{mod}, \Lambda_i)$, vanishing a.e. outside $B_i$, and bounded a.e.
by $1$, the quantitative shell-annulus error bound holds for every $i$, both
$\mathrm{tr}(M_{\mathbf{1}_{A_i}} \circ T)$ and $\mathrm{tr}(M_{\rho_i} \circ T)$ converge to
$\int_G d\,d\mu$, and their difference tends to $0$. -/
theorem tendsto_operatorTrace_modShell_cutoff
    {G ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [TopologicalSpace G] [T2Space G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.Regular]
    {mod : G → ℝ} (hmod : Continuous mod) (hpos : ∀ g, 0 < mod g)
    {Λ ε : ι → ℝ} (hΛ : Tendsto Λ l atTop) (hε : ∀ i, 0 < ε i)
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {d : G → ℂ} (hd : Integrable d μ)
    (hTB : ∀ i,
      Lp.multiplicationOperator (linftyIndicatorComplex μ (modShell mod ((1 + ε i) * Λ i))
        (measurableSet_modShell hmod _)) ∘L T ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule)
    (hCcB : ∀ i (f : G → ℝ) (hf_cont : Continuous f) (hf_supp : HasCompactSupport f),
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, ((f x : ℝ) : ℂ) * (modShell mod ((1 + ε i) * Λ i)).indicator d x ∂μ =
        (Lp.multiplicationOperator (continuousCompactSupportToLinftyC μ
          (Continuous.comp Complex.continuous_ofReal hf_cont)
          (hf_supp.comp_left Complex.ofReal_zero)) ∘L
          (Lp.multiplicationOperator (linftyIndicatorComplex μ (modShell mod ((1 + ε i) * Λ i))
            (measurableSet_modShell hmod _)) ∘L T)).operatorTrace)
    (ρ : ι → Lp ℂ ∞ μ)
    (hρA : ∀ i, ∀ᵐ x ∂μ, x ∈ modShell mod (Λ i) → ρ i x = 1)
    (hρB : ∀ i, ∀ᵐ x ∂μ, x ∉ modShell mod ((1 + ε i) * Λ i) → ρ i x = 0)
    (hρ1 : ∀ i, ∀ᵐ x ∂μ, ‖ρ i x‖ ≤ 1) :
    (∀ i,
      ‖(Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace -
          (Lp.multiplicationOperator
            (linftyIndicatorComplex μ (modShell mod (Λ i)) (measurableSet_modShell hmod (Λ i))) ∘L
              T).operatorTrace‖ ≤
        ∫ x in modShell mod ((1 + ε i) * Λ i) \ modShell mod (Λ i), ‖d x‖ ∂μ) ∧
    Tendsto (fun i ↦
        (Lp.multiplicationOperator
          (linftyIndicatorComplex μ (modShell mod (Λ i)) (measurableSet_modShell hmod (Λ i))) ∘L
            T).operatorTrace)
      l (𝓝 (∫ x, d x ∂μ)) ∧
    Tendsto (fun i ↦ (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace)
      l (𝓝 (∫ x, d x ∂μ)) ∧
    Tendsto (fun i ↦
        (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace -
          (Lp.multiplicationOperator
            (linftyIndicatorComplex μ (modShell mod (Λ i)) (measurableSet_modShell hmod (Λ i))) ∘L
              T).operatorTrace)
      l (𝓝 0) := by
  have hAB (i : ι) : modShell mod (Λ i) ⊆ modShell mod ((1 + ε i) * Λ i) := by
    rcases le_or_gt (Λ i) 0 with hle | hgt
    · intro g hg
      have hcontr : 0 < Λ i := (hpos g).trans_le (mem_modShell_iff.1 hg).2
      exact (not_lt.2 hle hcontr).elim
    · exact modShell_mono hgt (by nlinarith [hε i])
  have hρ_tr (i : ι) :
      ∫ x, ρ i x * d x ∂μ = (Lp.multiplicationOperator (ρ i) ∘L T).operatorTrace :=
    integral_mul_eq_operatorTrace_of_cutoff_mem_traceClass
      (measurableSet_modShell hmod _) (hTB i) hd.integrableOn (hCcB i) (hρB i)
  have hA_tr (i : ι) :
      ∫ x, (linftyIndicatorComplex μ (modShell mod (Λ i))
          (measurableSet_modShell hmod (Λ i))) x * d x ∂μ =
        (Lp.multiplicationOperator
          (linftyIndicatorComplex μ (modShell mod (Λ i)) (measurableSet_modShell hmod (Λ i))) ∘L
            T).operatorTrace := by
    refine integral_mul_eq_operatorTrace_of_cutoff_mem_traceClass
      (measurableSet_modShell hmod _) (hTB i) hd.integrableOn (hCcB i) ?_
    filter_upwards [coeFn_linftyIndicatorComplex μ
      (measurableSet_modShell hmod (Λ i))] with x hx hxnotB
    rw [hx, Set.indicator_of_notMem (fun hxA ↦ hxnotB (hAB i hxA))]
  have hcover : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ modShell mod (Λ i) := by
    refine Eventually.of_forall fun g ↦ ?_
    let M : ℝ := max (mod g) (mod g)⁻¹
    have hMpos : 0 < M := lt_of_lt_of_le (hpos g) (le_max_left _ _)
    filter_upwards [hΛ.eventually (eventually_ge_atTop M)] with i hi
    have hΛpos : 0 < Λ i := hMpos.trans_le hi
    rw [mem_modShell_iff]
    refine ⟨?_, (le_max_left _ _).trans hi⟩
    rw [inv_le_comm₀ hΛpos (hpos g)]
    exact (le_max_right _ _).trans hi
  have hlim := tendsto_operatorTrace_cutoff_and_indicator hd
    (fun i ↦ measurableSet_modShell hmod (Λ i)) ρ hρA hρ1 hρ_tr hA_tr hcover
  refine ⟨fun i ↦ norm_operatorTrace_cutoff_sub_indicator_le hd
    (measurableSet_modShell hmod (Λ i)) (measurableSet_modShell hmod _)
    (ρ i) (hρA i) (hρB i) (hρ1 i) (hρ_tr i) (hA_tr i), hlim.1, hlim.2.1, hlim.2.2⟩

end LebesgueAndCutoffs

/-! ### Concrete intended-domain witnesses and Brislawn's counterexample -/

section Witnesses

namespace GaussianRankOne

/-- The real-valued Gaussian weight $x \mapsto e^{-x^2 / 2}$ viewed as a complex-valued function on
$\mathbb{R}$. -/
def weight (x : ℝ) : ℂ :=
  ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ)

/-- Definitional unfolding lemma for `MeasureTheory.GaussianRankOne.weight`. -/
theorem weight_def (x : ℝ) :
    weight x = ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) := by
  rfl

private theorem continuous_weight : Continuous weight := by
  have h : weight = fun x : ℝ ↦ ((Real.exp (-(x ^ 2 / 2)) : ℝ) : ℂ) :=
    funext weight_def
  rw [h]
  fun_prop

/-- `MeasureTheory.GaussianRankOne.weight` belongs to
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem memLp_weight : MemLp weight 2 (volume : Measure ℝ) := by
  rw [← integrable_norm_rpow_iff continuous_weight.aestronglyMeasurable two_ne_zero
    ENNReal.ofNat_ne_top]
  have heq : (fun x : ℝ ↦ ‖weight x‖ ^ (2 : ℝ≥0∞).toReal) =
      fun x : ℝ ↦ Real.exp (-1 * x ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofNat, Real.rpow_two, weight_def, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact integrable_exp_neg_mul_sq one_pos

/-- The $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$ class of
`MeasureTheory.GaussianRankOne.weight`. -/
def weightLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_weight.toLp weight

/-- Definitional unfolding lemma for `MeasureTheory.GaussianRankOne.weightLp`. -/
theorem weightLp_def :
    weightLp = memLp_weight.toLp weight := by
  rfl

/-- The Gaussian rank-one integral operator on $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$ with
kernel $(x, y) \mapsto e^{-(x^2 + y^2)/2}$. -/
def op :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hilbertSchmidtIntegralCLM (Lp.prodMul weightLp (star weightLp))

/-- Definitional unfolding lemma for `MeasureTheory.GaussianRankOne.op`. -/
theorem op_def :
    op = hilbertSchmidtIntegralCLM (Lp.prodMul weightLp (star weightLp)) := by
  rfl

/-- `MeasureTheory.GaussianRankOne.op` equals the rank-one operator
`InnerProductSpace.rankOne ℂ GaussianRankOne.weightLp GaussianRankOne.weightLp`. -/
theorem op_eq_rankOne :
    op = InnerProductSpace.rankOne ℂ weightLp weightLp := by
  rw [op_def, hilbertSchmidtIntegralCLM_prodMul_star]

end GaussianRankOne

/-- **Non-vacuous intended-domain witness on $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$.**
The continuous Gaussian rank-one operator `GaussianRankOne.op` is a nonzero trace-class
integral operator on the non-compact modulated locally compact abelian group $(\mathbb{R}, +)$
(with proper positive modulus $\exp$) whose continuous integrable diagonal $d(x) = e^{-x^2}$
satisfies the $L^\infty$ diagonal trace identity for all $\rho \in L^\infty(\mathbb{R})$, agrees
everywhere with the Besicovitch Vitali smoothening of the kernel on the diagonal, and has
nonzero canonical trace $\sqrt{\pi}$. -/
theorem exists_nontrivial_traceClass_diagonal_witness :
    ∃ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
      (K : Lp ℂ 2 ((volume : Measure ℝ).prod volume))
      (kRep : ℝ × ℝ → ℂ) (d : ℝ → ℂ),
      T = hilbertSchmidtIntegralCLM K ∧
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule ∧
      K =ᵐ[(volume : Measure ℝ).prod volume] kRep ∧
      Continuous kRep ∧
      Integrable d volume ∧
      (∀ x : ℝ,
        (x, x) ∈ vitaliLebesgueSet
            (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)) kRep ∧
          vitaliSmoothening
            (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)) kRep (x, x) = d x) ∧
      (∀ ρ : Lp ℂ ∞ (volume : Measure ℝ),
        ∫ x, ρ x * d x ∂volume = (Lp.multiplicationOperator ρ ∘L T).operatorTrace) ∧
      T.operatorTrace = (√Real.pi : ℂ) ∧
      T.operatorTrace ≠ 0 ∧
      IsProperMap (Set.codRestrict Real.exp (Set.Ioi 0) Real.exp_pos) := by
  let K : Lp ℂ 2 ((volume : Measure ℝ).prod volume) :=
    Lp.prodMul GaussianRankOne.weightLp (star GaussianRankOne.weightLp)
  let kRep : ℝ × ℝ → ℂ :=
    fun p ↦ GaussianRankOne.weight p.1 * star (GaussianRankOne.weight p.2)
  let d : ℝ → ℂ := fun x ↦ ((Real.exp (-x ^ 2) : ℝ) : ℂ)
  have hg_ae : GaussianRankOne.weightLp =ᵐ[volume] GaussianRankOne.weight :=
    GaussianRankOne.memLp_weight.coeFn_toLp
  have hkRep_cont : Continuous kRep :=
    (GaussianRankOne.continuous_weight.comp continuous_fst).mul
      (continuous_star.comp (GaussianRankOne.continuous_weight.comp continuous_snd))
  have hK_ae : K =ᵐ[(volume : Measure ℝ).prod volume] kRep := by
    filter_upwards [Lp.coeFn_prodMul GaussianRankOne.weightLp (star GaussianRankOne.weightLp),
      (Measure.quasiMeasurePreserving_fst (β := ℝ) (ν := volume)).tendsto_ae.eventually hg_ae,
      (Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually
        (Lp.coeFn_star GaussianRankOne.weightLp),
      (Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually hg_ae]
      with p hpm h1 hst h2
    rw [hpm, h1, hst, Pi.star_apply, h2]
  have hd_int : Integrable d volume := by
    have hreal : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
      simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos
    exact Complex.ofRealCLM.integrable_comp hreal
  have hd_diag (x : ℝ) : kRep (x, x) = d x := by
    simp only [kRep, d, GaussianRankOne.weight_def, Complex.star_def, Complex.conj_ofReal]
    norm_cast
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul_tr (ρ : Lp ℂ ∞ (volume : Measure ℝ)) :
      ∫ x, ρ x * d x ∂volume =
        (Lp.multiplicationOperator ρ ∘L GaussianRankOne.op).operatorTrace := by
    have hcomp : Lp.multiplicationOperator ρ ∘L GaussianRankOne.op =
        InnerProductSpace.rankOne ℂ (Lp.multiplicationOperator ρ GaussianRankOne.weightLp)
          GaussianRankOne.weightLp := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      rw [ContinuousLinearMap.comp_apply, GaussianRankOne.op_eq_rankOne,
        InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul]
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae ρ GaussianRankOne.weightLp, hg_ae] with x hmul hx
    rw [hmul, hx, smul_eq_mul, RCLike.inner_apply]
    have hgw : GaussianRankOne.weight x * GaussianRankOne.weight x = d x := by
      simp only [GaussianRankOne.weight_def, d]
      norm_cast
      rw [← Real.exp_add]
      congr 1
      ring
    calc ρ x * d x = ρ x * (GaussianRankOne.weight x * GaussianRankOne.weight x) := by rw [hgw]
      _ = ρ x * GaussianRankOne.weight x * (starRingEnd ℂ) (GaussianRankOne.weight x) := by
          simp only [GaussianRankOne.weight_def, Complex.conj_ofReal]; ring
  have htr : GaussianRankOne.op.operatorTrace = (√Real.pi : ℂ) := by
    have h1 := hmul_tr 1
    have h_lhs : ∫ x, (1 : Lp ℂ ∞ (volume : Measure ℝ)) x * d x ∂volume = (√Real.pi : ℂ) := by
      have hae : (fun x ↦ (1 : Lp ℂ ∞ (volume : Measure ℝ)) x * d x) =ᵐ[volume]
          fun x ↦ Complex.ofRealCLM (Real.exp (-1 * x ^ 2)) := by
        filter_upwards [Lp.coeFn_one (E := ℂ) (μ := (volume : Measure ℝ))] with x hx
        rw [hx, Pi.one_apply, one_mul]
        simp [d]
      rw [integral_congr_ae hae,
        Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq one_pos),
        integral_gaussian, div_one]
      rfl
    have h_rhs : Lp.multiplicationOperator (E := ℂ) (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
      simpa only [map_one, one_smul] using
        Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := (volume : Measure ℝ)) 1
    rw [h_lhs, h_rhs, ContinuousLinearMap.id_comp] at h1
    exact h1.symm
  have hproper : IsProperMap (Set.codRestrict Real.exp (Set.Ioi 0) Real.exp_pos) := by
    have heq : Set.codRestrict Real.exp (Set.Ioi 0) Real.exp_pos =
        Real.expOrderIso.toHomeomorph := by
      ext x
      exact (Real.coe_expOrderIso_apply x).symm
    rw [heq]
    exact Real.expOrderIso.toHomeomorph.isProperMap
  refine ⟨GaussianRankOne.op, K, kRep, d, rfl, ?_, hK_ae, hkRep_cont, hd_int, ?_,
    hmul_tr, htr, ?_, hproper⟩
  · rw [GaussianRankOne.op_eq_rankOne]
    exact ContinuousLinearMap.rankOne_mem_traceClass
      GaussianRankOne.weightLp GaussianRankOne.weightLp
  · intro x
    have hloc : LocallyIntegrable kRep ((volume : Measure ℝ).prod volume) :=
      hkRep_cont.locallyIntegrable
    have hpt := mem_vitaliLebesgueSet_of_continuousOn_nhds
      (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)) hloc (x := (x, x))
      ⟨Set.univ, Filter.univ_mem, hkRep_cont.continuousOn⟩
    exact ⟨hpt.1, hpt.2.trans (hd_diag x)⟩
  · rw [htr]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

/-- **Brislawn's non-trace-class counterexample.** On
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$, there exists a compact Hilbert–Schmidt integral
operator $\mathcal{T}_K$ represented by a compactly supported piecewise-continuous kernel $k$
whose Besicovitch diagonal smoothening exists everywhere and is Lebesgue integrable on
$\mathbb{R}$ with integral $1/2$, yet $\mathcal{T}_K$ is not trace-class. -/
theorem exists_hilbertSchmidt_integrableDiag_notMem_traceClass :
    ∃ (K : Lp ℂ 2 ((volume : Measure ℝ).prod volume)) (kRep : ℝ × ℝ → ℂ) (d : ℝ → ℂ),
      K =ᵐ[(volume : Measure ℝ).prod volume] kRep ∧
      HasCompactSupport kRep ∧
      (∀ p : ℝ × ℝ, p.1 ≠ p.2 → p.2 ≠ 0 → p.1 ≠ 1 → ContinuousAt kRep p) ∧
      (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt ∧
      IsCompactOperator (hilbertSchmidtIntegralCLM K) ∧
      (∀ x : ℝ,
        (x, x) ∈ vitaliSmootheningDomain
            (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)) kRep ∧
          vitaliSmoothening
            (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)) kRep (x, x) = d x) ∧
      Integrable d volume ∧
      ∫ x, d x ∂volume = (2 : ℂ)⁻¹ ∧
      hilbertSchmidtIntegralCLM K ∉
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule :=
  ⟨UnitVolterra.kernelLp, UnitVolterra.kernel, UnitVolterra.diag, UnitVolterra.coeFn_kernelLp,
    UnitVolterra.hasCompactSupport_kernel,
    fun _ h12 h20 h11 ↦ UnitVolterra.continuousAt_kernel h12 h20 h11,
    UnitVolterra.op_def ▸ UnitVolterra.isHilbertSchmidt_op,
    UnitVolterra.op_def ▸ UnitVolterra.isCompactOperator_op,
    fun x ↦ vitaliSmoothening_eq_of_tendsto
      (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume))
      (UnitVolterra.tendsto_setAverage_kernel_diag x)
      (eventually_pos_lt_top_integrableOn_of_locallyIntegrable _
        UnitVolterra.locallyIntegrable_kernel (x, x)),
    UnitVolterra.integrable_diag, UnitVolterra.integral_diag,
    UnitVolterra.op_def ▸ UnitVolterra.op_notMem_traceClass⟩

end Witnesses

end MeasureTheory
